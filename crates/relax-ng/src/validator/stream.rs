//! Push validation: the one implementation of the derivative steps. The
//! tree walk in the parent module ([`validate`](crate::validate)) is a thin
//! driver that turns an [`Element`](super::Element) tree into the events
//! this validator takes. See `docs/packages/relax-ng.md` (section "Streaming validation")
//! for the event model and its limits.

use std::collections::BTreeSet;
use std::fmt;

use super::{ExpandedName, ValidationError, ValidationErrorKind, check_datatypes_supported};
use crate::CompiledSchema;
use crate::datatypes::{DatatypeContext, DatatypeError, DatatypeRegistry};
use crate::derive::{Id, Interner, NOT_ALLOWED};
use crate::grammar::Pattern;

/// A misuse of [`StreamValidator`]: the event sequence is not a single
/// well-formed element. Never a finding about the document's validity —
/// those are [`ValidationError`]s. After a `StreamError` the validator's
/// state is unspecified; discard it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StreamError {
    /// `end_element` without a matching `start_element`.
    UnbalancedEnd,
    /// A second root element started after the first one was closed.
    SecondRoot,
    /// Text other than whitespace outside the root element.
    TextOutsideRoot,
    /// `finish` before the root element was started and closed.
    Unfinished,
}

impl fmt::Display for StreamError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::UnbalancedEnd => "end_element without a matching start_element",
            Self::SecondRoot => "a second root element started",
            Self::TextOutsideRoot => "text outside the root element",
            Self::Unfinished => "the root element was not started and closed",
        })
    }
}

impl std::error::Error for StreamError {}

/// One open element: where its states and links start, and the text
/// collected since the last child boundary.
struct Frame<L> {
    first_state: usize,
    first_link: usize,
    context: DatatypeContext,
    location: Option<L>,
    /// Text since the last child boundary, not yet offered to the pattern:
    /// a `data`/`value`/`list` needs the complete run.
    pending: Option<String>,
    /// Children (elements and flushed text runs) seen so far.
    children: usize,
    /// Inside an element that was skipped as unexpected and is validated by
    /// recovery; every error found here is marked as recovered.
    recovered: bool,
}

/// If the open element turns out to have the content of state `content`,
/// `after` is what may follow it in state `parent` of its parent.
struct Link {
    content: usize,
    parent: usize,
    after: Id,
}

/// A push validator: validates one document from `start_element` /
/// `text` / `end_element` events, without a document tree. The findings
/// are the same [`ValidationError`]s, in the same order, as
/// [`validate`](crate::validate) reports for the equivalent tree — which
/// is implemented on top of this type.
///
/// `L` is the location type carried into findings (as
/// [`Element::Location`](super::Element::Location) in the tree path).
pub struct StreamValidator<'s, L> {
    interner: Interner<'s>,
    start: Id,
    /// The schema's start pattern when error recovery is on (tree path only).
    recovery: Option<&'s Pattern>,
    stack: Vec<Frame<L>>,
    /// The states of every open element, one after the other: each is a
    /// distinct pattern its remaining content may match, or `NOT_ALLOWED`
    /// once it cannot. More than one only where the schema has several
    /// elements of the same name with different followers.
    states: Vec<Id>,
    /// The links of every open element, in the order of `parent`. An element
    /// that error recovery opened has none.
    links: Vec<Link>,
    /// The next states of the innermost element, while they are derived.
    derived: Vec<Id>,
    path: Vec<ExpandedName>,
    errors: Vec<ValidationError<L>>,
    /// Depth inside an unexpected element's subtree, which is skipped.
    skipping: usize,
    seen_root: bool,
}

impl<'s, L: Clone> StreamValidator<'s, L> {
    /// Starts a validation of one document against `schema`. Like
    /// [`validate`](crate::validate), returns [`DatatypeError`] instead if
    /// `registry` cannot check every datatype the schema uses.
    pub fn new(
        schema: &'s CompiledSchema,
        registry: &'s DatatypeRegistry,
    ) -> Result<Self, DatatypeError> {
        Self::with_recovery(schema, registry, false)
    }

    /// [`new`](Self::new), optionally with the recovery after an unexpected
    /// element of [`ValidationOptions`](super::ValidationOptions), which the
    /// tree path offers.
    pub(crate) fn with_recovery(
        schema: &'s CompiledSchema,
        registry: &'s DatatypeRegistry,
        recover: bool,
    ) -> Result<Self, DatatypeError> {
        let mut checked_refs = BTreeSet::new();
        check_datatypes_supported(
            &schema.start,
            &schema.definitions,
            registry,
            &mut checked_refs,
        )?;
        for pattern in schema.definitions.values() {
            check_datatypes_supported(pattern, &schema.definitions, registry, &mut checked_refs)?;
        }
        let mut interner = Interner::new(&schema.definitions, registry);
        let start = interner.intern(&schema.start);
        Ok(Self {
            interner,
            start,
            recovery: recover.then_some(&schema.start),
            stack: Vec::new(),
            states: Vec::new(),
            links: Vec::new(),
            derived: Vec::new(),
            path: Vec::new(),
            errors: Vec::new(),
            skipping: 0,
            seen_root: false,
        })
    }

    /// An element starts. `attributes` are all of its attributes (any
    /// order, no `xmlns` declarations); `namespace_bindings` the prefix
    /// bindings in scope, as
    /// [`Element::namespace_bindings`](super::Element::namespace_bindings).
    /// `location` is carried into every finding raised against the element.
    pub fn start_element(
        &mut self,
        name: ExpandedName,
        attributes: impl IntoIterator<Item = (ExpandedName, String)>,
        namespace_bindings: impl IntoIterator<Item = (String, String)>,
        location: Option<L>,
    ) -> Result<(), StreamError> {
        if self.skipping > 0 {
            self.skipping += 1;
            return Ok(());
        }
        // Between elements only the open ones hold pattern ids.
        if self.interner.is_oversized() {
            let states = self.states.iter_mut();
            let after = self.links.iter_mut().map(|link| &mut link.after);
            self.interner
                .compact(std::iter::once(&mut self.start).chain(states).chain(after));
        }
        let name_id = self.interner.name_id(&name);
        self.flush(true);
        let (first_state, first_link) = (self.states.len(), self.links.len());
        let mut recovered = false;
        if let Some(parent) = self.stack.last_mut() {
            parent.children += 1;
            recovered = parent.recovered;
            for index in parent.first_state..first_state {
                let starts = self.interner.starts(self.states[index], &name, name_id);
                for start in starts.iter() {
                    let known = self.states[first_state..]
                        .iter()
                        .position(|&state| state == start.content);
                    let content = first_state + known.unwrap_or(self.states.len() - first_state);
                    if known.is_none() {
                        self.states.push(start.content);
                    }
                    self.links.push(Link {
                        content,
                        parent: index,
                        after: start.after,
                    });
                }
            }
        } else {
            if self.seen_root {
                return Err(StreamError::SecondRoot);
            }
            self.seen_root = true;
            let starts = self.interner.starts(self.start, &name, name_id);
            self.states.extend(starts.iter().map(|start| start.content));
        }
        if self.states.len() == first_state {
            // The parent's states stay as they are: the element is skipped,
            // never consumed.
            self.errors.push(ValidationError {
                kind: ValidationErrorKind::UnexpectedElement(name.clone()),
                path: self.path.clone(),
                location: location.clone(),
                recovered,
            });
            let guess = self
                .recovery
                .and_then(|start| self.interner.recovery_contents(start, &name));
            let Some(content) = guess else {
                self.skipping = 1;
                return Ok(());
            };
            self.states.push(content);
            recovered = true;
        }

        self.path.push(name);
        let bindings: Vec<(String, String)> = namespace_bindings.into_iter().collect();
        let context_id = self.interner.context_id(&bindings);
        let context = DatatypeContext::from_bindings(bindings);
        for (name, value) in attributes {
            let name_id = self.interner.name_id(&name);
            let (interner, states) = (&mut self.interner, &mut self.states[first_state..]);
            if !states
                .iter()
                .any(|&state| interner.attribute_known_by_id(state, &name, name_id))
            {
                self.errors.push(ValidationError {
                    kind: ValidationErrorKind::UnexpectedAttribute(name),
                    path: self.path.clone(),
                    location: location.clone(),
                    recovered,
                });
                continue;
            }
            self.derived.clear();
            self.derived.extend(states.iter().map(|&state| {
                interner.deriv_attribute_by_id(state, &name, name_id, &value, context_id, &context)
            }));
            if self.derived.iter().all(|&state| state == NOT_ALLOWED) {
                self.errors.push(ValidationError {
                    kind: ValidationErrorKind::InvalidAttributeValue(name, value),
                    path: self.path.clone(),
                    location: location.clone(),
                    recovered,
                });
            } else {
                states.copy_from_slice(&self.derived);
            }
        }
        self.stack.push(Frame {
            first_state,
            first_link,
            context,
            location,
            pending: None,
            children: 0,
            recovered,
        });
        Ok(())
    }

    /// Character data inside the current element. Consecutive calls are
    /// one run (text is merged up to the next start or end tag); an empty
    /// `text` is a no-op. Whitespace outside the root is ignored, any
    /// other text there is a [`StreamError::TextOutsideRoot`].
    pub fn text(&mut self, text: &str) -> Result<(), StreamError> {
        if self.skipping > 0 {
            return Ok(());
        }
        match self.stack.last_mut() {
            Some(_) if text.is_empty() => {}
            Some(frame) => frame.pending.get_or_insert_with(String::new).push_str(text),
            None if text.trim_ascii().is_empty() => {}
            None => return Err(StreamError::TextOutsideRoot),
        }
        Ok(())
    }

    /// [`text`](Self::text) for a run the caller already owns: moved in
    /// without a copy when no text is pending. Unlike `text`, an empty run
    /// is kept and offered to the pattern: the tree path has always done
    /// so for an `Element` that yields an empty `Content::Text`.
    pub(crate) fn text_owned(&mut self, text: String) -> Result<(), StreamError> {
        if self.skipping > 0 {
            return Ok(());
        }
        match self.stack.last_mut() {
            Some(frame) if frame.pending.is_none() => frame.pending = Some(text),
            _ => return self.text(&text),
        }
        Ok(())
    }

    /// Whether the element just started was skipped (an unexpected element
    /// without recovery): its content needs no events, only its
    /// `end_element`.
    pub(crate) fn is_skipping(&self) -> bool {
        self.skipping > 0
    }

    /// The findings so far, so a caller can report early or stop after enough
    /// of them instead of validating the rest of the document.
    pub fn findings(&self) -> &[ValidationError<L>] {
        &self.errors
    }

    /// The current element ends.
    pub fn end_element(&mut self) -> Result<(), StreamError> {
        if self.skipping > 0 {
            self.skipping -= 1;
            return Ok(());
        }
        self.flush(false);
        let Some(frame) = self.stack.pop() else {
            return Err(StreamError::UnbalancedEnd);
        };
        let interner = &mut self.interner;
        let (outer, states) = self.states.split_at_mut(frame.first_state);
        // What the element has turned out to be: every state that may end
        // here. If none may, any it could still have become.
        let mut complete = false;
        self.derived.clear();
        self.derived.extend(states.iter().map(|&state| {
            let nullable = interner.nullable(state);
            complete |= nullable;
            if nullable { state } else { NOT_ALLOWED }
        }));
        if !complete {
            self.errors.push(ValidationError {
                kind: ValidationErrorKind::MissingContent,
                path: self.path.clone(),
                location: frame.location,
                recovered: frame.recovered,
            });
            self.derived.copy_from_slice(states);
        }
        let links = &self.links[frame.first_link..];
        if let (Some(parent), false) = (self.stack.last(), links.is_empty()) {
            let mut links = links.iter().peekable();
            for (index, state) in outer.iter_mut().enumerate().skip(parent.first_state) {
                let mut after = Vec::new();
                while let Some(link) = links.next_if(|link| link.parent == index) {
                    if self.derived[link.content - frame.first_state] != NOT_ALLOWED {
                        after.push(link.after);
                    }
                }
                *state = interner.choice(after);
            }
        }
        self.states.truncate(frame.first_state);
        self.links.truncate(frame.first_link);
        self.path.pop();
        Ok(())
    }

    /// The document ends; returns the findings (empty means valid).
    /// [`StreamError::Unfinished`] if the root element is not complete.
    pub fn finish(self) -> Result<Vec<ValidationError<L>>, StreamError> {
        if !self.seen_root || !self.stack.is_empty() || self.skipping > 0 {
            return Err(StreamError::Unfinished);
        }
        Ok(self.errors)
    }

    /// Offers the collected text of the innermost element to its states as
    /// one text node. `followed` is whether a child starts right after it.
    fn flush(&mut self, followed: bool) {
        let Some(frame) = self.stack.last_mut() else {
            return;
        };
        let Some(text) = frame.pending.take() else {
            return;
        };
        // §6.2.7 weak match, as in the tree walk: whitespace-only text next to
        // other children is not offered to the pattern. "Other children" means
        // an earlier child or one that starts right after this run.
        let strip_whitespace = followed || frame.children > 0;
        frame.children += 1;
        let blank = text.trim_ascii().is_empty();
        if strip_whitespace && blank {
            return;
        }
        let (interner, states) = (&mut self.interner, &mut self.states[frame.first_state..]);
        let context = &frame.context;
        self.derived.clear();
        self.derived.extend(
            states
                .iter()
                .map(|&state| interner.deriv_text(state, &text, context)),
        );
        if self.derived.iter().any(|&state| state != NOT_ALLOWED) {
            for (state, &derived) in states.iter_mut().zip(&self.derived) {
                // Whitespace that is the only content also counts as none.
                *state = if blank {
                    interner.choice(vec![*state, derived])
                } else {
                    derived
                };
            }
        } else if !blank
            || states
                .iter()
                .all(|&state| state == NOT_ALLOWED || interner.wants_text(state))
        {
            self.errors.push(ValidationError {
                kind: ValidationErrorKind::UnexpectedText,
                path: self.path.clone(),
                location: frame.location.clone(),
                recovered: frame.recovered,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ResolveError, SchemaResolver, SchemaSource, SchemaSyntax};

    struct NoResolver;

    impl SchemaResolver for NoResolver {
        fn resolve(&self, href: &str, _base_uri: &str) -> Result<SchemaSource, ResolveError> {
            Err(ResolveError::new(format!("no includes (`{href}`)")))
        }
    }

    fn schema(text: &str) -> CompiledSchema {
        let document = crate::parse(&SchemaSource::new(
            text,
            "memory:/main.rnc",
            SchemaSyntax::Compact,
        ))
        .expect("schema parses");
        crate::simplify(&document, &NoResolver).expect("schema simplifies")
    }

    fn name(local: &str) -> ExpandedName {
        ExpandedName::new(None::<String>, local)
    }

    fn open(validator: &mut StreamValidator<'_, u32>, local: &str, at: u32) {
        validator
            .start_element(name(local), [], [], Some(at))
            .expect("events");
    }

    fn kinds(errors: &[ValidationError<u32>]) -> Vec<ValidationErrorKind> {
        errors.iter().map(|error| error.kind().clone()).collect()
    }

    #[test]
    fn reports_findings_with_path_and_location() {
        let compiled = schema("start = element a { element b { empty } }");
        let registry = DatatypeRegistry::new();
        let mut validator = StreamValidator::new(&compiled, &registry).unwrap();
        open(&mut validator, "a", 1);
        open(&mut validator, "c", 2);
        open(&mut validator, "b", 3); // inside the skipped subtree
        validator.end_element().unwrap();
        validator.end_element().unwrap();
        validator.end_element().unwrap();
        let errors = validator.finish().unwrap();
        assert_eq!(
            kinds(&errors),
            [
                ValidationErrorKind::UnexpectedElement(name("c")),
                ValidationErrorKind::MissingContent
            ]
        );
        assert_eq!(errors[0].path(), [name("a")]);
        assert_eq!(errors[0].location(), Some(&2));
        assert_eq!(errors[1].location(), Some(&1));
    }

    #[test]
    fn data_needs_the_complete_text() {
        let compiled = schema(
            "datatypes xsd = \"http://www.w3.org/2001/XMLSchema-datatypes\"\n\
             start = element n { xsd:integer }",
        );
        let registry = DatatypeRegistry::new();
        let mut validator = StreamValidator::<()>::new(&compiled, &registry).unwrap();
        validator.start_element(name("n"), [], [], None).unwrap();
        validator.text("1").unwrap();
        validator.text("2").unwrap();
        validator.end_element().unwrap();
        assert!(validator.finish().unwrap().is_empty());
    }

    #[test]
    fn whitespace_only_text_is_weak_next_to_children() {
        let compiled = schema("start = element a { element b { empty }?, text }");
        let registry = DatatypeRegistry::new();
        let mut validator = StreamValidator::<()>::new(&compiled, &registry).unwrap();
        validator.start_element(name("a"), [], [], None).unwrap();
        validator.text(" ").unwrap();
        validator.start_element(name("b"), [], [], None).unwrap();
        validator.end_element().unwrap();
        validator.end_element().unwrap();
        // The leading blank must not have consumed `text` and so
        // forbidden the following `b`.
        assert!(validator.finish().unwrap().is_empty());
    }

    /// §4.2 and §6.2.7 mean XML's four whitespace characters. A no-break
    /// space is a character like any other.
    #[test]
    fn a_no_break_space_is_not_whitespace() {
        let compiled = schema("start = element a { element b { empty }* }");
        let registry = DatatypeRegistry::new();
        for (text, expected) in [(" \t\r\n", 0), ("\u{a0}", 1)] {
            let mut validator = StreamValidator::<()>::new(&compiled, &registry).unwrap();
            validator.start_element(name("a"), [], [], None).unwrap();
            validator.text(text).unwrap();
            validator.start_element(name("b"), [], [], None).unwrap();
            validator.text(text).unwrap();
            validator.end_element().unwrap();
            validator.end_element().unwrap();
            // Next to a child and as an element's only content.
            assert_eq!(validator.finish().unwrap().len(), 2 * expected, "{text:?}");
        }
    }

    /// Which of several elements with one name a child is shows only in its
    /// attributes or content; what may follow it depends on that.
    #[test]
    fn same_named_elements_keep_their_order() {
        let by_attribute = r#"start = element r { a*, b?, c* }
            a = element s { attribute class { "a" } }
            b = element s { attribute class { "b" } }
            c = element s { attribute class { "c" } }"#;
        let by_content = r#"start = element r { a*, b?, c* }
            a = element s { "a" }
            b = element s { "b" }
            c = element s { "c" }"#;
        let by_child = r"start = element r { a*, b?, c* }
            a = element s { element a { empty } }
            b = element s { element b { empty } }
            c = element s { element c { empty } }";
        let registry = DatatypeRegistry::new();
        for (index, text) in [by_attribute, by_content, by_child].into_iter().enumerate() {
            let compiled = schema(text);
            let valid = |order: &str| {
                let mut v = StreamValidator::<()>::new(&compiled, &registry).unwrap();
                v.start_element(name("r"), [], [], None).unwrap();
                for kind in order.chars().map(String::from) {
                    let attribute = (index == 0).then(|| (name("class"), kind.clone()));
                    v.start_element(name("s"), attribute, [], None).unwrap();
                    if index == 1 {
                        v.text(&kind).unwrap();
                    } else if index == 2 {
                        v.start_element(name(&kind), [], [], None).unwrap();
                        v.end_element().unwrap();
                    }
                    v.end_element().unwrap();
                }
                v.end_element().unwrap();
                v.finish().unwrap().is_empty()
            };
            for order in ["", "a", "c", "aa", "bcc", "aabcc"] {
                assert!(valid(order), "{order} by {index}");
            }
            for order in ["ba", "ca", "cb", "bb", "abb", "bcb", "d"] {
                assert!(!valid(order), "{order} by {index}");
            }
        }
    }

    /// Two ways to read each of the nested elements are not 2^depth states.
    #[test]
    fn ambiguity_does_not_multiply_with_depth() {
        let compiled = schema(
            "start = x
             x = element x { x?, b? } | element x { x?, c? } | element x { x, x }
             b = element b { empty }
             c = element c { empty }",
        );
        let registry = DatatypeRegistry::new();
        let mut v = StreamValidator::<()>::new(&compiled, &registry).unwrap();
        for _ in 0..200 {
            v.start_element(name("x"), [], [], None).unwrap();
        }
        assert!(v.states.len() <= 3 * 200, "{}", v.states.len());
        for _ in 0..200 {
            v.end_element().unwrap();
        }
        assert!(v.finish().unwrap().is_empty());
    }

    /// §6.2.7: white space that is all of the content also matches as none.
    #[test]
    fn whitespace_as_the_only_content_also_counts_as_none() {
        let compiled = schema("start = element a { empty | (text, element b { empty }) }");
        let registry = DatatypeRegistry::new();
        for (text, findings) in [("", 0), (" ", 0), ("x", 1)] {
            let mut v = StreamValidator::<()>::new(&compiled, &registry).unwrap();
            v.start_element(name("a"), [], [], None).unwrap();
            v.text(text).unwrap();
            v.end_element().unwrap();
            assert_eq!(v.finish().unwrap().len(), findings, "{text:?}");
        }
    }

    /// Many literals are looked up instead of compared; `token` and
    /// `string` keep their equality, and other branches still count.
    #[test]
    fn many_literals_match_as_each_would() {
        let compiled = schema(
            r#"start = element a { attribute v {
                 "a b" | "c" | "d" | "e" | "f" | "g" | "h" | string "i  j" | string " k"
                 | xsd:integer | list { "l", ("m" | "n")+ }
               } }"#,
        );
        let registry = DatatypeRegistry::new();
        let valid = |value: &str| {
            let mut v = StreamValidator::<()>::new(&compiled, &registry).unwrap();
            let attribute = (name("v"), value.to_owned());
            v.start_element(name("a"), [attribute], [], None).unwrap();
            v.end_element().unwrap();
            v.finish().unwrap().is_empty()
        };
        for value in [
            "a b", " a\n b ", "c", " c ", "h", "i  j", " k", "12", "l m n",
        ] {
            assert!(valid(value), "{value:?}");
        }
        for value in ["ab", "a", "", "i j", " i  j", "k", "x", "l", "l c"] {
            assert!(!valid(value), "{value:?}");
        }
    }

    /// One derivative serves every text only where no text is compared.
    #[test]
    fn the_same_state_judges_each_text_it_compares() {
        let compiled = schema(
            r#"start = element r { (m | n)* }
               m = element m { text, element x { empty }? }
               n = element n { "one" | xsd:integer | (text, element x { empty }) }"#,
        );
        let registry = DatatypeRegistry::new();
        let mut v = StreamValidator::<&str>::new(&compiled, &registry).unwrap();
        v.start_element(name("r"), [], [], None).unwrap();
        for (element, text, valid) in [
            ("m", "one", true),
            ("n", "one", true),
            ("m", "two", true),
            ("n", "two", false),
            ("n", "2", true),
            ("n", "one", true),
        ] {
            let before = v.errors.len();
            v.start_element(name(element), [], [], Some(text)).unwrap();
            v.text(text).unwrap();
            v.end_element().unwrap();
            assert_eq!(v.errors.len() == before, valid, "{element} {text}");
        }
        v.end_element().unwrap();
    }

    #[test]
    fn misuse_is_an_explicit_error() {
        let compiled = schema("start = element a { empty }");
        let registry = DatatypeRegistry::new();
        let fresh = || StreamValidator::<()>::new(&compiled, &registry).unwrap();

        assert_eq!(fresh().end_element(), Err(StreamError::UnbalancedEnd));
        assert_eq!(fresh().text("x"), Err(StreamError::TextOutsideRoot));
        assert!(fresh().text(" \n").is_ok());
        assert_eq!(fresh().finish().unwrap_err(), StreamError::Unfinished);

        let mut validator = fresh();
        validator.start_element(name("a"), [], [], None).unwrap();
        assert_eq!(validator.finish().unwrap_err(), StreamError::Unfinished);

        let mut validator = fresh();
        validator.start_element(name("a"), [], [], None).unwrap();
        validator.end_element().unwrap();
        assert_eq!(
            validator.start_element(name("a"), [], [], None),
            Err(StreamError::SecondRoot)
        );
    }

    /// Every combination of optional attributes is a state of its own. The
    /// interner drops the ones no open element needs; that must change
    /// neither the findings nor their order, also below open elements.
    #[test]
    fn dropping_unneeded_states_changes_no_finding() {
        let schema = schema(
            r#"start = item
               item = element item {
                 attribute a { text }?, attribute b { "1" }?, attribute c { text }?,
                 attribute d { text }?, attribute e { text }?, attribute f { text }?,
                 attribute g { text }, item*, element end { empty }?
               }"#,
        );
        let registry = DatatypeRegistry::new();
        let run = |max_operands: Option<usize>| {
            let mut v = StreamValidator::<usize>::new(&schema, &registry).unwrap();
            if let Some(max) = max_operands {
                v.interner.set_max_operands(max);
            }
            let mut most = 0;
            for i in 0..600_usize {
                let attributes = ["a", "b", "c", "d", "e", "f", "g"]
                    .into_iter()
                    .enumerate()
                    .filter(|(bit, _)| ((i * 37) >> bit) & 1 == 1)
                    .map(|(bit, local)| (name(local), (1 + i % (bit + 1)).to_string()));
                v.start_element(name("item"), attributes, [], Some(i))
                    .unwrap();
                if i % 5 == 0 && i % 3 != 0 {
                    v.start_element(name("end"), [], [], Some(i)).unwrap();
                    v.end_element().unwrap();
                }
                if i % 3 != 0 {
                    v.end_element().unwrap();
                }
                most = most.max(v.interner.operands());
            }
            for _ in 0..200 {
                v.end_element().unwrap();
            }
            (v.finish().unwrap(), most)
        };
        let (all, kept) = run(None);
        let (findings, bounded) = run(Some(64));
        assert!(!all.is_empty());
        assert_eq!(findings, all);
        assert!(bounded < kept, "{bounded} < {kept}");
    }

    #[test]
    fn an_untyped_alternative_does_not_hide_a_value_constraint() {
        // `id` may be any text, but only `x` opens the branch with a child:
        // the value must not be ignored, in whichever order values arrive.
        let schema = schema(
            r#"element list { element item {
                 attribute id { text } | ( attribute id { "x" }, element sub { empty } )
               }* }"#,
        );
        let registry = DatatypeRegistry::new();
        let findings = |items: &[(&str, bool)]| {
            let mut v = StreamValidator::<()>::new(&schema, &registry).unwrap();
            v.start_element(name("list"), [], [], None).unwrap();
            for (value, child) in items {
                v.start_element(name("item"), [(name("id"), (*value).to_owned())], [], None)
                    .unwrap();
                if *child {
                    v.start_element(name("sub"), [], [], None).unwrap();
                    v.end_element().unwrap();
                }
                v.end_element().unwrap();
            }
            v.end_element().unwrap();
            v.finish().unwrap().len()
        };
        assert_eq!(findings(&[("y", false), ("x", true), ("x", false)]), 0);
        assert_eq!(findings(&[("x", true), ("y", true)]), 1);
        assert_eq!(findings(&[("y", true), ("x", true)]), 1);
    }

    #[test]
    fn many_distinct_attribute_values_past_the_memo_cap_still_validate() {
        // More distinct values than the derivative memo keeps: the findings
        // for a bad value must be the same whether it was memoised (early)
        // or not (late).
        let schema = schema(r#"element list { element item { attribute id { xsd:integer } }* }"#);
        let registry = DatatypeRegistry::new();
        let findings_with_bad_value_at = |bad: usize| {
            let mut v = StreamValidator::<()>::new(&schema, &registry).unwrap();
            v.start_element(name("list"), [], [], None).unwrap();
            for i in 0..3000 {
                let value = if i == bad {
                    "x".to_owned()
                } else {
                    i.to_string()
                };
                v.start_element(name("item"), [(name("id"), value)], [], None)
                    .unwrap();
                v.end_element().unwrap();
            }
            v.end_element().unwrap();
            v.finish().unwrap().len()
        };
        let early = findings_with_bad_value_at(5);
        assert!(early > 0);
        assert_eq!(findings_with_bad_value_at(2500), early);
    }
}
