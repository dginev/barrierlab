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
use crate::derive::{Id, Interner, NOT_ALLOWED, Start};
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

/// The states of the start pattern and of every open element, one after the
/// other. A state is one pattern the remaining content may match, or
/// `NOT_ALLOWED` once it cannot. An element has more than one only if the
/// schema allows several of its name there, with different followers.
struct States {
    ids: Vec<Id>,
    /// Scratch space of [`Self::advance`].
    derived: Vec<Id>,
}

impl States {
    /// The position of state `id` of the innermost element, whose states
    /// begin at `first`; added if it is new.
    fn position_or_push(&mut self, first: usize, id: Id) -> usize {
        match self.ids[first..].iter().position(|&known| known == id) {
            Some(offset) => first + offset,
            None => {
                self.ids.push(id);
                self.ids.len() - 1
            }
        }
    }

    /// Replaces every state from `first` on by its `step`. If that rules out
    /// all of them they stay as they are, and the result is `false`.
    fn advance(&mut self, first: usize, step: impl FnMut(Id) -> Id) -> bool {
        self.derived.clear();
        self.derived
            .extend(self.ids[first..].iter().copied().map(step));
        let possible = self.derived.iter().any(|&id| id != NOT_ALLOWED);
        if possible {
            self.ids[first..].copy_from_slice(&self.derived);
        }
        possible
    }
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
    /// The schema's start pattern when error recovery is on (tree path only).
    recovery: Option<&'s Pattern>,
    stack: Vec<Frame<L>>,
    states: States,
    /// The links of every open element, in the order of `parent`. An element
    /// that error recovery opened has none.
    links: Vec<Link>,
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
            recovery: recover.then_some(&schema.start),
            stack: Vec::new(),
            states: States {
                ids: vec![start],
                derived: Vec::new(),
            },
            links: Vec::new(),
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
        let name_id = self.interner.name_id(&name);
        self.flush(true);
        let (first_parent, mut recovered) = match self.stack.last_mut() {
            Some(parent) => {
                parent.children += 1;
                (parent.first_state, parent.recovered)
            }
            None if self.seen_root => return Err(StreamError::SecondRoot),
            None => (0, false),
        };
        self.seen_root = true;
        let (first_state, first_link) = (self.states.ids.len(), self.links.len());
        for parent in first_parent..first_state {
            let starts = self
                .interner
                .starts(self.states.ids[parent], &name, name_id);
            for &Start { content, after } in starts.iter() {
                self.links.push(Link {
                    content: self.states.position_or_push(first_state, content),
                    parent,
                    after,
                });
            }
        }
        if self.links.len() == first_link {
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
            self.states.ids.push(content);
            recovered = true;
        }

        self.path.push(name);
        let bindings: Vec<(String, String)> = namespace_bindings.into_iter().collect();
        let context_id = self.interner.context_id(&bindings);
        let context = DatatypeContext::from_bindings(bindings);
        for (name, value) in attributes {
            let name_id = self.interner.name_id(&name);
            if !self.states.ids[first_state..]
                .iter()
                .any(|&state| self.interner.attribute_known_by_id(state, &name, name_id))
            {
                self.errors.push(ValidationError {
                    kind: ValidationErrorKind::UnexpectedAttribute(name),
                    path: self.path.clone(),
                    location: location.clone(),
                    recovered,
                });
                continue;
            }
            let valid = self.states.advance(first_state, |state| {
                self.interner
                    .deriv_attribute_by_id(state, &name, name_id, &value, context_id, &context)
            });
            if !valid {
                self.errors.push(ValidationError {
                    kind: ValidationErrorKind::InvalidAttributeValue(name, value),
                    path: self.path.clone(),
                    location: location.clone(),
                    recovered,
                });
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

    /// The findings so far.
    pub(crate) fn findings(&self) -> &[ValidationError<L>] {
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
        let complete = self.states.advance(frame.first_state, |state| {
            if self.interner.nullable(state) {
                state
            } else {
                NOT_ALLOWED
            }
        });
        if !complete {
            self.errors.push(ValidationError {
                kind: ValidationErrorKind::MissingContent,
                path: self.path.clone(),
                location: frame.location,
                recovered: frame.recovered,
            });
        }
        let links = &self.links[frame.first_link..];
        if !links.is_empty() {
            let first_parent = self.stack.last().map_or(0, |parent| parent.first_state);
            let (outer, states) = self.states.ids.split_at_mut(frame.first_state);
            outer[first_parent..].fill(NOT_ALLOWED);
            for links in links.chunk_by(|a, b| a.parent == b.parent) {
                // The parent moves on past what the element has turned out
                // to be; past all it could have been if its content is wrong.
                let after = links
                    .iter()
                    .filter(|link| {
                        !complete || states[link.content - frame.first_state] != NOT_ALLOWED
                    })
                    .map(|link| link.after)
                    .collect();
                outer[links[0].parent] = self.interner.choice(after);
            }
        }
        self.states.ids.truncate(frame.first_state);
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
        let mut accepted = false;
        self.states.advance(frame.first_state, |state| {
            let derived = self.interner.deriv_text(state, &text, &frame.context);
            accepted |= derived != NOT_ALLOWED;
            if blank {
                // §6.2.7 again: whitespace that is all of the content also
                // counts as no content, so the state without it remains.
                self.interner.choice(vec![state, derived])
            } else {
                derived
            }
        });
        if accepted {
            return;
        }
        let remaining = self.states.ids[frame.first_state..].to_vec();
        let remaining = self.interner.choice(remaining);
        if !blank || self.interner.wants_text(remaining) {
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

    /// Three ways to read each of the nested elements are not 3^depth states.
    #[test]
    fn ambiguity_does_not_multiply_with_depth() {
        let compiled = schema(
            "start = x
             x = element x { x?, b? } | element x { x?, c? } | element x { x, x }
             b = element b { empty }
             c = element c { empty }",
        );
        let registry = DatatypeRegistry::new();
        let mut validator = StreamValidator::<()>::new(&compiled, &registry).unwrap();
        for _ in 0..200 {
            validator.start_element(name("x"), [], [], None).unwrap();
        }
        assert!(validator.states.ids.len() <= 1 + 3 * 200);
        for _ in 0..200 {
            validator.end_element().unwrap();
        }
        assert!(validator.finish().unwrap().is_empty());
    }

    /// §4.2 and §6.2.7 mean XML's whitespace characters. A no-break space is
    /// a character like any other.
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
