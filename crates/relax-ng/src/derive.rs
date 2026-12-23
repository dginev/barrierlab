//! Interned patterns and memoised derivatives — the engine behind
//! [`crate::validate`] (barrierlab#65).
//!
//! The validator never derives [`Pattern`] trees directly. Every pattern it
//! touches is interned into a [`Node`] with a small numeric [`Id`]:
//! structurally equal nodes get the same id, so a derivative that comes out
//! the same as an earlier one *is* the earlier one. That makes three things
//! cheap that were expensive on trees:
//!
//! - comparing and deduplicating patterns (an id comparison),
//! - remembering per-pattern facts (nullability, whether text is wanted,
//!   the closed form of a `group` position) once instead of re-walking,
//! - remembering derivatives: real documents repeat the same element names,
//!   attributes and attribute values against the same content models over
//!   and over.
//!
//! Leaves the schema owns (`element`, `attribute`, `data`, `value`, `list`)
//! are interned by address — they are never built during validation, only
//! referenced — and `ref` by its definition's position, so neither needs a
//! string comparison at validation time.
//!
//! The rules themselves are unchanged from the tree-based validator they
//! replace: same derivative cases, same §6.2.7 handling, same
//! simplifications when building `choice`/`group`/`interleave` (`choice`
//! additionally flattens nested choices and drops duplicate branches, which
//! changes no result: `choice` is associative and idempotent).

use std::borrow::{Borrow, Cow};
use std::collections::hash_map::RandomState;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, BuildHasherDefault, Hash, Hasher};
use std::rc::Rc;

use crate::datatypes::{DatatypeContext, DatatypeRegistry, collapse_whitespace};
use crate::grammar::{Context, Param, Pattern};
use crate::simplify::{Definitions, name_class_matches};
use crate::validator::ExpandedName;

/// An interned pattern.
pub(crate) type Id = u32;

pub(crate) const EMPTY: Id = 0;
pub(crate) const NOT_ALLOWED: Id = 1;
const TEXT: Id = 2;

/// A pattern as the validator sees it: composites hold ids, leaves point
/// into the compiled schema.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Node<'s> {
    Empty,
    NotAllowed,
    Text,
    Leaf(Leaf<'s>),
    Ref(usize),
    Choice(Rc<[Id]>),
    Group(Rc<[Id]>),
    Interleave(Rc<[Id]>),
    OneOrMore(Id),
}

/// A schema-owned `element`/`attribute`/`data`/`value`/`list` pattern,
/// compared and hashed by address.
#[derive(Clone, Copy)]
struct Leaf<'s>(&'s Pattern);

impl PartialEq for Leaf<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for Leaf<'_> {}

impl Hash for Leaf<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.0, state);
    }
}

/// The `value` branches of a `choice` with a built-in type, for a lookup
/// instead of a comparison with each: a match always leaves `empty`.
struct Literals<'s> {
    /// Of type `token`, white space collapsed.
    tokens: HashSet<Cow<'s, str>>,
    /// Of type `string`.
    strings: HashSet<&'s str>,
    /// Every other branch.
    rest: Vec<Id>,
}

/// Fewer literals than this are compared one by one.
const MIN_LITERALS: usize = 8;

/// The context id of an element without namespace bindings.
const NO_BINDINGS: u32 = u32::MAX;

/// Slots for the names met lately: 2 to this power.
const RECENT_NAMES_BITS: u32 = 9;

/// A slot picked from the lengths and three bytes of the local name.
fn recent_slot(name: &ExpandedName) -> usize {
    let local = name.local.as_bytes();
    let byte = |at: usize| u64::from(local.get(at).copied().unwrap_or_default());
    let namespace = name.namespace.as_ref().map_or(0, String::len);
    let key = byte(0)
        | byte(local.len() / 2) << 8
        | byte(local.len().wrapping_sub(1)) << 16
        | (local.len() as u64) << 24
        | (namespace as u64) << 32;
    // Fibonacci hashing: the high bits depend on every bit of the key.
    (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - RECENT_NAMES_BITS)) as usize
}

/// Facts about one node, each computed the first time it is asked for.
#[derive(Clone, Copy, Default)]
struct Facts {
    nullable: Option<bool>,
    structurally_nullable: Option<bool>,
    wants_text: Option<bool>,
    accepts_text: Option<bool>,
    compares_text: Option<bool>,
    /// The derivative by any text, where none is compared.
    text_deriv: Option<Id>,
    closed: Option<Id>,
}

/// One way a child element can start: what it must contain, and what then
/// may follow it in its parent. The two belong together: which `element`
/// pattern a child matches shows only in its attributes and content, and
/// that decides what may come next.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Start {
    pub(crate) content: Id,
    pub(crate) after: Id,
}

/// One event a pattern is derived by. `group` is sequential for text,
/// unordered for attributes.
#[derive(Clone, Copy)]
enum Event<'e> {
    Attribute {
        name: &'e ExpandedName,
        name_id: u32,
        value: &'e str,
        context_id: u32,
        context: &'e DatatypeContext,
    },
    Text {
        text: &'e str,
        context: &'e DatatypeContext,
    },
}

impl Event<'_> {
    fn sequential(&self) -> bool {
        !matches!(self, Event::Attribute { .. })
    }
}

/// Multiply-rotate hashing for maps keyed only by ids and other small
/// integers the interner hands out itself. Maps keyed by document strings
/// (names, attribute values, namespace bindings) use [`KeyedMap`] instead.
#[derive(Clone, Copy, Default)]
pub(crate) struct IdHasher(u64);

impl IdHasher {
    const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(Self::SEED);
    }
}

impl Hasher for IdHasher {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

/// Most distinct attribute values memoised per (pattern, name, bindings).
const MAX_MEMOISED_VALUES: usize = 1024;

/// Operands of interned composites kept before the states no open element
/// needs are dropped ([`Interner::compact`]): about 17 MB in all, most of it
/// the memos that come with each state (240,000 MathML elements with random
/// attributes; a limit 16 times higher took 272 MB and was no faster).
const MAX_OPERANDS: usize = 1 << 18;

/// What one document name counts towards [`MAX_OPERANDS`]: the name itself
/// and its memos. A wildcard (`attribute * { text }`) accepts any number of
/// different names.
const NAME_OPERANDS: usize = 16;

type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;

/// A map for keys that come from the document (names, attribute values,
/// namespace bindings), so an attacker chooses them and the hash must resist
/// collision flooding. The key is hashed once with the standard
/// `RandomState` (SipHash, seeded randomly per map); the 64-bit result then
/// selects a bucket in a map that only mixes that value again, and keys that
/// share a hash are told apart by full comparison. Compared with a plain
/// `HashMap<K, V>` a miss followed by an insert hashes the key once, not
/// twice, and growing the table re-hashes nothing. Without the seed an
/// attacker cannot predict which keys collide, exactly as with `HashMap`.
pub(crate) struct KeyedMap<K, V> {
    state: RandomState,
    slots: IdMap<u64, Slot<K, V>>,
    len: usize,
}

enum Slot<K, V> {
    One(K, V),
    Many(Vec<(K, V)>),
}

impl<K, V> KeyedMap<K, V> {
    pub(crate) fn new() -> Self {
        Self::with_state(RandomState::new())
    }

    /// A map that hashes with `state`; maps sharing one state give the same
    /// hash for the same key, so a caller can hash once for several maps.
    pub(crate) fn with_state(state: RandomState) -> Self {
        Self {
            state,
            slots: IdMap::default(),
            len: 0,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The hash to pass to [`Self::get_hashed`] and [`Self::insert_hashed`].
    pub(crate) fn hash_of<Q: Hash + ?Sized>(&self, key: &Q) -> u64 {
        self.state.hash_one(key)
    }

    pub(crate) fn get_hashed<Q>(&self, hash: u64, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Eq + ?Sized,
    {
        match self.slots.get(&hash)? {
            Slot::One(slot_key, value) => (slot_key.borrow() == key).then_some(value),
            Slot::Many(entries) => entries
                .iter()
                .find(|(slot_key, _)| slot_key.borrow() == key)
                .map(|(_, value)| value),
        }
    }

    /// Adds `key`, which must not be present yet (callers insert after a
    /// miss of [`Self::get_hashed`] with the same hash).
    pub(crate) fn insert_hashed(&mut self, hash: u64, key: K, value: V) {
        self.len += 1;
        match self.slots.entry(hash) {
            std::collections::hash_map::Entry::Vacant(vacant) => {
                vacant.insert(Slot::One(key, value));
            }
            std::collections::hash_map::Entry::Occupied(mut occupied) => match occupied.get_mut() {
                Slot::Many(entries) => entries.push((key, value)),
                slot @ Slot::One(..) => {
                    let Slot::One(first_key, first_value) =
                        std::mem::replace(slot, Slot::Many(Vec::with_capacity(2)))
                    else {
                        unreachable!("matched One above")
                    };
                    if let Slot::Many(entries) = slot {
                        entries.push((first_key, first_value));
                        entries.push((key, value));
                    }
                }
            },
        }
    }
}

/// Interned nodes plus every memo table, for one schema and registry.
pub(crate) struct Interner<'s> {
    definitions: &'s Definitions,
    registry: &'s DatatypeRegistry,
    nodes: Vec<Node<'s>>,
    facts: Vec<Facts>,
    ids: IdMap<Node<'s>, Id>,
    /// Schema patterns already interned, by address.
    schema_ids: IdMap<usize, Id>,
    /// Each definition's interned body, by position.
    ref_targets: Vec<Option<Id>>,
    names: KeyedMap<ExpandedName, u32>,
    /// Names met lately, each at its [`recent_slot`]: a document uses few
    /// names many times, and comparing one is cheaper than hashing it. A
    /// name that loses its slot to another is still in `names`.
    recent_names: Vec<Option<(ExpandedName, u32)>>,
    contexts: KeyedMap<Vec<(String, String)>, u32>,
    starts: IdMap<(Id, u32), Rc<[Start]>>,
    attribute_known: IdMap<(Id, u32), bool>,
    attribute_value_matters: IdMap<(Id, u32), bool>,
    /// Seeds the hashes of attribute values, shared by all value maps.
    value_state: RandomState,
    attribute_derivs: IdMap<(Id, u32, u32), KeyedMap<Box<str>, Id>>,
    /// The attribute derivatives no value can change
    /// ([`Self::attribute_value_matters`]).
    untyped_attribute_derivs: IdMap<(Id, u32), Id>,
    literals: IdMap<Id, Option<Rc<Literals<'s>>>>,
    /// Recovery only ([`Self::recovery_contents`]): every `element` pattern
    /// of the schema, collected on first use.
    all_elements: Option<Vec<&'s Pattern>>,
    recovery_contents: IdMap<u32, Option<Id>>,
    /// Operands held by `nodes`, and how many are too many.
    operands: usize,
    max_operands: usize,
}

impl<'s> Interner<'s> {
    pub(crate) fn new(definitions: &'s Definitions, registry: &'s DatatypeRegistry) -> Self {
        let mut interner = Self {
            definitions,
            registry,
            nodes: Vec::new(),
            facts: Vec::new(),
            ids: IdMap::default(),
            schema_ids: IdMap::default(),
            ref_targets: vec![None; definitions.len()],
            names: KeyedMap::new(),
            recent_names: vec![None; 1 << RECENT_NAMES_BITS],
            contexts: KeyedMap::new(),
            starts: IdMap::default(),
            attribute_known: IdMap::default(),
            attribute_value_matters: IdMap::default(),
            value_state: RandomState::new(),
            attribute_derivs: IdMap::default(),
            untyped_attribute_derivs: IdMap::default(),
            literals: IdMap::default(),
            all_elements: None,
            recovery_contents: IdMap::default(),
            operands: 0,
            max_operands: MAX_OPERANDS,
        };
        for node in [Node::Empty, Node::NotAllowed, Node::Text] {
            interner.node_id(node);
        }
        interner
    }

    fn node_id(&mut self, node: Node<'s>) -> Id {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let id = Id::try_from(self.nodes.len()).expect("fewer than 2^32 distinct patterns");
        self.operands += 1 + operands(&node).len();
        self.nodes.push(node.clone());
        self.facts.push(Facts::default());
        self.ids.insert(node, id);
        id
    }

    /// Whether [`Self::compact`] is due.
    pub(crate) fn is_oversized(&self) -> bool {
        self.operands > self.max_operands
    }

    #[cfg(test)]
    pub(crate) fn operands(&self) -> usize {
        self.operands
    }

    #[cfg(test)]
    pub(crate) fn set_max_operands(&mut self, max_operands: usize) {
        self.max_operands = max_operands;
    }

    /// Forgets every pattern not reachable from `live`, and every memo and
    /// name; rewrites `live` to the new ids. Every other id becomes invalid.
    ///
    /// Each distinct combination of attributes is a state of its own, so a
    /// document can force as many as it has elements. Dropping them only
    /// costs recomputation: a memo is never needed for a result.
    pub(crate) fn compact<'i>(&mut self, live: impl Iterator<Item = &'i mut Id>) {
        let mut fresh = Self::new(self.definitions, self.registry);
        let mut moved = IdMap::default();
        for id in live {
            *id = self.copy_into(&mut fresh, &mut moved, *id);
        }
        // What is live cannot be dropped: with many open elements, wait
        // until as much again was added, so the copying stays linear.
        fresh.max_operands = self.max_operands.max(2 * fresh.operands);
        *self = fresh;
    }

    fn copy_into(&self, fresh: &mut Self, moved: &mut IdMap<Id, Id>, id: Id) -> Id {
        if let Some(&known) = moved.get(&id) {
            return known;
        }
        let node = self.node(id);
        let copied: Rc<[Id]> = operands(&node)
            .iter()
            .map(|&operand| self.copy_into(fresh, moved, operand))
            .collect();
        let copy = fresh.node_id(match node {
            Node::Choice(_) => Node::Choice(copied),
            Node::Group(_) => Node::Group(copied),
            Node::Interleave(_) => Node::Interleave(copied),
            Node::OneOrMore(_) => Node::OneOrMore(copied[0]),
            node @ (Node::Empty | Node::NotAllowed | Node::Text | Node::Leaf(_) | Node::Ref(_)) => {
                node
            }
        });
        moved.insert(id, copy);
        copy
    }

    fn node(&self, id: Id) -> Node<'s> {
        self.nodes[id as usize].clone()
    }

    /// The id for a document name, so memo keys stay small.
    pub(crate) fn name_id(&mut self, name: &ExpandedName) -> u32 {
        let slot = recent_slot(name);
        if let Some((recent, id)) = &self.recent_names[slot]
            && recent == name
        {
            return *id;
        }
        let id = self.name_id_hashed(name);
        self.recent_names[slot] = Some((name.clone(), id));
        id
    }

    fn name_id_hashed(&mut self, name: &ExpandedName) -> u32 {
        let hash = self.names.hash_of(name);
        if let Some(&id) = self.names.get_hashed(hash, name) {
            return id;
        }
        let id = u32::try_from(self.names.len()).expect("fewer than 2^32 distinct names");
        self.names.insert_hashed(hash, name.clone(), id);
        self.operands += NAME_OPERANDS;
        id
    }

    /// The id for an element's namespace bindings: attribute derivatives
    /// are only reused under the same bindings, since `QName`-typed values
    /// resolve against them.
    pub(crate) fn context_id(&mut self, bindings: &[(String, String)]) -> u32 {
        if bindings.is_empty() {
            return NO_BINDINGS;
        }
        let hash = self.contexts.hash_of(bindings);
        if let Some(&id) = self.contexts.get_hashed(hash, bindings) {
            return id;
        }
        let id = u32::try_from(self.contexts.len()).expect("fewer than 2^32 contexts");
        assert_ne!(id, NO_BINDINGS);
        self.contexts.insert_hashed(hash, bindings.to_vec(), id);
        id
    }

    /// Interns a pattern of the compiled schema.
    pub(crate) fn intern(&mut self, pattern: &'s Pattern) -> Id {
        let address = std::ptr::from_ref(pattern) as usize;
        if let Some(&id) = self.schema_ids.get(&address) {
            return id;
        }
        let id = match pattern {
            Pattern::Empty => EMPTY,
            Pattern::NotAllowed => NOT_ALLOWED,
            Pattern::Text => TEXT,
            Pattern::Element { .. }
            | Pattern::Attribute { .. }
            | Pattern::Data { .. }
            | Pattern::Value { .. }
            | Pattern::List(_) => self.node_id(Node::Leaf(Leaf(pattern))),
            Pattern::Group(values) => {
                let ids = values.iter().map(|value| self.intern(value)).collect();
                self.group(ids)
            }
            Pattern::Interleave(values) => {
                let ids = values.iter().map(|value| self.intern(value)).collect();
                self.interleave(ids)
            }
            Pattern::Choice(values) => {
                let ids = values.iter().map(|value| self.intern(value)).collect();
                self.choice(ids)
            }
            Pattern::OneOrMore(values) => {
                let inner = self.intern(&values[0]);
                if inner == NOT_ALLOWED {
                    NOT_ALLOWED
                } else {
                    self.node_id(Node::OneOrMore(inner))
                }
            }
            Pattern::Ref(name) => {
                let position = self
                    .definitions
                    .position(name)
                    .expect("RELAX NG §4.18 guarantees every ref target exists");
                self.node_id(Node::Ref(position))
            }
            Pattern::Optional(_)
            | Pattern::ZeroOrMore(_)
            | Pattern::Mixed(_)
            | Pattern::ExternalRef { .. }
            | Pattern::ParentRef(_)
            | Pattern::Grammar(_) => {
                unreachable!("resolved into other patterns by simplify_pattern")
            }
        };
        self.schema_ids.insert(address, id);
        id
    }

    /// A `ref`'s target. Following `ref` never loops: RELAX NG §4.19,
    /// checked at compile time, rules out a `ref` chain reaching itself
    /// without crossing an `element`, and `element` is a leaf here.
    fn ref_target(&mut self, position: usize) -> Id {
        if let Some(id) = self.ref_targets[position] {
            return id;
        }
        let id = self.intern(self.definitions.pattern_at(position));
        self.ref_targets[position] = Some(id);
        id
    }

    /// `choice` without `notAllowed` branches, nested choices flattened and
    /// duplicates dropped (first occurrence kept); a single branch stands
    /// for itself.
    pub(crate) fn choice(&mut self, values: Vec<Id>) -> Id {
        // Short lists are checked linearly; HTML's content-model choices
        // run to over a hundred branches, so longer ones use a set.
        const LINEAR: usize = 16;
        let mut branches: Vec<Id> = Vec::with_capacity(values.len());
        let mut seen: IdMap<Id, ()> = IdMap::default();
        let mut add = |branch: Id| {
            if branches.len() < LINEAR {
                if !branches.contains(&branch) {
                    branches.push(branch);
                }
            } else {
                if seen.is_empty() {
                    seen.extend(branches.iter().map(|&known| (known, ())));
                }
                if seen.insert(branch, ()).is_none() {
                    branches.push(branch);
                }
            }
        };
        for value in values {
            match &self.nodes[value as usize] {
                Node::NotAllowed => {}
                Node::Choice(inner) => inner.iter().for_each(|&branch| add(branch)),
                _ => add(value),
            }
        }
        match branches.len() {
            0 => NOT_ALLOWED,
            1 => branches[0],
            _ => self.node_id(Node::Choice(branches.into())),
        }
    }

    fn group(&mut self, values: Vec<Id>) -> Id {
        self.sequence(values, Node::Group)
    }

    fn interleave(&mut self, values: Vec<Id>) -> Id {
        self.sequence(values, Node::Interleave)
    }

    /// `group`/`interleave` as simplification builds them: any
    /// `notAllowed` operand makes the whole `notAllowed`, `empty` operands
    /// are dropped when others remain, and a single operand stands for
    /// itself.
    fn sequence(&mut self, mut values: Vec<Id>, wrap: fn(Rc<[Id]>) -> Node<'s>) -> Id {
        if values.contains(&NOT_ALLOWED) {
            return NOT_ALLOWED;
        }
        if values.len() > 1 {
            values.retain(|&value| value != EMPTY);
        }
        match values.len() {
            0 => EMPTY,
            1 => values[0],
            _ => self.node_id(wrap(values.into())),
        }
    }

    /// Whether `id` accepts having nothing more follow. `data`/`value`
    /// ask the registry whether it accepts the implicit empty string.
    pub(crate) fn nullable(&mut self, id: Id) -> bool {
        if let Some(known) = self.facts[id as usize].nullable {
            return known;
        }
        let result = match self.node(id) {
            Node::Empty | Node::Text => true,
            Node::NotAllowed => false,
            Node::Leaf(Leaf(pattern)) => self.leaf_nullable(pattern),
            Node::Choice(values) => values.iter().any(|&value| self.nullable(value)),
            Node::Group(values) | Node::Interleave(values) => {
                values.iter().all(|&value| self.nullable(value))
            }
            Node::OneOrMore(inner) => self.nullable(inner),
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.nullable(target)
            }
        };
        self.facts[id as usize].nullable = Some(result);
        result
    }

    fn leaf_nullable(&mut self, pattern: &'s Pattern) -> bool {
        match pattern {
            Pattern::Element { .. } | Pattern::Attribute { .. } => false,
            Pattern::Data {
                datatype,
                datatype_library,
                params,
                except,
                ..
            } => {
                let empty = DatatypeContext::empty();
                self.data_matches(datatype, datatype_library, params, "", &empty)
                    && !self.text_matches_except(except, "", &empty)
            }
            Pattern::Value {
                value,
                datatype,
                datatype_library,
                namespace,
                context,
            } => self.value_equals(
                value,
                datatype,
                datatype_library,
                namespace,
                context,
                "",
                &DatatypeContext::empty(),
            ),
            // A `list` with no text at all behaves like its inner pattern
            // seeing zero tokens: structurally, not rule-3-nullable — a
            // bare `data`/`value` slot still needs an actual token.
            Pattern::List(values) => {
                let inner = self.intern(&values[0]);
                self.structurally_nullable(inner)
            }
            _ => unreachable!("only schema leaves are interned as leaves"),
        }
    }

    /// Whether `id` is satisfied by *zero* events in the strict structural
    /// sense: unlike [`Self::nullable`], a bare `data`/`value`/`list` needs
    /// one text event to occur at all, even if its datatype would accept
    /// the empty string. That narrower rule (§6.2.7 rule 3) belongs only
    /// at the top level of an element or attribute; this one is what rule
    /// 2 needs, what decides whether a `list` has enough tokens, and what
    /// gates `group`'s sequential "skip a satisfied prefix". An
    /// `attribute` counts as satisfied: attributes are matched separately
    /// from child and token sequencing.
    pub(crate) fn structurally_nullable(&mut self, id: Id) -> bool {
        if let Some(known) = self.facts[id as usize].structurally_nullable {
            return known;
        }
        let result = match self.node(id) {
            Node::Empty | Node::Text => true,
            Node::NotAllowed => false,
            Node::Leaf(Leaf(pattern)) => match pattern {
                Pattern::Attribute { .. } => true,
                Pattern::List(values) => {
                    let inner = self.intern(&values[0]);
                    self.structurally_nullable(inner)
                }
                _ => false,
            },
            Node::Choice(values) => values
                .iter()
                .any(|&value| self.structurally_nullable(value)),
            Node::Group(values) | Node::Interleave(values) => values
                .iter()
                .all(|&value| self.structurally_nullable(value)),
            Node::OneOrMore(inner) => self.structurally_nullable(inner),
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.structurally_nullable(target)
            }
        };
        self.facts[id as usize].structurally_nullable = Some(result);
        result
    }

    /// Whether some *reachable* position in `id` is a text-desiring leaf
    /// (`text`/`data`/`value`/`list`) that a whitespace-only event, once it
    /// fails to match, must count as a real candidate for rather than be
    /// dropped as insignificant whitespace (§6.2.7). A `choice` refuses to
    /// drop only if *every* branch wants text — one that doesn't is where
    /// the whitespace harmlessly falls through. `interleave` and `group`
    /// need every operand satisfied, so one operand wanting text is
    /// enough; `group` only looks as far as its satisfied prefix reaches.
    pub(crate) fn wants_text(&mut self, id: Id) -> bool {
        if let Some(known) = self.facts[id as usize].wants_text {
            return known;
        }
        let result = match self.node(id) {
            Node::Text => true,
            Node::Empty | Node::NotAllowed => false,
            Node::Leaf(Leaf(pattern)) => matches!(
                pattern,
                Pattern::Data { .. } | Pattern::Value { .. } | Pattern::List(_)
            ),
            Node::Choice(values) => values.iter().all(|&value| self.wants_text(value)),
            Node::Interleave(values) => values.iter().any(|&value| self.wants_text(value)),
            Node::Group(values) => {
                let mut found = false;
                for &value in values.iter() {
                    found = found || self.wants_text(value);
                    if !self.structurally_nullable(value) {
                        break;
                    }
                }
                found
            }
            Node::OneOrMore(inner) => self.wants_text(inner),
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.wants_text(target)
            }
        };
        self.facts[id as usize].wants_text = Some(result);
        result
    }

    /// Whether a text event could match anywhere in `id` without crossing
    /// an `element`. If not, every text derivative of `id` is `notAllowed`
    /// and need not be computed.
    fn accepts_text(&mut self, id: Id) -> bool {
        if let Some(known) = self.facts[id as usize].accepts_text {
            return known;
        }
        let result = match self.node(id) {
            Node::Text => true,
            Node::Empty | Node::NotAllowed => false,
            Node::Leaf(Leaf(pattern)) => matches!(
                pattern,
                Pattern::Data { .. } | Pattern::Value { .. } | Pattern::List(_)
            ),
            Node::Choice(values) | Node::Group(values) | Node::Interleave(values) => {
                values.iter().any(|&value| self.accepts_text(value))
            }
            Node::OneOrMore(inner) => self.accepts_text(inner),
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.accepts_text(target)
            }
        };
        self.facts[id as usize].accepts_text = Some(result);
        result
    }

    /// Whether the derivative of `id` by a text can depend on what the text
    /// says: a `data`, `value` or `list` is reachable without crossing an
    /// `element`. If not, only `text` can match, and one derivative serves
    /// every text.
    fn compares_text(&mut self, id: Id) -> bool {
        if let Some(known) = self.facts[id as usize].compares_text {
            return known;
        }
        let result = match self.node(id) {
            Node::Empty | Node::NotAllowed | Node::Text => false,
            Node::Leaf(Leaf(pattern)) => matches!(
                pattern,
                Pattern::Data { .. } | Pattern::Value { .. } | Pattern::List(_)
            ),
            Node::Choice(values) | Node::Group(values) | Node::Interleave(values) => {
                values.iter().any(|&value| self.compares_text(value))
            }
            Node::OneOrMore(inner) => self.compares_text(inner),
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.compares_text(target)
            }
        };
        self.facts[id as usize].compares_text = Some(result);
        result
    }

    /// The closed form of a `group` position a later position's event was
    /// matched past: standard concatenation-derivative rule, D(A·B)'s
    /// "skip A" branch is D(B), so A is fixed to `empty` and cannot match
    /// more child events later. `attribute` positions stay as they are:
    /// they are matched separately, and closing one would mark a missing
    /// attribute as present.
    fn closed(&mut self, id: Id) -> Id {
        if let Some(known) = self.facts[id as usize].closed {
            return known;
        }
        let result = match self.node(id) {
            Node::Leaf(Leaf(Pattern::Attribute { .. })) => id,
            Node::Group(values) => {
                let closed = values.iter().map(|&value| self.closed(value)).collect();
                self.group(closed)
            }
            Node::Interleave(values) => {
                let closed = values.iter().map(|&value| self.closed(value)).collect();
                self.interleave(closed)
            }
            Node::Choice(values) => {
                let closed = values.iter().map(|&value| self.closed(value)).collect();
                self.choice(closed)
            }
            Node::OneOrMore(inner) => self.closed(inner),
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.closed(target)
            }
            _ => EMPTY,
        };
        self.facts[id as usize].closed = Some(result);
        result
    }

    /// Every way a child element named `name` can start in `id`; none if no
    /// position allows it. No two have the same content or the same rest:
    /// those are one, with a `choice` of the other half.
    ///
    /// In a `group` a position is only reachable once every earlier one is
    /// structurally satisfied, and the earlier ones are closed in the rest.
    pub(crate) fn starts(&mut self, id: Id, name: &ExpandedName, name_id: u32) -> Rc<[Start]> {
        if let Some(known) = self.starts.get(&(id, name_id)) {
            return Rc::clone(known);
        }
        let mut found = Vec::new();
        let node = self.node(id);
        let sequential = matches!(node, Node::Group(_));
        match node {
            Node::Leaf(Leaf(Pattern::Element {
                name: name_class,
                body,
                ..
            })) => {
                if name_class_matches(name_class, &name.namespace, &name.local) {
                    found.push(Start {
                        content: self.intern(&body[0]),
                        after: EMPTY,
                    });
                }
            }
            Node::Choice(values) => {
                for &value in values.iter() {
                    found.extend_from_slice(&self.starts(value, name, name_id));
                }
            }
            Node::Group(values) | Node::Interleave(values) => {
                for (index, &value) in values.iter().enumerate() {
                    for start in self.starts(value, name, name_id).iter() {
                        let mut rest = values.to_vec();
                        rest[index] = start.after;
                        let after = if sequential {
                            for earlier in rest.iter_mut().take(index) {
                                *earlier = self.closed(*earlier);
                            }
                            self.group(rest)
                        } else {
                            self.interleave(rest)
                        };
                        found.push(Start { after, ..*start });
                    }
                    if sequential && !self.structurally_nullable(value) {
                        break;
                    }
                }
            }
            // Consume one occurrence now, then either continue or stop.
            Node::OneOrMore(inner) => {
                let again = self.choice(vec![id, EMPTY]);
                for start in self.starts(inner, name, name_id).iter() {
                    let after = self.group(vec![start.after, again]);
                    found.push(Start { after, ..*start });
                }
            }
            Node::Ref(position) if self.definitions.may_reach_element_at(position, &name.local) => {
                let target = self.ref_target(position);
                found.extend_from_slice(&self.starts(target, name, name_id));
            }
            _ => {}
        }
        if found.len() > 1 {
            let by_after = self.united(found.iter().map(|start| (start.after, start.content)));
            let by_content = self.united(by_after.iter().map(|&(after, content)| (content, after)));
            let start = |(content, after)| Start { content, after };
            found = by_content.into_iter().map(start).collect();
        }
        let found: Rc<[Start]> = found.into();
        self.starts.insert((id, name_id), Rc::clone(&found));
        found
    }

    /// Makes one pair of all pairs with the same first pattern, in the order
    /// of their first occurrence: the second is the `choice` of theirs.
    fn united(&mut self, pairs: impl Iterator<Item = (Id, Id)>) -> Vec<(Id, Id)> {
        let mut positions: IdMap<Id, usize> = IdMap::default();
        let mut united: Vec<(Id, Vec<Id>)> = Vec::new();
        for (first, second) in pairs {
            let position = *positions.entry(first).or_insert(united.len());
            if position == united.len() {
                united.push((first, Vec::new()));
            }
            united[position].1.push(second);
        }
        united
            .into_iter()
            .map(|(first, seconds)| (first, self.choice(seconds)))
            .collect()
    }

    /// What may follow a child element named `name`, whatever it contains.
    #[cfg(test)]
    pub(crate) fn deriv_element(&mut self, id: Id, name: &ExpandedName) -> Id {
        let name_id = self.name_id(name);
        let starts = self.starts(id, name, name_id);
        self.choice(starts.iter().map(|start| start.after).collect())
    }

    /// The derivative of `id` by an attribute. `context_id` must be
    /// [`Self::context_id`] of the bindings `context` was built from.
    #[cfg(test)]
    pub(crate) fn deriv_attribute(
        &mut self,
        id: Id,
        name: &ExpandedName,
        value: &str,
        context_id: u32,
        context: &DatatypeContext,
    ) -> Id {
        let name_id = self.name_id(name);
        self.deriv_attribute_by_id(id, name, name_id, value, context_id, context)
    }

    /// [`Self::deriv_attribute`] for a name already interned with
    /// [`Self::name_id`].
    pub(crate) fn deriv_attribute_by_id(
        &mut self,
        id: Id,
        name: &ExpandedName,
        name_id: u32,
        value: &str,
        context_id: u32,
        context: &DatatypeContext,
    ) -> Id {
        self.deriv(
            id,
            Event::Attribute {
                name,
                name_id,
                value,
                context_id,
                context,
            },
        )
    }

    /// The derivative of `id` by a text value: a child text run, or one
    /// token of a `list`.
    pub(crate) fn deriv_text(&mut self, id: Id, text: &str, context: &DatatypeContext) -> Id {
        self.deriv(id, Event::Text { text, context })
    }

    fn deriv(&mut self, id: Id, event: Event<'_>) -> Id {
        match event {
            Event::Attribute { name, name_id, .. }
                if !self.attribute_value_matters(id, name, name_id) =>
            {
                if let Some(&known) = self.untyped_attribute_derivs.get(&(id, name_id)) {
                    return known;
                }
                let result = self.deriv_uncached(id, event);
                self.untyped_attribute_derivs.insert((id, name_id), result);
                result
            }
            Event::Attribute {
                name_id,
                value,
                context_id,
                ..
            } => {
                let key = (id, name_id, context_id);
                let hash = self.value_state.hash_one(value);
                if let Some(&known) = self
                    .attribute_derivs
                    .get(&key)
                    .and_then(|values| values.get_hashed(hash, value))
                {
                    return known;
                }
                let result = self.deriv_uncached(id, event);
                let state = &self.value_state;
                let values = self
                    .attribute_derivs
                    .entry(key)
                    .or_insert_with(|| KeyedMap::with_state(state.clone()));
                // Values that repeat (enumerations, flags) are worth a memo;
                // values that do not (ids, URLs, timestamps) would grow it by
                // one entry per attribute for the whole document. The cap
                // keeps memory independent of document size; the result is
                // the same either way, a full table only recomputes.
                if values.len() < MAX_MEMOISED_VALUES {
                    values.insert_hashed(hash, value.into(), result);
                }
                result
            }
            Event::Text { .. } => {
                if !self.accepts_text(id) {
                    return NOT_ALLOWED;
                }
                if self.compares_text(id) {
                    return self.deriv_uncached(id, event);
                }
                if let Some(known) = self.facts[id as usize].text_deriv {
                    return known;
                }
                let result = self.deriv_uncached(id, event);
                self.facts[id as usize].text_deriv = Some(result);
                result
            }
        }
    }

    fn deriv_uncached(&mut self, id: Id, event: Event<'_>) -> Id {
        match self.node(id) {
            Node::Empty | Node::NotAllowed => NOT_ALLOWED,
            // `text` absorbs any amount of text, including separate runs
            // between elements, so it is not used up.
            Node::Text => match event {
                Event::Text { .. } => TEXT,
                _ => NOT_ALLOWED,
            },
            Node::Leaf(Leaf(pattern)) => self.deriv_leaf(pattern, event),
            Node::Choice(values) => {
                let mut derived = Vec::new();
                if let Event::Text { text, .. } = event
                    && let Some(literals) = self.literals(id, &values)
                {
                    let collapsed = if text.bytes().any(|byte| byte.is_ascii_whitespace()) {
                        Cow::Owned(collapse_whitespace(text))
                    } else {
                        Cow::Borrowed(text)
                    };
                    if literals.tokens.contains(&collapsed) || literals.strings.contains(text) {
                        derived.push(EMPTY);
                    }
                    derived.extend(literals.rest.iter().map(|&value| self.deriv(value, event)));
                } else {
                    derived.extend(values.iter().map(|&value| self.deriv(value, event)));
                }
                self.choice(derived)
            }
            Node::Group(values) => self.deriv_positions(&values, event.sequential(), event, false),
            Node::Interleave(values) => self.deriv_positions(&values, false, event, true),
            // Consume one occurrence now, then either continue or stop.
            Node::OneOrMore(inner) => {
                let derived = self.deriv(inner, event);
                let rest = self.choice(vec![id, EMPTY]);
                self.group(vec![derived, rest])
            }
            Node::Ref(position) => {
                let may_match = match event {
                    Event::Attribute { name, .. } => self
                        .definitions
                        .may_reach_attribute_at(position, &name.local),
                    Event::Text { .. } => true,
                };
                if !may_match {
                    return NOT_ALLOWED;
                }
                let target = self.ref_target(position);
                self.deriv(target, event)
            }
        }
    }

    /// The literals among the branches `values` of the choice `id`, if there
    /// are enough of them.
    fn literals(&mut self, id: Id, values: &[Id]) -> Option<Rc<Literals<'s>>> {
        if values.len() < MIN_LITERALS || !self.registry.has_native_builtin() {
            return None;
        }
        if let Some(known) = self.literals.get(&id) {
            return known.clone();
        }
        let mut literals = Literals {
            tokens: HashSet::new(),
            strings: HashSet::new(),
            rest: Vec::new(),
        };
        for &branch in values {
            match self.nodes[branch as usize] {
                Node::Leaf(Leaf(Pattern::Value {
                    value,
                    datatype,
                    datatype_library,
                    ..
                })) if datatype_library.as_deref().unwrap_or("").is_empty() => {
                    if datatype.as_deref() == Some("string") {
                        literals.strings.insert(value);
                    } else {
                        literals.tokens.insert(collapse_whitespace(value).into());
                    }
                }
                _ => literals.rest.push(branch),
            }
        }
        let enough = values.len() - literals.rest.len() >= MIN_LITERALS;
        let result = enough.then(|| Rc::new(literals));
        self.literals.insert(id, result.clone());
        result
    }

    /// Derives every operand position `event` can match at, rebuilding the
    /// container around the one that changed. If `sequential` (`group` for
    /// child content), a position is only reachable once every earlier one
    /// is structurally satisfied, and those earlier ones are closed in the
    /// result. Otherwise (`interleave`, and `group` for attributes, which
    /// have no order) every position stays open.
    fn deriv_positions(
        &mut self,
        values: &[Id],
        sequential: bool,
        event: Event<'_>,
        interleave: bool,
    ) -> Id {
        let mut alternatives = Vec::new();
        for (index, &value) in values.iter().enumerate() {
            let derived = self.deriv(value, event);
            if derived != NOT_ALLOWED {
                let mut branch = values.to_vec();
                if sequential {
                    for earlier in branch.iter_mut().take(index) {
                        *earlier = self.closed(*earlier);
                    }
                }
                branch[index] = derived;
                alternatives.push(if interleave {
                    self.interleave(branch)
                } else {
                    self.group(branch)
                });
            }
            if sequential && !self.structurally_nullable(value) {
                break;
            }
        }
        self.choice(alternatives)
    }

    fn deriv_leaf(&mut self, pattern: &'s Pattern, event: Event<'_>) -> Id {
        let matched = match (pattern, event) {
            (
                Pattern::Attribute {
                    name: name_class,
                    body,
                    ..
                },
                Event::Attribute {
                    name,
                    value,
                    context,
                    ..
                },
            ) => {
                name_class_matches(name_class, &name.namespace, &name.local) && {
                    let body = self.intern(&body[0]);
                    self.value_matches(body, value, context)
                }
            }
            (
                Pattern::Data {
                    datatype,
                    datatype_library,
                    params,
                    except,
                    ..
                },
                Event::Text { text, context },
            ) => {
                self.data_matches(datatype, datatype_library, params, text, context)
                    && !self.text_matches_except(except, text, context)
            }
            (
                Pattern::Value {
                    value,
                    datatype,
                    datatype_library,
                    namespace,
                    context: schema_context,
                },
                Event::Text { text, context },
            ) => self.value_equals(
                value,
                datatype,
                datatype_library,
                namespace,
                schema_context,
                text,
                context,
            ),
            (Pattern::List(values), Event::Text { text, context }) => {
                let inner = self.intern(&values[0]);
                self.list_matches(inner, text, context)
            }
            _ => false,
        };
        if matched { EMPTY } else { NOT_ALLOWED }
    }

    fn data_matches(
        &self,
        datatype: &str,
        datatype_library: &Option<String>,
        params: &[Param],
        text: &str,
        context: &DatatypeContext,
    ) -> bool {
        let library = datatype_library.as_deref().unwrap_or("");
        self.registry
            .get(library)
            .expect("checked upfront by check_datatypes_supported")
            .matches(datatype, &param_pairs(params), text, context)
    }

    #[allow(clippy::too_many_arguments)]
    fn value_equals(
        &self,
        value: &str,
        datatype: &Option<String>,
        datatype_library: &Option<String>,
        namespace: &Option<String>,
        schema_context: &Context,
        text: &str,
        context: &DatatypeContext,
    ) -> bool {
        let library = datatype_library.as_deref().unwrap_or("");
        let type_name = datatype.as_deref().unwrap_or("token");
        self.registry
            .get(library)
            .expect("checked upfront by check_datatypes_supported")
            .values_equal(
                type_name,
                value,
                &schema_value_context(namespace, schema_context),
                text,
                context,
            )
    }

    fn text_matches_except(
        &mut self,
        except: &'s [Pattern],
        text: &str,
        context: &DatatypeContext,
    ) -> bool {
        except.iter().any(|item| {
            let item = self.intern(item);
            let derived = self.deriv_text(item, text, context);
            self.nullable(derived)
        })
    }

    /// Whether `text`, split on XML whitespace, matches `id` (a `list`'s
    /// inner pattern) token by token. Ends with structural nullability, not
    /// [`Self::nullable`]: a slot no token reached is not excused because
    /// its datatype would also accept the empty string.
    fn list_matches(&mut self, id: Id, text: &str, context: &DatatypeContext) -> bool {
        let mut current = id;
        for token in text.split_ascii_whitespace() {
            current = self.deriv_text(current, token, context);
            if current == NOT_ALLOWED {
                return false;
            }
        }
        self.structurally_nullable(current)
    }

    /// Whether `value` (an attribute value) satisfies `id` on its own,
    /// including §6.2.7: a whitespace-only or empty value that doesn't
    /// otherwise fit still matches if nothing in `id` wants text (e.g.
    /// `attribute id { empty }` accepts `id=" "`).
    fn value_matches(&mut self, id: Id, value: &str, context: &DatatypeContext) -> bool {
        let derived = self.deriv_text(id, value, context);
        if derived != NOT_ALLOWED && self.structurally_nullable(derived) {
            return true;
        }
        value.trim_ascii().is_empty() && !self.wants_text(id)
    }

    /// Whether some `attribute` reachable in `id` (through the same
    /// positions an attribute derivative looks at) has a name class
    /// matching `name`, whatever the value: tells "not allowed here" apart
    /// from "allowed, but wrong value".
    #[cfg(test)]
    pub(crate) fn attribute_name_known(&mut self, id: Id, name: &ExpandedName) -> bool {
        let name_id = self.name_id(name);
        self.attribute_known_by_id(id, name, name_id)
    }

    /// [`Self::attribute_name_known`] for a name already interned with
    /// [`Self::name_id`].
    pub(crate) fn attribute_known_by_id(
        &mut self,
        id: Id,
        name: &ExpandedName,
        name_id: u32,
    ) -> bool {
        if let Some(&known) = self.attribute_known.get(&(id, name_id)) {
            return known;
        }
        let result = match self.node(id) {
            Node::Leaf(Leaf(Pattern::Attribute {
                name: name_class, ..
            })) => name_class_matches(name_class, &name.namespace, &name.local),
            Node::Group(values) | Node::Interleave(values) | Node::Choice(values) => values
                .iter()
                .any(|&value| self.attribute_known_by_id(value, name, name_id)),
            Node::OneOrMore(inner) => self.attribute_known_by_id(inner, name, name_id),
            Node::Ref(position) => {
                self.definitions
                    .may_reach_attribute_at(position, &name.local)
                    && {
                        let target = self.ref_target(position);
                        self.attribute_known_by_id(target, name, name_id)
                    }
            }
            _ => false,
        };
        self.attribute_known.insert((id, name_id), result);
        result
    }

    /// Whether the derivative of `id` by an attribute `name` can depend on
    /// its value: some `attribute` reachable in `id` with a matching name
    /// class has content other than plain `text`. If not (`attribute * {
    /// text }`, most `id`/`href`/`title`s), one derivative serves every
    /// value, and ids or URLs that never repeat cost no value lookup.
    fn attribute_value_matters(&mut self, id: Id, name: &ExpandedName, name_id: u32) -> bool {
        if let Some(&known) = self.attribute_value_matters.get(&(id, name_id)) {
            return known;
        }
        let result = match self.node(id) {
            Node::Leaf(Leaf(Pattern::Attribute {
                name: name_class,
                body,
                ..
            })) => {
                name_class_matches(name_class, &name.namespace, &name.local) && {
                    let body = self.intern(&body[0]);
                    !self.is_plain_text(body)
                }
            }
            Node::Group(values) | Node::Interleave(values) | Node::Choice(values) => values
                .iter()
                .any(|&value| self.attribute_value_matters(value, name, name_id)),
            Node::OneOrMore(inner) => self.attribute_value_matters(inner, name, name_id),
            Node::Ref(position) => {
                self.definitions
                    .may_reach_attribute_at(position, &name.local)
                    && {
                        let target = self.ref_target(position);
                        self.attribute_value_matters(target, name, name_id)
                    }
            }
            _ => false,
        };
        self.attribute_value_matters.insert((id, name_id), result);
        result
    }

    /// Whether `id` is `text`, also behind `ref`s: every value matches it.
    fn is_plain_text(&mut self, id: Id) -> bool {
        match self.node(id) {
            Node::Text => true,
            Node::Ref(position) => {
                let target = self.ref_target(position);
                self.is_plain_text(target)
            }
            _ => false,
        }
    }

    /// Error recovery after an element no position allowed: the union (a
    /// `choice`) of the content of *every* `element` pattern in the schema
    /// — wherever it sits, not only where the parent would allow it —
    /// whose name class matches `name`, or `None` if the schema has no
    /// such element. A document that is valid against this union is valid
    /// against at least one definition of the name; an error against it is
    /// an error against all of them. `start` is the schema's start
    /// pattern, which `definitions` does not hold.
    pub(crate) fn recovery_contents(
        &mut self,
        start: &'s Pattern,
        name: &ExpandedName,
    ) -> Option<Id> {
        let name_id = self.name_id(name);
        if let Some(&known) = self.recovery_contents.get(&name_id) {
            return known;
        }
        if self.all_elements.is_none() {
            let mut elements = Vec::new();
            collect_elements(start, &mut elements);
            for pattern in self.definitions.values() {
                collect_elements(pattern, &mut elements);
            }
            self.all_elements = Some(elements);
        }
        let mut found = Vec::new();
        let candidates = self.all_elements.take().unwrap_or_default();
        for &pattern in &candidates {
            if let Pattern::Element {
                name: name_class,
                body,
                ..
            } = pattern
                && name_class_matches(name_class, &name.namespace, &name.local)
            {
                found.push(self.intern(&body[0]));
            }
        }
        self.all_elements = Some(candidates);
        let result = (!found.is_empty()).then(|| self.choice(found));
        self.recovery_contents.insert(name_id, result);
        result
    }
}

/// The ids a composite node is built from.
fn operands<'n>(node: &'n Node<'_>) -> &'n [Id] {
    match node {
        Node::Choice(values) | Node::Group(values) | Node::Interleave(values) => values,
        Node::OneOrMore(inner) => std::slice::from_ref(inner),
        Node::Empty | Node::NotAllowed | Node::Text | Node::Leaf(_) | Node::Ref(_) => &[],
    }
}

/// Every `element` pattern in `pattern`, nested ones included, in document
/// order. Does not follow `ref`: [`Interner::recovery_contents`] visits all
/// definitions itself.
fn collect_elements<'s>(pattern: &'s Pattern, out: &mut Vec<&'s Pattern>) {
    match pattern {
        Pattern::Element { body, .. } => {
            out.push(pattern);
            body.iter().for_each(|child| collect_elements(child, out));
        }
        Pattern::Group(values)
        | Pattern::Interleave(values)
        | Pattern::Choice(values)
        | Pattern::OneOrMore(values) => {
            values.iter().for_each(|child| collect_elements(child, out))
        }
        _ => {}
    }
}

pub(crate) fn param_pairs(params: &[Param]) -> Vec<(&str, &str)> {
    params
        .iter()
        .map(|param| (param.name.as_str(), param.value.as_str()))
        .collect()
}

/// The namespace-resolution context for a `value` pattern's *own* literal
/// text, as written in the schema — used as the "expected" side of
/// `values_equal` for `QName`/`NOTATION`-like types. Deliberately built
/// from the schema, never the document: `namespace` is §4.9's (already
/// inherited) `ns` attribute, used to resolve the literal if it's
/// unprefixed; `schema_context.namespaces` are the schema's own in-scope
/// `xmlns:` bindings, used to resolve it if it has a prefix.
fn schema_value_context(namespace: &Option<String>, schema_context: &Context) -> DatatypeContext {
    let mut bindings: Vec<(String, String)> = schema_context
        .namespaces
        .iter()
        .map(|(prefix, uri)| (prefix.clone(), uri.clone()))
        .collect();
    bindings.push((String::new(), namespace.clone().unwrap_or_default()));
    DatatypeContext::from_bindings(bindings)
}

#[cfg(test)]
mod keyed_map_tests {
    use super::KeyedMap;

    #[test]
    fn keys_sharing_a_hash_stay_distinct() {
        let mut map: KeyedMap<Box<str>, u32> = KeyedMap::new();
        for (index, key) in ["a", "b", "c"].into_iter().enumerate() {
            // A fixed hash forces every key into one bucket.
            assert_eq!(map.get_hashed(7, key), None);
            map.insert_hashed(7, key.into(), index as u32);
        }
        assert_eq!(map.len(), 3);
        assert_eq!(map.get_hashed(7, "a"), Some(&0));
        assert_eq!(map.get_hashed(7, "b"), Some(&1));
        assert_eq!(map.get_hashed(7, "c"), Some(&2));
        assert_eq!(map.get_hashed(7, "d"), None);
        assert_eq!(map.get_hashed(8, "a"), None);
    }

    #[test]
    fn lookup_by_own_hash_round_trips() {
        let mut map: KeyedMap<Box<str>, u32> = KeyedMap::new();
        let hash = map.hash_of("x");
        map.insert_hashed(hash, "x".into(), 1);
        assert_eq!(map.get_hashed(map.hash_of("x"), "x"), Some(&1));
        assert_eq!(map.get_hashed(map.hash_of("y"), "y"), None);
    }
}
