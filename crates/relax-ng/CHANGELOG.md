# Changelog

All notable changes to this crate are documented here. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Releases up to 0.2.1 are described
in the git history only.

## [Unreleased]

### Added

- **API:** `StreamValidator::findings` gives the findings so far, so a caller can stop early.

### Changed

- **Validator:** an attribute whose content is plain `text` in every pattern that can match it (most
  `id`, `href`, `title`; `attribute * { text }`) is derived once, not once per value. Values that
  never repeat used to be derived anew past the 1,024-value memo. A 26 MB HTML page with 239,000
  elements validates in 87 ms instead of 853 ms; findings are unchanged.
- **Validator:** a `choice` with eight or more literals looks a value up in a set instead of
  comparing it with every literal, and a `pattern` facet no longer clones its compiled expression
  for each value. A `list` of 20,000 tokens against 400 literals takes 0.2 s instead of 2.3 s.
- **Validator:** the derivative by a text is kept where the pattern compares no text (no `data`,
  `value` or `list` in reach), instead of being derived again for every text.
- **Validator:** element and attribute names met lately are recognized by comparison, without
  hashing the name and its namespace again.

### Fixed

- **Compact syntax:** `include "…" inherit = prefix` and `external "…" inherit = prefix` hand that
  namespace to the referenced file. The clause was parsed and then ignored, so unprefixed names
  there ended up in the including file's `default namespace`, or in none. A `default namespace` now
  also reaches a referenced file in the XML syntax.
- **Compact syntax:** a quoted identifier (`\list`, `\start`) is the name without its backslash and
  never a keyword. The backslash used to stay in the name, so `element \list { … }` matched no
  document.
- **Memory:** the validator drops derivative states that no open element needs once they take
  about 17 MB. Every distinct combination of attributes is a state of its
  own, so a document that mixes many optional attributes made memory grow with its size. Findings
  are unchanged.
- **Whitespace:** only XML's whitespace characters count as whitespace. A no-break space or another
  Unicode space between elements, or inside an element whose content is `empty`, was ignored; it is
  now reported as unexpected text. XSD values are trimmed the same way.
- **Validation:** several elements of the same name in one content model, told apart by their
  attributes or content, now keep their order and number. `a*, b?` with both an `element s` also
  accepted `b` before `a` and `b` twice: a child was matched against the content of all candidates
  at once and the parent moved on as if it had been each of them.
- **Validation:** an element that contains only white space also matches a pattern for no content
  (specification 6.2.7) when another branch accepts the text but needs more after it.

## [0.2.6] - 2026-11-11

### Changed

- **Internals:** the tree path (`validate`, `validate_with_options`, `Schema::validate`) now runs
  on the `StreamValidator` core and only turns the `Element` tree into events, so there is one
  implementation of the derivation steps (barrierlab#77). Findings, their order and the opt-in
  recovery are unchanged; `Element::Location` still needs no `Clone`.

### Fixed

- **Memory:** the memo of attribute derivatives kept one entry per distinct attribute value, so
  unique ids or URLs made memory grow with document size, also in `StreamValidator`. It now holds
  at most 1,024 values per pattern and attribute name; findings are unchanged. On 1,000,000
  elements the push path peaks at 0.3 MiB instead of 302 MiB. Numbers:
  [Measured](https://casoon.github.io/barrierlab/docs/packages/relax-ng/#measured).

## [0.2.5] - 2026-11-10

### Added

- **API:** `StreamValidator` (also `Schema::stream_validator`) and `StreamError` validate a
  document from `start_element`/`text`/`end_element` events without an `Element` tree; the findings
  equal those of `validate` (barrierlab#77). No new dependencies.
- **Datatypes:** `pattern` facets accept the XSD name escapes `\i`, `\I`, `\c`, `\C` and
  character-class subtraction (`[\i-[:]]`); the `regex` crate knows neither (barrierlab#173).
- **API:** `validate_with_options`/`Schema::validate_with_options` with `ValidationOptions` add an
  opt-in recovery after an unexpected element: its subtree is checked against the element's
  definitions elsewhere in the schema, and the extra errors report `is_recovered()`. Off by
  default; the verdict and the plain error list are unchanged. The tree walk only; `StreamValidator` has no recovery (barrierlab#76).

## [0.2.4] - 2026-11-09

### Added

- **API:** feature `serialize` adds `Schema::to_bytes`/`from_bytes`, a stable, versioned binary
  form of the compiled schema that a host can build once and load instead of compiling
  (barrierlab#72). Malformed input is a `LoadError`; no new dependencies.

### Changed

- **Datatypes:** XSD `pattern` facets compile their regular expression once per thread instead of on
  every value check (barrierlab#70); results are unchanged.
- **Validator:** document names, attribute values and namespace bindings are hashed once per lookup
  instead of two to four times (name interning, value memo, table growth), still with a randomly
  seeded SipHash so documents cannot be crafted to collide. Schema validation of large real HTML
  pages is about a fifth faster (barrierlab#70); results are unchanged.

## [0.2.3] - 2026-10-31

### Changed

- **Validator:** attribute and child-element events skip every `ref` whose definition cannot
  lead to a matching name, instead of walking it each time. On real HTML pages validation does
  about half the work (astro-post-audit#109); results and their order are unchanged.
- **Validator:** patterns are interned during validation, so equal patterns are shared and
  compared by number; nullability and element and attribute derivatives are computed once per
  pattern, and `ref` is resolved by position instead of by name. On top of the change above,
  schema validation of real HTML pages runs 20–60 times faster (barrierlab#65); results are
  unchanged.

## [0.2.2] - 2026-10-27

### Fixed

- **Validator:** `validate` no longer recurses once per element nesting level; open elements are
  kept on a heap stack, so arbitrarily deep documents cannot overflow the call stack
  (auditmysite#783). Results and their order are unchanged.
