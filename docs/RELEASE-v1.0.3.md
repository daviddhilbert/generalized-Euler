This release adds errata for earlier revisions and repairs one unused definition. No theorem
changes. The blueprint links point to this tag.

**Errata.** The [README](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.3/README.md#errata)
now has an Errata section with two entries.

- At revisions before dc3239d (28 November 2026), `IsOMinimalFieldTheory` and
  `ResidueSectionsOnElementaryPullbacks` did not tie the field order to the order symbol of the
  language. No theory satisfies them, so the main theorems at those revisions hold only
  vacuously. Every tagged release, v1.0.0 and later, contains the fix. Projects pinned to an
  earlier revision should move to a release or add the premise
  `∀ F : OrderedFieldTerms L, InterpretsOrderedFieldTerms F →`.
- In v1.0.0–v1.0.2 the definition `IsPowerBoundedTheory` still had the same defect. No theorem
  used it, so no result was affected.

**Lean formalization.**

- `IsPowerBoundedTheory` now carries the same premise and has moved from `PowerBounded.lean` to
  `FieldCellTransfer.lean`, next to `IsOMinimalFieldTheory`. It is still unused.
- New module `Section2.OMinimalFieldTheoryExample` checks the repaired `IsOMinimalFieldTheory`
  on the theory of the real field in the language of ordered fields. ℝ is a model whose
  operations and order are named by the language. Tarski's o-minimality theorem, stated as an
  explicit hypothesis since it is not in Mathlib, implies `IsOMinimalFieldTheory` for this
  theory. The structure moved along the swap n ↔ −n of the integers is still a model but
  interprets no ordered-field terms, so the repaired predicate no longer covers it.

The library builds in 4376 jobs and contains no `sorry`. The new theorems and the headline
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Manuscript.** Unchanged from v1.0.2:
[`manuscript/generalized-euler.pdf`](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.3/manuscript/generalized-euler.pdf)
supersedes [arXiv:1509.07695v2](https://arxiv.org/abs/1509.07695v2).

**Blueprint.** [`blueprint/`](https://github.com/daviddhilbert/generalized-Euler/tree/v1.0.3/blueprint)
is unchanged apart from the links to this tag and the job count. The
[status note](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.3/SECTIONS-2-5-LEAN-HANDOFF.md)
lists the literature inputs and the remaining differences from the manuscript.

Asset: the manuscript PDF.
