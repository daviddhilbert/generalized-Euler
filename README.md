# Generalized Euler characteristic in power-bounded T-convex valued fields

The revised manuscript is in [`manuscript/`](manuscript)
([PDF](manuscript/generalized-euler.pdf), [LaTeX source](manuscript/generalized-euler.tex)).
It supersedes [arXiv:1509.07695v2](https://arxiv.org/abs/1509.07695v2): errors and gaps in v2
are corrected, Question 4.16 is answered in every degree, and the introduction states the
standing hypotheses on the base.

## Lean formalization

Sections 2–5 are formalized in Lean 4.35.0 with Mathlib, in four Lake packages
(`section 2` … `section 5`). The headline theorem
`GeneralizedEuler.Section5.generalized_euler_main`
([`HeadlineTheorem.lean`](section%205/Section5/HeadlineTheorem.lean)) starts from a two-sorted
structure satisfying the axioms Ax. 1–10 of Definition 2.7 and a base as in Hypothesis 5.11. In a
saturated canonical elementary extension it proves Theorem 5.40 (the semiring isomorphism ∫₊ with
K₊VF[k] ≅ K₊RV[≤k]/isp), Theorem 5.41 (the ring isomorphism onto ℤ^(2)[X] ≅ ℤ × ℤ and the two
Euler characteristics as its projections) and Theorem 5.42 (relative Fubini). Results from the
literature cited in the manuscript are explicit hypotheses. The library contains no `sorry`, and
the headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

Build everything from the `section 5` folder:

```sh
lake build Section2 Section3 Section4 Section5
```

- [Status note](SECTIONS-2-5-LEAN-HANDOFF.md): literature inputs, where each numbered result is,
  conventions and limitations.
- [Blueprint](blueprint): the numbered statements with their Lean declarations and dependency
  graph. Each section folder has a README with finer coverage.

## Errata

**Vacuous main theorems before v1.0.0.** At revisions before
[dc3239d](https://github.com/daviddhilbert/generalized-Euler/commit/dc3239d8f1c93f6dfced9312cd8072cdce32e1a3)
(28 November 2026), the predicates `IsOMinimalFieldTheory` (in
[`FieldCellTransfer.lean`](section%202/Section2/FieldCellTransfer.lean)) and
`ResidueSectionsOnElementaryPullbacks` asked for o-minimality with respect to any field order on
a model, without tying that order to the order symbol of the language. No theory satisfies them.
For example, if a model's structure is transported along the swap n ↔ −n of the positive and
negative integers, the result is still a model, but the definable set {x ≤ 0} then has every
positive integer as an isolated point. Every theorem at those revisions that assumes these
predicates for a theory with a model therefore holds only vacuously, and `#print axioms` does not
show this. Commit dc3239d adds the premise `∀ F : OrderedFieldTerms L,
InterpretsOrderedFieldTerms F →` to both predicates, so they speak only of the order named by
the language. All tagged releases (v1.0.0 and later) contain the fix. Projects pinned to an
earlier revision should move to v1.0.0 or later, or add the same premise.
[`OMinimalFieldTheoryExample.lean`](section%202/Section2/OMinimalFieldTheoryExample.lean) checks
the repaired predicate on the theory of the real field: ℝ is a model whose operations and order
are named by the language, Tarski's theorem (stated as a hypothesis, since it is not in Mathlib)
implies `IsOMinimalFieldTheory` for this theory, and the swapped structure above is a model that
the repaired predicate no longer covers.

**Untied `IsPowerBoundedTheory` up to v1.0.2.** In v1.0.0–v1.0.2 the definition
`IsPowerBoundedTheory` (then in `section 2/Section2/PowerBounded.lean`) still had the defect
described above: it asked for power boundedness with respect to any field order on a real closed
model, not the order named by the language, and so presumably holds for no theory with such a
model. No theorem used it, so no result was affected. On main after v1.0.2 it is in
[`FieldCellTransfer.lean`](section%202/Section2/FieldCellTransfer.lean) and carries the same
premise `∀ F : OrderedFieldTerms L, InterpretsOrderedFieldTerms F →`.

## Licence

Everything in this repository, including the manuscript, is licensed under the
[Apache License 2.0](LICENSE).
