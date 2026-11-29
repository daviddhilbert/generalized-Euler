# Generalized Euler characteristic in power-bounded T-convex valued fields

Yimu Yin. The revised manuscript is in [`manuscript/`](manuscript)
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

## Licence

Everything in this repository, including the manuscript, is licensed under the
[Apache License 2.0](LICENSE).
