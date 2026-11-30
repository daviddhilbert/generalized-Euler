This release repairs two literature inputs that could not be satisfied. One of them was a
hypothesis of the headline theorems, so **in v1.0.0–v1.0.3 the headline theorems held only
vacuously**. From this release on they do not. Please use v1.0.4 or later. The blueprint links
point to this tag.

**Errata.** The [README](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.4/README.md#errata)
records both defects, together with the two from earlier revisions.

- *Macpherson–Marker–Steinhorn inputs without density.* `MMSBijectionDimension`, which records
  Macpherson–Marker–Steinhorn, Theorem 4.7, quantified over all linearly ordered structures with
  a weakly o-minimal theory and definable-closure exchange, without asking the order to be
  dense. In a discrete order every nonempty set has full dimension, so the statement is false:
  in a one-point structure the unique bijection from M¹ onto M² is definable and relates sets of
  dimensions 1 and 2. `generalized_euler_main` and `generalized_euler_main_canonical` assume it,
  as do `canonical_fixed_base_integration_and_euler_unconditional`,
  `canonical_value_fiber_dimension` and `ordinaryRVProjectionLaws_of_mms`.
- *`RestrictedAnalyticHahnFacts` had no instances.* Its field `(L.completeTheory ℝ).IsUniversal`
  asked that every sentence true in ℝ be a universal formula, in the syntactic sense of
  Mathlib's `Theory.IsUniversal`. No complete theory of a nonempty structure satisfies this, so
  `existsUnique_restrictedAnalyticHahnExpansion` held only vacuously. The Example 2.10 theorem
  `restrictedAnalyticHahn_canonicalModel` does not use this structure and was not affected.

**Lean formalization.**

- `MMSBijectionDimension`, `MMSFiniteUnionDimension` and `MMSRankDimension` now assume a dense
  order without endpoints. The RV sort and the field satisfy this. No proof changed beyond
  supplying these instances for the RV sort. New: `not_MMSBijectionDimension_of_discrete`
  proves the old statement false.
- `RestrictedAnalyticHahnFacts.universal` now states what DMM (1994), Theorem 2.14 says: a
  universal theory `T₀` true in ℝ such that `T₀ ⊨ᵇ φ` for every sentence `φ` true in ℝ. New:
  `not_isUniversal_completeTheory` proves the old field impossible.
- Removed the unused `exists_qf_equivalent_of_canonical_representative_step`, whose hypotheses
  did not tie the field operations and order to the language. The proof of Theorem 2.16 makes
  the same reduction through `CanonicalQEModel`, whose instances are tied.

How these were found: the Hahn defect was reported from a project that uses this library. The
MMS defect turned up in a check of every hypothesis of the two headline theorems and of the
Prop-valued definitions in Sections 2–5. That check covered instances not tied to the language,
syntactic classes applied to complete theories, free topologies, global statements and
structures that nothing constructs, and found nothing else that makes a used theorem vacuous.

The library builds in 4376 jobs and contains no `sorry`. The headline theorems and the new
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Manuscript.** Unchanged from v1.0.2:
[`manuscript/generalized-euler.pdf`](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.4/manuscript/generalized-euler.pdf)
supersedes [arXiv:1509.07695v2](https://arxiv.org/abs/1509.07695v2).

**Blueprint.** [`blueprint/`](https://github.com/daviddhilbert/generalized-Euler/tree/v1.0.4/blueprint)
is unchanged apart from the links to this tag and the line links to the three MMS definitions.
The [status note](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.4/SECTIONS-2-5-LEAN-HANDOFF.md)
lists the literature inputs and the remaining differences from the manuscript.

Asset: the manuscript PDF.
