This release closes the places where the Lean formalization of v1.0.1 was narrower than the
manuscript, except for a few that are not of independent interest (listed below). The blueprint
links point to this tag.

**Manuscript.** [`manuscript/generalized-euler.pdf`](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.2/manuscript/generalized-euler.pdf)
supersedes [arXiv:1509.07695v2](https://arxiv.org/abs/1509.07695v2). The only change from v1.0.1
is in the references. For the Wilkie inequality over a trivially valued base (Theorem 2.16,
Proposition 2.21), the proofs now cite Remark 5.7 of van den Dries 1997 alongside Corollary 5.6.
For the valuation property of polynomially bounded expansions of the real field, they cite
van den Dries–Speissegger, Proposition 9.2. Statement numbering is unchanged.

**Lean formalization.** In the saturated canonical model and over a fixed small two-sorted base,
the following are now proved as the manuscript states them:

- Lemma 2.28 for every definable set, via Macpherson–Marker–Steinhorn Theorem 4.7 instead of a
  chart hypothesis;
- Lemma 3.2 for every definable function, with the value–residue separation and weak
  o-minimality derived;
- Corollary 3.4 with the val-interval clause;
- Lemma 3.12, both assertions, for atoms in products of the VF and RV sorts with named disc
  codes; the unary form of Theorem B it uses is derived from Holly normal form;
- Corollary 3.21 for closed discs, and Lemma 3.22 over a two-sorted base;
- the three consequences of the answer to Question 4.16: the split injection, the absence of an
  additive retraction, and the classification of products of RV-annuli;
- Lemmas 5.12 and 5.13 with the contraction clause;
- Lemma 5.15 without the branchwise mean value hypothesis;
- Definition 5.22 with tag-dependent foci, with its degree bound and Lemmas 5.34 and 5.36–5.38
  for such runs;
- Lemma 5.33 for RV[≤k].

No new literature input is added. The library builds in 4375 jobs and contains no `sorry`. The
new theorems and the headline theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`.

Left as is, since they are not of independent interest: direct proofs of Question 4.16 in
degrees 0 and 1 (the general answer covers them), the order bookkeeping of Remark 2.8, the
extension in Remark 2.30, Remarks 4.13 and 5.28, and uniqueness of E_Γ. Corollary 3.4 uses
saturation, the manuscript's standing assumption; without it, uniform finiteness is an explicit
premise.

**Blueprint.** [`blueprint/`](https://github.com/daviddhilbert/generalized-Euler/tree/v1.0.2/blueprint)
links 459 declarations. The
[status note](https://github.com/daviddhilbert/generalized-Euler/blob/v1.0.2/SECTIONS-2-5-LEAN-HANDOFF.md)
lists the literature inputs and the remaining differences from the manuscript.

Asset: the manuscript PDF.
