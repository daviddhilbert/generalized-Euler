module

public import Section5.TwoCellAnnotation
public import Section5.TaggedTwoCellContractionOrders

/-! Lemma 5.26. Let `A ⊆ VF² × RV^m` be a fixed-base definable family with
finite fibers over its field tuples and selected head start, so an object of
`VF_*` when the head start is empty. There is a fixed-base definable
injection `f` of `A` into `VF² × RV^l` fixing both field coordinates and
retaining every old RV coordinate, hence relatively unary in both field
coordinates, and there are standard contractions in the sense of
Definition 5.22 of `f(A)` in the two orders whose graded terminal classes
are equal.

The injection is the annotation of Lemma 5.20, after which every fiber over
the RV tags is a 2-cell, and the standard contractions are those of the
tagged form of Lemma 5.25. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- Lemma 5.26. For every fixed-base definable family `A` with two field
coordinates and finite fibers there are a fixed-base definable bijection `f`
of `A` onto a family `B` which fixes both field coordinates and keeps every
old RV coordinate (so it is relatively unary in both coordinates, and the
old selected labels stay selected), and standard contractions of `B` in the
two orders of the field coordinates with equal graded terminal classes. -/
theorem two_cell_standard_contractions
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (A : RetainedFieldFamily 𝓜 S 2 k) (zero : S.carrier .rv) (hz : zero.val = 0) :
    ∃ (B : RetainedFieldFamily 𝓜 S 2 k) (old : A.tags → B.tags)
      (f : MixedGraphIso 𝓜 S
        {a : SortedAssignment Z (MixedVariables 2 A.tags) | mixedTuple a ∈ A.carrier}
        {b : SortedAssignment Z (MixedVariables 2 B.tags) | mixedTuple b ∈ B.carrier})
      (U V : RetainedFieldFamily 𝓜 S 0 (k+2)) (a b : ℕ) (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
      (∀ x, (f.equiv x).val .vf = x.val .vf) ∧ (∀ x, (f.equiv x).val .rv ∘ old = x.val .rv) ∧
      B.select = old ∘ A.select ∧
      TaggedHeadContractionRun B U ∧ TaggedHeadContractionRun (B.permuteVF (Equiv.swap 0 1)) V ∧
      U.terminalGradedClass idx zero hz = V.terminalGradedClass idy zero hz := by
  obtain ⟨B,G,old,f,_,sel,fix,keep⟩ := two_cell_annotation S head chart he small A
  obtain ⟨U,V,a,b,idx,idy,ru,rv,eq⟩ := tagged_two_cell_contraction_orders S head chart he small B G zero hz
  exact ⟨B,old,f,U,V,a,b,idx,idy,fix,keep,sel,ru,rv,eq⟩

/-- Lemma 5.26 for an object of `VF_*`, that is, with empty head start. -/
theorem two_cell_standard_contractions_VF
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (A : RetainedFieldFamily 𝓜 S 2 0) (zero : S.carrier .rv) (hz : zero.val = 0) :
    ∃ (B : RetainedFieldFamily 𝓜 S 2 0) (old : A.tags → B.tags)
      (f : MixedGraphIso 𝓜 S
        {a : SortedAssignment Z (MixedVariables 2 A.tags) | mixedTuple a ∈ A.carrier}
        {b : SortedAssignment Z (MixedVariables 2 B.tags) | mixedTuple b ∈ B.carrier})
      (U V : RetainedFieldFamily 𝓜 S 0 2) (a b : ℕ) (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
      (∀ x, (f.equiv x).val .vf = x.val .vf) ∧ (∀ x, (f.equiv x).val .rv ∘ old = x.val .rv) ∧
      TaggedHeadContractionRun B U ∧ TaggedHeadContractionRun (B.permuteVF (Equiv.swap 0 1)) V ∧
      U.terminalGradedClass idx zero hz = V.terminalGradedClass idy zero hz := by
  obtain ⟨B,old,f,U,V,a,b,idx,idy,fix,keep,_,ru,rv,eq⟩ :=
    two_cell_standard_contractions S head chart he small A zero hz
  exact ⟨B,old,f,U,V,a,b,idx,idy,fix,keep,ru,rv,eq⟩

end GeneralizedEuler.Section5
