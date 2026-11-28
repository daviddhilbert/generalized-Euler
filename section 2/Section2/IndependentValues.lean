module

public import Section2.FieldTypeLift
public import Section2.QuotientInterpretation
public import Section2.RVMonomials
public import Section2.RVVectorSpace

/-! Over a proper saturated pair the value group contains two
independent values, as needed at the trivial-value base in Remark 2.27. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z

variable {L : Language.{u,v}} {E : Type w} [Field E] {K : Type z}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (g : E → PositiveField K →* PositiveField K)
  (P : E → RV0 O → RV0 O) (hP : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (hzero : ∀ x, g 0 x = 1) (hone : ∀ x, g 1 x = x)
  (hadd : ∀ e d x, g (e + d) x = g e x * g d x)
  (hmul : ∀ e d x, g (e * d) x = g e (g d x))
  (hunit : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)

set_option linter.style.haveILetI false in
theorem exists_independent_positiveFieldValues
    (proper : O.valuation.IsNontrivial)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := convexStructure O L
    ∀ R : RealizesQuotientInterpretation I (A := K) (canonicalStructure O hO P),
      (∀ x, R.rep .rv x = rv O x) →
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Unit →
      ∃ a b : PositiveField K,
        letI := unsignedValueModule O g P hP hzero hone hadd hmul hunit
        LinearIndependent E (![positiveFieldValue O a, positiveFieldValue O b]) := by
  letI := convexStructure O L
  letI := unsignedValueModule O g P hP hzero hone hadd hmul hunit
  intro R rep sat
  classical
  obtain ⟨ε, ne, small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp proper
  let a : PositiveField K := ⟨|ε|, abs_pos.mpr ne⟩
  have eqVal : O.valuation (a : K) = O.valuation ε := valuation_abs O ε
  let W := RVVariables (Unit ⊕ Unit)
  let M := canonicalStructure (L := L) O hO P
  let J := convexLanguage L
  let old : SortedTerm L E W .rv := .var (.inl ())
  let fresh : SortedTerm L E W .rv := .var (.inr ())
  let rename (i : TaggedVar W) : Unit ⊕ Unit :=
    match i with | ⟨.rv, j⟩ => j | ⟨.vf, j⟩ => j.elim
  let avoid : E ⊕ Unit → SortedFormula L E W
    | .inl e => (rvSameUnsignedValueFormula fresh (rvPowerTerm e old)).neg
    | .inr _ => (SortedFormula.equal fresh rvZeroTerm).neg
  let req (i : E ⊕ Unit) : J.Formula (Unit ⊕ Unit) :=
    (I.translate (avoid i)).relabel rename
  let forbidden : E ⊕ Unit → O.ValueGroup
    | .inl e => unsignedValue O (P e (rv O a))
    | .inr _ => 0
  let params (_ : Unit) : K := a
  have test (i : E ⊕ Unit) (x : K) :
      (req i).Realize (Sum.elim params (fun _ => x)) ↔ O.valuation x ≠ forbidden i := by
    rw [Formula.realize_relabel, R.realize_translate]
    let v := R.assignment (Sum.elim params (fun _ => x) ∘ rename)
    have hr (j : Unit ⊕ Unit) : v .rv j = rv O (Sum.elim params (fun _ => x) j) := by
      change R.assignment (Sum.elim params (fun _ => x) ∘ rename) .rv j = _
      rw [RealizesQuotientInterpretation.assignment_apply, rep]
      rfl
    change (avoid i).realize M v ↔ _
    rcases i with e | j
    · rw [show avoid (.inl e) = (rvSameUnsignedValueFormula fresh (rvPowerTerm e old)).neg from rfl,
        SortedFormula.realize_neg]
      have val := realize_rvSameUnsignedValueFormula O hO P fresh (rvPowerTerm e old) v
      change (rvSameUnsignedValueFormula fresh (rvPowerTerm e old)).realize M v ↔ _ at val
      rw [val, realize_rvPowerTerm]
      change (unsignedValue O (v .rv (.inr ())) ≠ unsignedValue O (P e (v .rv (.inl ())))) ↔ _
      rw [hr, hr, unsignedValue_rv]
      rfl
    · rw [show avoid (.inr j) = (SortedFormula.equal fresh rvZeroTerm).neg from rfl,
        SortedFormula.realize_neg]
      change fresh.realize M v ≠ rvZeroTerm.realize M v ↔ _
      rw [realize_rvZeroTerm]
      change v .rv (.inr ()) ≠ 0 ↔ O.valuation x ≠ 0
      rw [hr]
      exact (rv_eq_zero_iff O).not.trans (map_eq_zero O.valuation).not.symm
  have inj : Function.Injective (fun n : ℕ => O.valuation ((a : K) ^ n)) := by
    simpa only [map_pow, eqVal] using
      (pow_right_injective₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr ne)) small.ne)
  have finite (C : Finset (J.Formula (Unit ⊕ Unit))) (hC : (C : Set _) ⊆ Set.range req) :
      ∃ x, ∀ φ ∈ C, φ.Realize (Sum.elim params (fun _ => x)) := by
    rw [← Set.image_univ] at hC
    obtain ⟨D, _, rfl⟩ := Finset.subset_set_image_iff.mp hC
    have hf : (forbidden '' (D : Set (E ⊕ Unit))).Finite := D.finite_toSet.image _
    obtain ⟨n, hn⟩ := (hf.preimage inj.injOn).exists_notMem
    refine ⟨(a : K) ^ n, fun φ hφ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hφ
    exact (test i _).mpr (fun he => hn ⟨i, hi, he.symm⟩)
  obtain ⟨x, hx⟩ := sat params (Set.range req) finite
  have hx₀ : x ≠ 0 := (map_ne_zero O.valuation).mp
    ((test (.inr ()) x).mp (hx _ (Set.mem_range_self (f := req) (.inr ()))))
  let b : PositiveField K := ⟨|x|, abs_pos.mpr hx₀⟩
  have outside (e : E) : e • positiveFieldValue O a ≠ positiveFieldValue O b := by
    intro he
    apply (test (.inl e) x).mp (hx _ (Set.mem_range_self (f := req) (.inl e)))
    change O.valuation x = unsignedValue O (P e (rv O a))
    rw [unsignedValue_namedPower O g P hP hzero hone hadd hmul hunit, he,
      positiveFieldValue_coe, show (b : K) = |x| from rfl, valuation_abs]
  refine ⟨b, a, linearIndependent_fin2.mpr ⟨?_, outside⟩⟩
  intro hz
  have one := congrArg (fun v : Additive (O.ValueGroupˣ) => (v.toMul : O.ValueGroup)) hz
  change ((positiveFieldValue O a).toMul : O.ValueGroup) = 1 at one
  rw [positiveFieldValue_coe, eqVal] at one
  exact small.ne one

end GeneralizedEuler.Section2
