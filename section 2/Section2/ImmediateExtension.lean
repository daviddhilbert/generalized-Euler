module

public import Section2.LeadingTermMap
public import Section2.LeadingTermPower

/-! Valuation and residue calculations for Lemma 2.22. -/

public section

namespace GeneralizedEuler.Section2

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The set of leading terms represented in a field substructure. -/
@[expose]
def fieldRV (A : Subfield K) : Set (RV0 O) := rv O '' (A : Set K)

/-- Weak immediacy in the multiplicative value convention. Every
approximation by the base can be improved. -/
def IsWeaklyImmediate (A : Subfield K) (a : K) : Prop :=
  ∀ c ∈ A, ∃ d ∈ A, O.valuation (a - d) < O.valuation (a - c)

theorem weaklyImmediate_of_old_translates {A : Subfield K} {a : K} (ha : a ∉ A)
    (h : ∀ c ∈ A, rv O (a - c) ∈ fieldRV O A) :
    IsWeaklyImmediate O A a := by
  intro c hc
  obtain ⟨e, he, hrv⟩ := h c hc
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (fun hac => ha (hac.symm ▸ hc))
  refine ⟨c + e, A.add_mem hc he, ?_⟩
  have hv := (rv_eq_rv_iff_valuation O hac).mp hrv
  rw [sub_add_eq_sub_sub, ← neg_sub e, O.valuation.map_neg]
  exact hv

theorem old_translates_of_weaklyImmediate {A : Subfield K} {a : K}
    (h : IsWeaklyImmediate O A a) (c : K) (hc : c ∈ A) :
    rv O (a - c) ∈ fieldRV O A := by
  obtain ⟨d, hd, hv⟩ := h c hc
  have hac : a - c ≠ 0 := by
    intro hac
    rw [hac, map_zero] at hv
    exact (not_lt_of_ge zero_le) hv
  refine ⟨d - c, A.sub_mem hd hc, (rv_eq_rv_iff_valuation O hac).mpr ?_⟩
  rw [sub_sub_sub_cancel_right, ← neg_sub a, O.valuation.map_neg]
  exact hv

/-- Weak immediacy transfer for a specified one-generator elementary
extension. The direct residue-property argument is given below. -/
def WeakImmediacyTransfer (A B : Subfield K) (a : K) : Prop :=
  IsWeaklyImmediate O A a → ∀ y ∈ B, y ∉ A → IsWeaklyImmediate O A y

/-- In the no-new-translate case, Tyne's result gives equality of the entire
RV images. This includes preservation of both values and residues. -/
theorem fieldRV_eq_of_old_translates {A B : Subfield K} {a : K}
    (hab : A ≤ B) (ha : a ∉ A) (htyne : WeakImmediacyTransfer O A B a)
    (h : ∀ c ∈ A, rv O (a - c) ∈ fieldRV O A) :
    fieldRV O B = fieldRV O A := by
  have hweak := htyne (weaklyImmediate_of_old_translates O ha h)
  apply Set.Subset.antisymm
  · rintro t ⟨y, hy, rfl⟩
    by_cases hyA : y ∈ A
    · exact ⟨y, hyA, rfl⟩
    · simpa only [sub_zero] using
        old_translates_of_weaklyImmediate O (hweak y hy hyA) 0 A.zero_mem
  · exact Set.image_mono hab

/-- Residues represented by elements of the old field. -/
@[expose] def fieldResidues (A : Subfield K) : Set (Residue O) :=
  IsLocalRing.residue O '' {x : O | (x : K) ∈ A}

/-- Tyne's Residue Property, Theorem 13.4, for one field adjunction.
A new residue is witnessed by an affine expression in the generator. -/
@[expose] def TyneResidueProperty (A B : Subfield K) (a : K) : Prop :=
  (∃ y : O, (y : K) ∈ B ∧ IsLocalRing.residue O y ∉ fieldResidues O A) →
  ∃ c ∈ A, ∃ d ∈ A, ∃ h : c * a - d ∈ O,
    IsLocalRing.residue O ⟨c * a - d, h⟩ ∉ fieldResidues O A

theorem rv_not_old_of_new_residue {A : Subfield K} {y : O}
    (hy : IsLocalRing.residue O y ∉ fieldResidues O A) : rv O y.val ∉ fieldRV O A := by
  rintro ⟨c, hc, he⟩
  have hc' : c ∈ O := (O.valuation_le_one_iff _).mp (by
    rw [show O.valuation c = O.valuation y.val by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) he]
    exact (O.valuation_le_one_iff _).mpr y.property)
  refine hy ⟨⟨c, hc'⟩, hc, ?_⟩
  have h := congrArg (rvResidue O) he
  rwa [rvResidue_rv, rvResidue_rv, totalResidue_of_mem O hc', totalResidue_of_mem O y.property] at h

theorem new_residue_of_new_rv_at_old_value {A B : Subfield K} (hAB : A ≤ B) {y : K}
    (hy : y ∈ B) (hnew : rv O y ∉ fieldRV O A)
    (hvalue : O.valuation y ∈ O.valuation '' (A : Set K)) :
    ∃ z : O, (z : K) ∈ B ∧ IsLocalRing.residue O z ∉ fieldResidues O A := by
  obtain ⟨c, hc, he⟩ := hvalue
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hnew ⟨0, A.zero_mem, rfl⟩
  have hc0 : c ≠ 0 := (map_ne_zero O.valuation).mp
    (he.trans_ne ((map_ne_zero O.valuation).mpr hy0))
  have hunit : O.valuation (y / c) = 1 := by
    rw [map_div₀, he, div_self ((map_ne_zero O.valuation).mpr hy0)]
  let z : O := ⟨y / c, (O.valuation_le_one_iff _).mp hunit.le⟩
  refine ⟨z, B.div_mem hy (hAB hc), ?_⟩
  rintro ⟨d, hd, hdres⟩
  have hz := (IsLocalRing.residue_ne_zero_iff_isUnit z).mpr ((O.valuation_eq_one_iff z).mpr hunit)
  have hv : rv O d.val = rv O z.val := by
    rw [← residueRV_residue_of_ne_zero O d (hdres.trans_ne hz), hdres,
      residueRV_residue_of_ne_zero O z hz]
  apply hnew
  refine ⟨d.val * c, A.mul_mem hd hc, ?_⟩
  rw [map_mul, hv]
  change rv O (y / c) * rv O c = rv O y
  rw [← map_mul, div_mul_cancel₀ _ hc0]

/-- Turn Tyne's affine residue witness into a new translated leading term. -/
theorem exists_new_translate_of_tyne_residue_property {A B : Subfield K} {a : K}
    (hRes : TyneResidueProperty O A B a)
    (hNew : ∃ y : O, (y : K) ∈ B ∧ IsLocalRing.residue O y ∉ fieldResidues O A) :
    ∃ d ∈ A, rv O (a - d) ∉ fieldRV O A := by
  obtain ⟨c, hc, d, hd, h, fresh⟩ := hRes hNew
  have hc0 : c ≠ 0 := by
    intro hc0
    apply fresh
    exact ⟨_, by simpa [hc0] using A.neg_mem hd, rfl⟩
  have hnew := rv_not_old_of_new_residue O fresh
  refine ⟨d / c, A.div_mem hd hc, ?_⟩
  rintro ⟨z, hz, he⟩
  apply hnew
  refine ⟨c * z, A.mul_mem hc hz, ?_⟩
  rw [map_mul, he, ← map_mul, mul_sub, mul_div_cancel₀ _ hc0]

/-- Over a trivially valued base, a new field element has a translate
with a new leading term. This is the first step of the trivial-base case
of Lemma 2.22. -/
theorem exists_new_translate_of_trivial_base {A : Subfield K} {a : K} (ha : a ∉ A)
    (htriv : ∀ x ∈ A, x ≠ 0 → O.valuation x = 1) :
    ∃ d ∈ A, rv O (a - d) ∉ fieldRV O A := by
  by_cases h : rv O a ∈ fieldRV O A
  · obtain ⟨c, hc, hrv⟩ := h
    have ha0 : a ≠ 0 := fun he => ha (he.symm ▸ A.zero_mem)
    have hc0 : c ≠ 0 := by
      intro he
      rw [he, map_zero, eq_comm, rv_eq_zero_iff] at hrv
      exact ha0 hrv
    refine ⟨c, hc, ?_⟩
    rintro ⟨d, hd, hrd⟩
    have hval : O.valuation (a - c) < 1 := by
      simpa only [htriv c hc hc0] using (rv_eq_rv_iff_valuation O hc0).mp hrv.symm
    have hd0 : d ≠ 0 := by
      intro he
      rw [he, map_zero, eq_comm, rv_eq_zero_iff, sub_eq_zero] at hrd
      exact ha (hrd.symm ▸ hc)
    have hvalue := congrArg (unsignedValue O) hrd
    rw [unsignedValue_rv, unsignedValue_rv, htriv d hd hd0] at hvalue
    exact (ne_of_lt hval) hvalue.symm
  · exact ⟨0, A.zero_mem, by simpa only [sub_zero]⟩

end GeneralizedEuler.Section2
