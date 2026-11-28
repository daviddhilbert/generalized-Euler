module

public import Section4.SignedShears
public import Section2.RVCoordinatePrimitives
import all Section2.RVSplitCoordinates
import all Section2.RVVectorSpace
import all Section4.SignedShears

/-! Choose the positive value section for the actual RV sort of the
fixed base. The normalized residue coordinates then lie in that base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder GeneralizedEuler.Section2

variable {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J : Language} [J.Structure K] [J.Structure (Residue O)] {hO : IsOrderConvex O}
  {P : F → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := J) O hO P))

@[expose] def positiveRVBase
    (powers : ∀ e (x : Additive (PositiveRV O)),
      positiveRVToRV0 O (e • x).toMul = P e (positiveRVToRV0 O x.toMul)) :
    Submodule F (Additive (PositiveRV O)) where
  carrier := {x | positiveRVToRV0 O x.toMul ∈ S.carrier .rv}
  zero_mem' := by
    change positiveRVToRV0 O (1 : PositiveRV O) ∈ S.carrier .rv
    rw [positiveRVToRV0_one]
    exact S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
  add_mem' {a b} ha hb := by
    change positiveRVToRV0 O (a.toMul * b.toMul) ∈ S.carrier .rv
    rw [positiveRVToRV0_mul]
    let args : SortedArgs (CanonicalSort O) [.rv, .rv] :=
      Fin.cases (positiveRVToRV0 O a.toMul) (Fin.cases (positiveRVToRV0 O b.toMul) (fun i => i.elim0))
    exact S.closed .rvMul args (fun i => Fin.cases ha (Fin.cases hb (fun j => j.elim0)) i)
  smul_mem' e x hx := by
    change positiveRVToRV0 O (e • x).toMul ∈ S.carrier .rv
    rw [powers]
    let args : SortedArgs (CanonicalSort O) [.rv] :=
      Fin.cases (positiveRVToRV0 O x.toMul) (fun i => i.elim0)
    exact S.closed (.power e) args (fun i => Fin.cases hx (fun j => j.elim0) i)

variable (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)),
    positiveRVToRV0 O (e • x).toMul = P e (positiveRVToRV0 O x.toMul))

@[expose] def fixedBaseValueSubmodule : Submodule F (Additive O.ValueGroupˣ) :=
  (positiveRVBase O S powers).map v

@[expose] def fixedBaseResidueParameters : Set (Residue O) :=
  residueRV O ⁻¹' S.carrier .rv

include hv in
theorem valueCoordinate_mem_fixedBaseValueSubmodule (neg : rv O (-1) ∈ S.carrier .rv)
    (t : S.carrier .rv) : Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈
      fixedBaseValueSubmodule O S v powers := by
  by_cases hz : t.val = 0
  · rw [hz, RVValueSection.valueCoordinate_zero]
    exact (fixedBaseValueSubmodule O S v powers).zero_mem
  obtain ⟨x,hx⟩ := rv_surjective O t.val
  have hx₀ : x ≠ 0 := fun he => hz (hx ▸ he.symm ▸ (rv O).map_zero)
  let a : PositiveField K := ⟨|x|,abs_pos.mpr hx₀⟩
  let u := (positiveRv O).rangeRestrict a
  have hu : positiveRVToRV0 O u = rv O |x| := by
    unfold positiveRVToRV0
    exact (rv_coe_unit O (Units.mk0 a a.property.ne')).symm
  have mem : rv O |x| ∈ S.carrier .rv := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h, hx]
      exact t.property
    rw [abs_of_neg h, ← neg_one_mul, map_mul, hx]
    let args : SortedArgs (CanonicalSort O) [.rv, .rv] :=
      Fin.cases (rv O (-1)) (Fin.cases t.val (fun i => i.elim0))
    exact S.closed .rvMul args (fun i => Fin.cases neg (Fin.cases t.property (fun j => j.elim0)) i)
  refine ⟨Additive.ofMul u, show positiveRVToRV0 O u ∈ S.carrier .rv from hu.symm ▸ mem, ?_⟩
  rw [hv]
  apply congrArg Additive.ofMul
  apply Units.ext
  change (positiveValueMap O u : O.ValueGroup) = _
  rw [positiveValueMap_coe, hu, RVValueSection.coe_valueCoordinate hz, unsignedValue_rv,
    valuation_abs, ← hx, unsignedValue_rv]

include hv in
/-- The value splitting and both old-coordinate conditions used in the
fixed-base tensor presentation of Proposition 4.21. -/
theorem exists_fixedBase_linearValueSection (neg : rv O (-1) ∈ S.carrier .rv) :
    ∃ (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id),
      (∀ γ : fixedBaseValueSubmodule O S v powers, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv) ∧
      ∀ t : S.carrier .rv,
        Additive.ofMul ((linearValueSection v hv s hs).encode t.val).1 ∈ fixedBaseValueSubmodule O S v powers ∧
        ((linearValueSection v hv s hs).encode t.val).2 ∈ fixedBaseResidueParameters O S := by
  let G := fixedBaseValueSubmodule O S v powers
  have surj : Function.Surjective v := fun γ => by
    obtain ⟨t,h⟩ := positiveValueMap_surjective O γ.toMul
    exact ⟨Additive.ofMul t, (hv _).trans (congrArg Additive.ofMul h)⟩
  obtain ⟨s,hs,reps⟩ := exists_linearSection_preserving_base (E := F)
    (G := Additive (PositiveRV O)) (V := Additive O.ValueGroupˣ) v surj (positiveRVBase O S powers)
  have mem (γ : G) : positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv := reps _ γ.property
  refine ⟨s,hs,mem,?_⟩
  intro t
  let section₀ := linearValueSection v hv s hs
  have old (t : S.carrier .rv) := valueCoordinate_mem_fixedBaseValueSubmodule O S v hv powers neg t
  have preserves (t : RV0 O) (ht : t ∈ S.carrier .rv) :
      section₀.representative (RVValueSection.valueCoordinate t) ∈ S.carrier .rv :=
    mem ⟨_,old ⟨t,ht⟩⟩
  exact ⟨old t, (section₀.encode_mem_old_coordinates S preserves t).2⟩

end GeneralizedEuler.Section4
