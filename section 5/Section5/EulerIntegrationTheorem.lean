module

public import Section5.FieldEulerCharacters
public import Section5.TwoPointEulerRing
import all Section5.IntegrationIsomorphism
import all Section4.ValueScissors
import all Section4.ResidueScissors
import all Section4.DegreeZeroInclusion
import all Section4.EulerRetractions

/-! Theorem 5.41 in the form of the manuscript, over a fixed base.

`GradedEulerIsomorphism` is the data of Remark 4.23 and Proposition 4.24:
a ring isomorphism `ggk RV[*] ≅ ℤ[X, Y^{(2)}]` given on `ggk Γ[*]` by the
pair of the geometric and bounded graded Euler maps, on `ggk RES[*]` by
the residue Euler map followed by the involution `X ↦ -X`, and sending
`1_K + [P] = 1 + [RV°°] - [1]` to `1 + 2YX + X`. It induces
`E_Γ : ggk RV[*]/(1_K + [P]) ≅ ℤ^{(2)}[X]`, and `E_{Γ,g}`, `E_{Γ,b}` are
`E_Γ` followed by the geometric and bounded evaluations.

With the integration hypotheses, `∫^G` is the groupification of `∫₊`
(the quotient by the elementary ideal is `ringIntegrationEquiv`)
followed by `E_Γ`, and `∫^R_g`, `∫^R_b` are the compositions with
`E_{Γ,g}`, `E_{Γ,b}`. They are the only ring homomorphisms to `ℤ`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder
open SemiringGroupification
open GeneralizedEuler.Section4.ValueObject

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (neg : rv O (-1) ∈ S.carrier .rv)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "lab" => signedLabel O hO
local notation "ℛ" => RVSemiring 𝓜 S
local notation "idealValues" => allSigns (Z := SignTypeˣ) (lowerRay (V := Additive O.ValueGroupˣ))

omit [TopologicalSpace K] in
/-- The ideal `(1_K + [P])` of Theorem 5.41: `1_K + [P] = 1 + [RV°°] - [1]`. -/
theorem elementaryBlowupIdeal_eq_span :
    elementaryBlowupIdeal O hO power S neg =
      Ideal.span {1 + of ℛ (multiplierClass O hO power S neg) - of ℛ (residuePointClass O hO power S)} := by
  rw [elementaryBlowupIdeal,map_add,map_one]

/-- Remark 4.23 and Proposition 4.24 over the base: the graded ring
isomorphism `ggk RV[*] ≅ ℤ[X, Y^{(2)}]` from the residue Euler map and
the two value Euler maps. The value maps are normalized by the unit
point and the signed punctured ideal values `±(0,1)`, whose sharp is
`RV°°`: the geometric one gives `-2` (each open ray `-1`), the bounded
one `0`. -/
structure GradedEulerIsomorphism {JS : Language} [JS.Structure (SignedValueGroup O)]
    (A : Set (SignedValueGroup O))
    (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
      isRVSet 𝓜 S (sharp 𝓜 lab D))
    (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
      ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent 𝓜 S.carrier (sharp 𝓜 lab D) (sharp 𝓜 lab C)) where
  /-- The residue Euler characteristic `χ_K` on `K₊ RES[*]`. -/
  residueEuler : ResidueSemiring 𝓜 S lab →+* ℤ
  /-- The geometric value Euler characteristic `χ_{Γ,g}`. -/
  geometric : SemiringOfSets (J := JS) A →+* ℤ
  /-- The bounded value Euler characteristic `χ_{Γ,b}`. -/
  bounded : SemiringOfSets (J := JS) A →+* ℤ
  unitDefinable : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O))
  idealDefinable : A.Definable JS idealValues
  residue_point : residueEuler (residueClass (residuePointObject O hO power S)
    (residuePoint_finite O hO power S lab)) = 1
  residue_line : residueEuler (residueClass (sharpObject 𝓜 S lab {1} (defSharp unitDefinable))
    (sharp_residue 𝓜 S lab A defSharp {1} (Set.finite_singleton _) unitDefinable)) = -1
  geometric_unit : geometric (pieceClass {1} unitDefinable) = 1
  bounded_unit : bounded (pieceClass {1} unitDefinable) = 1
  geometric_ideal : geometric (pieceClass idealValues idealDefinable) = -2
  bounded_ideal : bounded (pieceClass idealValues idealDefinable) = 0
  /-- The isomorphism `ggk RV[*] ≅ ℤ[X, Y^{(2)}]`. -/
  equiv : SemiringGroupification.Ring ℛ ≃+* valueRing
  on_value : ∀ x, (equiv (map (valueFactorHom 𝓜 S lab A @defSharp @liftIso) x)).val =
    (GradedEuler.value A geometric x,GradedEuler.value A bounded x)
  on_residue : ∀ a, equiv (of ℛ (includeResidue 𝓜 S lab a)) =
    diagonal (signTwist (GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous 𝓜 S lab) residueEuler a))
  special : equiv (1 + of ℛ (multiplierClass O hO power S neg) - of ℛ (residuePointClass O hO power S)) = special


variable {S neg}

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  {defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D → isRVSet (canonicalStructure (L := L) O hO power) S (sharp (canonicalStructure (L := L) O hO power) (signedLabel O hO) D)}
  {liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
      ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent (canonicalStructure (L := L) O hO power) S.carrier (sharp (canonicalStructure (L := L) O hO power) (signedLabel O hO) D) (sharp (canonicalStructure (L := L) O hO power) (signedLabel O hO) C)}
  (D : GradedEulerIsomorphism S neg A @defSharp @liftIso)

omit [TopologicalSpace K] in
theorem GradedEulerIsomorphism.map_elementaryBlowupIdeal :
    Ideal.span {Section4.special} = (elementaryBlowupIdeal O hO power S neg).map D.equiv := by
  rw [elementaryBlowupIdeal_eq_span,Ideal.map_span,Set.image_singleton,D.special]

/-- `E_Γ : ggk RV[*]/(1_K + [P]) ≅ ℤ^{(2)}[X]`. -/
@[expose] def GradedEulerIsomorphism.EGamma : (SemiringGroupification.Ring ℛ ⧸ elementaryBlowupIdeal O hO power S neg) ≃+*
    TwoPointEulerRing :=
  Ideal.quotientEquiv _ _ D.equiv D.map_elementaryBlowupIdeal

/-- `E_{Γ,g}`. -/
@[expose] def GradedEulerIsomorphism.EGammaGeometric : (SemiringGroupification.Ring ℛ ⧸ elementaryBlowupIdeal O hO power S neg) →+* ℤ :=
  geometricEvaluation.comp D.EGamma.toRingHom

/-- `E_{Γ,b}`. -/
@[expose] def GradedEulerIsomorphism.EGammaBounded : (SemiringGroupification.Ring ℛ ⧸ elementaryBlowupIdeal O hO power S neg) →+* ℤ :=
  boundedEvaluation.comp D.EGamma.toRingHom

omit [TopologicalSpace K] in
theorem GradedEulerIsomorphism.EGamma_mk (x : SemiringGroupification.Ring ℛ) :
    D.EGamma (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (D.equiv x) :=
  Ideal.quotientEquiv_mk _ _ _ _ x

omit [TopologicalSpace K] in
theorem GradedEulerIsomorphism.EGammaGeometric_mk (x : SemiringGroupification.Ring ℛ) :
    D.EGammaGeometric (Ideal.Quotient.mk _ x) = (D.equiv x).val.1.eval 1 := by
  change geometricEvaluation (D.EGamma _) = _
  rw [EGamma_mk,geometricEvaluation_mk]

omit [TopologicalSpace K] in
theorem GradedEulerIsomorphism.EGammaBounded_mk (x : SemiringGroupification.Ring ℛ) :
    D.EGammaBounded (Ideal.Quotient.mk _ x) = (D.equiv x).val.2.eval (-1) := by
  change boundedEvaluation (D.EGamma _) = _
  rw [EGamma_mk,boundedEvaluation_mk]

omit [TopologicalSpace K] in
/-- On the sharp `I^♯` of a value set `I ⊆ Γ^k`, `E_{Γ,g}` is the
geometric Euler characteristic of `I` and `E_{Γ,b}` is `(-1)^k` times
the bounded one. -/
theorem GradedEulerIsomorphism.EGamma_sharp {k : ℕ} (I : Set (Fin k → SignedValueGroup O)) (hI : A.Definable JS I) :
    D.EGammaGeometric (Ideal.Quotient.mk _ (of ℛ (objectClass 𝓜 S ⟨k,sharpObject 𝓜 S lab I (defSharp hI)⟩))) =
        D.geometric (pieceClass I hI) ∧
      D.EGammaBounded (Ideal.Quotient.mk _ (of ℛ (objectClass 𝓜 S ⟨k,sharpObject 𝓜 S lab I (defSharp hI)⟩))) =
        (-1) ^ k * D.bounded (pieceClass I hI) := by
  have hv := D.on_value (of _ (pieceClass I hI))
  rw [map_of,valueFactorHom_piece _ _ _ _ @defSharp @liftIso I hI] at hv
  have g := GradedEuler.value_class A D.geometric (ValueObject.single I hI)
  have b := GradedEuler.value_class A D.bounded (ValueObject.single I hI)
  change GradedEuler.value A D.geometric (of _ (pieceClass I hI)) =
    Polynomial.C (D.geometric (pieceClass I hI)) * Polynomial.X ^ k at g
  change GradedEuler.value A D.bounded (of _ (pieceClass I hI)) =
    Polynomial.C (D.bounded (pieceClass I hI)) * Polynomial.X ^ k at b
  rw [EGammaGeometric_mk,EGammaBounded_mk,hv]
  dsimp only
  rw [g,b]
  simp [mul_comm]

omit [TopologicalSpace K] in
/-- On a class `[U]` of `RES[k]`, `E_{Γ,g}` is `(-1)^k χ_K(U)` and
`E_{Γ,b}` is `χ_K(U)`, as in Proposition 4.24. -/
theorem GradedEulerIsomorphism.EGamma_residue {k : ℕ} (U : RVObject 𝓜 S k) (hu : U.IsResidue 𝓜 S lab) :
    D.EGammaGeometric (Ideal.Quotient.mk _ (of ℛ (objectClass 𝓜 S ⟨k,U⟩))) =
        (-1) ^ k * D.residueEuler (residueClass U hu) ∧
      D.EGammaBounded (Ideal.Quotient.mk _ (of ℛ (objectClass 𝓜 S ⟨k,U⟩))) = D.residueEuler (residueClass U hu) := by
  have hr := D.on_residue (residueClass U hu)
  rw [includeResidue_class] at hr
  have hp := GradedEuler.polynomialMeasure_X _ _ (GradedEuler.residue_homogeneous 𝓜 S lab) D.residueEuler
    (⟨⟨k,U⟩,hu⟩ : ResidueObject 𝓜 S lab)
  change GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous 𝓜 S lab) D.residueEuler
    (residueClass U hu) = Polynomial.C (D.residueEuler (residueClass U hu)) * Polynomial.X ^ k at hp
  rw [EGammaGeometric_mk,EGammaBounded_mk,hr,hp]
  change (signTwist _).eval 1 = _ ∧ (signTwist _).eval (-1) = _
  simp [signTwist,mul_comm]

variable (H : IntegrationHypotheses S neg)

/-- The ring isomorphism `ggk VF_* ≅ ggk RV[*]/(1_K + [P])` induced by
`∫₊`: the groupification of `∫₊ = (𝕃)⁻¹`, followed by the
identification of the groupified quotient with the quotient by the
ideal. -/
theorem GradedEulerIsomorphism.ringIntegrationEquiv_of (x : VFSemiring 𝓜 S) :
    groupifiedBlowupQuotientEquiv O hO power S neg (ringIntegrationEquiv S neg H (of _ x)) =
      of _ ((positiveLiftEquiv S neg H).symm x) := by
  unfold ringIntegrationEquiv
  rw [RingEquiv.trans_apply,RingEquiv.apply_symm_apply,groupifyRingEquiv_of]

/-- `∫^G : ggk VF_* → ggk RV[*]/(1_K + [P]) → ℤ^{(2)}[X]`. -/
@[expose] def GradedEulerIsomorphism.integralG : SemiringGroupification.Ring (VFSemiring 𝓜 S) ≃+* TwoPointEulerRing :=
  (ringIntegrationEquiv S neg H).trans D.EGamma

/-- `∫^R_g`, through `E_{Γ,g}`. -/
@[expose] def GradedEulerIsomorphism.integralRg : SemiringGroupification.Ring (VFSemiring 𝓜 S) →+* ℤ :=
  D.EGammaGeometric.comp (ringIntegrationEquiv S neg H).toRingHom

/-- `∫^R_b`, through `E_{Γ,b}`. -/
@[expose] def GradedEulerIsomorphism.integralRb : SemiringGroupification.Ring (VFSemiring 𝓜 S) →+* ℤ :=
  D.EGammaBounded.comp (ringIntegrationEquiv S neg H).toRingHom

theorem GradedEulerIsomorphism.integralG_lift (a : ℛ) :
    D.integralG H (of _ (liftClassHom H.liftIso a)) = Ideal.Quotient.mk _ (D.equiv (of ℛ a)) := by
  change D.EGamma (ringIntegrationEquiv S neg H _) = _
  rw [ringIntegrationEquiv_lift,EGamma_mk]

theorem GradedEulerIsomorphism.integralRg_apply (x : SemiringGroupification.Ring (VFSemiring 𝓜 S)) :
    D.integralRg H x = geometricEvaluation (D.integralG H x) := rfl

theorem GradedEulerIsomorphism.integralRb_apply (x : SemiringGroupification.Ring (VFSemiring 𝓜 S)) :
    D.integralRb H x = boundedEvaluation (D.integralG H x) := rfl

theorem GradedEulerIsomorphism.twoPointProd_integralG (x : SemiringGroupification.Ring (VFSemiring 𝓜 S)) :
    twoPointProd (D.integralG H x) = (D.integralRg H x,D.integralRb H x) := rfl

/-- `∫^R_g` and `∫^R_b` are the only ring homomorphisms `ggk VF_* → ℤ`. -/
theorem GradedEulerIsomorphism.integral_ringHom (f : SemiringGroupification.Ring (VFSemiring 𝓜 S) →+* ℤ) :
    f = D.integralRg H ∨ f = D.integralRb H := by
  rcases twoPoint_ringHom (f.comp (D.integralG H).symm.toRingHom) with h | h
  · left
    apply RingHom.ext
    intro x
    have hx := DFunLike.congr_fun h (D.integralG H x)
    change f ((D.integralG H).symm (D.integralG H x)) = _ at hx
    rw [RingEquiv.symm_apply_apply] at hx
    exact hx
  · right
    apply RingHom.ext
    intro x
    have hx := DFunLike.congr_fun h (D.integralG H x)
    change f ((D.integralG H).symm (D.integralG H x)) = _ at hx
    rw [RingEquiv.symm_apply_apply] at hx
    exact hx

theorem GradedEulerIsomorphism.integralRg_ne_integralRb : D.integralRg H ≠ D.integralRb H := by
  intro h
  apply geometricEvaluation_ne_bounded
  apply RingHom.ext
  intro y
  have hy := DFunLike.congr_fun h ((D.integralG H).symm y)
  rw [integralRg_apply,integralRb_apply,RingEquiv.apply_symm_apply] at hy
  exact hy

theorem GradedEulerIsomorphism.integralR_lift (a : ℛ) :
    D.integralRg H (of _ (liftClassHom H.liftIso a)) = (D.equiv (of ℛ a)).val.1.eval 1 ∧
      D.integralRb H (of _ (liftClassHom H.liftIso a)) = (D.equiv (of ℛ a)).val.2.eval (-1) := by
  rw [integralRg_apply,integralRb_apply,integralG_lift,geometricEvaluation_mk,boundedEvaluation_mk]
  exact ⟨rfl,rfl⟩

theorem GradedEulerIsomorphism.integralR_lift_sharp {k : ℕ} (I : Set (Fin k → SignedValueGroup O)) (hI : A.Definable JS I) :
    D.integralRg H (of _ (liftObjectClass ⟨k,sharpObject 𝓜 S lab I (defSharp hI)⟩)) =
        D.geometric (pieceClass I hI) ∧
      D.integralRb H (of _ (liftObjectClass ⟨k,sharpObject 𝓜 S lab I (defSharp hI)⟩)) =
        (-1) ^ k * D.bounded (pieceClass I hI) := by
  rw [← liftClassHom_class H.liftIso]
  change D.EGammaGeometric (ringIntegrationEquiv S neg H _) = _ ∧
    D.EGammaBounded (ringIntegrationEquiv S neg H _) = _
  rw [ringIntegrationEquiv_lift]
  exact D.EGamma_sharp I hI

theorem GradedEulerIsomorphism.integralR_lift_residue {k : ℕ} (U : RVObject 𝓜 S k) (hu : U.IsResidue 𝓜 S lab) :
    D.integralRg H (of _ (liftObjectClass ⟨k,U⟩)) = (-1) ^ k * D.residueEuler (residueClass U hu) ∧
      D.integralRb H (of _ (liftObjectClass ⟨k,U⟩)) = D.residueEuler (residueClass U hu) := by
  rw [← liftClassHom_class H.liftIso]
  change D.EGammaGeometric (ringIntegrationEquiv S neg H _) = _ ∧
    D.EGammaBounded (ringIntegrationEquiv S neg H _) = _
  rw [ringIntegrationEquiv_lift]
  exact D.EGamma_residue U hu

/-- The faithful statement of Theorem 5.41 for the data `D`. -/
@[expose] def GradedEulerIsomorphism.Statement : Prop :=
  -- the ring isomorphism `ggk VF_* ≅ ggk RV[*]/(1_K + [P])` is induced by `∫₊`
  (∀ x : VFSemiring 𝓜 S, groupifiedBlowupQuotientEquiv O hO power S neg (ringIntegrationEquiv S neg H (of _ x)) =
      of _ ((positiveLiftEquiv S neg H).symm x)) ∧
  (∀ a : ℛ, ringIntegrationEquiv S neg H (of _ (liftClassHom H.liftIso a)) =
      Ideal.Quotient.mk (elementaryBlowupIdeal O hO power S neg) (of ℛ a)) ∧
  -- `∫^G = E_Γ ∘ ∫`, `∫^R_g = E_{Γ,g} ∘ ∫`, `∫^R_b = E_{Γ,b} ∘ ∫`
  (∀ x, D.integralG H x = D.EGamma (ringIntegrationEquiv S neg H x)) ∧
  (∀ x, D.integralRg H x = D.EGammaGeometric (ringIntegrationEquiv S neg H x) ∧
    D.integralRb H x = D.EGammaBounded (ringIntegrationEquiv S neg H x)) ∧
  -- `E_Γ` is induced by `ggk RV[*] ≅ ℤ[X, Y^{(2)}]`, and `E_{Γ,g}`, `E_{Γ,b}` are the two evaluations
  (∀ y, D.EGamma (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (D.equiv y)) ∧
  (∀ y, D.EGammaGeometric y = geometricEvaluation (D.EGamma y) ∧
    D.EGammaBounded y = boundedEvaluation (D.EGamma y)) ∧
  -- under `ℤ^{(2)}[X] ≅ ℤ × ℤ` they are the two projections
  (∀ x, twoPointProd (D.integralG H x) = (D.integralRg H x,D.integralRb H x)) ∧
  -- they are the only ring homomorphisms to `ℤ`, and they differ
  (∀ f : SemiringGroupification.Ring (VFSemiring 𝓜 S) →+* ℤ, f = D.integralRg H ∨ f = D.integralRb H) ∧
  D.integralRg H ≠ D.integralRb H ∧
  -- values on lifted value sets and residue sets
  (∀ {k : ℕ} (I : Set (Fin k → SignedValueGroup O)) (hI : A.Definable JS I),
    D.integralRg H (of _ (liftObjectClass ⟨k,sharpObject 𝓜 S lab I (defSharp hI)⟩)) = D.geometric (pieceClass I hI) ∧
    D.integralRb H (of _ (liftObjectClass ⟨k,sharpObject 𝓜 S lab I (defSharp hI)⟩)) =
      (-1) ^ k * D.bounded (pieceClass I hI)) ∧
  (∀ {k : ℕ} (U : RVObject 𝓜 S k) (hu : U.IsResidue 𝓜 S lab),
    D.integralRg H (of _ (liftObjectClass ⟨k,U⟩)) = (-1) ^ k * D.residueEuler (residueClass U hu) ∧
    D.integralRb H (of _ (liftObjectClass ⟨k,U⟩)) = D.residueEuler (residueClass U hu))

theorem GradedEulerIsomorphism.statement : D.Statement H :=
  ⟨ringIntegrationEquiv_of H,ringIntegrationEquiv_lift S neg H,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,
    D.EGamma_mk,fun _ => ⟨rfl,rfl⟩,D.twoPointProd_integralG H,D.integral_ringHom H,
    D.integralRg_ne_integralRb H,fun I hI => D.integralR_lift_sharp H I hI,
    fun U hu => D.integralR_lift_residue H U hu⟩


variable (S neg) in
/-- Some value language, signed value parameters and Remark 4.23 data
exist over the base. -/
@[expose] def HasGradedEulerIsomorphism : Prop :=
  ∃ (JS : Language.{z,z}) (_ : JS.Structure (SignedValueGroup O)) (A : Set (SignedValueGroup O))
    (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
      isRVSet 𝓜 S (sharp 𝓜 lab D))
    (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
      ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent 𝓜 S.carrier (sharp 𝓜 lab D) (sharp 𝓜 lab C)),
    Nonempty (GradedEulerIsomorphism S neg A @defSharp @liftIso)

/-- Theorem 5.41 over the base: the Remark 4.23 data exist and satisfy
the statement of Theorem 5.41 with respect to `∫₊`. -/
@[expose] def HasEulerIntegration (H : IntegrationHypotheses S neg) : Prop :=
  ∃ (JS : Language.{z,z}) (_ : JS.Structure (SignedValueGroup O)) (A : Set (SignedValueGroup O))
    (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
      isRVSet 𝓜 S (sharp 𝓜 lab D))
    (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
      ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent 𝓜 S.carrier (sharp 𝓜 lab D) (sharp 𝓜 lab C))
    (D : GradedEulerIsomorphism S neg A @defSharp @liftIso), D.Statement H

theorem hasEulerIntegration_of (H : IntegrationHypotheses S neg)
    (h : HasGradedEulerIsomorphism S neg) : HasEulerIntegration H := by
  obtain ⟨JS,inst,A,defSharp,liftIso,⟨D⟩⟩ := h
  exact ⟨JS,inst,A,defSharp,liftIso,D,D.statement H⟩

end GeneralizedEuler.Section5
