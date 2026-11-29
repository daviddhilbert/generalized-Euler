module

public import Section5.CanonicalTensorPresentation
public import Section4.AllDegreeValueInclusion
public import Section4.RectangleRange
public import Section4.ResidueGrading
public import Section4.HomogeneousValueLift
import all Section4.SignedRectangleFactors
import all Section4.SignedValueGeneration
import all Section4.SignedTensorFactors
import all Section4.ValueEmbedding
import all Section4.ValuePadding
import all Section4.BoundedValueEuler
import all Section4.ValueDescent
import all Section4.ResidueFamilyEuler
import all Section4.SignedShears
import all Section4.ValuePullback
import all Section4.FiniteFiberEuler
import all Section2.RVSplitCoordinates
import all Section2.RVCoordinatePrimitives
import all Section4.GradedEulerMaps
import all Section4.ValueBoxes
import all Section4.RectangleMap
import all Section4.HomogeneousValueLift
import all Section4.ResidueGrading
import all Section4.Scissors

/-! The fixed-base RV data used in Section 4: saturation of the RV sort
over the base, RV witnesses over the base (Remark 4.1), and quantifier
elimination with RV parameters from the base. These are exactly the
fields of the Section 5 integration package that the Section 4 results
use. They make no reference to VF-generation, so the tensor comparison,
the positive residue classification and the Euler formulas of Section 4
are stated here over any base carrying them. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder
open GeneralizedEuler.Section4.ValueObject

universe z

section Inputs

variable {E : Type z} {F : Type z} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {J : Language.{z,z}} [J.Structure F] {O : ValuationSubring F} [J.Structure (Residue O)]
  {convex : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O convex power

/-- The RV data over a fixed base used by the results of Section 4.
The field types are those of the corresponding fields of
`FixedBaseProjectionIntegration`. -/
structure FixedBaseRVInputs (S : SortedSubstructure M₀) (neg : rv O (-1) ∈ S.carrier .rv) : Prop where
  rvSaturation : ∀ k, RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (RVVariables (Fin k)))
    (BaseAssignments S.carrier (RVVariables (Fin k)))
  rvPoint : ∀ {k} (D : Set (Fin k → RV0 O)), isRVSet M₀ S D → D.Nonempty →
    ∃ t ∈ D, ∀ j, t j ∈ S.carrier .rv
  rvQE : ∀ {I : Type} (φ : SortedFormula J E (FullRVVariables S I)),
    ∃ q : SortedFormula J E (FullRVVariables S I), q.IsQF ∧
      ∀ x, q.realize M₀ x ↔ φ.realize M₀ x

variable [TopologicalSpace F]

/-- The Section 5 integration package contains the Section 4 RV data. -/
theorem FixedBaseProjectionIntegration.toRVInputs {S : SortedSubstructure M₀}
    {neg : rv O (-1) ∈ S.carrier .rv} (H : FixedBaseProjectionIntegration S neg) :
    FixedBaseRVInputs S neg :=
  ⟨H.rvSaturation, H.rvPoint, H.rvQE⟩

end Inputs

/-- Unary saturation over a parameter set follows from the realization of
finitely satisfiable one-variable types over a larger parameter set. -/
theorem unaryValueSaturation_of_types {V : Type*} {J : Language} [J.Structure V] {A A' : Set V}
    (sub : A ⊆ A')
    (types : ∀ Δ : Set (J[[A']].Formula (Fin 1)),
      (∀ C : Finset (J[[A']].Formula (Fin 1)), (C : Set _) ⊆ Δ →
        ∃ x : Fin 1 → V, ∀ φ ∈ C, φ.Realize x) →
      ∃ x : Fin 1 → V, ∀ φ ∈ Δ, φ.Realize x) :
    UnaryValueSaturation J A := by
  classical
  unfold UnaryValueSaturation
  intro Δ fin
  let φ := J.lhomWithConstantsMap (Set.inclusion sub)
  let tr (ψ : J[[A]].Formula Unit) : J[[A']].Formula (Fin 1) :=
    (φ.onFormula ψ).relabel (fun _ => (0 : Fin 1))
  have real (ψ : J[[A]].Formula Unit) (x : Fin 1 → V) : (tr ψ).Realize x ↔ ψ.Realize (fun _ => x 0) := by
    simp only [tr, Language.Formula.realize_relabel, Language.LHom.realize_onFormula]
    rfl
  obtain ⟨x, hx⟩ := types (tr '' Δ) (by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.subset_set_image_iff.mp hC
    obtain ⟨y, hy⟩ := fin D hD
    refine ⟨fun _ => y (), fun ψ hψ => ?_⟩
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hψ
    exact (real χ _).mpr (hy χ hχ))
  exact ⟨fun _ => x 0, fun ψ hψ => (real ψ x).mp (hx _ ⟨ψ, hψ, rfl⟩)⟩

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{z,z}} [L.Structure K] {E : Type z} [Field E] {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO power)}
  {neg : rv O (-1) ∈ S.carrier .rv}
  [Module E (Additive (PositiveRV O))] [Module E (Additive O.ValueGroupˣ)]
  (v : Additive (PositiveRV O) →ₗ[E] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)),
    positiveRVToRV0 O (e • x).toMul = power e (positiveRVToRV0 O x.toMul))
  {JG JH JS : Language} [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)]

local notation "N" => canonicalStructure (L := L) O hO power
local notation "G" => fixedBaseValueSubmodule O S v powers
local notation "B" => fixedBaseResidueParameters O S

local instance smallBaseAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance smallBaseSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

omit [Field E] [Module E (Additive (PositiveRV O))] [Module E (Additive O.ValueGroupˣ)] in
/-- The product of two homogeneous object classes is homogeneous of the
sum of their degrees. -/
theorem objectClass_mul_mem_homogeneousRV {k l : ℕ} (U : RVObject N S k) (V : RVObject N S l) :
    objectClass N S ⟨k,U⟩ * objectClass N S ⟨l,V⟩ ∈ homogeneousRV N S (k+l) := by
  have e := rv_reindex_equivalent N S finSumFinEquiv.symm _ (rv_product_definable U.definable V.definable)
  have rel := scissors_sound N S (RVRelation.prod U V (U.cartesianProduct V) e)
  rw [map_mul] at rel
  change objectClass N S ⟨k+l, U.cartesianProduct V⟩ = objectClass N S ⟨k,U⟩ * objectClass N S ⟨l,V⟩ at rel
  rw [← rel]
  exact (homogeneousRVClass (U.cartesianProduct V)).property

open scoped TensorProduct in
omit [Field E] [Module E (Additive (PositiveRV O))] [Module E (Additive O.ValueGroupˣ)] in
/-- The balanced map `D` is graded: a pure tensor of a residue class of
degree `i` and a value class of degree `j` goes to degree `i + j`. -/
theorem balancedRectangleMap_homogeneous (A : Set (SignedValueGroup O))
    (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
      isRVSet N S (sharp N (signedLabel O hO) D))
    (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C))
    (he : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O))) {i j : ℕ}
    (x : residueDegree (M := N) (S := S) (signedLabel O hO) i) (y : homogeneousValue (J := JS) A j) :
    letI := (Polynomial.eval₂RingHom (Nat.castRingHom _)
      (residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
        (sharp_residue N S (signedLabel O hO) A defSharp {1} (Set.finite_singleton _) he))).toAlgebra
    letI := (Polynomial.eval₂RingHom (Nat.castRingHom _)
      (pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he)).toAlgebra
    balancedRectangleMap N S (signedLabel O hO) A defSharp liftIso 1 he (x.val ⊗ₜ[Polynomial ℕ] y.val) ∈
      homogeneousRV N S (i+j) := by
  classical
  let lab := signedLabel O hO
  let t := residueClass (sharpObject N S lab {1} (defSharp he))
    (sharp_residue N S lab A defSharp {1} (Set.finite_singleton _) he)
  let := (Polynomial.eval₂RingHom (Nat.castRingHom _) t).toAlgebra
  let := (Polynomial.eval₂RingHom (Nat.castRingHom _)
    (pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he)).toAlgebra
  have pure := rectangleHom_pure (includeResidue N S lab) (valueFactorHom N S lab A defSharp liftIso)
    t (pieceClass {1} he) (balance_finite_value N S lab A defSharp liftIso {1} (Set.finite_singleton _) he)
    x.val y.val
  change balancedRectangleMap N S lab A defSharp liftIso 1 he (x.val ⊗ₜ[Polynomial ℕ] y.val) ∈ _
  rw [show balancedRectangleMap N S lab A defSharp liftIso 1 he (x.val ⊗ₜ[Polynomial ℕ] y.val) =
    includeResidue N S lab x.val * valueFactorHom N S lab A defSharp liftIso y.val from pure]
  obtain ⟨I, _, U, hU, hx⟩ := residueDegree_sum_generators O hO power S x
  rw [hx, map_sum, Finset.sum_mul]
  apply AddSubmonoid.sum_mem
  intro a _
  rw [includeResidue_class]
  refine AddSubmonoid.closure_induction
    (motive := fun z _ => objectClass N S ⟨i, U a⟩ * valueFactorHom N S lab A defSharp liftIso z ∈
      homogeneousRV N S (i+j)) ?_ ?_ ?_ y.property
  · rintro _ ⟨D, hd, rfl⟩
    rw [valueFactorHom_piece]
    exact objectClass_mul_mem_homogeneousRV _ _
  · rw [map_zero, mul_zero]
    exact (homogeneousRV N S (i+j)).zero_mem
  · intro z w _ _ hz hw
    rw [map_add, mul_add]
    exact (homogeneousRV N S (i+j)).add_mem hz hw

include hv in
/-- Proposition 4.21 over any base carrying the Section 4 RV data. The
value section, base coordinates and morphism lifts are constructed from
the base, and value saturation is obtained from RV saturation. -/
theorem FixedBaseRVInputs.tensorPresentation
    [LinearOrder E] [IsStrictOrderedRing E]
    [IsStrictOrderedModule E (Additive O.ValueGroupˣ)]
    (H : FixedBaseRVInputs S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (A : Set (SignedValueGroup O))
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)), (G : Set _).Definable JG D →
      Polyhedral.SemilinearOver G D)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A) :
    ∃ (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)),
      Function.Bijective (balancedRectangleMap N S (signedLabel O hO) A
        (fixedBaseSharpDefinable v hv powers neg A interpret @semi) liftIso 1
        (fixedBaseSignedUnitDefinable v powers A interpret)) := by
  let defSharp {k} {D : Set (Fin k → SignedValueGroup O)} :=
    fixedBaseSharpDefinable v hv powers neg A interpret @semi (D := D)
  let he := fixedBaseSignedUnitDefinable v powers A interpret
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  refine ⟨fun {_} => value_morphism_lift O hO power S v hv s hs powers G A reps
    interpret @defSharp @H.rvPoint affine, ?_⟩
  exact proposition_4_21_from_affine_partitions O v hv s hs G B hO power g agrees units clamp powers
    S A defSharp interpret he affine @H.rvPoint primitives base reps neg (fun φ => H.rvQE φ)
    (fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret @defSharp k (H.rvSaturation k))
    (fun {_} => realizes_descending_rv_family S (H.rvSaturation _))

include hv in
/-- Lemma 4.19 over any base carrying the Section 4 RV data: the
balanced map is surjective. Only RV saturation, quantifier elimination
and the base coordinates are used, not the RV witnesses. -/
theorem FixedBaseRVInputs.rectangleSurjective
    [LinearOrder E] [IsStrictOrderedRing E]
    [IsStrictOrderedModule E (Additive O.ValueGroupˣ)]
    (H : FixedBaseRVInputs S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (A : Set (SignedValueGroup O))
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)), (G : Set _).Definable JG D →
      Polyhedral.SemilinearOver G D)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)) :
    Function.Surjective (balancedRectangleMap N S (signedLabel O hO) A
      (fixedBaseSharpDefinable v hv powers neg A interpret @semi) liftIso 1
      (fixedBaseSignedUnitDefinable v powers A interpret)) := by
  let defSharp {k} {D : Set (Fin k → SignedValueGroup O)} :=
    fixedBaseSharpDefinable v hv powers neg A interpret @semi (D := D)
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  have signedDef {n} {D : Set (Fin n → Additive O.ValueGroupˣ)} (hd : (G : Set _).Definable JG D) :
      A.Definable JS ((fun γ => positiveValueLabel O ∘ γ) '' D) :=
    signed_stratum_definable (V := Additive O.ValueGroupˣ) (Z := SignTypeˣ) (J := JG) (H := JS)
      (G : Set (Additive O.ValueGroupˣ)) A @interpret (fun _ => 1) D hd
  exact canonical_rectangle_surjective O v hv s hs G B hO power g agrees units clamp powers S A
    defSharp liftIso @signedDef 1 (fixedBaseSignedUnitDefinable v powers A interpret) primitives base reps neg
    (fun φ => H.rvQE φ)
    (fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret @defSharp k (H.rvSaturation k))
    (fun {_} => realizes_descending_rv_family S (H.rvSaturation _))

section Euler

variable [LinearOrder E] [IsStrictOrderedRing E]
  [IsStrictOrderedModule E (Additive O.ValueGroupˣ)]
  (A : Set (SignedValueGroup O))
  (interpret : SignedInterpretation (J := JG) (H := JS)
    (fixedBaseValueSubmodule O S v powers : Set (Additive O.ValueGroupˣ)) A)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (fixedBaseValueSubmodule O S v powers : Set (Additive O.ValueGroupˣ)).Definable JG D →
      Polyhedral.SemilinearOver (fixedBaseValueSubmodule O S v powers) D)

local notation "he" => fixedBaseSignedUnitDefinable v powers A interpret
local notation "defSharp" => fixedBaseSharpDefinable v hv powers neg A interpret @semi
local notation "Pnt" => pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he
local notation "signedMap" => signedPieceMap O G A (positiveStratum_definable v powers A interpret)

include hv in
/-- Proposition 4.24 over any base carrying the Section 4 RV data, with
the geometry and Euler measures of the two axes as inputs. -/
theorem FixedBaseRVInputs.eulerFormulas
    (H : FixedBaseRVInputs S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
    (bounded geometric : SemiringOfSets (J := JS) A →+* ℤ)
    (bp : bounded Pnt = 1)
    (br : bounded (signedMap (pieceClass _ (fixedBaseValueBoxes v powers primitives).ray)) = 0)
    (gp : geometric Pnt = 1)
    (gr : geometric (signedMap (pieceClass _ (fixedBaseValueBoxes v powers primitives).ray)) = -1)
    (ordinary : ResidueSemiring N S (signedLabel O hO) →+* ℤ)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO) ordinary))
    (unitLine : ordinary (residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
      (sharp_residue N S (signedLabel O hO) A (defSharp) {1} (Set.finite_singleton _) he)) = -1)
    (singleton : ordinary (residueClass (residuePointObject O hO power S)
      (residuePoint_finite O hO power S (signedLabel O hO))) = 1) :
    SectionFourEulerFormulas O hO power S A (defSharp) he ordinary := by
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  have box := fixedBaseValueBoxes v powers primitives
  have order := PaddedBox.definable_le_of_definable_lt G primitives.value_lt
  exact section_four_euler_maps_from_affine_partitions O v hv s hs G B hO power g agrees units clamp powers
    S A (defSharp) interpret he box (positiveStratum_definable v powers A interpret) @H.rvPoint
    primitives base reps neg (fun φ => H.rvQE φ)
    (fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret (defSharp) k (H.rvSaturation k))
    (fun {_} => realizes_descending_rv_family S (H.rvSaturation _)) order bounded geometric bp br gp gr
    @semi affine ordinary residueCoordinates unitLine singleton

include hv in
set_option backward.isDefEq.respectTransparency false in
/-- Descend the unsigned Euler measures across the finite sign strata
and apply Proposition 4.24. -/
theorem FixedBaseRVInputs.eulerFormulasOfUnsignedMeasures
    (H : FixedBaseRVInputs S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
    (bounded geometric : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ)
    (bp : bounded.weight _ (fixedBaseValueBoxes v powers primitives).point = 1)
    (br : bounded.weight _ (fixedBaseValueBoxes v powers primitives).ray = 0)
    (gp : geometric.weight _ (fixedBaseValueBoxes v powers primitives).point = 1)
    (gr : geometric.weight _ (fixedBaseValueBoxes v powers primitives).ray = -1)
    (ordinary : ResidueSemiring N S (signedLabel O hO) →+* ℤ)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO) ordinary))
    (unitLine : ordinary (residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
      (sharp_residue N S (signedLabel O hO) A (defSharp) {1} (Set.finite_singleton _) he)) = -1)
    (singleton : ordinary (residueClass (residuePointObject O hO power S)
      (residuePoint_finite O hO power S (signedLabel O hO))) = 1) :
    SectionFourEulerFormulas O hO power S A (defSharp) he ordinary := by
  let σ := signedMap
  let signed (m : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ) :=
    signedPieceMeasure @interpret m
  have normalize (m : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ) {k}
      (D : Set (Fin k → Additive O.ValueGroupˣ)) (hd : (G : Set _).Definable JG D) :
      (signed m).descend (σ (pieceClass D hd)) = m.weight D hd := by
    calc
      _ = (signed m).descend (pieceClass _ (positiveStratum_definable v powers A interpret hd)) :=
        congrArg (signed m).descend (signedPieceMap_class O G A (positiveStratum_definable v powers A interpret) D hd)
      _ = m.weight D hd := (PieceMeasure.descend_piece (signed m) _ _).trans
        (signedPieceMeasure_stratum @interpret m (fun _ => 1) D hd)
  have normalizePoint (m : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ) :
      (signed m).descend Pnt = m.weight _ (fixedBaseValueBoxes v powers primitives).point := by
    have eq := signedPieceMap_generator O G A (positiveStratum_definable v powers A interpret)
    change σ (pieceClass _ (fixedBaseValueBoxes v powers primitives).point) = Pnt at eq
    exact (congrArg (signed m).descend eq).symm.trans (normalize m _ _)
  exact H.eulerFormulas v hv powers A interpret @semi g agrees units clamp primitives affine
    (signed bounded).descend (signed geometric).descend ((normalizePoint bounded).trans bp)
    ((normalize bounded _ _).trans br) ((normalizePoint geometric).trans gp)
    ((normalize geometric _ _).trans gr) ordinary residueCoordinates unitLine singleton

include hv in
/-- Ordinary geometric Euler on the unsigned ordered module. The bounded
measure and the fixed-base affine partitions are constructed from
semilinearity and the saturation of the RV sort. -/
theorem FixedBaseRVInputs.eulerFormulasOfOrdinaryValueGeometry
    [NoMinOrder (Additive O.ValueGroupˣ)] [NoMaxOrder (Additive O.ValueGroupˣ)]
    (H : FixedBaseRVInputs S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) JG)
    (ray : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (upperRay 0), euler.measure.weight _ d = -1)
    (ordinary : ResidueSemiring N S (signedLabel O hO) →+* ℤ)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO) ordinary))
    (unitLine : ordinary (residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
      (sharp_residue N S (signedLabel O hO) A (defSharp) {1} (Set.finite_singleton _) he)) = -1)
    (singleton : ordinary (residueClass (residuePointObject O hO power S)
      (residuePoint_finite O hO power S (signedLabel O hO))) = 1) :
    SectionFourEulerFormulas O hO power S A (defSharp) he ordinary := by
  let box := fixedBaseValueBoxes v powers primitives
  have le := PaddedBox.definable_le_of_definable_lt G primitives.value_lt
  have arithmetic : ValueLanguage (J := JG) (⊤ : Submodule E (Additive O.ValueGroupˣ)) :=
    ⟨box.arithmetic.add.mono (Set.subset_univ _), fun c => (box.arithmetic.smul c).mono (Set.subset_univ _)⟩
  have saturation := box.arithmetic.avoidance
    (fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret (defSharp) k (H.rvSaturation k))
  have affine := signedAffinePartitions_of_semilinearity interpret box.arithmetic @semi saturation
  let order := le.mono (Set.subset_univ _)
  let bounded := Polyhedral.boundedPieceMeasure arithmetic order euler @semi box.arithmetic saturation
  let geometric := euler.measure.restrict (Set.subset_univ (G : Set (Additive O.ValueGroupˣ)))
  exact H.eulerFormulasOfUnsignedMeasures v hv powers A interpret @semi g agrees units clamp primitives affine
    bounded geometric (Polyhedral.boundedValue_point arithmetic order euler @semi box.point)
    (Polyhedral.boundedValue_upperRay arithmetic order euler @semi box.ray box.point)
    (Polyhedral.ordinaryValue_point euler _) (ray _) ordinary residueCoordinates unitLine singleton

include hv in
set_option backward.isDefEq.respectTransparency false in
/-- Question 4.16 and Corollary 4.22a over any base carrying the Section 4
RV data. Both value-group Euler measures and the affine partitions are
constructed from ordinary Euler data on the ordered value space. The
unary value saturation over the base enlarged by finitely many values,
a positive value of the base, and the residue Euler map are inputs. -/
theorem FixedBaseRVInputs.valueInjectivityOfOrdinaryValueGeometry
    [NoMinOrder (Additive O.ValueGroupˣ)] [NoMaxOrder (Additive O.ValueGroupˣ)]
    (H : FixedBaseRVInputs S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) JG)
    (ray : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (upperRay 0), euler.measure.weight _ d = -1)
    (step : Additive O.ValueGroupˣ) (positive : 0 < step) (oldStep : step ∈ G)
    (satUnary : ∀ fs : Finset (Additive O.ValueGroupˣ),
      UnaryValueSaturation JG (↑(G ⊔ Submodule.span E (fs : Set (Additive O.ValueGroupˣ))) : Set (Additive O.ValueGroupˣ)))
    (ordinary : ResidueSemiring N S (signedLabel O hO) →+* ℤ)
    (zeroDouble : ∀ {i} (R : RVObject N S i) (h : R.IsResidue N S (signedLabel O hO)),
      ordinary (residueClass R h) = 0 → residueClass R h + residueClass R h = residueClass R h)
    (unitLine : ordinary (residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
      (sharp_residue N S (signedLabel O hO) A (defSharp) {1} (Set.finite_singleton _) he)) = -1) :
    ∃ (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)),
      Function.Injective (valueFactorHom N S (signedLabel O hO) A (defSharp) liftIso) ∧
      ∀ {i} (R : RVObject N S i) (finite : R.IsResidue N S (signedLabel O hO)) (k : ℕ),
        Function.Injective (fun x : homogeneousValue (J := JS) A k =>
          objectClass N S ⟨i,R⟩ * valueFactorHom N S (signedLabel O hO) A (defSharp) liftIso x.val) ↔
          ordinary (residueClass R finite) ≠ 0 := by
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  let box := fixedBaseValueBoxes v powers primitives
  have le := PaddedBox.definable_le_of_definable_lt G primitives.value_lt
  have arithmetic : ValueLanguage (J := JG) (⊤ : Submodule E (Additive O.ValueGroupˣ)) :=
    ⟨box.arithmetic.add.mono (Set.subset_univ _), fun c => (box.arithmetic.smul c).mono (Set.subset_univ _)⟩
  have valueSat := fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret (defSharp) k
    (H.rvSaturation k)
  have saturation := box.arithmetic.avoidance valueSat
  have affine := signedAffinePartitions_of_semilinearity interpret box.arithmetic @semi saturation
  let order := le.mono (Set.subset_univ _)
  let boundedM := Polyhedral.boundedPieceMeasure arithmetic order euler @semi box.arithmetic saturation
  let geometricM := euler.measure.restrict (Set.subset_univ (G : Set (Additive O.ValueGroupˣ)))
  let σ := signedMap
  let signed (m : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ) :=
    signedPieceMeasure @interpret m
  have normalize (m : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ) {k}
      (D : Set (Fin k → Additive O.ValueGroupˣ)) (hd : (G : Set _).Definable JG D) :
      (signed m).descend (σ (pieceClass D hd)) = m.weight D hd := by
    calc
      _ = (signed m).descend (pieceClass _ (positiveStratum_definable v powers A interpret hd)) :=
        congrArg (signed m).descend (signedPieceMap_class O G A (positiveStratum_definable v powers A interpret) D hd)
      _ = m.weight D hd := (PieceMeasure.descend_piece (signed m) _ _).trans
        (signedPieceMeasure_stratum @interpret m (fun _ => 1) D hd)
  have normalizePoint (m : PieceMeasure JG (G : Set (Additive O.ValueGroupˣ)) ℤ) :
      (signed m).descend Pnt = m.weight _ box.point := by
    have eq := signedPieceMap_generator O G A (positiveStratum_definable v powers A interpret)
    change σ (pieceClass _ box.point) = Pnt at eq
    exact (congrArg (signed m).descend eq).symm.trans (normalize m _ _)
  have bp : (signed boundedM).descend Pnt = 1 :=
    (normalizePoint boundedM).trans (Polyhedral.boundedValue_point arithmetic order euler @semi box.point)
  have br : (signed boundedM).descend (σ (pieceClass _ box.ray)) = 0 :=
    (normalize boundedM _ _).trans (Polyhedral.boundedValue_upperRay arithmetic order euler @semi box.ray box.point)
  have gp : (signed geometricM).descend Pnt = 1 :=
    (normalizePoint geometricM).trans (Polyhedral.ordinaryValue_point euler _)
  have gr : (signed geometricM).descend (σ (pieceClass _ box.ray)) = -1 :=
    (normalize geometricM _ _).trans (ray _)
  refine ⟨fun {_} => value_morphism_lift O hO power S v hv s hs powers G A reps
    interpret (fun {_} {_} => defSharp) @H.rvPoint affine, ?_⟩
  exact section_four_value_injectivity_and_cancellation O v hv s hs G B hO power g agrees units clamp powers
    S A (defSharp) interpret he box (positiveStratum_definable v powers A interpret) @H.rvPoint primitives base
    reps neg (fun φ => H.rvQE φ) valueSat (fun {_} => realizes_descending_rv_family S (H.rvSaturation _))
    le step positive satUnary (signed boundedM).descend (signed geometricM).descend bp br gp gr oldStep
    @semi affine ordinary zeroDouble unitLine

section ResidueEuler

variable (H : FixedBaseRVInputs S neg)
  (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
  (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
    (fixedBaseValueSubmodule O S v powers : Set (Additive O.ValueGroupˣ)) (fixedBaseResidueParameters O S)
    (fun e γ => (e • Additive.ofMul γ).toMul) power)
  (chi : OrdinaryResidueEuler.{z} JH (fixedBaseResidueParameters O S))

private noncomputable def rvInputsSection := (exists_fixedBase_linearValueSection O S v hv powers neg).choose

omit [LinearOrder E] [IsStrictOrderedRing E]
  [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
private theorem rvInputsSection_split : v.comp (rvInputsSection v hv powers (neg := neg)) = LinearMap.id :=
  (exists_fixedBase_linearValueSection O S v hv powers neg).choose_spec.choose

local notation "s" => rvInputsSection v hv powers (neg := neg)
local notation "split" => rvInputsSection_split v hv powers (neg := neg)
local notation "T" => linearValueSection v hv s split

include H g agrees units clamp primitives in
omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
private theorem rvInputsSlice {I : Type} [Finite I] (D : Set (I → RV0 O))
    (d : isRVSet N S D) (γ : I → O.ValueGroupˣ) : (B).Definable JH (residueCoordinateSlice O T γ D) := by
  have commuting e (a : O.ValueGroupˣ) : power e ((T).representative a) = (T).representative (e • Additive.ofMul a).toMul := by
    unfold RVValueSection.representative linearValueSection
    change power e (positiveRVToRV0 O (s (Additive.ofMul a)).toMul) = _
    rw [← powers, ← (s).map_smul]
    rfl
  have old := (exists_fixedBase_linearValueSection O S v hv powers neg).choose_spec.choose_spec.2
  exact residue_coordinate_slice_definable O hO power S B (G : Set (Additive O.ValueGroupˣ)) T
    (fun e a => (e • Additive.ofMul a).toMul) primitives g agrees clamp units commuting (fun φ => H.rvQE φ) old D d γ

/-- The residue Euler map over the base, computed from ordinary
residue-field Euler. -/
noncomputable def FixedBaseRVInputs.residueEulerMeasure :
    ResidueSemiring N S (signedLabel O hO) →+* ℤ :=
  residueFamilyEuler O hO power S T chi (rvInputsSlice v hv powers H g agrees units clamp primitives)

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- Ordinary dimension and Euler characteristic on actual residue objects. -/
noncomputable def FixedBaseRVInputs.residuePositiveMeasure
    (ordinary : OrdinaryResidueClassGeometry.{z} L B)
    (p : RVCoordinateDefinability (L := L) (JG := JG) (JH := L) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power) :
    ResidueSemiring N S (signedLabel O hO) →+* ResidueClass :=
  positiveResidueMeasure O hO power S T (rvInputsSlice v hv powers H g agrees units clamp p) ordinary

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- The graded positive classification in Remark 4.8 over the base.
The Section 2 separation theorem supplies the normalized label graphs. -/
noncomputable def FixedBaseRVInputs.positiveResidueClassification
    {F : OrderedFieldTerms L} {Theory : L.Theory} [Residue O ⊨ Theory]
    (qe : EliminatesQuantifiers Theory)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (ordinary : OrdinaryResidueClassGeometry.{z} L B)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (ray : ∀ d : (B).Definable L (residuePositiveRay O hO),
      ordinary.measure.weight _ d = ResidueClass.inhabited 1 (-1) (by omega))
    (p : RVCoordinateDefinability (L := L) (JG := JG) (JH := L) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power) :
    ResidueEulerClassification (M := N) (S := S) (signedLabel O hO)
      (ResidueClass.eulerHom.comp (H.residuePositiveMeasure v hv powers g agrees units clamp ordinary p)) := by
  apply classify_positive_residue_classes O hO power S T
    (rvInputsSlice v hv powers H g agrees units clamp p) ordinary qe only @H.rvPoint terms ray
  intro I finite D dD
  have commuting e (a : O.ValueGroupˣ) : power e ((T).representative a) =
      (T).representative (e • Additive.ofMul a).toMul := by
    unfold RVValueSection.representative linearValueSection
    change power e (positiveRVToRV0 O (s (Additive.ofMul a)).toMul) = _
    rw [← powers, ← (s).map_smul]
    rfl
  have old := (exists_fixedBase_linearValueSection O S v hv powers neg).choose_spec.choose_spec.2
  let Q := (T).canonicalCoordinatePresentation p g agrees clamp units commuting
  have hSep := Q.separated_rv_pullback S dD (fun φ => H.rvQE φ) old
    ((T).separated_decoded_coordinate_graph p)
  exact SeparatedSets.preimage id id (fun _ => trivial) (fun _ => trivial) hSep

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- A zero-Euler residue class absorbs its duplicate over the base. -/
theorem FixedBaseRVInputs.residueEuler_zero_double
    {F : OrderedFieldTerms L} {Theory : L.Theory} [Residue O ⊨ Theory]
    (qe : EliminatesQuantifiers Theory)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (ordinary : OrdinaryResidueEuler.{z} L B) (classify : OrdinaryResidueClassification L B ordinary)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (p : RVCoordinateDefinability (L := L) (JG := JG) (JH := L) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    {k : ℕ} (U : RVObject N S k) (hu : U.IsResidue N S (signedLabel O hO))
    (zero : H.residueEulerMeasure v hv powers g agrees units clamp p ordinary (residueClass U hu) = 0) :
    residueClass U hu + residueClass U hu = residueClass U hu :=
  residue_zero_double_of_ordinary_classification O hO power S qe only T ordinary
    (rvInputsSlice v hv powers H g agrees units clamp p) @H.rvPoint U hu terms classify zero

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- The residue Euler map takes the value `1` on the residue point. -/
theorem FixedBaseRVInputs.residueEulerMeasure_point :
    H.residueEulerMeasure v hv powers g agrees units clamp primitives chi
      (residueClass (residuePointObject O hO power S) (residuePoint_finite O hO power S (signedLabel O hO))) = 1 :=
  residueFamilyEuler_point O hO power S T chi (rvInputsSlice v hv powers H g agrees units clamp primitives)

/-- The residue Euler map takes the value `-1` on the unit line of the
positive value `1`. -/
theorem FixedBaseRVInputs.residueEulerMeasure_unitLine
    (residueRay : ∀ d : (B).Definable JH (residuePositiveRay O hO), chi.weight _ d = -1) :
    H.residueEulerMeasure v hv powers g agrees units clamp primitives chi
      (residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
        (sharp_residue N S (signedLabel O hO) A (defSharp) {1} (Set.finite_singleton _) he)) = -1 := by
  unfold FixedBaseRVInputs.residueEulerMeasure
  rw [residueFamilyEuler_class, residueWeight]
  exact residueFamilyWeight_unitLine O hO power S T chi
    (rvInputsSlice v hv powers H g agrees units clamp primitives) _ _ _ rfl residueRay

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- The graded residue Euler map is an isomorphism onto `ℤ[X]`, by the
ordinary dimension--Euler classification of residue sets. -/
theorem FixedBaseRVInputs.residueEulerMeasure_coordinates
    {F : OrderedFieldTerms L} {Theory : L.Theory} [Residue O ⊨ Theory]
    (qe : EliminatesQuantifiers Theory)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (ordinary : OrdinaryResidueEuler.{z} L B) (classify : OrdinaryResidueClassification L B ordinary)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (p : RVCoordinateDefinability (L := L) (JG := JG) (JH := L) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power) :
    Function.Bijective (GradedEuler.residue N S (signedLabel O hO)
      (H.residueEulerMeasure v hv powers g agrees units clamp p ordinary)) := by
  let label := signedLabel O hO
  let χ := H.residueEulerMeasure v hv powers g agrees units clamp p ordinary
  let U : RVObject N S 1 := residuePointObject O hO power S
  have hU : U.IsResidue N S label := residuePoint_finite O hO power S label
  let Point := residueClass U hU
  let slice {I : Type} [Finite I] := rvInputsSlice v hv powers H g agrees units clamp p (I := I)
  have point : χ Point = 1 := residueFamilyEuler_point O hO power S _ ordinary @slice
  have mark : GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous N S label) χ Point =
      Polynomial.X := by
    have eq := GradedEuler.residue_class N S label χ U hU
    rw [GradedEuler.residue, SemiringGroupification.lift_of] at eq
    change GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous N S label) χ Point =
      Polynomial.C (χ Point) * Polynomial.X ^ 1 at eq
    rw [eq, point, Polynomial.C_1, pow_one, one_mul]
  exact residuePolynomial_bijective_of_generators (M := N) (S := S) label χ Point mark
    (fun U hu => residue_generator_of_ordinary_classification O hO power S qe only _ ordinary @slice
      @H.rvPoint U hu terms classify)

include hv interpret semi in
/-- Proposition 4.24 from ordinary Euler data on the two induced
structures. The residue classification is applied to the constructed map. -/
theorem FixedBaseRVInputs.eulerFormulasOfOrdinaryGeometry
    [NoMinOrder (Additive O.ValueGroupˣ)] [NoMaxOrder (Additive O.ValueGroupˣ)]
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) JG)
    (valueRay : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (upperRay 0), euler.measure.weight _ d = -1)
    (residueRay : ∀ d : (B).Definable JH (residuePositiveRay O hO), chi.weight _ d = -1)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO)
      (H.residueEulerMeasure v hv powers g agrees units clamp primitives chi))) :
    SectionFourEulerFormulas O hO power S A (defSharp) he
      (H.residueEulerMeasure v hv powers g agrees units clamp primitives chi) :=
  H.eulerFormulasOfOrdinaryValueGeometry v hv powers A interpret @semi g agrees units clamp primitives
    euler valueRay _ residueCoordinates
    (H.residueEulerMeasure_unitLine v hv powers A interpret @semi g agrees units clamp primitives chi residueRay)
    (H.residueEulerMeasure_point v hv powers g agrees units clamp primitives chi)

end ResidueEuler

end Euler

end GeneralizedEuler.Section5
