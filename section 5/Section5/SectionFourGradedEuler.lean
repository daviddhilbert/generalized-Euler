module

public import Section5.EulerIntegrationTheorem
public import Section4.GeometricRVCoordinates
import all Section5.BlowupClassProducts
import all Section4.RectangleEulerCoordinates
import all Section4.Factors
import all Section4.GradedEulerMaps
import all Section4.ValueEmbedding
import all Section4.ValueDescent
import all Section4.PositivePresentations
import all Section4.SignedTensorFactors
import all Section4.SignedRectangleFactors
import all Section4.RectangleMap
import all Section4.ValuePullback
import all Section4.ValueFactorMap
import all Section4.ResidueScissors
import all Section4.TaggedBoxPresentations
import all Section4.EulerRing
import all Section4.GeometricValuePresentation
import all Section4.SemiringGroupification
import all Section4.SignedPuncturedIdeal

/-! Remark 4.23 and Proposition 4.24 over the base, from the inputs of
the Section 4 Euler comparison: the coordinates of
`geometric_rv_coordinates` give a `GradedEulerIsomorphism`. This keeps
the isomorphism `ggk RV[*] ≅ ℤ[X, Y^{(2)}]` that
`section_four_euler_maps` forgets. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section4
open FirstOrder GeneralizedEuler.Section2 ValueObject
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  (G : Submodule F (Additive O.ValueGroupˣ))
  {J JG JH JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JH.Structure (Residue O)] [JS.Structure (SignedValueGroup O)]
  (B : Set (Residue O)) (hO : IsOrderConvex O) (P : F → RV0 O → RV0 O)
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul = P e (positiveRVToRV0 O x.toMul))
open SemiringGroupification
open scoped TensorProduct
local instance sectionFourGradedAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance sectionFourGradedSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (S : SortedSubstructure (canonicalStructure (L := J) O hO P)) (A : Set (SignedValueGroup O))
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet _ S (sharp (canonicalStructure (L := J) O hO P) (signedLabel O hO) D))
  (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
    ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
        ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
      RVDefinablyEquivalent (canonicalStructure (L := J) O hO P) S.carrier
        (sharp (canonicalStructure (L := J) O hO P) (signedLabel O hO) D) (sharp (canonicalStructure (L := J) O hO P) (signedLabel O hO) C))
  (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (he : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O)))
local notation "model" => canonicalStructure (L := J) O hO P
local notation "lab" => signedLabel O hO
local notation "res" => includeResidue model S lab
local notation "val" => valueFactorHom model S lab A defSharp liftIso
local notation "point" => pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he
local notation "torus" => residueClass (sharpObject model S lab {1} (defSharp he))
  (sharp_residue model S lab A defSharp {1} (Set.finite_singleton _) he)


open PaddedBox
variable [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  (L : BoxLanguage (J := JG) G)
  (signedDef : ∀ {n} {D : Set (Fin n → Additive O.ValueGroupˣ)}, (G : Set _).Definable JG D →
    A.Definable JS (mapTuples (positiveValueEmb O) '' D))
local notation "σ" => PieceMeasure.descend (embeddingMeasure (G : Set (Additive O.ValueGroupˣ)) A (positiveValueEmb O) signedDef)

variable
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet _ S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO (G : Set (Additive O.ValueGroupˣ)) B
      (fun e γ => (e • Additive.ofMul γ).toMul) P)
    (base : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
      ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
    (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
    (minus : rv O (-1) ∈ S.carrier .rv)
    (qe : ∀ {I : Type} [Finite I] (φ : SortedFormula J F (FullRVVariables S I)), ∃ q : SortedFormula J F (FullRVVariables S I), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO P) x ↔ φ.realize (canonicalStructure (L := J) O hO P) x)
    (sat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
      (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
        ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
    (rvSat : ∀ {n} (D : ℕ → Set (Fin n → RV0 O)), (∀ i, isRVSet _ S (D i)) → Antitone D →
      (∀ i, (D i).Nonempty) → ∃ y, ∀ i, y ∈ D i)
    (χ : ResidueSemiring (canonicalStructure (L := J) O hO P) S (signedLabel O hO) →+* Polynomial ℤ)
    (line : χ (residueClass
      (sharpObject (canonicalStructure (L := J) O hO P) S (signedLabel O hO) {1} (defSharp he))
      (sharp_residue (canonicalStructure (L := J) O hO P) S (signedLabel O hO) A defSharp {1}
        (Set.finite_singleton _) he)) = -Polynomial.X)
    (order : (G : Set (Additive O.ValueGroupˣ)).Definable JG {x : Fin 2 → Additive O.ValueGroupˣ | x 0 ≤ x 1})
    (bounded geometric : SemiringOfSets (J := JS) A →+* ℤ)
    (bp : bounded (pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he) = 1)
    (br : bounded ((PieceMeasure.descend
      (embeddingMeasure (G : Set (Additive O.ValueGroupˣ)) A (positiveValueEmb O) signedDef)) (pieceClass _ L.ray)) = 0)
    (gp : geometric (pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he) = 1)
    (gr : geometric ((PieceMeasure.descend
      (embeddingMeasure (G : Set (Additive O.ValueGroupˣ)) A (positiveValueEmb O) signedDef)) (pieceClass _ L.ray)) = -1)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)), (G : Set _).Definable JG D → Polyhedral.SemilinearOver G D)


local notation "rvPoint" => residuePointObject O hO P S
local notation "resPt" => residueClass rvPoint (residuePoint_finite O hO P S lab)
local notation "idealValues" => allSigns (Z := SignTypeˣ) (lowerRay (V := Additive O.ValueGroupˣ))


include g agrees units clamp powers hv hs interpret liftIso witness primitives base reps minus qe sat rvSat
  order bounded geometric bp br gp gr semi in
/-- The data of Remark 4.23 over the base, with the residue Euler map
`ordinary` and the value Euler maps `geometric` and `bounded`. -/
theorem section_four_graded_euler_isomorphism (ordinary : ResidueSemiring model S lab →+* ℤ)
    (residueCoordinates : Function.Bijective (GradedEuler.residue model S lab ordinary))
    (unitLine : ordinary torus = -1) (singleton : ordinary resPt = 1) :
    Nonempty (GradedEulerIsomorphism S minus A @defSharp @liftIso) := by
  let χ := GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous model S lab) ordinary
  have cls {k} (U : RVObject model S k) (hu : U.IsResidue model S lab) :
      χ (residueClass U hu)=Polynomial.C (ordinary (residueClass U hu))*Polynomial.X^k :=
    GradedEuler.polynomialMeasure_X _ _ (GradedEuler.residue_homogeneous model S lab) ordinary ⟨⟨k,U⟩,hu⟩
  have hp : χ resPt=Polynomial.X := by rw [cls,singleton]; simp
  have ht : χ torus= -Polynomial.X := by rw [cls,unitLine]; simp
  have bij : Function.Bijective (lift χ) := residueCoordinates
  obtain ⟨C,c,di,coords,specialEq⟩ := geometric_rv_coordinates O v hv s hs G B hO P g agrees units clamp powers
    S A defSharp liftIso @interpret he L signedDef witness primitives base reps minus @qe sat rvSat χ ht order
    bounded geometric bp br gp gr @semi bij hp
  obtain ⟨di',ei⟩ := punctured_value_class L A (1 : SignTypeˣ) interpret (by decide)
  change pieceClass idealValues di' = σ (pieceClass _ L.ray) + σ (pieceClass _ L.ray) at ei
  have mult := multiplierClass_eq_signed_lower_ray O hO P S minus (defSharp di)
  refine ⟨{
    residueEuler := ordinary
    geometric := geometric
    bounded := bounded
    unitDefinable := he
    idealDefinable := di
    residue_point := singleton
    residue_line := unitLine
    geometric_unit := gp
    bounded_unit := bp
    geometric_ideal := by
      change geometric (pieceClass idealValues di') = -2
      rw [ei,map_add,gr]
      norm_num
    bounded_ideal := by
      change bounded (pieceClass idealValues di') = 0
      rw [ei,map_add,br]
      norm_num
    equiv := c.equiv
    on_value := fun x => (congrArg Subtype.val (c.on_value x)).trans (coords x)
    on_residue := c.on_residue
    special := by
      rw [mult]
      exact specialEq }⟩

end GeneralizedEuler.Section5
