module

public import Section5.CanonicalTensorPresentation
public import Section5.SectionFourGradedEuler
public import Section5.PerDegreeIntegration
import all Section5.CanonicalTensorPresentation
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

/-! Theorems 5.40 and 5.41 in the form of the manuscript over the bases
of the canonical integration theorem. The chain from the ordinary Euler
geometry to `canonical_euler_characters` is repeated with the stronger
conclusion `HasGradedEulerIsomorphism`, which keeps the isomorphism
`ggk RV[*] ≅ ℤ[X, Y^{(2)}]` of Remark 4.23 and the two value Euler maps.
`canonical_fixed_base_integration_and_euler_full` has the hypotheses of
`canonical_fixed_base_integration_and_euler`. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder
open GeneralizedEuler.Section4.ValueObject

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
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

local instance canonicalEulerIntegrationJG1 : JG.Structure (Additive O.ValueGroupˣ) := inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance canonicalEulerIntegrationJS2 : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))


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
local notation "line" => residueClass (sharpObject N S (signedLabel O hO) {1} (defSharp he))
  (sharp_residue N S (signedLabel O hO) A (defSharp) {1} (Set.finite_singleton _) he)
local notation "resPoint" => residueClass (residuePointObject O hO power S)
  (residuePoint_finite O hO power S (signedLabel O hO))
local notation "signedMap" => signedPieceMap O G A (positiveStratum_definable v powers A interpret)

include hv in
/-- Remark 4.23 over the base, with the geometry and Euler measures of
the two axes as inputs. -/
theorem FixedBaseProjectionIntegration.gradedEulerIsomorphism
    (H : FixedBaseProjectionIntegration S neg)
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
    (unitLine : ordinary line = -1) (singleton : ordinary resPoint = 1) :
    ∃ liftIso : (∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
            ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
          RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)),
      Nonempty (GradedEulerIsomorphism S neg A (defSharp) @liftIso) := by
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  have box := fixedBaseValueBoxes v powers primitives
  have order := PaddedBox.definable_le_of_definable_lt G primitives.value_lt
  exact ⟨_,section_four_graded_euler_isomorphism O v hv s hs G B hO power g agrees units clamp powers
    S A (defSharp) (fun {_} => value_morphism_lift O hO power S v hv s hs powers G A reps @interpret
      (fun {_} {_} hd => fixedBaseSharpDefinable v hv powers neg A interpret @semi hd) @H.rvPoint affine)
    interpret he box (positiveStratum_definable v powers A interpret) @H.rvPoint
    primitives base reps neg (fun φ => H.rvQE φ)
    (fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret (defSharp) k (H.rvSaturation k))
    (fun {_} => realizes_descending_rv_family S (H.rvSaturation _)) order bounded geometric bp br gp gr
    @semi ordinary residueCoordinates unitLine singleton⟩

include hv in
set_option backward.isDefEq.respectTransparency false in
/-- Descend the unsigned Euler measures across the finite sign strata
and apply the field Euler comparison. The two normalizations on each
unsigned axis are transported by the actual positive-stratum inclusion. -/
theorem FixedBaseProjectionIntegration.gradedEulerIsomorphismOfUnsignedMeasures
    (H : FixedBaseProjectionIntegration S neg)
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
    (unitLine : ordinary line = -1) (singleton : ordinary resPoint = 1) :
    ∃ liftIso : (∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
            ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
          RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)),
      Nonempty (GradedEulerIsomorphism S neg A (defSharp) @liftIso) := by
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
  exact H.gradedEulerIsomorphism v hv powers A interpret @semi g agrees units clamp primitives affine
    (signed bounded).descend (signed geometric).descend ((normalizePoint bounded).trans bp)
    ((normalize bounded _ _).trans br) ((normalizePoint geometric).trans gp)
    ((normalize geometric _ _).trans gr) ordinary residueCoordinates unitLine singleton

include hv in
/-- Use ordinary geometric Euler on the unsigned ordered module. The
bounded measure and the fixed-base affine partitions are constructed
from semilinearity and the saturation of the canonical RV sort. -/
theorem FixedBaseProjectionIntegration.gradedEulerIsomorphismOfOrdinaryValueGeometry
    [NoMinOrder (Additive O.ValueGroupˣ)] [NoMaxOrder (Additive O.ValueGroupˣ)]
    (H : FixedBaseProjectionIntegration S neg)
    (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power)
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) JG)
    (ray : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (upperRay 0), euler.measure.weight _ d = -1)
    (ordinary : ResidueSemiring N S (signedLabel O hO) →+* ℤ)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO) ordinary))
    (unitLine : ordinary line = -1) (singleton : ordinary resPoint = 1) :
    ∃ liftIso : (∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
            ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
          RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)),
      Nonempty (GradedEulerIsomorphism S neg A (defSharp) @liftIso) := by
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
  exact H.gradedEulerIsomorphismOfUnsignedMeasures v hv powers A interpret @semi g agrees units clamp primitives affine
    bounded geometric (Polyhedral.boundedValue_point arithmetic order euler @semi box.point)
    (Polyhedral.boundedValue_upperRay arithmetic order euler @semi box.ray box.point)
    (Polyhedral.ordinaryValue_point euler _) (ray _) ordinary residueCoordinates unitLine singleton

section ResidueEuler

variable (H : FixedBaseProjectionIntegration S neg)
  (g : E → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (power e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0)
  (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
    (fixedBaseValueSubmodule O S v powers : Set (Additive O.ValueGroupˣ)) (fixedBaseResidueParameters O S)
    (fun e γ => (e • Additive.ofMul γ).toMul) power)
  (chi : OrdinaryResidueEuler.{z} JH (fixedBaseResidueParameters O S))


local notation "s" => residueEulerSection v hv powers (neg := neg)
local notation "split" => residueEulerSection_split v hv powers (neg := neg)
local notation "T" => linearValueSection v hv s split
local notation "χ" => H.residueEulerMeasure v hv powers g agrees units clamp primitives chi

include hv interpret semi in
/-- Only the ordinary Euler data are required to construct both axis
measures. The residue classification is applied to the constructed map. -/
theorem FixedBaseProjectionIntegration.gradedEulerIsomorphismOfOrdinaryGeometry
    [NoMinOrder (Additive O.ValueGroupˣ)] [NoMaxOrder (Additive O.ValueGroupˣ)]
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) JG)
    (valueRay : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (upperRay 0), euler.measure.weight _ d = -1)
    (residueRay : ∀ d : (B).Definable JH (residuePositiveRay O hO), chi.weight _ d = -1)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO) χ)) :
    ∃ liftIso : (∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
        ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
            ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
          RVDefinablyEquivalent N S.carrier (sharp N (signedLabel O hO) D) (sharp N (signedLabel O hO) C)),
      Nonempty (GradedEulerIsomorphism S neg A (defSharp) @liftIso) := by
  apply H.gradedEulerIsomorphismOfOrdinaryValueGeometry v hv powers A interpret @semi g agrees units clamp primitives
    euler valueRay χ residueCoordinates
  · unfold FixedBaseProjectionIntegration.residueEulerMeasure
    rw [residueFamilyEuler_class, residueWeight]
    exact residueFamilyWeight_unitLine O hO power S T chi
      (residueEulerSlice v hv powers H g agrees units clamp primitives) _ _ _ rfl residueRay
  · exact residueFamilyEuler_point O hO power S T chi (residueEulerSlice v hv powers H g agrees units clamp primitives)

end ResidueEuler

end Euler

section NativeEuler

variable [OrderTopology K] [TopologicalSpace (Residue O)] [LinearOrder E] [IsStrictOrderedRing E]
  [IsStrictOrderedModule E (Additive O.ValueGroupˣ)]

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
include hv in
/-- The Euler comparison uses ordinary o-minimal geometry on the two
induced structures. Both Euler measures, the affine lifting partition,
and the graded residue isomorphism are constructed below. -/
theorem FixedBaseProjectionIntegration.nativeGradedEulerIsomorphism
    (H : FixedBaseProjectionIntegration S neg) (proper : O.valuation.IsNontrivial)
    {F : OrderedFieldTerms L} (fieldTerms : InterpretsOrderedFieldTerms (A := K) F)
    {graph : E → L.Formula (Fin 2)} (g : NamedFieldPowers K graph) (P : NamedRVPowers O g.pow)
    (eq : P.pow = power) (continuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)))
    (matching : MatchesContinuousFunctions L O)
    {Theory : L.Theory} [Residue O ⊨ Theory] (qe : EliminatesQuantifiers Theory)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (semi : ∀ {n} (D : Set (Fin n → Additive O.ValueGroupˣ)),
      (G : Set _).Definable (orderedValueLanguage E) D → Polyhedral.SemilinearOver G D)
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) (orderedValueLanguage E))
    (valueRay : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable (orderedValueLanguage E) (upperRay 0),
      euler.measure.weight _ d = -1)
    (chi : OrdinaryResidueEuler.{z} L B)
    (residueRay : ∀ d : (B).Definable L (residuePositiveRay O hO), chi.weight _ d = -1)
    (classify : OrdinaryResidueClassification L B chi) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    NamedFieldPowers (Residue O) graph → InterpretsOrderedFieldTerms (A := Residue O) F →
    HasGradedEulerIsomorphism S neg := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro q terms
  have native := fixedBaseNativeCoordinateDefinability (S := S) v powers fieldTerms g P eq continuous matching q terms
  have agrees : ∀ e, AgreesWithFieldPower O (g.pow e) (power e) := eq ▸ P.agrees
  have clamp : ∀ e t, ¬ IsPositiveRV O t → power e t = 0 := eq ▸ P.offPositive
  obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp proper
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ne : t ≠ 1 := fun h => small.ne (congrArg Units.val h)
  letI : Nontrivial (Additive O.ValueGroupˣ) := ⟨⟨Additive.ofMul t,0,ne⟩⟩
  let A := fixedBaseSignedParameters (S := S) v powers
  let J := orderedValueLanguage E
  let Jsign : Language.{z,z} := signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) J
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := J) (H := Jsign)
      (G : Set (Additive O.ValueGroupˣ)) A := fixedBaseSignedInterpretation v powers
  let label := signedLabel O hO
  let ordinary : ResidueSemiring N S label →+* ℤ := H.residueEulerMeasure v hv powers g.pow agrees P.units clamp native chi
  let U : RVObject N S 1 := residuePointObject O hO power S
  have hU : U.IsResidue N S label := residuePoint_finite O hO power S label
  let Point := residueClass U hU
  let slice {I : Type} [Finite I] := residueEulerSlice v hv powers H g.pow agrees P.units clamp native (I := I)
  have point : ordinary Point = 1 := by
    exact residueFamilyEuler_point O hO power S _ chi @slice
  have mark : GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous N S label) ordinary Point = Polynomial.X := by
    have eq := GradedEuler.residue_class N S label ordinary U hU
    rw [GradedEuler.residue, SemiringGroupification.lift_of] at eq
    change GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous N S label) ordinary Point =
      Polynomial.C (ordinary Point) * Polynomial.X ^ 1 at eq
    rw [eq, point, Polynomial.C_1, pow_one, one_mul]
  have bij := residuePolynomial_bijective_of_generators (M := N) (S := S) label ordinary Point mark
    (fun U hu => residue_generator_of_ordinary_classification O hO power S qe only _ chi @slice @H.rvPoint U hu terms classify)
  obtain ⟨li,D⟩ := H.gradedEulerIsomorphismOfOrdinaryGeometry v hv powers A interpret @semi g.pow agrees P.units
    clamp native chi euler valueRay residueRay bij
  exact ⟨Jsign,inferInstance,A,_,li,D⟩

end NativeEuler

section CanonicalEuler

variable {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} [LinearOrder E] [IsStrictOrderedRing E]


set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [L.Structure K] in
/-- Remark 4.23 for a canonical model and any base carrying the
integration data, with the canonical model's own power symbols. -/
theorem canonical_graded_euler_isomorphism (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (qe : EliminatesQuantifiers T)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (continuousPowers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    let O := d.ring
    let g := d.powers
    let P := d.rvPowers
    letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    ∀ (base : SortedSubstructure d.structureOn) (neg : rv O (-1) ∈ base.carrier .rv),
      FixedBaseProjectionIntegration base neg →
      let J := orderedValueLanguage E
      IsStrictOrderedModule E (Additive O.ValueGroupˣ) →
      (∀ {n} (D : Set (Fin n → Additive O.ValueGroupˣ)),
        (fixedBaseValueSubmodule O base v powers : Set _).Definable J D →
          Polyhedral.SemilinearOver (fixedBaseValueSubmodule O base v powers) D) →
      ∀ (euler : Polyhedral.ClosedIntervalEulerData J),
        (∀ w : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable J (upperRay 0),
          euler.measure.weight _ w = -1) →
        ∀ (chi : OrdinaryResidueEuler.{z} L (fixedBaseResidueParameters O base)),
          (∀ w : (fixedBaseResidueParameters O base).Definable L (residuePositiveRay O d.convex),
            chi.weight _ w = -1) →
          OrdinaryResidueClassification L (fixedBaseResidueParameters O base) chi →
          HasGradedEulerIsomorphism base neg := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O d.convex
  letI := residue_isOrderedRing O d.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hd.1.residueModel
  dsimp only
  intro base neg H ord semi euler valueRay chi residueRay classify
  letI := ord
  have c := canonical_powers_continuous d continuousPowers
  have residueTerms := d.residueOrderedTerms hd
  obtain ⟨residuePowers,_⟩ := continuousPowers (Residue O) residueTerms hd.1.residueModel
  exact FixedBaseProjectionIntegration.nativeGradedEulerIsomorphism
    (positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units)
    (positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units)
    (positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul)
    H hd.1.nontrivial d.orderedTerms g P rfl c hd.1.matching qe only @semi euler valueRay chi residueRay
    classify residuePowers residueTerms

end CanonicalEuler

end GeneralizedEuler.Section5
