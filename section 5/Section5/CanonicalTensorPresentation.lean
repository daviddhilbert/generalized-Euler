module

public import Section2.NativeCoordinateGraphs
public import Section5.CanonicalSaturatedIntegration
public import Section5.UnsignedValueSaturation
public import Section4.AffineRectangleIsomorphism
public import Section5.FieldEulerCharacters
public import Section4.SignedTensorFactors
public import Section4.BoxPresentations
public import Section4.SemilinearSharp
public import Section4.SignedDisjointLanguage
public import Section4.SignedEulerDescent
public import Section4.BoundedValueEuler
public import Section4.SignedAffinePartitions
public import Section4.ResidueFamilyEuler
public import Section4.ResidueStableEquality
public import Section4.PositiveResidueRange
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

/-! Assemble the fixed-base and saturation data for Proposition 4.21
from the canonical ambient already used for integration. -/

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

local instance : JG.Structure (Additive O.ValueGroupˣ) := inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

omit [TopologicalSpace K] in
/-- The signed value parameters over a fixed RV base comprise both
signs over its unsigned value submodule. -/
def fixedBaseSignedParameters : Set (SignedValueGroup O) :=
  {a | Additive.ofMul a.2 ∈ G}

include hv in
omit [TopologicalSpace K] in
/-- The parameters of the signed structure are exactly the signed values
of the nonzero RV elements in the base. -/
theorem fixedBaseSignedParameters_eq_image (neg0 : rv O (-1) ∈ S.carrier .rv) :
    fixedBaseSignedParameters (S := S) v powers = (signedLabel O hO) '' (S.carrier .rv \ {0}) := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, old, hx⟩ := ha
    obtain ⟨u, unz, hu⟩ := exists_old_signed_unit O hO S neg0 a.1
    let t := positiveRVToRV0 O x.toMul
    have pos := positiveRVToRV0_pos O x.toMul
    have value : signedLabel O hO t = (1, a.2) := by
      rw [signedLabel_code O hO x.toMul]
      have hvx := congrArg Additive.toMul ((hv x).symm.trans hx)
      change (1, positiveValueMap O x.toMul) = (1, a.2)
      exact Prod.ext rfl hvx
    let args : SortedArgs (CanonicalSort O) [.rv,.rv] :=
      Fin.cases u.val (Fin.cases t (fun i => i.elim0))
    have mem : u.val * t ∈ S.carrier .rv :=
      S.closed .rvMul args (fun i => Fin.cases u.property (Fin.cases old (fun j => j.elim0)) i)
    refine ⟨u.val * t, ⟨mem, mul_ne_zero unz (pos.ne_zero O)⟩, ?_⟩
    rw [signedLabel_mul O hO unz (pos.ne_zero O), hu, value]
    exact Prod.ext (mul_one _) (one_mul _)
  · rintro ⟨t, ⟨old, nz⟩, rfl⟩
    have val : (signedLabel O hO t).2 = RVValueSection.valueCoordinate t := by
      apply Units.ext
      exact (unsignedValue_of_signedLabel O hO t nz).symm.trans (RVValueSection.coe_valueCoordinate nz).symm
    change Additive.ofMul (signedLabel O hO t).2 ∈ G
    rw [val]
    exact valueCoordinate_mem_fixedBaseValueSubmodule O S v hv powers neg0 ⟨t,old⟩

omit [TopologicalSpace K] in
theorem fixedBaseSignedInterpretation :
    SignedInterpretation (J := JG)
      (H := signedDisjointLanguage SignTypeˣ (G : Set (Additive O.ValueGroupˣ)) JG)
      (G : Set (Additive O.ValueGroupˣ)) (fixedBaseSignedParameters (S := S) v powers) :=
  signedDisjoint_interpretation (Z := SignTypeˣ) (V := Additive O.ValueGroupˣ) (J := JG)
    (G : Set (Additive O.ValueGroupˣ)) _ (fun _ h => h)

set_option linter.style.haveILetI false in
/-- The native value and residue structures provide the coordinate formulas
over the original base and over every field-generated base. -/
theorem fixedBaseNativeCoordinateDefinability [OrderTopology K] [TopologicalSpace (Residue O)]
    {F : OrderedFieldTerms L} (fieldTerms : InterpretsOrderedFieldTerms (A := K) F)
    {graph : E → L.Formula (Fin 2)} (g : NamedFieldPowers K graph) (P : NamedRVPowers O g.pow)
    (eq : P.pow = power) (continuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)))
    (matching : MatchesContinuousFunctions L O) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    NamedFieldPowers (Residue O) graph → InterpretsOrderedFieldTerms (A := Residue O) F →
    RVCoordinateDefinability (L := L) (JG := orderedValueLanguage E) (JH := L) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro q terms
  have zero : (0 : Residue O) ∈ B := by
    change residueRV O 0 ∈ S.carrier .rv
    rw [residueRV_zero]
    exact S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)
  have one : (1 : Residue O) ∈ B := by
    change residueRV O 1 ∈ S.carrier .rv
    rw [residueRV_one]
    exact S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
  apply nativeRVCoordinateDefinability O hO _ _ (Submodule.zero_mem G) zero one power graph terms
  intro e r
  rw [← eq, namedRVPower_residue_eq O hO fieldTerms g P continuous matching q terms]
  exact q.defines e r

omit [TopologicalSpace K] in
theorem fixedBaseSignedUnitDefinable (A : Set (SignedValueGroup O))
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A) :
    A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O)) := by
  let D := signInsert (fun _ : Fin 1 => (1 : SignTypeˣ)) '' (zeroTuple (V := Additive O.ValueGroupˣ) 1)
  have d : A.Definable JS D := signed_stratum_definable (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ))
    A @interpret (fun _ : Fin 1 => (1 : SignTypeˣ)) (zeroTuple 1) (zeroTuple_definable (J := JG) G 1)
  have eq : D = ({1} : Set (Fin 1 → SignedValueGroup O)) := by
    change signInsert (fun _ : Fin 1 => (1 : SignTypeˣ)) '' ({0} : Set (Fin 1 → Additive O.ValueGroupˣ)) = _
    rw [Set.image_singleton]
    rfl
  exact eq ▸ d

include hv in
omit [TopologicalSpace K] in
/-- The signed-value pullback is definable over the fixed base. The
semilinear description is the induced ordered-module theorem of van den Dries. -/
theorem fixedBaseSharpDefinable [LinearOrder E] [IsStrictOrderedRing E]
    [IsStrictOrderedModule E (Additive O.ValueGroupˣ)]
    (neg0 : rv O (-1) ∈ S.carrier .rv)
    (A : Set (SignedValueGroup O))
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)), (G : Set _).Definable JG D →
      Polyhedral.SemilinearOver G D)
    {k} {D : Set (Fin k → SignedValueGroup O)} (hd : A.Definable JS D) :
    isRVSet N S (sharp N (signedLabel O hO) D) := by
  have representative (a : G) : ∃ t : S.carrier .rv,
      IsPositiveRV O t.val ∧ Additive.ofMul (RVValueSection.valueCoordinate t.val) = a.val := by
    obtain ⟨x, hx, he⟩ := a.property
    refine ⟨⟨positiveRVToRV0 O x.toMul, hx⟩, positiveRVToRV0_pos O x.toMul, ?_⟩
    simpa only [valueCoordinate_positiveRV, ← hv] using he
  have action (e : E) (t : RV0 O) (ht : IsPositiveRV O t) :
      IsPositiveRV O (power e t) ∧ Additive.ofMul (RVValueSection.valueCoordinate (power e t)) =
        e • Additive.ofMul (RVValueSection.valueCoordinate t) := by
    obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ht
    have hp : positiveRVToRV0 O (e • Additive.ofMul x).toMul = power e (positiveRVToRV0 O x) :=
      powers e (Additive.ofMul x)
    rw [← hp]
    refine ⟨positiveRVToRV0_pos O _, ?_⟩
    rw [valueCoordinate_positiveRV, valueCoordinate_positiveRV, ← hv (e • Additive.ofMul x),
      v.map_smul, hv (Additive.ofMul x)]
    rfl
  exact isRVSet_sharp_of_semilinear_sections O hO S neg0 (fun e t h => (action e t h).1)
    (fun e t h => (action e t h).2) G representative D (fun b => semi _ ((interpret D).mp hd b))

include hv in
/-- The tensor comparison over an original or field-generated base.
The value section, base coordinates, witness property, saturation,
QE and morphism lifts are obtained from the preceding results. -/
theorem FixedBaseProjectionIntegration.tensorPresentation
    [LinearOrder E] [IsStrictOrderedRing E]
    [IsStrictOrderedModule E (Additive O.ValueGroupˣ)]
    (H : FixedBaseProjectionIntegration S neg)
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

include interpret in
omit [TopologicalSpace K] [LinearOrder E] [IsStrictOrderedRing E]
  [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
theorem positiveStratum_definable {k} {D : Set (Fin k → Additive O.ValueGroupˣ)}
    (defD : (G : Set (Additive O.ValueGroupˣ)).Definable JG D) :
    A.Definable JS ((fun x => positiveValueLabel O ∘ x) '' D) :=
  signed_stratum_definable (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A @interpret
    (fun _ => (1 : SignTypeˣ)) D defD

local notation "signedMap" => signedPieceMap O G A (positiveStratum_definable v powers A interpret)

omit [TopologicalSpace K] [LinearOrder E] [IsStrictOrderedRing E]
  [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- The value boxes used by the Euler comparison have fixed-base
definitions in the language of the coordinate primitives. -/
theorem fixedBaseValueBoxes
    (primitives : RVCoordinateDefinability (L := L) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power) :
    PaddedBox.BoxLanguage (J := JG) G :=
  PaddedBox.BoxLanguage.of_order G
    ⟨definableFun_of_graph primitives.value_mul, fun e => definableFun_of_graph (primitives.value_power e)⟩
    primitives.value_lt

include hv in
/-- Theorem 5.41 over the canonical base, with the geometry and Euler
measures of the two axes as inputs. Section 4 supplies the formulas. -/
theorem FixedBaseProjectionIntegration.eulerCharacters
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
    ∃ q : SemiringGroupification.Ring (VFSemiring N S) ≃+* ℤ × ℤ,
      ∀ f : SemiringGroupification.Ring (VFSemiring N S) →+* ℤ,
        f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom := by
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  have box := fixedBaseValueBoxes v powers primitives
  have order := PaddedBox.definable_le_of_definable_lt G primitives.value_lt
  apply field_euler_characters S neg H.original A (defSharp) he ordinary
  exact section_four_euler_maps_from_affine_partitions O v hv s hs G B hO power g agrees units clamp powers
    S A (defSharp) interpret he box (positiveStratum_definable v powers A interpret) @H.rvPoint
    primitives base reps neg (fun φ => H.rvQE φ)
    (fun k => realizes_unsigned_value_types_of_rv_saturation S (G : Set _) A interpret (defSharp) k (H.rvSaturation k))
    (fun {_} => realizes_descending_rv_family S (H.rvSaturation _)) order bounded geometric bp br gp gr
    @semi affine ordinary residueCoordinates unitLine singleton

include hv in
set_option backward.isDefEq.respectTransparency false in
/-- Descend the unsigned Euler measures across the finite sign strata
and apply the field Euler comparison. The two normalizations on each
unsigned axis are transported by the actual positive-stratum inclusion. -/
theorem FixedBaseProjectionIntegration.eulerCharactersOfUnsignedMeasures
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
    ∃ q : SemiringGroupification.Ring (VFSemiring N S) ≃+* ℤ × ℤ,
      ∀ f : SemiringGroupification.Ring (VFSemiring N S) →+* ℤ,
        f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom := by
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
  exact H.eulerCharacters v hv powers A interpret @semi g agrees units clamp primitives affine
    (signed bounded).descend (signed geometric).descend ((normalizePoint bounded).trans bp)
    ((normalize bounded _ _).trans br) ((normalizePoint geometric).trans gp)
    ((normalize geometric _ _).trans gr) ordinary residueCoordinates unitLine singleton

include hv in
/-- Use ordinary geometric Euler on the unsigned ordered module. The
bounded measure and the fixed-base affine partitions are constructed
from semilinearity and the saturation of the canonical RV sort. -/
theorem FixedBaseProjectionIntegration.eulerCharactersOfOrdinaryValueGeometry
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
    ∃ q : SemiringGroupification.Ring (VFSemiring N S) ≃+* ℤ × ℤ,
      ∀ f : SemiringGroupification.Ring (VFSemiring N S) →+* ℤ,
        f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom := by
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
  exact H.eulerCharactersOfUnsignedMeasures v hv powers A interpret @semi g agrees units clamp primitives affine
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

private noncomputable def residueEulerSection := (exists_fixedBase_linearValueSection O S v hv powers neg).choose

omit [TopologicalSpace K] [LinearOrder E] [IsStrictOrderedRing E]
  [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
private theorem residueEulerSection_split : v.comp (residueEulerSection v hv powers (neg := neg)) = LinearMap.id :=
  (exists_fixedBase_linearValueSection O S v hv powers neg).choose_spec.choose

local notation "s" => residueEulerSection v hv powers (neg := neg)
local notation "split" => residueEulerSection_split v hv powers (neg := neg)
local notation "T" => linearValueSection v hv s split

include H g agrees units clamp primitives in
omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
private theorem residueEulerSlice {I : Type} [Finite I] (D : Set (I → RV0 O))
    (d : isRVSet N S D) (γ : I → O.ValueGroupˣ) : (B).Definable JH (residueCoordinateSlice O T γ D) := by
  have commuting e (a : O.ValueGroupˣ) : power e ((T).representative a) = (T).representative (e • Additive.ofMul a).toMul := by
    unfold RVValueSection.representative linearValueSection
    change power e (positiveRVToRV0 O (s (Additive.ofMul a)).toMul) = _
    rw [← powers, ← (s).map_smul]
    rfl
  have old := (exists_fixedBase_linearValueSection O S v hv powers neg).choose_spec.choose_spec.2
  exact residue_coordinate_slice_definable O hO power S B (G : Set (Additive O.ValueGroupˣ)) T
    (fun e a => (e • Additive.ofMul a).toMul) primitives g agrees clamp units commuting (fun φ => H.rvQE φ) old D d γ

/-- The canonical residue Euler map, computed from ordinary residue-field Euler. -/
noncomputable def FixedBaseProjectionIntegration.residueEulerMeasure :
    ResidueSemiring N S (signedLabel O hO) →+* ℤ :=
  residueFamilyEuler O hO power S T chi (residueEulerSlice v hv powers H g agrees units clamp primitives)

local notation "χ" => H.residueEulerMeasure v hv powers g agrees units clamp primitives chi

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- Ordinary dimension and Euler characteristic on actual residue objects. -/
noncomputable def FixedBaseProjectionIntegration.residuePositiveMeasure
    (ordinary : OrdinaryResidueClassGeometry.{z} L B)
    (p : RVCoordinateDefinability (L := L) (JG := JG) (JH := L) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) power) :
    ResidueSemiring N S (signedLabel O hO) →+* ResidueClass :=
  positiveResidueMeasure O hO power S T (residueEulerSlice v hv powers H g agrees units clamp p) ordinary

omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- The positive classification in Remark 4.8 over the fixed base.
The Section 2 separation theorem supplies the normalized label graphs. -/
noncomputable def FixedBaseProjectionIntegration.positiveResidueClassification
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
    (residueEulerSlice v hv powers H g agrees units clamp p) ordinary qe only @H.rvPoint terms ray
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

include hv in
omit [LinearOrder E] [IsStrictOrderedRing E] [IsStrictOrderedModule E (Additive O.ValueGroupˣ)] in
/-- A zero-Euler residue class absorbs its duplicate over the fixed
base, as required by the positive cancellation criterion of Section 4. -/
theorem FixedBaseProjectionIntegration.residueEuler_zero_double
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
    (residueEulerSlice v hv powers H g agrees units clamp p) @H.rvPoint U hu terms classify zero

include hv interpret semi in
/-- Only the ordinary Euler data are required to construct both axis
measures. The residue classification is applied to the constructed map. -/
theorem FixedBaseProjectionIntegration.eulerCharactersOfOrdinaryGeometry
    [NoMinOrder (Additive O.ValueGroupˣ)] [NoMaxOrder (Additive O.ValueGroupˣ)]
    (euler : Polyhedral.ClosedIntervalEulerData (V := Additive O.ValueGroupˣ) JG)
    (valueRay : ∀ d : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable JG (upperRay 0), euler.measure.weight _ d = -1)
    (residueRay : ∀ d : (B).Definable JH (residuePositiveRay O hO), chi.weight _ d = -1)
    (residueCoordinates : Function.Bijective (GradedEuler.residue N S (signedLabel O hO) χ)) :
    ∃ q : SemiringGroupification.Ring (VFSemiring N S) ≃+* ℤ × ℤ,
      ∀ f : SemiringGroupification.Ring (VFSemiring N S) →+* ℤ,
        f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom := by
  apply H.eulerCharactersOfOrdinaryValueGeometry v hv powers A interpret @semi g agrees units clamp primitives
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
theorem FixedBaseProjectionIntegration.nativeEulerCharacters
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
    ∃ q : SemiringGroupification.Ring (VFSemiring N S) ≃+* ℤ × ℤ,
      ∀ f : SemiringGroupification.Ring (VFSemiring N S) →+* ℤ,
        f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom := by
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
  exact H.eulerCharactersOfOrdinaryGeometry v hv powers A interpret @semi g.pow agrees P.units clamp native chi
    euler valueRay residueRay bij

end NativeEuler

section CanonicalEuler

variable {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} [LinearOrder E] [IsStrictOrderedRing E]

set_option linter.style.haveILetI false in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [L.Structure K]
  [LinearOrder E] [IsStrictOrderedRing E] in
private theorem canonical_powers_continuous (d : CanonicalQEModel T Tv F graph K)
    (continuousPowers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := Preorder.topology K
    ∀ e, Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := Preorder.topology K
  obtain ⟨g,continuous⟩ := continuousPowers K d.orderedTerms d.models
  intro e
  have eq (x : PositiveField K) : (d.powers.pow e x : K) = g.pow e x := by
    let a : Fin 2 → K := ![x.val, (g.pow e x : K)]
    have h := (d.powers.defines e a).mp ((g.defines e a).mpr (totalFieldPower_positive _ x))
    exact (totalFieldPower_positive _ x).symm.trans h
  rw [funext eq]
  exact continuous e

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [L.Structure K]
  [LinearOrder E] [IsStrictOrderedRing E] in
/-- Remark 4.8 in a canonical ambient, with all leading-term coordinate
formulas supplied by the canonical power and residue structures. -/
theorem canonical_positive_residue_classification (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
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
    ∀ (base : SortedSubstructure d.structureOn) (neg : rv d.ring (-1) ∈ base.carrier .rv),
      FixedBaseProjectionIntegration base neg →
      ∀ (ordinary : OrdinaryResidueClassGeometry.{z} L (fixedBaseResidueParameters d.ring base)),
        (∀ p : (fixedBaseResidueParameters d.ring base).Definable L (residuePositiveRay d.ring d.convex),
          ordinary.measure.weight _ p = ResidueClass.inhabited 1 (-1) (by omega)) →
        ∃ μ : ResidueSemiring d.structureOn base (signedLabel d.ring d.convex) →+* ResidueClass,
          Nonempty (ResidueEulerClassification (M := d.structureOn) (S := base) (signedLabel d.ring d.convex)
            (ResidueClass.eulerHom.comp μ)) := by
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
  intro base neg H ordinary ray
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have terms := d.residueOrderedTerms hd
  obtain ⟨q,_⟩ := continuousPowers (Residue O) terms hd.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v powers d.orderedTerms g P rfl
    (canonical_powers_continuous d continuousPowers) hd.1.matching q terms
  exact ⟨H.residuePositiveMeasure v hv powers g.pow P.agrees P.units P.offPositive ordinary p,
    ⟨H.positiveResidueClassification v hv powers g.pow P.agrees P.units P.offPositive qe only ordinary terms ray p⟩⟩

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [L.Structure K] in
/-- Theorem 5.41 for a canonical model and any fixed field-generated
base supplied by the integration theorem. The linear maps and the
residue power graphs use the canonical model's own power symbols. -/
theorem canonical_euler_characters (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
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
          ∃ q : SemiringGroupification.Ring (VFSemiring d.structureOn base) ≃+* ℤ × ℤ,
            ∀ f : SemiringGroupification.Ring (VFSemiring d.structureOn base) →+* ℤ,
              f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom := by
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
  exact FixedBaseProjectionIntegration.nativeEulerCharacters
    (positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units)
    (positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units)
    (positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul)
    H hd.1.nontrivial d.orderedTerms g P rfl c hd.1.matching qe only @semi euler valueRay chi residueRay
    classify residuePowers residueTerms

end CanonicalEuler

section SaturatedEuler

variable {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} [LinearOrder E] [IsStrictOrderedRing E]

set_option linter.style.haveILetI false in
/-- Ordinary o-minimal Euler and semilinear geometry on the two
induced structures, over the parameters of the stated base. -/
@[expose] def CanonicalEulerGeometry (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    SortedSubstructure d.structureOn → Prop := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let J := orderedValueLanguage E
  let values := fixedBaseValueSubmodule O base v powers
  let residue := fixedBaseResidueParameters O base
  exact IsStrictOrderedModule E (Additive O.ValueGroupˣ) ∧
    (∀ {n} (D : Set (Fin n → Additive O.ValueGroupˣ)),
      (values : Set _).Definable J D → Polyhedral.SemilinearOver values D) ∧
    (∃ e : Polyhedral.ClosedIntervalEulerData J,
      ∀ w : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable J (upperRay 0), e.measure.weight _ w = -1) ∧
    (∃ chi : OrdinaryResidueEuler.{z} L residue,
      (∀ w : residue.Definable L (residuePositiveRay O d.convex), chi.weight _ w = -1) ∧
      Nonempty (OrdinaryResidueClassification L residue chi))

variable {W : TCsort → Type z} {M : SortedStructure L E W} [TopologicalSpace (W .vf)]

/-- The two integer Euler characters on the groupified fixed-base
Grothendieck semiring. -/
@[expose] def HasFieldEulerComparison (base : SortedSubstructure M) : Prop :=
  ∃ q : SemiringGroupification.Ring (VFSemiring M base) ≃+* ℤ × ℤ,
    ∀ f : SemiringGroupification.Ring (VFSemiring M base) →+* ℤ,
      f = (RingHom.fst ℤ ℤ).comp q.toRingHom ∨ f = (RingHom.snd ℤ ℤ).comp q.toRingHom

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [L.Structure K] in
/-- The integration and Euler comparisons over the original base and
every field-generated base in a canonical elementary extension. -/
theorem canonical_fixed_base_integration_and_euler {generators : ℕ → Type z}
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type z) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T)
    (presentation : ContinuousFieldPresentation.{z,z,z,z} T F generators)
    (pair : ∀ (A : Type z) (V : (convexLanguage L).Structure A),
      letI := V; A ⊨ Tv → Nonempty (ProperTConvexPair T F A V))
    (residueModel : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O ho.isOrderConvex))
    (powers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T → ∃ g : NamedFieldPowers A graph,
        ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{z,z,z} T)
    (wilkie : OneGeneratorWilkieBounds.{z,z,z,z} hQE F graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (tyne : ∀ {A : Type z} (c : CanonicalQEModel T Tv F graph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (geometry : ∀ {A : Type z} (c : CanonicalQEModel T Tv F graph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometry c)
    (euler : ∀ {A : Type z} (c : CanonicalQEModel T Tv F graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (base : SortedSubstructure d.structureOn), base.structureOn.IsVFGenerated →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (A : Type z) (c : CanonicalQEModel T Tv F graph A), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        letI := Preorder.topology A
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {Q : TCsort → Type z} (φ : SortedFormula L E Q) (v : ∀ s, Q s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let steady := (e.comp base.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ steady.carrier .rv,
            Nonempty (FixedBaseProjectionIntegration steady neg) ∧ HasFieldEulerComparison steady ∧
              ∀ n (p : fieldAssignment n (CanonicalSort c.ring)),
                Nonempty (FixedBaseProjectionIntegration (relativeBase steady p) (relativeBase_neg steady neg p)) ∧
                  HasFieldEulerComparison (relativeBase steady p) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base gen proper
  obtain ⟨A,c,hc,e,elem,neg,⟨original⟩,generated⟩ :=
    canonical_fixed_base_integration d hd hQE hQEv U axioms hOM presentation pair residueModel powers
      pullback wilkie exchange tyne only geometry base gen proper
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology A
  have comparison (b : SortedSubstructure c.structureOn) (negative : rv c.ring (-1) ∈ b.carrier .rv)
      (H : FixedBaseProjectionIntegration b negative) : HasFieldEulerComparison b := by
    obtain ⟨ordered, semi, ⟨value, valueRay⟩, chi, residueRay, ⟨classify⟩⟩ := euler c hc b
    exact canonical_euler_characters c hc hQE only powers b negative H ordered @semi value valueRay chi residueRay classify
  refine ⟨A,c,hc,e,elem,neg,⟨original⟩,comparison _ neg original,?_⟩
  intro n p
  obtain ⟨H⟩ := generated n p
  exact ⟨⟨H⟩,comparison _ _ H⟩

end SaturatedEuler

end GeneralizedEuler.Section5
