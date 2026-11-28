module

public import Section5.CanonicalTensorPresentation
public import Section4.UngradedResidueClasses
import all Section5.CanonicalTensorPresentation
import all Section4.PositiveResidueClassification
import all Section4.ResidueFamilyEuler

/-! Remarks 4.8 and 4.15 for the ungraded residue semiring in a canonical
ambient, over every fixed base supplied by the integration theorem. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} {L : Language.{z,z}} {E : Type z} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- Remarks 4.8 and 4.15 in a canonical ambient: the graded positive
residue classification of `gsk RES[*]` together with the ungraded
description of `gsk RES` through the forgetful map. -/
theorem canonical_ungraded_residue_classification (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF) (qe : EliminatesQuantifiers T)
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
            (ResidueClass.eulerHom.comp μ)) ∧
          Nonempty (UngradedResidueDescription (L := L) d.ring d.convex d.rvPowers.pow base μ) := by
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
  refine ⟨H.residuePositiveMeasure v hv powers g.pow P.agrees P.units P.offPositive ordinary p,
    ⟨H.positiveResidueClassification v hv powers g.pow P.agrees P.units P.offPositive qe only ordinary terms ray p⟩,?_⟩
  exact ungraded_residue_classification O d.convex P.pow base _ _ ordinary qe only H.rvPoint terms ray

end GeneralizedEuler.Section5
