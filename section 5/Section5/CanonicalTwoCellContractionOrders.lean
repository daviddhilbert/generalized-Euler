module

public import Section5.TwoCellContractionOrders
public import Section5.CanonicalPreparation

/-! Lemma 5.25 over a canonical base. Hypothesis 5.11 makes the base an
elementary substructure, which supplies the named centers, paradigm and
slope of a balanced 2-cell. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- Lemma 5.25 over a VF-generated canonical base with a nontrivial value.
The elementarity hypothesis of `two_cell_contraction_runs` is discharged by
`canonical_elementary_field_bases`. -/
theorem canonical_two_cell_contraction_runs (d : CanonicalQEModel T Tv terms graph K)
    (hQE : EliminatesQuantifiers T)
    (Tc : SortedTheory L E)
    (hQEs : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ, ψ.IsQF ∧
      ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ ψ ∈ Tc, ψ.realize d.structureOn) →
    d.ring.valuation.IsNontrivial →
    (∀ B : L.Substructure K,
      letI := fieldOnFieldSubstructure terms d.orderedTerms B
      let f := ringInclusionOfFieldSubstructure terms d.orderedTerms B
      let Q := d.ring.comap f
      ∃ R : L.Structure (Residue Q), letI := R
        ∃ i : Residue Q ↪[L] Residue d.ring, ∀ x, i x = mapResidue Q d.ring f (fun _ => Iff.rfl) x) →
    (∀ S : SortedSubstructure d.structureOn, S.structureOn.IsVFGenerated →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ ψ ∈ Tc, ψ.realize S.structureOn) →
    ∀ S : SortedSubstructure d.structureOn, S.structureOn.IsVFGenerated →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ (_ : HeadPreparationHypotheses d.ring d.convex d.rvPowers.pow S)
        (_ : PositioningChartHypotheses S)
        (C : Set (K × K))
        (defC : SortedDefinableOver d.structureOn S.carrier (fieldPairAssignment d.ring ⁻¹' C))
        (_ : TwoCellFamily (RetainedFieldFamily.fieldPairSet d.convex d.rvPowers.pow S C defC))
        (zero : S.carrier .rv) (hz : zero.val = 0),
      ∃ (U V : RetainedFieldFamily d.structureOn S 0 2) (a b : ℕ)
        (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
        HeadContractionRun (RetainedFieldFamily.fieldPairSet d.convex d.rvPowers.pow S C defC) U ∧
        HeadContractionRun ((RetainedFieldFamily.fieldPairSet d.convex d.rvPowers.pow S C defC).permuteVF
          (Equiv.swap 0 1)) V ∧
          U.terminalGradedClass idx zero hz = V.terminalGradedClass idy zero hz := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro models nd residue proper S gen val head chart C defC G zero hz
  exact two_cell_contraction_runs S head chart
    (fun φ v => (canonical_elementary_field_bases d hQE Tc hQEs models nd residue proper S gen val).1 φ v)
    C defC G zero hz

end GeneralizedEuler.Section5
