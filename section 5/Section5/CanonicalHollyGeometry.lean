module

public import Section5.CanonicalSaturatedIntegration
public import Section2.CanonicalHollyNormalForm

/-! The unary conjunct of `CanonicalIntegrationGeometry` is Remark 2.38
(Holly normal form). It follows from van den Dries (1997),
Proposition 7.6, together with inputs already used by the main theorem,
so the geometry hypothesis only needs its four other conjuncts. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- `CanonicalIntegrationGeometry` from its residue, nowhere-density,
RV-cell and smooth-partition conjuncts. The conjunct on unary field
sets is supplied by `CanonicalQEModel.canonical_unaryValuativeSet`. -/
theorem canonicalIntegrationGeometry_of_holly {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T terms) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    let M := d.structureOn
    HasInducedResidueDefinability d.ring M →
    (∀ n (A : Set (Fin n → Residue d.ring)), (Set.univ : Set (Residue d.ring)).Definable L A →
      interior A = ∅ → IsNowhereDense A) →
    HasAmbientRVCellDecomposition M →
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    CanonicalIntegrationGeometry d := by
  intro M h₁ h₂ h₃ h₅
  exact ⟨h₁, h₂, h₃,
    d.canonical_unaryValuativeSet hd presentation residueModel powers tyne vanDenDries, h₅⟩

end GeneralizedEuler.Section5
