module

public import Section3.DiscParameters
public import Section3.ImmediateDiscs
public import Section2.CanonicalImmediateExtension
public import Section2.FiniteFieldSaturation

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Field points definable over a base and finitely many proper disc codes
are in the field closure of the base. Its RV names can be arbitrary. -/
@[expose] def HasDiscParameterFieldClosure
    (d : CanonicalQEModel T Tv terms graph K) (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  ∀ (P : ∀ s, Set (CanonicalSort d.ring s)), #(P .vf) ≤ μ →
    ∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
      (c : Fin n → K) (t : Fin n → RV0 d.ring),
      (∀ i, unsignedValue d.ring (t i) ≠ 0) →
      representsDiscTuple d.ring closed D c t →
      ∀ {W : TCsort → Type u} (x : ∀ s, W s → CanonicalSort d.ring s),
        definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow P closed D {x} →
        range (x .vf) ⊆ (Substructure.closure L (P .vf) : Set K)

/-- Lemma 3.8 in the saturated model furnished by Lemma 2.20. -/
theorem disc_parameter_field_closure_of_homogeneity [T.IsUniversal]
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (K : Type u) [L.Structure K] [K ⊨ T], HasDefinableClosureExchange L K)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (hL : #(Σ i, L.Functions i) ≤ μ)
    (homogeneous : HasSmallImmediateAutomorphisms d.structureOn κ) :
    letI := d.field
    letI := d.languageStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    (letI := d.order
     HasTyneAdjunctionProperties terms d.orderedTerms d.ring) →
    HasDiscParameterFieldClosure d μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := d.models
  intro sat tyne
  have proper : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology K
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  letI := d.powers.value_denselyOrdered d.ring proper
  have size : μ < #K := cardinal_lt_of_realizesFieldTypes fun _ h => sat.realizesFieldTypes (h.trans_lt hκ)
  have input : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have detect := detects_new_RV_of_tyne terms d.orderedTerms d.ring tyne
  have move := immediate_move_outside_small_base d input hOM hQE hμ hκ hL homogeneous proper sat detect
  exact field_point_over_disc_parameters d.ring d.convex d.rvPowers.pow hμ size hL
    (fun B a c => termClosure_exchange hQE terms.zero (exchange K) B c a) move

/-- The original model has a canonical elementary extension in which
all small two-sorted bases satisfy Lemma 3.8. -/
theorem canonical_elementary_extension_disc_parameter_field_closure [T.IsUniversal]
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (K : Type u) (V : (convexLanguage L).Structure K),
      letI := V; K ⊨ Tv → Nonempty (ProperTConvexPair T terms K V))
    (residueModel : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O hO.isOrderConvex))
    (powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (K : Type u) [L.Structure K] [K ⊨ T], HasDefinableClosureExchange L K)
    (tyne : ∀ {K : Type u} (c : CanonicalQEModel T Tv terms graph K), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn),
      c.satisfiesTCVF ∧ HasDiscParameterFieldClosure c μ ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N,c,e,hc,homogeneous,sat,elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  exact ⟨N,c,e,hc,disc_parameter_field_closure_of_homogeneity c hc hQE hOM pullback wilkie
    exchange hμ (Order.lt_succ μ) hL homogeneous sat (tyne c hc),elem⟩

end GeneralizedEuler.Section3
