module

public import Section5.UnaryAffinePreparation
public import Section5.PositioningChartHypotheses
public import Section5.HeadlineTheorem
import all Section5.CanonicalPreparation
import all Section5.PositioningChartHypotheses

/-! Lemma 5.15 over a small base of a canonical model. The branch tag, the
mean-value slope and the saturation and immediacy inputs of
`unary_affine_after_preparation` come from the positioning charts
`canonical_positioning_charts`, constructed from the literature inputs of the
headline theorem. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- Lemma 5.15 over a small base of a saturated canonical model, with no
branch or mean-value hypothesis. Suppose the canonical model realizes all
finitely satisfiable field types over at most `μ` names, and let `S` be a base
of size at most `μ`. Let `f` be injective on `A ⊆ VF`, with the graph of `f`
on `A` definable over `S`. Then there are a mean-value slope `deriv` of `f`
along a branch tag `code`, and finitely many centers in `VF(S)`, such that
the regularized preparation `P` along these centers (a special bijection) has
a graph definable over `S`, maps `A` onto an RV-pullback, and for every
`x ∈ A` the fiber `C` of `P` through `x` lies in `A`, carries constant branch
and derivative data, and, when it is not a point (that is, when it is the
preimage of an RV-polydisc `t^♯ × s` with `t ≠ 0`), `f` is `rv`-affine on `C`
with slope `rv (deriv x)`. -/
theorem canonical_unary_affine_of_saturation {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry' : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T terms)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ (A : Set K) (f : K → K),
      DefinableRelation d.structureOn S.carrier (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
        a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) →
      Set.InjOn f A →
      ∃ (deriv : K → K) (code : K → RV0 d.ring),
        (∀ a ∈ A, ∀ b ∈ A, code a = code b → a ≠ b →
          ∃ c ∈ Set.uIcc a b, f a - f b = deriv c * (a - b)) ∧
        ∃ cs : List (S.carrier .vf),
          let P := (UnaryPreparation.regularize (O := d.ring)).prepare Subtype.val cs
          SortedDefinableOver d.structureOn S.carrier
            {v : SortedAssignment (CanonicalSort d.ring) (MixedVariables 2 (HistoryIndex cs.length)) |
              P.map (v .vf 0) = (v .vf 1, decodeHistory d.ring cs.length (v .rv))} ∧
          (P.map '' A = {p | rv d.ring p.1 = P.lead p.2 ∧ ∃ x ∈ A, P.label x = p.2}) ∧
          ∀ x ∈ A, let C := P.label ⁻¹' {P.label x}
            C ⊆ A ∧ (∀ y ∈ C, affineData d.ring code deriv y = affineData d.ring code deriv x) ∧
            (C.Nontrivial →
              ∃ t : RV d.ring, (t : RV0 d.ring) = rv d.ring (deriv x) ∧ RVAffineOn d.ring C f t) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  classical
  intro sat S hS A f graphDef inj
  obtain ⟨induced, residueTame, ambientCells, calculus⟩ := geometry' d hd
  -- Holly normal form (Remark 2.38) from van den Dries (1997), Proposition 7.6
  have geometry : CanonicalIntegrationGeometry d :=
    canonicalIntegrationGeometry_of_holly d hd presentation residueModel powers tyne
      vanDenDries induced residueTame ambientCells calculus
  obtain ⟨_, _, _, holly, _⟩ := geometry
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  letI : Residue d.ring ⊨ T := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.residueModel
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have critical {P : Type u} (W : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality terms d.orderedTerms W (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ sat R S hS)
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have sortedQE {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort d.ring, d.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm
  have eps : ∃ x : K, 0 < x ∧ d.ring.valuation x < 1 := by
    obtain ⟨x,hx,hs⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
    exact ⟨|x|,abs_pos.mpr hx,by rwa [valuation_abs]⟩
  have detect := detects_new_RV_of_tyne terms d.orderedTerms d.ring (tyne d hd)
  have chart : PositioningChartHypotheses S := canonical_positioning_charts d adjunction hOM hQE only
    sortedQE hμ sat detect R eps critical holly calculus S hS
  obtain ⟨deriv, code, dataDef, mvt, _⟩ := PositioningChartHypotheses.fixed_branches S chart A f graphDef
  obtain ⟨cs, mapDef, image, leaves⟩ := unary_affine_after_preparation d.ring d.convex d.rvPowers.pow S
    terms.minusOne d.orderedTerms.realize_minusOne terms.valued.toFieldTerms
    (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    (chart.saturatedCenters (Empty ⊕ Bool) inferInstance) chart.immediate A f deriv code inj dataDef mvt
  exact ⟨deriv, code, mvt, cs, mapDef, image, leaves⟩

set_option linter.style.haveILetI false in
/-- Lemma 5.15 over the original small base, with no branch or mean-value
hypothesis. For an arbitrary base `S` of a canonical model, a saturated
canonical elementary extension is constructed, and over the image `B` of `S`
every unary map that is injective on a set `A ⊆ VF` and has graph definable
over `B` is `rv`-affine on the preimage of every RV-polydisc `t^♯ × s` with
`t ≠ 0` of a special bijection along centers in `VF(B)`, as in
`canonical_unary_affine_of_saturation`. -/
theorem canonical_small_base_unary_affine {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry' : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T terms) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let B := (e.comp S.inclusion).rangeSubstructure
          ∀ (A : Set N) (f : N → N),
            DefinableRelation c.structureOn B.carrier (fun a b : fieldAssignment 1 (CanonicalSort c.ring) =>
              a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) →
            Set.InjOn f A →
            ∃ (deriv : N → N) (code : N → RV0 c.ring),
              (∀ a ∈ A, ∀ b ∈ A, code a = code b → a ≠ b →
                ∃ x ∈ Set.uIcc a b, f a - f b = deriv x * (a - b)) ∧
              ∃ cs : List (B.carrier .vf),
                let P := (UnaryPreparation.regularize (O := c.ring)).prepare Subtype.val cs
                SortedDefinableOver c.structureOn B.carrier
                  {v : SortedAssignment (CanonicalSort c.ring) (MixedVariables 2 (HistoryIndex cs.length)) |
                    P.map (v .vf 0) = (v .vf 1, decodeHistory c.ring cs.length (v .rv))} ∧
                (P.map '' A = {p | rv c.ring p.1 = P.lead p.2 ∧ ∃ x ∈ A, P.label x = p.2}) ∧
                ∀ x ∈ A, let C := P.label ⁻¹' {P.label x}
                  C ⊆ A ∧ (∀ y ∈ C, affineData c.ring code deriv y = affineData c.ring code deriv x) ∧
                  (C.Nontrivial →
                    ∃ t : RV c.ring, (t : RV0 c.ring) = rv c.ring (deriv x) ∧ RVAffineOn c.ring C f t) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S
  classical
  let μ := max ℵ₀ (#(TaggedVar (fun s => (S.carrier s : Type u))))
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  have hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ := le_max_right _ _
  obtain ⟨N,c,e,hc,_,hSat,elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := convexStructure c.ring L
  let B := (e.comp S.inclusion).rangeSubstructure
  have bsmall : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight (fun s =>
      (Equiv.ofInjective _ ((e.comp S.inclusion).toEmbedding s).injective).symm))).le.trans hS
  have sat : ∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) N Names :=
    fun Names hNames => hSat.realizesFieldTypes (hNames.trans_lt (Order.lt_succ μ))
  exact ⟨N, c, hc, e, (fun φ v => (elem φ v).symm),
    canonical_unary_affine_of_saturation c hc hQE hQEv hOM presentation pair residueModel powers pullback
      wilkie exchange tyne only geometry' vanDenDries hμ sat B bsmall⟩

end GeneralizedEuler.Section5
