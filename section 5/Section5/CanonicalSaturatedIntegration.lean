module

public import Section5.CanonicalPreparation
public import Section2.CanonicalImmediateExtension

/-! Choose a saturated elementary extension, transport the original base
into it, and apply the fixed-base integration and Fubini construction. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- The literature results used in a canonical ambient model. -/
@[expose] def CanonicalIntegrationGeometry (d : CanonicalQEModel T Tv terms graph K) : Prop :=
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
  HasInducedResidueDefinability d.ring M ∧
  (∀ n (A : Set (Fin n → Residue d.ring)), (Set.univ : Set (Residue d.ring)).Definable L A →
    interior A = ∅ → IsNowhereDense A) ∧
  HasAmbientRVCellDecomposition M ∧
  (∀ (B : SortedSubstructure M) (U : Set K),
    SortedDefinableOver M B.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
    UnaryValuativeSet d.ring U) ∧
  (∀ (B : SortedSubstructure M) (g : K → K),
    (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g)

set_option linter.style.haveILetI false in
/-- Integration and positive Fubini over the image of the fixed base
and every field-generated base in a canonical elementary extension. -/
theorem canonical_fixed_base_integration {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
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
    (geometry : ∀ {N : Type u} (c : CanonicalQEModel T Tv terms graph N),
      c.satisfiesTCVF → CanonicalIntegrationGeometry c) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), S.structureOn.IsVFGenerated →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        letI := Preorder.topology N
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let B := (e.comp S.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ B.carrier .rv,
            Nonempty (FixedBaseProjectionIntegration B neg) ∧
            ∀ b (p : fieldAssignment b (CanonicalSort c.ring)),
              Nonempty (FixedBaseProjectionIntegration (relativeBase B p) (relativeBase_neg B neg p)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S gen nontrivial
  classical
  let μ := max (max ℵ₀ (#(Σ i, L.Functions i))) (#(TaggedVar (fun s => (S.carrier s : Type u))))
  have hμ : ℵ₀ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have hL : #(Σ i, L.Functions i) ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ := le_max_right _ _
  obtain ⟨N,c,e,hc,_,hSat,elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology N
  letI := convexStructure c.ring L
  let B := (e.comp S.inclusion).rangeSubstructure
  have bsmall : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight (fun s =>
      (Equiv.ofInjective _ ((e.comp S.inclusion).toEmbedding s).injective).symm))).le.trans hS
  have bgen := (e.comp S.inclusion).rangeSubstructure_isVFGenerated gen
  have bnontriv : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1 := by
    obtain ⟨t, ht, hval⟩ := nontrivial
    have mem : e.toEmbedding .rv t.val ∈ B.carrier .rv := by
      refine ⟨t, ?_⟩
      change e.toEmbedding .rv (S.inclusion.toEmbedding .rv t) = _
      rw [SortedSubstructure.inclusion_apply]
    refine ⟨⟨e.toEmbedding .rv t.val, mem⟩, ?_, ?_⟩
    · have zero : e.toEmbedding .rv (0 : RV0 d.ring) = 0 := e.map_fun .rvZero (fun j => j.elim0)
      exact fun eq => ht ((e.toEmbedding .rv).injective (eq.trans zero.symm))
    · let args : SortedArgs (CanonicalSort d.ring) [.rv] := Fin.cases t.val (fun k => k.elim0)
      have preserve := e.map_rel .residueNonzero args
      change (unsignedValue c.ring (e.toEmbedding .rv t.val) = 1) ↔
        (unsignedValue d.ring t.val = 1) at preserve
      exact fun h => hval (preserve.mp h)
  have sat : letI := convexStructure c.ring L
      ∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) N Names := by
    exact fun Names hNames => hSat.realizesFieldTypes (hNames.trans_lt (Order.lt_succ μ))
  obtain ⟨induced, residueTame, ambientCells, holly, calculus⟩ := geometry c hc
  exact ⟨N, c, hc, e, (fun φ v => (elem φ v).symm), canonical_fixed_base_integration_of_saturation c hc hQE hQEv U axioms
    hOM presentation pair residueModel powers pullback wilkie exchange tyne only hμ hL sat
    induced residueTame ambientCells holly calculus B bsmall bgen bnontriv⟩

end GeneralizedEuler.Section5
