module

public import Section5.CanonicalPreparation

/-! **Lemma 5.12 and Corollary 5.13 for the canonical models, with the
contraction clause.**

`canonical_liftsRVIsomorphisms` exports only that the lifts of isomorphic
RV objects are definably isomorphic (`LiftsRVIsomorphisms`). Under the same
hypotheses, `canonical_contracting_lifts` keeps the clause of the manuscript:

* every definable bijection `f : U → V` between subsets of `RV^k` (nonzero
  coordinates) lifts to a definable bijection `f♯ : U♯ → V♯` with
  `rv ∘ f♯ = f ∘ rv` (`HasDefinableFieldLift`), which is Lemma 5.12;
* every isomorphism of objects of `RV[k]` lifts to a definable bijection of
  the lifts whose RV part is the given isomorphism
  (`ObjectLift.HasDefinableObjectLift`), which is Corollary 5.13. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- **Lemma 5.12 and Corollary 5.13 in the canonical model.** The hypotheses
are those of `canonical_liftsRVIsomorphisms`. The first conclusion is
Lemma 5.12: a definable bijection between definable sets of nonzero RV
tuples lifts to a definable bijection of their pullbacks that contracts to
it. The second is Corollary 5.13: an isomorphism of objects of `RV[k]` lifts
to a definable bijection of the lifts whose RV part is the isomorphism. -/
theorem canonical_contracting_lifts (d : CanonicalQEModel T Tv terms graph K)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (hTCVF : d.satisfiesTCVF)
    (Tc : SortedTheory L E)
    (hQEs : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ, ψ.IsQF ∧
      ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ)
    (extend : ∀ {X : TCsort → Type u} (N : SortedStructure L E X),
      (∀ s, Nonempty (X s)) → (∀ φ ∈ Tc, φ.realize N) →
      Nonempty (CanonicalBoundaryExtension T Tv terms graph N))
    (adjunction : d.hasAdjunctionInputs d)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    let M := d.structureOn
    DenselyOrdered (RV0 d.ring) → NoMinOrder (RV0 d.ring) → NoMaxOrder (RV0 d.ring) →
    d.ring.valuation.IsNontrivial → (∀ ψ ∈ Tc, ψ.realize M) →
    (∀ B : L.Substructure K,
      letI := fieldOnFieldSubstructure terms d.orderedTerms B
      let f := ringInclusionOfFieldSubstructure terms d.orderedTerms B
      let Q := d.ring.comap f
      ∃ R : L.Structure (Residue Q), letI := R
        ∃ i : Residue Q ↪[L] Residue d.ring, ∀ x, i x = mapResidue Q d.ring f (fun _ => Iff.rfl) x) →
    (∀ S : SortedSubstructure M, S.structureOn.IsVFGenerated →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∀ ψ ∈ Tc, ψ.realize S.structureOn) →
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    HasInducedResidueDefinability d.ring M →
    (∀ n (A : Set (Fin n → Residue d.ring)), (Set.univ : Set (Residue d.ring)).Definable L A →
      interior A = ∅ → IsNowhereDense A) →
    (∀ A : Set K, (Set.univ : Set K).Definable₁ (convexLanguage L) A → FiniteConvexUnion A) →
    (letI := residueLinearOrder d.ring d.convex;
      InterpretsOrderedFieldTerms (A := Residue d.ring) terms) →
    (letI := Preorder.topology K; ∀ e, Continuous (fun x : PositiveField K => (d.powers.pow e x : K))) →
    (∀ (A : Set (Residue d.ring)) (r q : Residue d.ring), ¬ A.Definable₁ L {q} →
      (insert r A).Definable₁ L {q} → (insert q A).Definable₁ L {r}) →
    HasAmbientRVCellDecomposition M →
    ∀ (R : RealizesQuotientInterpretation I (A := K) M), (∀ x, R.rep .rv x = rv d.ring x) →
    ∀ S : SortedSubstructure M, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      S.structureOn.IsVFGenerated → (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      (∀ k (U V : Set (labelAssignment k (CanonicalSort d.ring))) (e : U ≃ V),
        SortedDefinableOver M S.carrier U → SortedDefinableOver M S.carrier V →
        DefinableRelation M S.carrier (fun a b => ∃ ha : a ∈ U, (e ⟨a,ha⟩).val = b) →
        (∀ a ∈ U, ∀ j, a .rv j ≠ 0) → (∀ b ∈ V, ∀ j, b .rv j ≠ 0) →
        HasDefinableFieldLift S e) ∧
      (∀ k (U V : GeneralizedEuler.Section4.RVObject M S k) (e : U.carrier ≃ V.carrier),
        SortedDefinableOver M S.carrier (rvGraph (fun a => (e a).val)) →
        ObjectLift.HasDefinableObjectLift U V e) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  intro M dense min max hVal hM residueRestriction proper sat induced residueTame weak
    residueTerms continuousPowers residueExchange ambientCells R rep S hS gen val
  letI : DenselyOrdered (RV0 d.ring) := dense
  letI : NoMinOrder (RV0 d.ring) := min
  letI : NoMaxOrder (RV0 d.ring) := max
  letI : OrderTopology (RV0 d.ring) := ⟨rfl⟩
  obtain ⟨elem, elem'⟩ := canonical_elementary_field_bases d hQE Tc hQEs
    hM hVal residueRestriction proper S gen val
  have satVF (k : ℕ) := realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
    (MixedVariables k Empty)
  have satRV (k : ℕ) := realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
    (RVVariables (Fin k))
  have minus : (-1 : K) ∈ S.carrier .vf := by
    let B := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    exact (mem_subfieldOfFieldSubstructure terms d.orderedTerms B _).mp (neg_mem (one_mem _))
  have neg : rv d.ring (-1) ∈ S.carrier .rv := by
    rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
    exact S.rvMap_mem minus
  obtain ⟨ex, closed⟩ := d.rvClosure_pregeometry hOM hQE hTCVF adjunction Tc hQEs hM
    (fun C gen ⟨t, ht, hn, hv⟩ => proper C gen ⟨⟨t, ht⟩, hn, hv⟩)
    residueTerms continuousPowers residueExchange S neg (val.elim fun t ht => ⟨t.val, t.property, ht⟩)
  have tame {n : ℕ} {A : Set (labelAssignment n (CanonicalSort d.ring))}
      (defA : SortedDefinableOver M S.carrier A) :
      interior (rvTupleAssignment ⁻¹' A) = ∅ → IsNowhereDense (rvTupleAssignment ⁻¹' A) := by
    apply rv_nowhereDense_of_empty_interior d.ring d.convex d.rvPowers.pow induced residueTame
    have he : {v : labelAssignment n (CanonicalSort d.ring) | v .rv ∈ rvTupleAssignment ⁻¹' A} = A := by
      ext v
      change rvTupleAssignment (v .rv) ∈ A ↔ v ∈ A
      have eq : rvTupleAssignment (v .rv) = v := by
        funext s i
        cases s with
        | vf => exact i.elim
        | rv => rfl
      rw [eq]
    rw [he]
    exact defA.mono (fun _ => Set.subset_univ _)
  have rvOrder : InterpretsRVOrder M := by
    intro x y
    rfl
  have sortedQE {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    exact ⟨ψ, hψ, fun v =>
      (eq (⟨CanonicalSort d.ring, M, v, fun s => by cases s <;> exact ⟨0⟩, hM⟩ :
        Tc.PointedModel W)).symm⟩
  let rank := rvProjectionRank_of_termClosure S ex closed satRV tame
    (fun A hA => rv_projection_charts_of_ambient_cells rvOrder ambientCells sortedQE S elem A hA)
  have liftSets : ∀ k (U V : Set (labelAssignment k (CanonicalSort d.ring))) (e : U ≃ V),
      SortedDefinableOver M S.carrier U → SortedDefinableOver M S.carrier V →
      DefinableRelation M S.carrier (fun a b => ∃ ha : a ∈ U, (e ⟨a,ha⟩).val = b) →
      (∀ a ∈ U, ∀ j, a .rv j ≠ 0) → (∀ b ∈ V, ∀ j, b .rv j ≠ 0) →
      HasDefinableFieldLift S e := by
    intro k U V e defU defV graph nonzeroU nonzeroV
    refine definable_field_lift_by_dimension d.ring d.convex d.rvPowers.pow S
      satVF satRV elem' elem gen terms.valued.toFieldTerms terms.minusOne
      d.orderedTerms.realize_minusOne (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
      (canonical_label_finiteConvexUnion d.ring d.convex d.rvPowers.pow S R rep weak)
      (fun _ _ _ defA defB => canonical_labelProjectionDimension_union_le d.ring d.convex d.rvPowers.pow
        induced residueTame defA defB)
      (by
        intro n U V e graph C defC
        exact RVProjectionRank.preimage_le S rank e graph defC) ?_ ?_
      k k U V e defU defV graph nonzeroU nonzeroV (labelProjectionDimension_le_arity U)
    · intro n k le A defA dim a ha
      exact RVProjectionRank.pointwiseBasis S rank le defA dim ha
    · intro n A defA
      exact canonical_rv_boundary_dimension_lt hOM hQE Tc extend d dense min max hM induced residueTame
        (fun s (a : S.carrier s) => a.val) n A defA
  refine ⟨liftSets, ?_⟩
  intro k U V e he
  exact ObjectLift.definable_lift_of_rv_object_iso U V e he
    (fun x y => toLex x < toLex y) (fun x y => toLex x < toLex y)
    (fun a b => lt_trans a b) (fun a b => lt_trans a b)
    (fun _ => lt_irrefl _) (fun _ => lt_irrefl _)
    (fun _ _ ne => lt_or_gt_of_ne (fun eq => ne (toLex.injective eq)))
    (fun _ _ ne => lt_or_gt_of_ne (fun eq => ne (toLex.injective eq)))
    (GeneralizedEuler.Section4.canonical_lex_definable d.ring d.convex d.rvPowers.pow S)
    (GeneralizedEuler.Section4.canonical_lex_definable d.ring d.convex d.rvPowers.pow S)
    (realizes_descending_rv_family S (satRV k)) (liftSets k)

end GeneralizedEuler.Section5
