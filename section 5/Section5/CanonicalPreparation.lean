module

public import Section5.SaturatedFixedBase
public import Section5.ProjectionLiftCovers
public import Section5.FixedBaseContractionInvariance
public import Section5.UnaryFieldwiseContractions
public import Section5.LiftDimensionInduction
public import Section5.CanonicalObjectLift
public import Section5.LabelRank
public import Section5.RVCellTransfer
public import Section5.FixedBaseIntegrationInputs
public import Section5.PositiveFubini
public import Section5.FixedBaseVFArity
public import Section5.StandardHeadDegree
public import Section3.CanonicalBoundary
public import Section3.ImmediateDiscs
public import Section3.CriticalFamilies
public import Section2.CanonicalRecovery
public import Section2.ElementaryGenerated
public import Section2.RVPregeometry
import all Section2.RecoveredValuedField
import all Section2.FieldCellTransfer

/-! Head preparation and projection covers from the earlier immediate
automorphism theorem and field saturation of the ambient model. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
private theorem canonical_generated_field_base (d : CanonicalQEModel T Tv terms graph K)
    (hQE : EliminatesQuantifiers T) (residue : d.HasResidueRestrictions) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), S.structureOn.IsVFGenerated →
    ∀ n (a : fieldAssignment n (CanonicalSort d.ring)),
      (relativeBase S a).structureOn.IsVFGenerated := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S hS n a
  let p := namedTuple S a
  let D := Substructure.closure L (Set.range (p .vf))
  obtain ⟨B, vf, rvB, gen⟩ := d.exists_vfGenerated_over_fieldSubstructure hQE D (residue D)
  apply vfGenerated_termGenerated_of_expansion d.ring d.convex d.rvPowers.pow p B vf _ gen
  rintro (t | i)
  · obtain ⟨c, hc⟩ := hS t
    rw [rvB]
    refine ⟨c.val, Substructure.subset_closure (Set.mem_range_self (f := p .vf) (.inl c)), ?_⟩
    exact (canonicalSubstructure_rvMap d.ring d.convex d.rvPowers.pow S c).symm.trans (congrArg Subtype.val hc)
  · exact i.elim

set_option linter.style.haveILetI false in
/-- Hypothesis 5.11 gives elementarity both at the original base and
after adjoining any finite tuple of field representatives. -/
theorem canonical_elementary_field_bases (d : CanonicalQEModel T Tv terms graph K)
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
      (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → S.carrier s),
        φ.realize S.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val)) ∧
      ∀ n (a : fieldAssignment n (CanonicalSort d.ring)),
        let C := d.structureOn.termGenerated (namedFieldAssignment S a)
        ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → C.carrier s),
          φ.realize C.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro hM hVal residueRestriction proper S generated nontrivial
  have elementary (B : SortedSubstructure d.structureOn) (gen : B.structureOn.IsVFGenerated)
      (hv : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1)
      {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s) :
      φ.realize B.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val) :=
    (elementary_iff_nontrivial_of_vfGenerated d.ring d.convex d.rvPowers.pow
      Tc hQEs hM hVal B (fun s => by
        obtain ⟨t, _, _⟩ := hv
        cases s
        · exact ⟨(gen t).choose⟩
        · exact ⟨t⟩) gen (proper B)).2 hv φ v
  refine ⟨fun φ v => elementary S generated nontrivial φ v, ?_⟩
  intro n a
  let p := namedFieldAssignment S a
  let C := d.structureOn.termGenerated p
  have gen : C.structureOn.IsVFGenerated :=
    canonical_generated_field_base d hQE residueRestriction S generated n a
  obtain ⟨t, hne, hval⟩ := nontrivial
  have hv : ∃ t : C.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1 :=
    ⟨d.structureOn.termGeneratedAssignment p .rv (.inl t), hne, hval⟩
  change ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → C.carrier s),
    φ.realize C.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val)
  intro W φ v
  exact elementary C gen hv φ v

set_option linter.style.haveILetI false in
/-- Lift RV isomorphisms by Lemma 5.12, using elementarity of the field
bases, saturation, the RV boundary theorem, and the projection-rank
characterization of RV dimension. -/
theorem canonical_liftsRVIsomorphisms (d : CanonicalQEModel T Tv terms graph K)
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
      LiftsRVIsomorphisms M S := by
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
  apply liftsRVIsomorphisms_of_label_lifts d.ring d.convex d.rvPowers.pow S
  · intro k
    exact realizes_descending_rv_family S (satRV k)
  · intro k U V e defU defV graph nonzeroU nonzeroV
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

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
private theorem small_generated_field (d : CanonicalQEModel T Tv terms graph K)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ)
    {W : TCsort → Type u} (hW : #(W .vf) ≤ μ)
    (p : ∀ s, W s → (letI := d.field; CanonicalSort d.ring) s) :
    #((d.structureOn.termGenerated p).carrier .vf) ≤ μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  change #(((canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow).termGenerated p).carrier .vf) ≤ μ
  rw [vf_carrier_termGenerated_eq d.ring d.convex d.rvPowers.pow]
  exact card_fieldClosure_le hμ hL _ (Cardinal.mk_range_le.trans hW)

private theorem card_sum_finite_le {A : Type u} (B : Type) [Finite B] {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hA : #A ≤ μ) : #(A ⊕ B) ≤ μ := by
  rw [Cardinal.mk_sum, Cardinal.lift_uzero]
  have hb : Cardinal.lift.{u,0} #B ≤ ℵ₀ := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_monotone (Cardinal.mk_lt_aleph0 (α := B)).le
  exact Cardinal.add_le_of_le hμ hA (hb.trans hμ)

set_option linter.style.haveILetI false in
/-- Section 3 identifies unary types over the field parameters of a
generated base and arbitrary RV parameters. -/
def canonical_head_preparation (d : CanonicalQEModel T Tv terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (sortedQE : letI := d.field
      letI := d.languageStructure
      letI := d.residueStructure
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn),
      (∀ n (I : Type), Finite I → RealizesFinitelySatisfiableTypes d.structureOn
        (WithBase S.carrier (VerticalPairVariables n I))
        (BaseAssignments S.carrier (VerticalPairVariables n I))) →
      HeadPreparationHypotheses d.ring d.convex d.rvPowers.pow S := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro detect S satHeads
  refine ⟨terms.minusOne, d.orderedTerms.realize_minusOne, terms.valued.toFieldTerms,
    (d.orderedTerms.valued d.ring).toInterpretsFieldTerms, satHeads, ?_⟩
  intro n b x y
  let w := centerAssignment d.ring d.convex d.rvPowers.pow S b
  let B := d.structureOn.termGenerated w
  exact sameUnaryType_of_matching_translates d hInput hOM hQE sortedQE detect B x y

set_option linter.style.haveILetI false in
/-- The graded lift covers for projection Fubini, over the original and
generated bases. Their preparation and local saturation are constructed
from the same ambient valued-field model. -/
theorem canonical_projection_graded_lift_cover (d : CanonicalQEModel T Tv terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (sortedQE : letI := d.field
      letI := d.languageStructure
      letI := d.residueStructure
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {I : QuotientInterpretation (convexLanguage L) L E} {b n q m : ℕ} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    let M := d.structureOn
    let Z := CanonicalSort d.ring
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (_ : RealizesQuotientInterpretation I (A := K) M)
      (S : SortedSubstructure M), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ (e : Fin (b+n) ≃ Fin q) (A : Set (SortedAssignment Z (MixedVariables q (Fin m)))),
      SortedDefinableOver M S.carrier A →
      (∀ x : Fin q → K, {r | (x,r) ∈ mixedTuple '' A}.Finite) →
      Nonempty (GradedLiftCover M S (fieldProjection (splitFieldSpace e A)) (splitFieldSpace e A)
        (baseRVZero S)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro M Z sat detect R S hS e A defA finite
  let head := canonical_head_preparation d hInput hOM hQE sortedQE detect S
    (fun k J hJ => by
      let : Finite J := hJ
      exact realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS (VerticalPairVariables k J))
  let : Finite (TaggedVar (MixedVariables b Empty)) := finite_tagged_variables _
  have satBase (p : fieldAssignment b Z) (V : TCsort → Type) [Finite (V .vf)] [Finite (V .rv)] :
      RealizesFinitelySatisfiableTypes M (WithBase (relativeBase S p).carrier V)
        (BaseAssignments (relativeBase S p).carrier V) :=
    realizes_generated_base_types_of_field_saturation R hμ sat S hS p V
  apply projection_graded_lift_cover_of_preparation S e A defA finite head
    (realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS (MixedVariables b Empty))
  · intro p _
    apply canonical_head_preparation d hInput hOM hQE sortedQE detect _
    intro k J hJ
    let : Finite J := hJ
    exact satBase p (VerticalPairVariables k J)
  · intro p _ k
    exact satBase p (RVVariables (Fin k))

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
private theorem valued_closure_eq_field_closure (d : CanonicalQEModel T Tv terms graph K) (D : Set K) :
    letI := d.languageStructure
    letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
    (Substructure.closure (convexLanguage L) D : Set K) = Substructure.closure L D := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
  let i : L →ᴸ convexLanguage L := LHom.sumInl
  letI : i.IsExpansionOn K := valuedStructureOfSorted_expansion d.ring d.convex d.rvPowers.pow ∅
  let B := Substructure.closure L D
  let Bv : (convexLanguage L).Substructure K := {
    carrier := B
    fun_mem := fun {n} f a ha => by
      cases f with
      | inl f =>
        change Structure.funMap (i.onFunction f) a ∈ B
        rw [LHom.map_onFunction]
        exact B.fun_mem f a ha
      | inr f => exact f.elim }
  apply Set.Subset.antisymm
  · exact (Substructure.closure_le (S := Bv)).mpr Substructure.subset_closure
  · let C := i.substructureReduct (Substructure.closure (convexLanguage L) D)
    exact (Substructure.closure_le (S := C)).mpr Substructure.subset_closure

set_option linter.style.haveILetI false in
/-- At a generated base, saturation separates a field point outside
term closure from every point uniquely determined by its unary type.
Exchange is stated for term closure in the universal field presentation. -/
theorem canonical_unary_recovery (d : CanonicalQEModel T Tv terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (sortedQE : letI := d.field
      letI := d.languageStructure
      letI := d.residueStructure
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    d.ring.valuation.IsNontrivial →
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    (∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D)) →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
      (∀ n (I : Type), Finite I → RealizesFinitelySatisfiableTypes d.structureOn
        (WithBase S.carrier (MixedVariables n I)) (BaseAssignments S.carrier (MixedVariables n I))) →
      UnaryRecoveryHypotheses S := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro proper sat detect exchange S hS satMixed
  refine ⟨satMixed, ?_, ?_⟩
  · letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
    intro D x y
    change y ∈ (Substructure.closure (convexLanguage L) (insert x D) : Set K) →
      y ∉ (Substructure.closure (convexLanguage L) D : Set K) →
      x ∈ (Substructure.closure (convexLanguage L) (insert y D) : Set K)
    rw [valued_closure_eq_field_closure d, valued_closure_eq_field_closure d,
      valued_closure_eq_field_closure d]
    exact exchange D x y
  · letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
    intro n a y hy
    let w := centerAssignment d.ring d.convex d.rvPowers.pow S a
    let B := d.structureOn.termGenerated w
    have size : #(B.carrier .vf) ≤ μ :=
      small_generated_field d hμ hL (card_sum_finite_le (Fin n) hμ hS) w
    have range : Set.range (w .vf) = S.carrier .vf ∪ Set.range a := by
      ext x
      constructor
      · rintro ⟨c | j, rfl⟩
        · exact Or.inl c.property
        · exact Or.inr (Set.mem_range_self j)
      · rintro (hx | ⟨j, rfl⟩)
        · exact ⟨.inl ⟨x,hx⟩, rfl⟩
        · exact ⟨.inr j, rfl⟩
    have hB : B.carrier .vf = (Substructure.closure (convexLanguage L)
        (S.carrier .vf ∪ Set.range a) : Set K) := by
      change (((canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow).termGenerated w).carrier .vf) = _
      rw [vf_carrier_termGenerated_eq d.ring d.convex d.rvPowers.pow, range,
        valued_closure_eq_field_closure d]
    have hy' : y ∉ B.carrier .vf := fun h => hy ((congrArg (fun D : Set K => y ∈ D) hB).mp h)
    have names : #(B.carrier .vf ⊕ Unit) ≤ μ := by
      simp only [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
      exact Cardinal.add_le_of_le hμ size (one_le_aleph0.trans hμ)
    obtain ⟨z, nez, same⟩ : ∃ z : K, z ≠ y ∧
        ∀ c : B.carrier .vf, rv d.ring (y - c.val) = rv d.ring (z - c.val) := by
      letI := convexStructure d.ring L
      exact exists_ne_of_matching_old_translates d.ring terms.valued.toFieldTerms
        hy' proper (d.orderedTerms.valued d.ring).toInterpretsFieldTerms (sat _ names)
    have unary : SameUnaryType d.structureOn (B.carrier .vf) y z :=
      sameUnaryType_of_matching_translates d hInput hOM hQE sortedQE detect B y z same
    exact ⟨z, nez, SameUnaryType.mono unary (by rw [hB]; exact Substructure.subset_closure)⟩

set_option linter.style.haveILetI false in
/-- Supply the unary fieldwise comparison with saturation and agreement
of unary types. In particular the blowup paths on the one-field
slices use saturation over the base generated by the slice parameter. -/
def canonical_unary_fieldwise (d : CanonicalQEModel T Tv terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (sortedQE : letI := d.field
      letI := d.languageStructure
      letI := d.residueStructure
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    RealizesQuotientInterpretation I (A := K) d.structureOn →
    ∀ S : SortedSubstructure d.structureOn, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      UnaryFieldwiseHypotheses d.ring d.convex d.rvPowers.pow S := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat detect R S hS
  let P := MixedVariables 1 Empty
  have fixed := realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
  refine ⟨terms.minusOne, d.orderedTerms.realize_minusOne, terms.valued.toFieldTerms,
    (d.orderedTerms.valued d.ring).toInterpretsFieldTerms, fixed P, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    let : Finite J := hJ
    exact fixed (MixedVariables 2 J)
  · intro n
    exact fixed (SumVariables P (RVVariables (Fin n)))
  · intro p n
    let : Finite (TaggedVar P) := finite_tagged_variables P
    exact realizes_generated_base_types_of_field_saturation R hμ sat S hS p (RVVariables (Fin n))
  · exact sameUnaryType_of_matching_translates d hInput hOM hQE sortedQE detect S

set_option linter.style.haveILetI false in
/-- The positioning and unary chart construction over a small canonical
base and each of its auxiliary extensions. The field calculus is
applied to the pure unary functions from Section 3. -/
theorem canonical_positioning_charts (d : CanonicalQEModel T Tv terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (sortedQE : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    letI := Preorder.topology K
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    RealizesQuotientInterpretation I (A := K) d.structureOn →
    (∃ eps : K, 0 < eps ∧ d.ring.valuation eps < 1) →
    (∀ {P : Type u} (U : Finset (L.Term (Option P))), ∃ (n : ℕ) (C : (P → K) → Finset K),
      (∅ : Set K).Definable L {v : Option P → K | v none ∈ C (v ∘ some)} ∧ (∀ a, (C a).card ≤ n) ∧
      ∀ a (j : U), criticalSet (fun y => j.val.realize (fun i => i.elim y a)) ⊆ C a) →
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    (∀ (B : SortedSubstructure d.structureOn) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      PositioningChartHypotheses S := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  classical
  intro sat detect R eps critical normal calculus S hS
  have fixed := realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
  let unary := canonical_unary_fieldwise d hInput hOM hQE sortedQE hμ sat detect R S hS
  refine ⟨?_, ?_, ?_, unary.immediate, ?_, ?_⟩
  · intro J hJ
    let : Finite J := hJ
    exact fixed (RVVariables J)
  · intro J hJ
    let : Finite J := hJ
    exact fixed (MixedVariables 2 J)
  · intro J hJ p
    let : Finite J := hJ
    let : Finite (TaggedVar (RVVariables J)) := finite_tagged_variables (RVVariables J)
    exact realizes_generated_base_types_of_field_saturation R hμ sat S hS p
      (MixedVariables 2 (Empty ⊕ Bool))
  · intro J _ p _ x y translates
    have vf := vf_carrier_named_rv S p
    have same : SameUnaryType d.structureOn (S.carrier .vf) x y :=
      unary.immediate x y (fun c => translates ⟨c.val, vf.symm ▸ c.property⟩)
    change SameUnaryType d.structureOn ((d.structureOn.termGenerated (namedTuple S p)).carrier .vf) x y
    exact vf.symm ▸ same
  · intro J _ p _ D f graph
    let B := d.structureOn.termGenerated (namedTuple S p)
    let e := eps.choose
    have he : 0 < e := eps.choose_spec.1
    have small : d.ring.valuation e < 1 := eps.choose_spec.2
    exact positioning_branch_data_of_qe B terms d.orderedTerms only sortedQE he small
      (fun U => critical U) (normal B) (calculus B) D f graph

set_option linter.style.haveILetI false in
private theorem small_sorted_base_of_field_generators (d : CanonicalQEModel T Tv terms graph K)
    (hQE : EliminatesQuantifiers T) (residue : d.HasResidueRestrictions)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ)
    {W : TCsort → Type u} (hW : #(TaggedVar W) ≤ μ)
    (p : ∀ s, W s → (letI := d.field; CanonicalSort d.ring s)) :
    #(TaggedVar (fun s => ((d.structureOn.termGenerated p).carrier s : Type u))) ≤ μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  classical
  let witness (i : W .rv) : K := (rv_surjective d.ring (p .rv i)).choose
  let vf : TaggedVar W → K
    | ⟨.vf, i⟩ => p .vf i
    | ⟨.rv, i⟩ => witness i
  let D := Substructure.closure L (Set.range vf)
  obtain ⟨B, hB, hRV, gen⟩ := d.exists_vfGenerated_over_fieldSubstructure hQE D (residue D)
  have hD : #(B.carrier .vf : Type u) ≤ μ := by
    rw [hB]
    exact card_fieldClosure_le hμ hL _ (Cardinal.mk_range_le.trans hW)
  have hr : #(B.carrier .rv : Type u) ≤ μ := (Cardinal.mk_le_of_surjective gen).trans hD
  have le : ∀ s, (d.structureOn.termGenerated p).carrier s ⊆ B.carrier s :=
    d.structureOn.termGenerated_le B (fun s i => ⟨p s i, by
      cases s
      · rw [hB]
        exact Substructure.subset_closure (Set.mem_range_self (f := vf) ⟨.vf, i⟩)
      · rw [hRV]
        exact ⟨witness i, Substructure.subset_closure (Set.mem_range_self (f := vf) ⟨.rv, i⟩),
          (rv_surjective d.ring (p .rv i)).choose_spec⟩⟩)
  let C := d.structureOn.termGenerated p
  let i : TaggedVar (fun s => (C.carrier s : Type u)) → B.carrier .vf ⊕ B.carrier .rv
    | ⟨.vf, x⟩ => .inl ⟨x.val, le .vf x.property⟩
    | ⟨.rv, x⟩ => .inr ⟨x.val, le .rv x.property⟩
  have hi : Function.Injective i := by
    rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h
    · simp only [i] at h
      exact congrArg (Sigma.mk (β := fun s => (C.carrier s : Type u)) TCsort.vf)
        (Subtype.ext (congrArg (fun b : B.carrier .vf => b.val) (Sum.inl.inj h)))
    · cases h
    · cases h
    · simp only [i] at h
      exact congrArg (Sigma.mk (β := fun s => (C.carrier s : Type u)) TCsort.rv)
        (Subtype.ext (congrArg (fun b : B.carrier .rv => b.val) (Sum.inr.inj h)))
  exact (Cardinal.mk_le_of_injective hi).trans (by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hμ hD hr)

omit [Field E] in
private theorem card_named_tuple_le {X : TCsort → Type u} {M : SortedStructure L E X}
    (S : SortedSubstructure M) (V : TCsort → Type) [Finite (V .vf)] [Finite (V .rv)]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ) :
    #(TaggedVar (WithBase S.carrier V)) ≤ μ := by
  let : Finite (TaggedVar V) := finite_tagged_variables V
  let e : TaggedVar (WithBase S.carrier V) ≃
      TaggedVar (fun s => (S.carrier s : Type u)) ⊕ TaggedVar V :=
    ⟨fun ⟨s, x⟩ => x.elim (fun b => .inl ⟨s,b⟩) (fun b => .inr ⟨s,b⟩),
      Sum.elim (fun ⟨s,x⟩ => ⟨s,.inl x⟩) (fun ⟨s,x⟩ => ⟨s,.inr x⟩),
      by rintro ⟨s, (_ | _)⟩ <;> rfl, by rintro (⟨s,x⟩ | ⟨s,x⟩) <;> rfl⟩
  exact (Cardinal.mk_congr e).le.trans (card_sum_finite_le (TaggedVar V) hμ hS)

set_option linter.style.haveILetI false in
/-- Assemble the integration inputs uniformly over small bases. The
head comparisons on RV slices and the comparisons at generated field
bases use the same ambient saturation and positioning construction. -/
private def canonical_integration_of_lifting (d : CanonicalQEModel T Tv terms graph K)
    (hQE : EliminatesQuantifiers T) (sortedQE : letI := d.field
      letI := d.languageStructure
      letI := d.residueStructure
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (adjunction : d.hasAdjunctionInputs d)
    (residue : d.HasResidueRestrictions)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    letI := Preorder.topology K
    let M := d.structureOn
    d.ring.valuation.IsNontrivial → DenselyOrdered d.ring.ValueGroup →
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    (∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D)) →
    RealizesQuotientInterpretation I (A := K) M →
    (∀ B : SortedSubstructure M, #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ →
      PositioningChartHypotheses B) →
    ∀ (S : SortedSubstructure M), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      ∀ neg : rv d.ring (-1) ∈ S.carrier .rv,
        LiftsRVIsomorphisms M S → IntegrationHypotheses S neg := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  classical
  intro M proper valueDense sat detect exchange R chart S hS neg lift
  let size (B : SortedSubstructure M) := #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ
  have fieldSize (B : SortedSubstructure M) (hB : size B) : #(B.carrier .vf : Type u) ≤ μ :=
    (Cardinal.mk_le_of_injective
      (f := fun x : B.carrier .vf => (⟨.vf, x⟩ : TaggedVar (fun s => (B.carrier s : Type u))))
      (fun _ _ h => by cases h; rfl)).trans hB
  have namedSize (B : SortedSubstructure M) (hB : size B) {V : TCsort → Type}
      [Finite (V .vf)] [Finite (V .rv)] (p : SortedAssignment (CanonicalSort d.ring) V) :
      size (M.termGenerated (namedTuple B p)) :=
    small_sorted_base_of_field_generators d hQE residue hμ hL
      (card_named_tuple_le B V hμ hB) (namedTuple B p)
  have fixed (B : SortedSubstructure M) (hB : size B) (V : TCsort → Type)
      [Finite (V .vf)] [Finite (V .rv)] :=
    realizes_fixed_base_types_of_field_saturation R hμ sat B.carrier hB V
  let head (B : SortedSubstructure M) (hB : size B) :=
    canonical_head_preparation d adjunction hOM hQE sortedQE detect B
      (fun n J hJ => by
        let : Finite J := hJ
        exact fixed B hB (VerticalPairVariables n J))
  let unary (B : SortedSubstructure M) (hB : size B) :=
    canonical_unary_fieldwise d adjunction hOM hQE sortedQE hμ sat detect R B hB
  let eps := ((Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp proper).choose
  have ⟨hne, hsmall⟩ := ((Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp proper).choose_spec
  let fieldwise (B : SortedSubstructure M) (hB : size B) : FieldwiseContractionHypotheses B := by
    refine ⟨fun n p => unary _ (namedSize B hB p), ?_⟩
    intro n p k D A C H J
    have hD : size D := namedSize B hB p
    refine ⟨terms.minusOne, d.orderedTerms.realize_minusOne, terms.valued.toFieldTerms,
      (d.orderedTerms.valued d.ring).toInterpretsFieldTerms, eps, hne, hsmall,
      fixed D hD (RVVariables (Fin k)), ?_, ?_, ?_, ?_, valueDense, ?_, ?_⟩
    · intro m
      exact fixed D hD (SumVariables (RVVariables (Fin k)) (RVVariables (Fin m)))
    · intro q m
      exact fixed _ (namedSize D hD q) (RVVariables (Fin m))
    · intro q B' V hV
      let : Finite V := hV
      exact fixed B' (namedSize D hD q) (MixedVariables 2 V)
    · intro q
      exact (unary _ (namedSize D hD q)).immediate
    · intro q m l
      exact fixed _ (namedSize D hD q) (SumVariables (RVVariables (Fin m ⊕ Fin l)) (MixedVariables 2 Empty))
    · intro q
      exact chart _ (namedSize D hD q)
  have recovery := canonical_unary_recovery d adjunction hOM hQE sortedQE hμ hL proper sat detect
    exchange S (fieldSize S hS) (fun n J hJ => by
      let : Finite J := hJ
      exact fixed S hS (MixedVariables n J))
  let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
  have zero : (0 : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure terms d.orderedTerms D 0).mp (zero_mem _)
  exact integrationInputs_of_geometry S neg (fieldwise S hS) (head S hS)
    (fun _ p => fieldwise _ (namedSize S hS p)) (fun _ p => head _ (namedSize S hS p))
    (fun _ p => chart _ (namedSize S hS p)) recovery eps hne hsmall ⟨0,zero⟩ rfl lift

section Integration

open GeneralizedEuler.Section4

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  {J : Language.{u,u}} [J.Structure F] {O : ValuationSubring F} [J.Structure (Residue O)]
  {convex : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O convex power
local notation "Z₀" => CanonicalSort O

/-- Integration over a fixed base and its field-generated extensions,
with the graded covers and positive Fubini identity constructed over the
same base. -/
structure FixedBaseProjectionIntegration (S : SortedSubstructure M₀) (neg : rv O (-1) ∈ S.carrier .rv) where
  original : IntegrationHypotheses S neg
  generated : ∀ b (p : fieldAssignment b Z₀),
    IntegrationHypotheses (relativeBase S p) (relativeBase_neg S neg p)
  saturation : ∀ b, RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (MixedVariables b Empty))
    (BaseAssignments S.carrier (MixedVariables b Empty))
  rvSaturation : ∀ k, RealizesFinitelySatisfiableTypes M₀ (WithBase S.carrier (RVVariables (Fin k)))
    (BaseAssignments S.carrier (RVVariables (Fin k)))
  rvPoint : ∀ {k} (D : Set (Fin k → RV0 O)), isRVSet M₀ S D → D.Nonempty →
    ∃ t ∈ D, ∀ j, t j ∈ S.carrier .rv
  rvQE : ∀ {I : Type} (φ : SortedFormula J E (FullRVVariables S I)),
    ∃ q : SortedFormula J E (FullRVVariables S I), q.IsQF ∧
      ∀ x, q.realize M₀ x ↔ φ.realize M₀ x
  dimension : HasVFProjectionRankBySingletons (L := J) (hO := convex) (power := power) →
    MixedVFDimensionInvariant S
  rvFiberDimension : letI := rvOrderTopology O convex
    OrdinaryRVProjectionLaws M₀ → MixedRVFiberDimensionInvariant M₀
  weakRV : letI := rvLinearOrder O convex
    UnaryRVWeakOMinimal M₀
  leastFieldArity : HasVFProjectionRankBySingletons (L := J) (hO := convex) (power := power) →
    ∀ {n m : ℕ} {D : Set (SortedAssignment Z₀ (MixedVariables n (Fin m)))},
      SortedDefinableOver M₀ S.carrier D → D.Nonempty →
      IsLeast (definableMixedEmbeddingArities M₀ S.carrier (mixedTuple '' D)) (vfDimension (mixedTuple '' D))
  cover : ∀ {b n q m : ℕ} (e : Fin (b+n) ≃ Fin q) (A : Set (SortedAssignment Z₀ (MixedVariables q (Fin m)))),
    SortedDefinableOver M₀ S.carrier A → (∀ x : Fin q → F, {r | (x,r) ∈ mixedTuple '' A}.Finite) →
    GradedLiftCover M₀ S (fieldProjection (splitFieldSpace e A)) (splitFieldSpace e A) (baseRVZero S)
  fubini : ∀ {b n b' n' q m : ℕ} (e : Fin (b+n) ≃ Fin q) (e' : Fin (b'+n') ≃ Fin q)
    (A : Set (SortedAssignment Z₀ (MixedVariables q (Fin m))))
    (defA : SortedDefinableOver M₀ S.carrier A)
    (finite : ∀ x : Fin q → F, {r | (x,r) ∈ mixedTuple '' A}.Finite),
    relativePositiveIntegral S neg _ original (saturation b) (fieldProjection_definable (splitFieldSpace_definable e defA))
        (fun p => generated b p.val) (Quotient.mk _ (cover e A defA finite).representative) =
      relativePositiveIntegral S neg _ original (saturation b')
        (fieldProjection_definable (splitFieldSpace_definable e' defA))
        (fun p => generated b' p.val) (Quotient.mk _ (cover e' A defA finite).representative)

/-- The filtered part of Theorem 5.40 from the same fixed-base
integration data and the ordinary ordered-sort rank theorem. -/
def FixedBaseProjectionIntegration.filtered {S : SortedSubstructure M₀}
    {neg : rv O (-1) ∈ S.carrier .rv} [OrderTopology F] (H : FixedBaseProjectionIntegration S neg)
    (rank : HasVFProjectionRankBySingletons (L := J) (hO := convex) (power := power)) (k : ℕ) :=
  filteredPositiveLiftEquiv S neg H.original (H.dimension rank) k

omit [Field E] in
/-- Definition 5.22 over any of the bases supplied by canonical
integration. Only the ordinary dimension theorems are required here. -/
theorem FixedBaseProjectionIntegration.standardHeadDegree
    {S : SortedSubstructure (canonicalStructure (L := J) O convex power)}
    {neg : rv O (-1) ∈ S.carrier .rv} [OrderTopology F]
    (H : FixedBaseProjectionIntegration S neg)
    (rank : HasVFProjectionRankBySingletons (L := J) (hO := convex) (power := power))
    (laws : letI := rvOrderTopology O convex; OrdinaryRVProjectionLaws M₀)
    {n k : ℕ} {A : RetainedFieldFamily M₀ S n k} {order : Equiv.Perm (Fin n)}
    (B : StandardHeadOutput A order) (P : Finset (Fin (k+n)))
    (nonempty : (B.pieces P).2.carrier.Nonempty) :
    (B.pieces P).1 ≤ vfDimension A.carrier + k := by
  have pos : 0 < |H.original.infinitesimal| := abs_pos.mpr H.original.infinitesimal_ne
  have small : O.valuation |H.original.infinitesimal| < 1 :=
    (valuation_abs O _).trans_lt H.original.infinitesimal_small
  exact B.piece_degree_le (H.dimension rank) (H.rvFiberDimension laws) H.weakRV pos small P nonempty

end Integration

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
private theorem canonical_continuity_cells (d : CanonicalQEModel T Tv terms graph K)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    (∀ (B : SortedSubstructure d.structureOn) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ g : K → K, (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => g (v 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = Set.univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn g B := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  classical
  intro calculus g defg
  let B : SortedSubstructure d.structureOn := ⟨fun _ => Set.univ, fun _ _ _ => Set.mem_univ _⟩
  have defUnit : (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) := by
    change (Set.univ : Set K).DefinableFun L _
    unfold Set.DefinableFun at defg ⊢
    exact defg.preimage_comp (Option.map (fun _ : Fin 1 => ()))
  obtain ⟨m, C, derivative, covers, pieces⟩ := calculus B g defUnit
  choose cells unary equality using fun i => hOM K _ d.orderedTerms (C i) (pieces i).1
  let all := Finset.univ.biUnion cells
  refine ⟨all, Set.eq_univ_of_forall ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := (covers x).exists
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.mp ((equality i) ▸ hi)
    exact Set.mem_iUnion₂.mpr ⟨D, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hD⟩, hx⟩
  · intro D hD
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hD
    have sub : D ⊆ C i := fun x hx => (equality i).symm ▸ Set.mem_iUnion₂.mpr ⟨D,hi,hx⟩
    refine ⟨unary i D hi, ?_⟩
    obtain ⟨_, _, diff, mvt, _⟩ := pieces i
    rcases diff with diff | zero
    · exact fun x hx => (continuousAt_of_hasOrderDerivativeAt (diff x (sub hx))).continuousWithinAt
    · intro x hx
      have convex : Set.OrdConnected D := by
        rcases unary i D hi with h | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, h⟩ | ⟨a,b,h⟩
        · rw [h]; exact Set.ordConnected_univ
        · rw [h]; exact Set.ordConnected_singleton
        · rw [h]; infer_instance
        · rw [h]; infer_instance
        · rw [h]; infer_instance
      have same (y : K) (hy : y ∈ D) : g y = g x := by
        by_cases eq : y = x
        · rw [eq]
        · obtain ⟨z, hz, h⟩ := mvt y (sub hy) x (sub hx) eq
          rwa [zero z (sub (convex.uIcc_subset hy hx hz)), zero_mul, sub_eq_zero] at h
      exact ((continuousOn_const : ContinuousOn (fun _ : K => g x) D).congr same) x hx

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
/-- Restrict a pure field family to the finitely many variables used by
its formula, and apply fixed-base saturation to its unary fibers. -/
private theorem canonical_uniform_finiteness (d : CanonicalQEModel T Tv terms graph K)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    let M := d.structureOn
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    RealizesQuotientInterpretation I (A := K) M →
    ∀ S : SortedSubstructure M, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ {P : Type u} (U : (P → K) → Finset K),
      (∅ : Set K).Definable L {w : Option P → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  letI : incl.IsExpansionOn K := convexStructure_expansion d.ring
  classical
  intro M sat R S hS P U defU
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp defU
  let Q := {p : P // some p ∈ φ.freeVarFinset}
  let : Finite Q := Finite.of_injective (fun p : Q => (⟨some p.val, p.property⟩ : φ.freeVarFinset))
    (fun _ _ eq => Subtype.ext (Option.some.inj (congrArg Subtype.val eq)))
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin Q
  let Z := CanonicalSort d.ring
  let A := MixedVariables n Empty
  let B := MixedVariables 1 Empty
  let W := SumVariables A B
  let restore (p : Fin n → K) (j : P) : K :=
    if h : some j ∈ φ.freeVarFinset then p (num ⟨j,h⟩) else 0
  let D : Set (SortedAssignment Z W) :=
    {w | w .vf (.inr 0) ∈ U (restore (w .vf ∘ Sum.inl))}
  let code (i : φ.freeVarFinset) : WithBase S.carrier W .vf :=
    match i with
    | ⟨none, _⟩ => .inr (.inr 0)
    | ⟨some p, hp⟩ => .inr (.inl (num ⟨p,hp⟩))
  have membership (p : P → K) (x : K) :
      x ∈ U p ↔ φ.Realize (fun i => i.elim x p) := by
    have h := Set.ext_iff.mp hφ (fun i => i.elim x p)
    change (x ∈ U ((fun i => i.elim x p) ∘ some)) ↔ φ.Realize (fun i => i.elim x p) at h
    exact h
  have defD : SortedDefinableOver M S.carrier D := by
    let τ := incl.onFormula (φ.restrictFreeVar code)
    refine ⟨liftValuedFormula terms.minusOne τ (Sum.elim SortedTerm.var Fin.elim0), fun w => ?_⟩
    rw [realize_liftValuedFormula,
      show valuedStructureOfSorted M (recoveredRing M terms.minusOne) = convexStructure d.ring L from
        recoveredValuedStructure_canonical_eq d.ring d.convex d.rvPowers.pow terms.minusOne
          d.orderedTerms.realize_minusOne, Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
    change _ ↔ Formula.Realize (φ.restrictFreeVar code) (Sum.elim Subtype.val (w .vf))
    rw [Formula.Realize, BoundedFormula.realize_restrictFreeVar
      (fun i => i.elim (w .vf (.inr 0)) (restore (w .vf ∘ Sum.inl))) (by
        rintro ⟨(_ | j), h⟩
        · rfl
        · simp [code, restore, h])]
    exact membership _ _
  have inj : Function.Injective (fun w : SortedAssignment Z B => w .vf 0) := by
    intro x y eq
    funext s i
    cases s with
    | vf => rw [Subsingleton.elim i (0 : Fin 1)]; exact eq
    | rv => exact i.elim
  obtain ⟨N, bound⟩ := uniform_finite_fiber_bound
    (realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS A)
    Set.univ (⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => Set.mem_univ _⟩⟩)
    D defD (fun p _ => by
      change ((fun w : SortedAssignment Z B => w .vf 0) ⁻¹' (U (restore (p .vf)) : Set K)).Finite
      exact (U (restore (p .vf))).finite_toSet.preimage inj.injOn)
  refine ⟨N, fun a => ?_⟩
  by_contra! big
  let p : SortedAssignment Z A
    | .vf => fun i => a (num.symm i).val
    | .rv => Empty.elim
  obtain ⟨embed⟩ : Nonempty (Fin (N + 1) ↪ ↥(U a)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt big)
  let w (i : Fin (N+1)) : SortedAssignment Z B
    | .vf => fun _ => (embed i).val
    | .rv => Empty.elim
  apply bound p (Set.mem_univ _) w
  · intro i
    change (embed i).val ∈ U (restore (p .vf))
    apply (membership _ _).mpr
    have old := (membership a (embed i).val).mp (embed i).property
    let ev (o : Option P) := o.elim (embed i).val (restore (p .vf))
    have he : φ.Realize ev ↔ φ.Realize (fun o => o.elim (embed i).val a) := by
      have eq : ∀ j : φ.freeVarFinset,
          ev j.val = j.val.elim (embed i).val a := by
        rintro ⟨(_ | j), hj⟩
        · rfl
        · simp [ev, restore, hj, p]
      unfold Formula.Realize
      exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (v := ev ∘ Subtype.val)
        ev (fun _ => rfl)).symm.trans
        (BoundedFormula.realize_restrictFreeVar _ eq)
    exact he.mpr old
  · intro i j eq
    apply embed.injective
    exact Subtype.ext (congrFun (congrFun eq .vf) 0)

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
private theorem canonical_holly_of_field_definition (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier
        {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    ∀ U : Set K, (Set.univ : Set K).Definable₁ (convexLanguage L) U → UnaryValuativeSet d.ring U := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro holly U defU
  let B : SortedSubstructure d.structureOn := ⟨fun _ => Set.univ, fun _ _ _ => Set.mem_univ _⟩
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp defU
  let Var (s : TCsort) := (B.carrier s : Type u) ⊕ MixedVariables 1 Empty s
  let name : ((Set.univ : Set K) ⊕ Fin 1) ⊕ Fin 0 → SortedTerm L E Var .vf :=
    Sum.elim (Sum.elim (fun a => .var (.inl ⟨a.val, Set.mem_univ _⟩)) (fun i => .var (.inr i))) Fin.elim0
  apply holly B U
  refine ⟨liftValuedFormula terms.minusOne φ name, fun x => ?_⟩
  rw [realize_liftValuedFormula,
    show valuedStructureOfSorted d.structureOn (recoveredRing d.structureOn terms.minusOne) =
      convexStructure d.ring L from recoveredValuedStructure_canonical_eq d.ring d.convex
        d.rvPowers.pow terms.minusOne d.orderedTerms.realize_minusOne,
    Formula.boundedFormula_realize_eq_realize]
  have eval : (fun i => (name (.inl i)).realize d.structureOn (fun s => Sum.elim Subtype.val (x s))) =
      Sum.elim Subtype.val (x .vf) := by
    funext i
    cases i <;> rfl
  rw [eval]
  exact Set.ext_iff.mp hφ (x .vf)

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
private theorem canonical_weak_of_holly (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier
        {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    ∀ U : Set K, (Set.univ : Set K).Definable₁ (convexLanguage L) U → FiniteConvexUnion U := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro holly U defU
  exact UnaryValuativeSet.finiteConvexUnion d.ring d.convex
    (canonical_holly_of_field_definition d holly U defU)

set_option linter.style.haveILetI false in
/-- Integration and positive Fubini in a saturated canonical model
of the interpreted T-convex theory. The lift, contraction comparisons,
and the integration data of all field-generated bases are constructed
from the same model and the cited ordered-field results. -/
theorem canonical_fixed_base_integration_of_saturation {G : ℕ → Type u}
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
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    letI := Preorder.topology K
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    let M := d.structureOn
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    HasInducedResidueDefinability d.ring M →
    (∀ n (A : Set (Fin n → Residue d.ring)), (Set.univ : Set (Residue d.ring)).Definable L A →
      interior A = ∅ → IsNowhereDense A) →
    HasAmbientRVCellDecomposition M →
    (∀ (B : SortedSubstructure M) (U : Set K),
      SortedDefinableOver M B.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ (S : SortedSubstructure M), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      S.structureOn.IsVFGenerated → (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ neg : rv d.ring (-1) ∈ S.carrier .rv,
        Nonempty (FixedBaseProjectionIntegration S neg) ∧
        ∀ b (p : fieldAssignment b (CanonicalSort d.ring)),
          Nonempty (FixedBaseProjectionIntegration (relativeBase S p) (relativeBase_neg S neg p)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  letI : OrderTopology K := ⟨rfl⟩
  classical
  intro M sat induced residueTame ambientCells holly calculus S hS gen val
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, rep, models⟩ := d.realizes_interpretedTheory hd presentation
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex d.rvPowers.pow
    terms d.orderedTerms terms.minusOne d.orderedTerms.realize_minusOne I Tv U hQEv axioms models
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have valueDense := d.powers.value_denselyOrdered d.ring nd
  have dense := rv_denselyOrdered d.ring d.convex
  obtain ⟨min, max⟩ := rv_noEndpoints d.ring d.convex
  have weak := canonical_weak_of_holly d holly
  have residueTerms := d.residueOrderedTerms hd
  have detect {F : Type u} (c : CanonicalQEModel T Tv terms graph F) (hc : c.satisfiesTCVF) :
      letI := c.field
      letI := c.languageStructure
      ∀ (B : L.Substructure F) (a : F),
        (∃ y ∈ adjoinFieldRepresentative B a, rv c.ring y ∉ rv c.ring '' (B : Set F)) →
        ∃ b : B, rv c.ring (a - b.val) ∉ rv c.ring '' (B : Set F) := by
    letI := c.field
    letI := c.order
    letI := c.languageStructure
    exact detects_new_RV_of_tyne terms c.orderedTerms c.ring (tyne c hc)
  have neg : rv d.ring (-1) ∈ S.carrier .rv := by
    let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    have mem : (-1 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure terms d.orderedTerms D _).mp (neg_mem (one_mem _))
    rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
    exact S.rvMap_mem mem
  letI : Residue d.ring ⊨ T := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.residueModel
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have critical {P : Type u} (U : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality terms d.orderedTerms U (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ sat R S hS)
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have sortedQE {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort d.ring, M, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm
  have extend {X : TCsort → Type u} (N : SortedStructure L E X) (_ : ∀ s, Nonempty (X s))
      (hN : ∀ ψ ∈ Tc, ψ.realize N) : Nonempty (CanonicalBoundaryExtension T Tv terms graph N) :=
    canonical_boundary_extension_of_interpreted_model presentation pair residueModel powers hQE
      pullback wilkie exchange detect hQEs N hN
  have eps : ∃ x : K, 0 < x ∧ d.ring.valuation x < 1 := by
    obtain ⟨x, hx, hs⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
    exact ⟨|x|, abs_pos.mpr hx, by rwa [valuation_abs]⟩
  have rvDim (laws : OrdinaryRVProjectionLaws M) : MixedRVFiberDimensionInvariant M := by
    obtain ⟨ε,he,hs⟩ := eps
    intro n m q a A B U f
    exact fixed_base_mixed_RV_fiber_dimension d.ring d.convex d.rvPowers.pow terms d.orderedTerms
      only sortedQE he hs (hOM K _ d.orderedTerms) (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ sat R S hS) laws f
  have weakRV : UnaryRVWeakOMinimal M := by
    intro U hU
    let All : SortedSubstructure M := ⟨fun _ => Set.univ,fun _ _ _ => Set.mem_univ _⟩
    exact canonical_label_finiteConvexUnion d.ring d.convex d.rvPowers.pow All R rep weak U hU
  have chart := canonical_positioning_charts d adjunction hOM hQE only sortedQE
    hμ sat (detect d hd) R eps critical holly calculus
  obtain ⟨pow, powContinuous⟩ := powers K d.orderedTerms d.models
  have continuousPowers (e : E) : Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
    have eq (x : PositiveField K) : (d.powers.pow e x : K) = pow.pow e x := by
      let a : Fin 2 → K := ![x.val, (pow.pow e x : K)]
      have h := (d.powers.defines e a).mp ((pow.defines e a).mpr (totalFieldPower_positive _ x))
      exact (totalFieldPower_positive _ x).symm.trans h
    rw [funext eq]
    exact powContinuous e
  have lift (B : SortedSubstructure M) (hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ)
      (gB : B.structureOn.IsVFGenerated) (vB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) :
      LiftsRVIsomorphisms M B :=
    canonical_liftsRVIsomorphisms d hOM hQE hd Tc hQEs extend adjunction hμ dense min max nd models
      residue proper sat induced residueTame weak residueTerms continuousPowers (exchange (Residue d.ring))
      ambientCells R rep B hB gB vB
  let integration (B : SortedSubstructure M) (hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ)
      (gB : B.structureOn.IsVFGenerated) (vB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1)
      (nB : rv d.ring (-1) ∈ B.carrier .rv) : IntegrationHypotheses B nB :=
    canonical_integration_of_lifting d hQE sortedQE hOM adjunction residue hμ hL nd valueDense sat (detect d hd)
      (termClosure_exchange hQE terms.zero (exchange K)) R chart B hB nB (lift B hB gB vB)
  have generatedSize (B : SortedSubstructure M) (hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ)
      {b : ℕ} (p : fieldAssignment b (CanonicalSort d.ring)) :
      #(TaggedVar (fun s => ((relativeBase B p).carrier s : Type u))) ≤ μ :=
    small_sorted_base_of_field_generators d hQE residue hμ hL
      (card_named_tuple_le B (MixedVariables b Empty) hμ hB) (namedTuple B p)
  have generatedValue (B : SortedSubstructure M)
      (vB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1)
      {b : ℕ} (p : fieldAssignment b (CanonicalSort d.ring)) :
      ∃ t : (relativeBase B p).carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1 := by
    obtain ⟨t, ht, hv⟩ := vB
    exact ⟨M.termGeneratedAssignment (namedTuple B p) .rv (.inl t), ht, hv⟩
  let integrateAt (B : SortedSubstructure M) (hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ)
      (gB : B.structureOn.IsVFGenerated) (vB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1)
      (nB : rv d.ring (-1) ∈ B.carrier .rv) : FixedBaseProjectionIntegration B nB := by
    let original := integration B hB gB vB nB
    let generated (b : ℕ) (p : fieldAssignment b (CanonicalSort d.ring)) :=
      integration (relativeBase B p) (generatedSize B hB p)
        (canonical_generated_field_base d hQE residue B gB b p)
        (generatedValue B vB p) (relativeBase_neg B nB p)
    let satBase (b : ℕ) := realizes_fixed_base_types_of_field_saturation R hμ sat B.carrier hB
      (MixedVariables b Empty)
    let satRV (k : ℕ) := realizes_fixed_base_types_of_field_saturation R hμ sat B.carrier hB
      (RVVariables (Fin k))
    have rvPoint {k} (D : Set (Fin k → RV0 d.ring)) (defD : GeneralizedEuler.Section4.isRVSet M B D)
        (ne : D.Nonempty) : ∃ t ∈ D, ∀ j, t j ∈ B.carrier .rv :=
      GeneralizedEuler.Section4.rv_base_witness M B B (fun _ => Set.Subset.rfl) Set.Subset.rfl
        (fun φ v => (canonical_elementary_field_bases d hQE Tc hQEs models nd residue proper B gB vB).1 φ v)
        defD ne
    let cover {b n q m : ℕ} (e : Fin (b+n) ≃ Fin q)
        (A : Set (SortedAssignment (CanonicalSort d.ring) (MixedVariables q (Fin m))))
        (defA : SortedDefinableOver M B.carrier A) (finite : ∀ x : Fin q → K, {r | (x,r) ∈ mixedTuple '' A}.Finite) :=
      Classical.choice (canonical_projection_graded_lift_cover d adjunction hOM hQE sortedQE hμ sat (detect d hd)
        R B hB e A defA finite)
    have fiberSat (n m : ℕ) (y : Fin m → RV0 d.ring) :
        let A := (M.termGenerated (namedTuple B (rvTermAssignment (Z := CanonicalSort d.ring) y))).carrier
        RealizesFinitelySatisfiableTypes M (WithBase A (MixedVariables n Empty))
          (BaseAssignments A (MixedVariables n Empty)) := by
      letI := finite_tagged_variables (RVVariables (Fin m))
      exact realizes_generated_base_types_of_field_saturation R hμ sat B hB
        (rvTermAssignment (Z := CanonicalSort d.ring) y) (MixedVariables n Empty)
    have numeral (j : ℕ) : (j : K) ∈ B.carrier .vf := by
      let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow B
      exact (mem_subfieldOfFieldSubstructure terms d.orderedTerms D _).mp (natCast_mem _ _)
    refine ⟨original, generated, satBase, satRV, @rvPoint, (fun φ => sortedQE φ),
      fun rank => mixedVFDimensionInvariant_of_vfProjectionRank B original.recovery rank fiberSat,
      rvDim, weakRV, fun rank {n m D} defD ne => leastVFArity_of_vfProjectionRank B original.recovery rank defD ne
        (fiberSat n m) original.zero (natRVEmbedding d.ring d.convex)
        (natRVEmbedding_mem_base d.ring d.convex d.rvPowers.pow B numeral), @cover, ?_⟩
    intro b n b' n' q m e e' A defA finite
    exact projection_fubini_positive_integrals B nB original e e' A defA finite
      (cover e A defA finite) (cover e' A defA finite) (satBase b) (satBase b')
      (fun p => generated b p.val) (fun p => generated b' p.val)
  refine ⟨neg, ⟨integrateAt S hS gen val neg⟩, fun b p => ⟨?_⟩⟩
  exact integrateAt (relativeBase S p) (generatedSize S hS p)
    (canonical_generated_field_base d hQE residue S gen b p)
    (generatedValue S val p) (relativeBase_neg S neg p)

end GeneralizedEuler.Section5
