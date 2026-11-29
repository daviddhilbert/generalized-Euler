module

public import Section5.CanonicalSaturatedIntegration
public import Section5.SingletonDiscParameters
public import Section5.NamedRVDiscClasses
import all Section5.CanonicalPreparation
import all Section5.CanonicalSaturatedIntegration

/-! Apply the named-disc comparison with the charts and elementary
field-generated extensions constructed from the canonical ambient. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- Lemma 3.34 over the small VF-generated nontrivially valued base.
Elementarity after adjoining the representatives and the positioning
charts both follow from the earlier canonical constructions. -/
theorem canonical_named_disc_comparison_of_saturation {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (powerBounded : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] [A ⊨ T], InterpretsOrderedFieldTerms (A := A) terms →
        IsPowerBounded (K := A) L)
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
    (geometry : CanonicalIntegrationGeometry d)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      S.structureOn.IsVFGenerated → (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
    ∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
    (c : Fin n → K) (t : Fin n → RV0 d.ring),
    representsDiscTuple d.ring closed D c t →
    ∀ {A : Set K} {f : K → K},
    GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 2 (CanonicalSort d.ring) | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1} →
    InjOn f A → ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring (f '' A) k := by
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
  intro sat hom cells S hS gen val
  obtain ⟨induced,_,_,holly,calculus⟩ := geometry
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex d.rvPowers.pow
    terms d.orderedTerms terms.minusOne d.orderedTerms.realize_minusOne I Tv U hQEv axioms models
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have realizes (Names : Type u) (h : #Names ≤ μ) :
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names :=
    sat.realizesFieldTypes (h.trans_lt hκ)
  have critical {P : Type u} (W : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality terms d.orderedTerms W (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ realizes R S hS)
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
  have charts := canonical_positioning_charts d adjunction hOM hQE only sortedQE
    hμ realizes detect R eps critical holly calculus
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  letI : Residue d.ring ⊨ T := hd.1.residueModel
  intro n closed D c t rep A f atom graphDef inj
  let fld := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
  have zeroBase : (0 : K) ∈ S.carrier .vf :=
    (mem_subfieldOfFieldSubstructure terms d.orderedTerms fld _).mp (zero_mem _)
  obtain ⟨p,cl,D',a,b,nonzero,rep',same⟩ := remove_singleton_disc_parameters S zeroBase closed D c t rep
  let B := d.structureOn.termGenerated (namedFieldAssignment S p)
  have genB : B.structureOn.IsVFGenerated := canonical_generated_field_base d hQE residue S gen n p
  have valB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1 := by
    obtain ⟨t,ht,hu⟩ := val
    exact ⟨d.structureOn.termGeneratedAssignment (namedFieldAssignment S p) .rv (.inl t),ht,hu⟩
  have hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
    small_sorted_base_of_field_generators d hQE residue hμ hL
      (card_named_tuple_le S (MixedVariables n Empty) hμ hS) (namedTuple S p)
  have hSmall : #(B.carrier .vf) ≤ μ :=
    (Cardinal.mk_le_of_injective (f := fun x : B.carrier .vf => (⟨TCsort.vf,x⟩ : TaggedVar
      (fun s => (B.carrier s : Type u)))) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)).trans hB
  obtain ⟨_,elementary⟩ := canonical_elementary_field_bases d hQE Tc hQEs models nd residue proper B genB valB
  have atom' : GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow B.carrier cl D' {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A :=
    ⟨atom.nonempty,fun U hU => atom.uniform U ((same _).mpr hU)⟩
  let g (y : K) := if h : y ∈ f '' A then h.choose else 0
  have bij : BijOn f A (f '' A) := ⟨mapsTo_image _ _,inj,fun _ h => h⟩
  have inv : InvOn g f A (f '' A) := by
    refine ⟨?_,?_⟩
    · intro x hx
      have h : f x ∈ f '' A := ⟨x,hx,rfl⟩
      exact (dite_eq_left h).trans (inj h.choose_spec.1 hx h.choose_spec.2)
    · intro y hy
      change f (if h : y ∈ f '' A then h.choose else 0) = y
      rw [dite_eq_left hy]
      exact hy.choose_spec.2
  exact named_disc_bijection_preserves_form d hd presentation hμ hκ hL sat hom induced
    (canonical_holly_of_field_definition d holly) cells
    (fun B a c => termClosure_exchange hQE terms.zero (exchange K) B c a)
    B genB hSmall valB (charts B hB) (calculus B) elementary cl D' a b nonzero rep' atom' ((same _).mp graphDef) bij inv
    (hOM (Residue d.ring) _ (d.residueOrderedTerms hd)) (powerBounded (Residue d.ring) (d.residueOrderedTerms hd)) (d.residueOrderedTerms hd)

/-- The exact mixed partitions and unary comparisons over every
small named base of the canonical ambient. -/
@[expose] def CanonicalNamedDiscResults
    (d : CanonicalQEModel T Tv terms graph K) (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
  (∀ {I J : Type} [Finite I] [Finite J]
    {A : Set (K × (I → RV0 d.ring))} {B : Set (K × (J → RV0 d.ring))} (e : A ≃ B),
    UnaryMixedGraphDefinable d.ring d.convex d.rvPowers.pow S e →
    ∃ (H : Type) (_ : Finite H), Nonempty (UnaryChartPartition d.ring d.convex d.rvPowers.pow S e H)) ∧
  (∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
  (c : Fin n → K) (t : Fin n → RV0 d.ring),
  representsDiscTuple d.ring closed D c t →
  (∀ {A : Set K} {f : K → K},
  GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
    {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A →
  definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
    {w : fieldAssignment 2 (CanonicalSort d.ring) | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1} →
  InjOn f A → ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring (f '' A) k) ∧
  (∀ {a b : K} {r s : d.ring.ValueGroup} {f : K → K}, r ≠ 0 →
    GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier closed D {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}}
      (openDisc d.ring a r) →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 2 (CanonicalSort d.ring) | w .vf 0 ∈ openDisc d.ring a r ∧ f (w .vf 0) = w .vf 1} →
    BijOn f (openDisc d.ring a r) (openDisc d.ring b s) →
    ∃ u : RV d.ring, RVAffineOn d.ring (openDisc d.ring a r) f u ∧
      ValAffineOn d.ring (openDisc d.ring a r) f (unsignedValueUnit d.ring u) ∧
      s = (unsignedValueUnit d.ring u : d.ring.ValueGroup) * r))

set_option linter.style.haveILetI false in
/-- Lemmas 3.34 and 3.36 for arbitrary small two-sorted bases, with
singleton disc codes handled by naming their centers. -/
theorem canonical_named_disc_results_of_saturation {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (powerBounded : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] [A ⊨ T], InterpretsOrderedFieldTerms (A := A) terms →
        IsPowerBounded (K := A) L)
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
    (geometry : CanonicalIntegrationGeometry d)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ)
    (moves : HasSmallImmediateAutomorphisms d.structureOn κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    CanonicalNamedDiscResults d μ := by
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
  intro sat hom cells S hS val
  obtain ⟨induced,_,_,holly,calculus⟩ := geometry
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have realizes (Names : Type u) (h : #Names ≤ μ) :
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names :=
    sat.realizesFieldTypes (h.trans_lt hκ)
  have critical {P : Type u} (W : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality terms d.orderedTerms W (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ realizes R S hS)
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
  have charts := canonical_positioning_charts d adjunction hOM hQE only sortedQE
    hμ realizes detect R eps critical holly calculus
  constructor
  · intro I J fi fj A B e defGraph
    letI := d.powers.value_denselyOrdered d.ring nd
    have fixed := realizes_fixed_base_types_of_field_saturation R hμ realizes S.carrier hS
    exact PositioningChartHypotheses.unary_chart_partition S (charts S hS) terms.valued.toFieldTerms
      terms.minusOne d.orderedTerms.realize_minusOne (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
      e (fun m n => fixed _) defGraph
  · letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    letI : Residue d.ring ⊨ T := hd.1.residueModel
    intro n closed D c t rep
    let fld := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    have zeroBase : (0 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure terms d.orderedTerms fld _).mp (zero_mem _)
    obtain ⟨p,cl,D',a,b,nonzero,rep',same⟩ := remove_singleton_disc_parameters S zeroBase closed D c t rep
    let B := d.structureOn.termGenerated (namedFieldAssignment S p)
    have valB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1 := by
      obtain ⟨t,ht,hu⟩ := val
      exact ⟨d.structureOn.termGeneratedAssignment (namedFieldAssignment S p) .rv (.inl t),ht,hu⟩
    have hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
      small_sorted_base_of_field_generators d hQE residue hμ hL
        (card_named_tuple_le S (MixedVariables n Empty) hμ hS) (namedTuple S p)
    have hSmall : #(B.carrier .vf) ≤ μ :=
      (Cardinal.mk_le_of_injective (f := fun x : B.carrier .vf => (⟨TCsort.vf,x⟩ : TaggedVar
        (fun s => (B.carrier s : Type u)))) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)).trans hB
    letI := d.powers.value_denselyOrdered d.ring nd
    have closure : HasDiscParameterFieldClosure d μ :=
      disc_parameter_field_closure_of_homogeneity d hd hQE hOM pullback wilkie exchange
        hμ hκ hL moves sat (tyne d hd)
    have noMax : NoMaxOrder d.ring.ValueGroup := by
      obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
      have large : 1 < (d.ring.valuation x)⁻¹ :=
        (one_lt_inv₀ (pos_iff_ne_zero.mpr ((map_ne_zero d.ring.valuation).mpr hx))).mpr small
      refine ⟨fun v => ?_⟩
      by_cases hv : v = 0
      · exact ⟨1,hv ▸ zero_lt_one⟩
      · exact ⟨v * (d.ring.valuation x)⁻¹,
          by simpa only [mul_one] using mul_lt_mul_of_pos_left large (pos_iff_ne_zero.mpr hv)⟩
    have atom' (A : Set K)
        (atom : GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex
          d.rvPowers.pow S.carrier closed D {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A) :
        GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex
          d.rvPowers.pow B.carrier cl D' {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A :=
      ⟨atom.nonempty,fun U hU => atom.uniform U ((same _).mpr hU)⟩
    constructor
    · intro A f atom graphDef inj
      let g (y : K) := if h : y ∈ f '' A then h.choose else 0
      have bij : BijOn f A (f '' A) := ⟨mapsTo_image _ _,inj,fun _ h => h⟩
      have inv : InvOn g f A (f '' A) := by
        refine ⟨?_,?_⟩
        · intro x hx
          have h : f x ∈ f '' A := ⟨x,hx,rfl⟩
          exact (dite_eq_left h).trans (inj h.choose_spec.1 hx h.choose_spec.2)
        · intro y hy
          change f (if h : y ∈ f '' A then h.choose else 0) = y
          rw [dite_eq_left hy]
          exact hy.choose_spec.2
      exact named_disc_bijection_preserves_form_for_two_sorted_base d hd presentation hμ hκ
        closure inferInstance noMax sat hom induced (canonical_holly_of_field_definition d holly) cells
        B hSmall valB (charts B hB) (calculus B) cl D' a b nonzero rep' (atom' A atom) ((same _).mp graphDef)
        bij inv (hOM (Residue d.ring) _ (d.residueOrderedTerms hd)) (powerBounded (Residue d.ring) (d.residueOrderedTerms hd)) (d.residueOrderedTerms hd)
    · intro x y r s f hr atom graphDef bij
      obtain ⟨τ,agree⟩ := field_term_on_atom_of_canonical_disc_parameter_closure d hμ closure B hSmall cl D'
        a b nonzero rep' _ f (atom' _ atom) ((same _).mp graphDef)
      exact affine_on_open_atom_over_disc_codes_of_term B (charts B hB) cl D' hr (atom' _ atom) bij τ agree

set_option linter.style.haveILetI false in
/-- The named-disc results and the exact unary partitions in the
canonical elementary extension constructed in Section 2. -/
theorem canonical_elementary_extension_named_disc_results {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (powerBounded : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] [A ⊨ T], InterpretsOrderedFieldTerms (A := A) terms →
        IsPowerBounded (K := A) L)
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
    (geometry : ∀ {N : Type u} (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF →
      CanonicalIntegrationGeometry c)
    (cells : ∀ {N : Type u} (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF →
      letI := c.field
      letI := c.order
      letI := c.orderedRing
      letI := c.languageStructure
      ∀ A, ValueDefinable (L := L) c.ring univ A → ∃ Q : Finset (Set c.ring.ValueGroup),
        (∀ V ∈ Q, IsUnaryCell V) ∧ A = ⋃ V ∈ Q, V)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      CanonicalNamedDiscResults c μ ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N,c,e,hc,moves,⟨sat,hom⟩,elem⟩ := canonical_extension_with_valued_homogeneity
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange
  exact ⟨N,c,e,hc,canonical_named_disc_results_of_saturation c hc hQE hQEv hOM powerBounded
    presentation pair residueModel powers pullback wilkie exchange tyne only (geometry c hc)
    hμ (Order.lt_succ μ) hL moves sat hom (cells c hc),elem⟩

end GeneralizedEuler.Section5
