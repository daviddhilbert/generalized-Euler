module

public import Section2.FieldClosureUnderRV
public import Section2.UnaryType
public import Section2.TaggedImmediateExtension
public import Section2.CanonicalRecovery
public import Section3.DiscEnds

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal

universe u v w
variable {L : Language.{u,v}}

set_option linter.style.haveILetI false in
/-- The prescribed point of Lemma 2.22 can be moved by an embedding of
just the generated field and the entire RV sort. -/
theorem immediate_adjunction_of_matching_translates
    {E : Type w} [Field E] {T : L.Theory} [T.IsUniversal]
    {Tconvex : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, v, u} T) (hQE : EliminatesQuantifiers T) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn) (a b : K),
      (∀ c : S.carrier .vf, rv d.ring (a - c.val) = rv d.ring (b - c.val)) →
      ∃ C : FixedRVLift d.structureOn d.structureOn Set.univ,
        C.source.carrier .vf =
          (adjoinFieldRepresentative (vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S) a : Set K) ∧
        (∃ ha : a ∈ C.source.carrier .vf, C.embedding.toEmbedding .vf ⟨a, ha⟩ = b) ∧
        (∀ c : S.carrier .vf, ∃ hc : c.val ∈ C.source.carrier .vf,
          C.embedding.toEmbedding .vf ⟨c.val, hc⟩ = c.val) ∧
        ∀ t : C.source.carrier .rv, C.embedding.toEmbedding .rv t = t.val := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  intro hDetect S a b hSame
  let hIdentity (t : S.carrier .rv) : S.inclusion.toEmbedding .rv t = t.val :=
    SortedSubstructure.inclusion_apply S .rv t
  let A := S.inclusion.extendImmediateByIdentity S hIdentity
  have hAVF : A.source.carrier .vf = S.carrier .vf :=
    S.inclusion.extendImmediateByIdentity_carrier_vf S hIdentity
  have hFix : ∀ t : A.source.carrier .rv, A.embedding.toEmbedding .rv t = t.val :=
    S.inclusion.extendImmediateByIdentity_fixesRV S hIdentity
  have hBase (x : A.source.carrier .vf) : A.embedding.toEmbedding .vf x = x.val := by
    let y : S.carrier .vf := ⟨x.val, hAVF ▸ x.property⟩
    exact (S.inclusion.extendImmediateByIdentity_agrees S hIdentity .vf y x.property).trans
      (SortedSubstructure.inclusion_apply S .vf y)
  have hTranslate (x : A.source.carrier .vf) :
      rv d.ring (a - x.val) = rv d.ring (b - A.embedding.toEmbedding .vf x) := by
    rw [hBase]
    exact hSame ⟨x.val, hAVF ▸ x.property⟩
  have hStep (x y : K) (hx : 0 < x) (hxy : rv d.ring x = rv d.ring y)
      (hNew : rv d.ring x ∉ rv d.ring '' A.source.carrier .vf) :
      ∃ C : FixedRVLift d.structureOn d.structureOn Set.univ,
        A ≤ C ∧ C.source.carrier .vf =
          (adjoinFieldRepresentative (vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow A.source) x : Set K) ∧
        ∃ hx : x ∈ C.source.carrier .vf, C.embedding.toEmbedding .vf ⟨x, hx⟩ = y := by
    let s : A.source.carrier .rv := ⟨rv d.ring x, A.rv_eq.symm ▸ Set.mem_univ _⟩
    have hr : rv d.ring y = A.embedding.toEmbedding .rv s := hxy.symm.trans (hFix s).symm
    exact exists_fixedRVExtension_of_generated_adjunction terms d.orderedTerms d.orderedTerms
      d.ring d.ring d.powers d.powers d.rvPowers d.rvPowers d.convex d.convex A
      hOM hQE s hNew ⟨x, hx⟩ y rfl hr (hInput A ⟨x, hx⟩ y s hNew rfl hr)
  obtain ⟨C, hAC, hC, haC, hMap⟩ := exists_fixedRVExtension_of_matched_translates terms
    d.orderedTerms d.ring d.convex d.rvPowers.pow A hFix hOM hQE a b hTranslate hDetect hStep
  have hReduct :
      vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow A.source =
        vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S := by
    ext x
    exact Set.ext_iff.mp hAVF x
  refine ⟨C, hReduct ▸ hC, ⟨haC, hMap⟩, ?_, fixesRV_of_extends hAC hFix⟩
  intro c
  obtain ⟨hMem, hAgree⟩ := (FixedRVLift.le_iff_extends A C).mp hAC
  let cA : A.source.carrier .vf := ⟨c.val, hAVF.symm ▸ c.property⟩
  exact ⟨hMem .vf cA.property, (hAgree .vf cA).symm.trans (hBase cA)⟩

set_option linter.style.haveILetI false in
/-- Quantifier-free formulas over the base agree at points with the
same translated leading terms. Only the simple adjunction is needed. -/
theorem realize_qf_of_matching_translates
    {E : Type w} [Field E] {T : L.Theory} [T.IsUniversal]
    {Tconvex : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, v, u} T) (hQE : EliminatesQuantifiers T)
    {W : TCsort → Type*} (φ : SortedFormula L E (AddSortedVar W .vf)) (hq : φ.IsQF) :
    letI := d.field
    letI := d.languageStructure
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn) (p : ∀ s, W s → CanonicalSort d.ring s),
      (∀ i, p .vf i ∈ S.carrier .vf) →
      ∀ a b : K, (∀ c : S.carrier .vf, rv d.ring (a - c.val) = rv d.ring (b - c.val)) →
      (φ.realize d.structureOn (extendSortedAssignment p a) ↔
        φ.realize d.structureOn (extendSortedAssignment p b)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro detect S p hp a b same
  obtain ⟨C, _, ⟨ha, ab⟩, base, fixed⟩ :=
    immediate_adjunction_of_matching_translates d hInput hOM hQE detect S a b same
  let old (s : TCsort) : W s → C.source.carrier s :=
    match s with
    | .vf => fun i => ⟨p .vf i, (base ⟨p .vf i, hp i⟩).choose⟩
    | .rv => fun i => ⟨p .rv i, C.rv_eq.symm ▸ Set.mem_univ _⟩
  let v := extendSortedAssignment old (⟨a, ha⟩ : C.source.carrier .vf)
  have incl : C.source.inclusion.mapAssignment v = extendSortedAssignment p a := by
    funext s i
    rw [SortedEmbedding.mapAssignment_apply, SortedSubstructure.inclusion_apply]
    rcases i with i | i
    · cases s <;> rfl
    · cases i.down
      rfl
  have move : C.embedding.mapAssignment v = extendSortedAssignment p b := by
    funext s i
    simp only [SortedEmbedding.mapAssignment_apply]
    rcases i with i | i
    · cases s
      · exact (base ⟨p .vf i, hp i⟩).choose_spec
      · exact fixed _
    · cases i.down
      exact ab
  rw [← incl, ← move]
  exact (C.source.inclusion.realize_qf hq v).trans (C.embedding.realize_qf hq v).symm

set_option linter.style.haveILetI false in
/-- Sorted QE turns the prescribed simple adjunction into agreement of
unary types, with all RV parameters kept fixed. -/
theorem sameUnaryType_of_matching_translates
    {E : Type w} [Field E] {T : L.Theory} [T.IsUniversal]
    {Tconvex : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, v, u} T) (hQE : EliminatesQuantifiers T) :
    letI := d.field
    letI := d.languageStructure
    (∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn) (a b : K),
      (∀ c : S.carrier .vf, rv d.ring (a - c.val) = rv d.ring (b - c.val)) →
      SameUnaryType d.structureOn (S.carrier .vf) a b := by
  letI := d.field
  letI := d.languageStructure
  intro qe detect S a b same
  apply SameUnaryType.of_extend
  intro W φ p hp
  obtain ⟨ψ, hq, eq⟩ := qe φ
  exact (eq _).symm.trans
    ((realize_qf_of_matching_translates d hInput hOM hQE ψ hq detect S p hp a b same).trans (eq _))

set_option linter.style.haveILetI false in
/-- The prescribed-point version of the Section 2 back-and-forth. This is
the unary step in 3.15 and supplies the invariance input of 3.20. -/
theorem immediate_automorphism_of_matching_translates_of_homogeneity
    {E : Type w} [Field E] {T : L.Theory} [T.IsUniversal]
    {Tconvex : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, v, u} T) (hQE : EliminatesQuantifiers T)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ)
    (homogeneous : HasSmallImmediateAutomorphisms d.structureOn κ)
    (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
      ∀ a b : K, (∀ c : S.carrier .vf, rv d.ring (a - c.val) = rv d.ring (b - c.val)) →
        ∃ f : SortedIsomorphism d.structureOn d.structureOn,
          f.toEmbedding .vf a = b ∧
          (∀ x ∈ S.carrier .vf, f.toEmbedding .vf x = x) ∧
          ∀ t : RV0 d.ring, f.toEmbedding .rv t = t := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  intro hDetect S hS a b hSame
  have hNames : #(S.carrier .vf ⊕ Unit) ≤ μ := by
    simp only [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
    exact Cardinal.add_le_of_le hμ hS (one_le_aleph0.trans hμ)
  obtain ⟨C, hC, ⟨haC, hMap⟩, hBase, hFix⟩ :=
    immediate_adjunction_of_matching_translates d hInput hOM hQE hDetect S a b hSame
  have hSmall : #(C.source.carrier .vf) ≤ μ := by
    rw [hC]
    let B := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    change #(Substructure.closure L (Set.range (Sum.elim (Subtype.val : B → K)
      (fun _ : Unit => a)))) ≤ μ
    exact card_fieldClosure_le hμ hL _ (Cardinal.mk_range_le.trans hNames)
  obtain ⟨f, hf, hRV⟩ := homogeneous C.source (hSmall.trans_lt hμκ) C.embedding hFix
  refine ⟨f, (hf .vf ⟨a, haC⟩).trans hMap, ?_, hRV⟩
  intro x hx
  obtain ⟨hc, hfix⟩ := hBase ⟨x, hx⟩
  exact (hf .vf ⟨x, hc⟩).trans hfix

set_option linter.style.haveILetI false in
/-- Type realization separates an outside field point from itself over
the given field base. Lemma 2.20 turns the prescribed lift into a move. -/
theorem immediate_move_outside_small_base
    {L : Language.{u,u}} {E : Type u} [Field E] {T : L.Theory} [T.IsUniversal]
    {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {K : Type u}
    (d : CanonicalQEModel T Tv terms graph K)
    (inputs : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (hL : #(Σ i, L.Functions i) ≤ μ)
    (homogeneous : HasSmallImmediateAutomorphisms d.structureOn κ) :
    letI := d.field
    letI := d.order
    letI := d.languageStructure
    letI := convexStructure d.ring L
    d.ring.valuation.IsNontrivial →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
      ∀ a ∉ S.carrier .vf, ∃ g : SortedIsomorphism d.structureOn d.structureOn,
        g.toEmbedding .vf a ≠ a ∧ (∀ x ∈ S.carrier .vf, g.toEmbedding .vf x = x) ∧
          ∀ t : RV0 d.ring, g.toEmbedding .rv t = t := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := convexStructure d.ring L
  intro proper sat detect S size a outside
  have names : #(S.carrier .vf ⊕ Unit) ≤ μ := by
    simp only [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
    exact Cardinal.add_le_of_le hμ size (one_le_aleph0.trans hμ)
  obtain ⟨b, different, same⟩ := exists_ne_of_matching_old_translates d.ring terms.valued.toFieldTerms
    outside proper (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    (sat.realizesFieldTypes (names.trans_lt hκ))
  obtain ⟨g, hit, fix, fixRV⟩ := immediate_automorphism_of_matching_translates_of_homogeneity d
    inputs hOM hQE hμ hκ homogeneous hL detect S size a b same
  exact ⟨g, hit ▸ different, fix, fixRV⟩

set_option linter.style.haveILetI false in
/-- The prescribed-point mover in a given model with full field saturation. -/
theorem immediate_automorphism_of_matching_translates
    {E : Type w} [Field E] {T : L.Theory} [T.IsUniversal]
    {Tconvex : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
    {graph : E → L.Formula (Fin 2)} {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u, v, u} T) (hQE : EliminatesQuantifiers T)
    (hQEv : EliminatesQuantifiers Tconvex)
    (F : FieldTerms (convexLanguage L))
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμK : μ < #K)
    (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    InterpretsFieldTerms (K := K) F →
    (∀ Names : Type u, #Names < #K →
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
      ∀ a b : K, (∀ c : S.carrier .vf, rv d.ring (a - c.val) = rv d.ring (b - c.val)) →
        ∃ f : SortedIsomorphism d.structureOn d.structureOn,
          f.toEmbedding .vf a = b ∧
          (∀ x ∈ S.carrier .vf, f.toEmbedding .vf x = x) ∧
          ∀ t : RV0 d.ring, f.toEmbedding .rv t = t := by
  intro hF hSat
  apply immediate_automorphism_of_matching_translates_of_homogeneity d hInput hOM hQE hμ
    (Order.lt_succ μ) _ hL
  intro S hS e he
  exact d.exists_small_immediate_automorphism hInput hOM hQE hQEv F hμ hμK hL hF hSat
    S (Order.le_of_lt_succ hS) e he

/-- All points of a disc realize the same translated leading term about
each point outside the disc. -/
theorem rv_translate_constant_off_disc {K : Type*} [Field K] (O : ValuationSubring K)
    {a x y c : K} {r : O.ValueGroup} (hx : x ∈ openDisc O a r)
    (hy : y ∈ openDisc O a r) (hc : c ∉ openDisc O a r) :
    rv O (x - c) = rv O (y - c) := by
  rw [← openDisc_change_center O hy] at hx hc
  have hne : y - c ≠ 0 := sub_ne_zero.mpr (fun h => hc
    (h ▸ mem_openDisc_center O (zero_le.trans_lt (show O.valuation (x - y) < r from hx)).ne' y))
  apply (rv_eq_rv_iff_valuation O hne).mpr
  rw [sub_sub_sub_cancel_right]
  have hfar : r ≤ O.valuation (c - y) := le_of_not_gt hc
  rw [← neg_sub, O.valuation.map_neg] at hfar
  exact lt_of_lt_of_le hx hfar

end GeneralizedEuler.Section3
