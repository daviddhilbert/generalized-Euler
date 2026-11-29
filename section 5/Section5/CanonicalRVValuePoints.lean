module

public import Section5.CanonicalNamedDiscComparison
public import Section3.RVValuePoints
import all Section5.CanonicalPreparation
import all Section5.CanonicalSaturatedIntegration
import all Section2.SignedValue

/-! The RV assertion of Lemma 3.6 over a small base with nontrivial value
in a saturated canonical model. RV exchange and the identification of
definable closure with term closure come from Remark 2.27. The positive
residue line is large by saturation, so every signed-value fiber is
larger than the term closure of a small set. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
omit [T.IsUniversal] in
/-- In a κ-saturated canonical model the positive residue line has more
than μ elements whenever μ < κ. Saturation realizes a unit whose leading
term avoids the leading terms of the nonzero residues. -/
theorem positive_residue_card_of_saturation (d : CanonicalQEModel T Tv terms graph K)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    letI := residueLinearOrder d.ring d.convex
    μ < #(Ioi (0 : Residue d.ring)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := convexStructure d.ring L
  intro sat
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  classical
  let O := d.ring
  by_contra! small
  let Names := {q : Residue O // q ≠ 0}
  have hNames : #Names ≤ μ := by
    let split : Names → Ioi (0 : Residue O) ⊕ Ioi (0 : Residue O) := fun q =>
      if h : 0 < q.val then .inl ⟨q.val,h⟩
      else .inr ⟨-q.val,neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) q.property)⟩
    have inj : Function.Injective split := by
      intro p q h
      simp only [split] at h
      split_ifs at h with hp hq hq
      all_goals first
        | exact Subtype.ext (congrArg (fun w : Ioi (0 : Residue O) => w.val) (Sum.inl_injective h))
        | exact Subtype.ext (neg_inj.mp
            (congrArg (fun w : Ioi (0 : Residue O) => w.val) (Sum.inr_injective h)))
    calc #Names ≤ #(Ioi (0 : Residue O) ⊕ Ioi (0 : Residue O)) := mk_le_of_injective inj
      _ = #(Ioi (0 : Residue O)) + #(Ioi (0 : Residue O)) := by rw [mk_sum,lift_id]
      _ ≤ μ := add_le_of_le hμ small small
  have hsat := sat.realizesFieldTypes (hNames.trans_lt hκ)
  choose rep hrep using fun q : Names => rv_surjective O (residueRV O q.val)
  let J := convexLanguage L
  let F := terms.valued.toFieldTerms
  have hF : InterpretsFieldTerms (K := K) F := (d.orderedTerms.valued O).toInterpretsFieldTerms
  let x : J.Term (Names ⊕ Unit) := .var (.inr ())
  let avoid (q : Names) : J.Formula (Names ⊕ Unit) := (rvEqualFormula F x (.var (.inl q))).not
  let unit : J.Formula (Names ⊕ Unit) := residueNonzeroFormula F x
  have evalAvoid (q : Names) (b : K) :
      (avoid q).Realize (Sum.elim rep (fun _ => b)) ↔ rv O b ≠ residueRV O q.val := by
    simp only [avoid,Formula.realize_not,realize_rvEqualFormula O hF,x,Term.realize_var,
      Sum.elim_inl,Sum.elim_inr,hrep]
  have evalUnit (b : K) :
      unit.Realize (Sum.elim rep (fun _ => b)) ↔ unsignedValue O (rv O b) = 1 := by
    simp only [unit,realize_residueNonzeroFormula O hF,x,Term.realize_var,Sum.elim_inr]
  obtain ⟨b,hb⟩ := hsat rep (insert unit (range avoid)) (by
    intro U hU
    let pick (φ : J.Formula (Names ⊕ Unit)) : Residue O :=
      if h : φ ∈ range avoid then h.choose.val else 0
    have finite : (pick '' (U : Set (J.Formula (Names ⊕ Unit)))).Finite := U.finite_toSet.image pick
    obtain ⟨q,hq,hbad⟩ := ((Set.Ioi_infinite (0 : Residue O)).sdiff finite).nonempty
    obtain ⟨w,hw⟩ := rv_surjective O (residueRV O q)
    refine ⟨w,fun φ hφ => ?_⟩
    rcases mem_insert_iff.mp (hU hφ) with h | h
    · rw [h]
      apply (evalUnit w).mpr
      rw [hw]
      exact unsignedValue_residueRV_of_ne_zero O (ne_of_gt hq)
    · have spec : avoid h.choose = φ := h.choose_spec
      rw [← spec]
      apply (evalAvoid h.choose w).mpr
      rw [hw]
      intro e
      apply hbad
      refine ⟨φ,hφ,?_⟩
      simp only [pick,dite_eq_left h]
      exact (residueRV_injective O e).symm)
  have hunit := (evalUnit b).mp (hb unit (mem_insert _ _))
  have inRange : rv O b ∈ range (residueRV O) := by
    rw [range_residueRV]
    exact Or.inr hunit
  obtain ⟨q,hq⟩ := inRange
  have q0 : q ≠ 0 := by
    intro h
    rw [h,residueRV_zero] at hq
    rw [← hq,map_zero] at hunit
    exact zero_ne_one hunit
  exact (evalAvoid ⟨q,q0⟩ b).mp (hb _ (mem_insert_of_mem _ ⟨⟨q,q0⟩,rfl⟩)) hq.symm

set_option linter.style.haveILetI false in
private theorem card_rvClosure_le (d : CanonicalQEModel T Tv terms graph K)
    (hQE : EliminatesQuantifiers T) (residue : d.HasResidueRestrictions)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ R : Set (RV0 d.ring), #R ≤ μ → #(S.rvClosure R) ≤ μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S hS R hR
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ RVVariables R s
  have hW : #(TaggedVar W) ≤ μ := by
    let encode : TaggedVar W → TaggedVar (fun s => (S.carrier s : Type u)) ⊕ R
      | ⟨s,.inl x⟩ => .inl ⟨s,x⟩
      | ⟨.rv,.inr x⟩ => .inr x
      | ⟨.vf,.inr x⟩ => x.elim
    have inj : Function.Injective encode := by
      rintro ⟨(_ | _),(x | x)⟩ ⟨(_ | _),(y | y)⟩ h <;> simp_all [encode] <;> first | exact x.elim | exact y.elim
    calc #(TaggedVar W) ≤ #(TaggedVar (fun s => (S.carrier s : Type u)) ⊕ R) := mk_le_of_injective inj
      _ = _ := by rw [mk_sum,lift_id,lift_id]
      _ ≤ μ := add_le_of_le hμ hS hR
  have small := small_sorted_base_of_field_generators d hQE residue hμ hL hW (S.rvNames R)
  change #((S.adjoinRV R).carrier .rv) ≤ μ
  exact (Cardinal.mk_le_of_injective (f := fun x : (S.adjoinRV R).carrier .rv => (⟨TCsort.rv,x⟩ :
    TaggedVar (fun s => ((S.adjoinRV R).carrier s : Type u))))
    (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)).trans small

set_option linter.style.haveILetI false in
/-- The RV assertion of Lemma 3.6 over the original small base with a
nontrivial value. For every choice of RV representatives of the signed
values the point is definable over the base and those representatives;
then it already lies in the base, that is, it is definable over the
base, which is definably closed in RV (Remark 2.27). -/
theorem canonical_rv_point_over_signed_values_of_saturation {G : ℕ → Type u}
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
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
    ∀ {n : ℕ} (γ : Fin n → SignedValueGroup d.ring) (x : RV0 d.ring),
      (∀ z : Fin n → RV0 d.ring, (∀ i, signedValue d.ring d.convex (z i) = γ i) →
        SortedDefinableOver d.structureOn (S.adjoinRV (range z)).carrier
          {v : ∀ s, RVVariables Unit s → CanonicalSort d.ring s | v .rv () = x}) →
      x ∈ S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  classical
  intro sat S hS val n γ x named
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex d.rvPowers.pow
    terms d.orderedTerms terms.minusOne d.orderedTerms.realize_minusOne I Tv U hQEv axioms models
  letI : Residue d.ring ⊨ T := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.residueModel
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  obtain ⟨pow, powContinuous⟩ := powers K d.orderedTerms d.models
  have continuousPowers (e : E) : Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
    have eq (x : PositiveField K) : (d.powers.pow e x : K) = pow.pow e x := by
      let a : Fin 2 → K := ![x.val, (pow.pow e x : K)]
      have h := (d.powers.defines e a).mp ((pow.defines e a).mpr (totalFieldPower_positive _ x))
      exact (totalFieldPower_positive _ x).symm.trans h
    rw [funext eq]
    exact powContinuous e
  have neg : rv d.ring (-1) ∈ S.carrier .rv := by
    let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    have mem : (-1 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure terms d.orderedTerms D _).mp (neg_mem (one_mem _))
    rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
    exact S.rvMap_mem mem
  obtain ⟨ex, closed⟩ := d.rvClosure_pregeometry hOM hQE hd adjunction Tc hQEs models
    (fun C gen ⟨t, ht, hn, hv⟩ => proper C gen ⟨⟨t, ht⟩, hn, hv⟩)
    (d.residueOrderedTerms hd) continuousPowers (exchange (Residue d.ring)) S neg
    (val.elim fun t ht => ⟨t.val, t.property, ht⟩)
  letI := residueLinearOrder d.ring d.convex
  have big := positive_residue_card_of_saturation d hμ hκ sat
  choose g hg using fun i => signedValueUnit_surjective d.ring d.convex (γ i)
  have fiber (i : Fin n) : {z : RV0 d.ring | signedValue d.ring d.convex z = γ i} =
      {z : RV0 d.ring | signedValue d.ring d.convex z = signedValue d.ring d.convex (g i : RV0 d.ring)} := by
    ext z
    change _ = _ ↔ _ = _
    rw [signedValue, WithZero.map'_coe, hg i]
  have inClosure : x ∈ S.rvClosure ∅ := by
    apply remove_large_fiber_parameters (fun B => S.rvClosure B) hμ
      (card_rvClosure_le d hQE residue hμ hL S hS) ex
      (fun i => {z : RV0 d.ring | signedValue d.ring d.convex z = γ i})
      (fun i => fiber i ▸ big.trans_le (signedValue_fiber_card d.ring d.convex (g i)))
      ∅ (by simp) x
    intro z hz
    rw [empty_union]
    exact closed (range z) x (named z hz)
  exact SortedSubstructure.adjoinRV_le (fun _ => Subset.rfl) (empty_subset _) .rv inClosure

set_option linter.style.haveILetI false in
/-- Lemma 3.6, RV assertion, in the form of the paper: if a leading term
`x` is definable over the base and the signed values `γ`, by one formula
in RV representatives of `γ` that works for every choice of those
representatives, then `x` lies in the base. -/
theorem canonical_rv_point_over_signed_value_parameters_of_saturation {G : ℕ → Type u}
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
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
    ∀ {n : ℕ} (γ : Fin n → SignedValueGroup d.ring) (x : RV0 d.ring),
      (∃ φ : SortedFormula L E (fun s => (S.carrier s : Type u) ⊕ RVVariables (Fin n ⊕ Unit) s),
        ∀ z : Fin n → RV0 d.ring, (∀ i, signedValue d.ring d.convex (z i) = γ i) →
        ∀ y : RV0 d.ring, y = x ↔ φ.realize d.structureOn
          (fun s => Sum.elim Subtype.val (rvTermAssignment (Sum.elim z (fun _ => y)) s))) →
      x ∈ S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat S hS val n γ x ⟨φ,hφ⟩
  apply canonical_rv_point_over_signed_values_of_saturation d hd hQE hQEv U axioms hOM presentation
    pair residueModel powers pullback wilkie exchange hμ hκ hL sat S hS val γ x
  intro z hz
  let B := (S.adjoinRV (range z)).carrier
  let rename (s : TCsort) : (S.carrier s : Type u) ⊕ RVVariables (Fin n ⊕ Unit) s →
      (B s : Type u) ⊕ RVVariables Unit s := fun
    | .inl b => .inl ⟨b.val,S.subset_adjoinRV _ s b.property⟩
    | .inr j => match s, j with
      | .rv, .inl i => .inl ⟨z i,S.subset_adjoinRV_rv _ (mem_range_self i)⟩
      | .rv, .inr u => .inr u
  refine ⟨φ.relabel rename,fun v => ?_⟩
  rw [SortedFormula.realize_relabel]
  show v .rv () = x ↔ _
  refine (hφ z hz (v .rv ())).trans ?_
  apply Iff.of_eq
  congr 1
  funext s j
  rcases j with b | j
  · rfl
  · cases s with
    | vf => exact j.elim
    | rv => rcases j with i | ⟨⟩ <;> rfl

set_option linter.style.haveILetI false in
/-- The RV assertion of Lemma 3.6 in the canonical saturated elementary
extension constructed in Section 2, in both forms: with arbitrary
representatives of the signed values, and with one formula uniform in
those representatives. -/
theorem canonical_elementary_extension_rv_points_over_signed_values {G : ℕ → Type u}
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
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v) ∧
      (letI := c.field
       letI := c.order
       letI := c.orderedRing
       letI := c.languageStructure
       letI := c.residueStructure
       ∀ (S : SortedSubstructure c.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
         (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1) →
       ∀ {n : ℕ} (γ : Fin n → SignedValueGroup c.ring) (x : RV0 c.ring),
         ((∀ z : Fin n → RV0 c.ring, (∀ i, signedValue c.ring c.convex (z i) = γ i) →
           SortedDefinableOver c.structureOn (S.adjoinRV (range z)).carrier
             {v : ∀ s, RVVariables Unit s → CanonicalSort c.ring s | v .rv () = x}) →
           x ∈ S.carrier .rv) ∧
         ((∃ φ : SortedFormula L E (fun s => (S.carrier s : Type u) ⊕ RVVariables (Fin n ⊕ Unit) s),
           ∀ z : Fin n → RV0 c.ring, (∀ i, signedValue c.ring c.convex (z i) = γ i) →
           ∀ y : RV0 c.ring, y = x ↔ φ.realize c.structureOn
             (fun s => Sum.elim Subtype.val (rvTermAssignment (Sum.elim z (fun _ => y)) s))) →
           x ∈ S.carrier .rv)) := by
  letI := d.field
  obtain ⟨N,c,e,hc,_,⟨sat,_⟩,elem⟩ := canonical_extension_with_valued_homogeneity
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange
  refine ⟨N,c,e,hc,elem,?_⟩
  intro S hS val n γ x
  exact ⟨canonical_rv_point_over_signed_values_of_saturation c hc hQE hQEv U axioms hOM presentation
      pair residueModel powers pullback wilkie exchange hμ (Order.lt_succ μ) hL sat S hS val γ x,
    canonical_rv_point_over_signed_value_parameters_of_saturation c hc hQE hQEv U axioms hOM
      presentation pair residueModel powers pullback wilkie exchange hμ (Order.lt_succ μ) hL sat
      S hS val γ x⟩

end GeneralizedEuler.Section5
