module

public import Section5.TaggedStandardHeadDegree
public import Section5.TaggedCenterGraphs
public import Section5.TranslationHeadContractions
public import Section5.FieldwiseContractionInduction
public import Section5.RelativelyUnaryContractions
public import Section5.SameOrderContractions
public import Section5.StandardOrderComparison
public import Section5.ContractionValues
public import Section5.FixedBaseContractionInvariance

/-! **Lemmas 5.34 and 5.36–5.38 for standard contractions whose foci depend
on the RV tags** (Definition 5.22 as `TaggedHeadContractionRun`).

A tagged head step `H` on a family `A` is compared with an ordinary step on
the same family as follows. The lift of `H` (`TaggedHeadContractionData.lifted`)
is the image of `A` under a fixed-base definable bijection that is
relatively unary in the head coordinate and keeps the old head start
(`exists_liftIso`). On the lifted family the head coordinate already ranges
over full leading-term fibers, so the plain regularization
(`TaggedHeadContractionData.liftedHead`, an ordinary step) recovers the target
of `H` up to a duplicated leading term (`liftedHead_fieldwise`). The
relatively unary comparison of ordinary steps (Corollary 5.37) then compares
the target of `H` with the target of any ordinary step on `A`
(`tagged_ordinary_headTarget_fieldwise`).

Carrying this through the runs gives, with tag-dependent foci on both sides:

* Lemma 5.36: `tagged_fieldwise_contraction_runs_common_blowup` and, for
  outputs in a common order, `tagged_same_order_outputs_commonBlowup`;
* Corollary 5.37: `tagged_relativelyUnary_contraction_runs_commonBlowup` and,
  for arbitrary orders at the two ends, `tagged_relativelyUnary_outputs_of_arbitrary_orders`;
* Lemma 5.38, extended to any two orders: `tagged_standard_output_order_independent`;
* Lemma 5.34 with one field coordinate and any head start:
  `tagged_unary_head_terminal_classes_common_blowup_of_iso`; and for any
  number of field coordinates, for definably bijective sets with finite RV
  fibers in standard contractions of any orders:
  `tagged_standard_contractions_commonBlowup_of_iso`.

`contractionValue_of_tagged_run` identifies the value of a family modulo
common blowups with the terminal class of any tagged run. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

section Restriction

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}

/-- Restricting the tags along a map that is injective on the terminal
labels and keeps the values of the selected coordinates preserves the
terminal graded class. -/
theorem RetainedFieldFamily.terminalGradedClass_of_tag_restriction {k a b : ℕ}
    (B C : RetainedFieldFamily M S 0 k) (ι : B.tags → C.tags)
    (idxB : Fin b ≃ B.tags) (idxC : Fin a ≃ C.tags)
    (restrict : ∀ t : C.tags → RV0 O, (Fin.elim0,t) ∈ C.carrier → (Fin.elim0,t ∘ ι) ∈ B.carrier)
    (extend : ∀ u : B.tags → RV0 O, (Fin.elim0,u) ∈ B.carrier →
      ∃ t, (Fin.elim0,t) ∈ C.carrier ∧ t ∘ ι = u)
    (inj : ∀ t t' : C.tags → RV0 O, (Fin.elim0,t) ∈ C.carrier → (Fin.elim0,t') ∈ C.carrier →
      t ∘ ι = t' ∘ ι → t = t')
    (selected : ∀ t : C.tags → RV0 O, (Fin.elim0,t) ∈ C.carrier →
      ∀ i, t (C.select i) = t (ι (B.select i)))
    (zero : S.carrier .rv) (hz : zero.val = M.funMap .rvZero (fun j => j.elim0)) :
    C.terminalGradedClass idxC zero hz = B.terminalGradedClass idxB zero hz := by
  classical
  let R (s : Fin a → RV0 O) (s' : Fin b → RV0 O) : Prop :=
    (Fin.elim0,s ∘ idxC.symm) ∈ C.carrier ∧ s' ∘ idxB.symm = s ∘ idxC.symm ∘ ι
  have defR : SortedDefinableOver M S.carrier
      {w : SortedAssignment (CanonicalSort O) (RVVariables (Fin a ⊕ Fin b)) |
        R (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)} := by
    let take : (s : TCsort) → MixedVariables 0 C.tags s → RVVariables (Fin a ⊕ Fin b) s
      | .vf => Fin.elim0
      | .rv => Sum.inl ∘ idxC.symm
    have mem := C.definable.pullback_relabel take
    letI := B.finiteTags
    have eqs := SortedDefinableOver.iInter (fun i : B.tags =>
      SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier)
        (Var := RVVariables (Fin a ⊕ Fin b)) .rv (Sum.inr (idxB.symm i)) (Sum.inl (idxC.symm (ι i))))
    convert mem.inter eqs using 1
    ext w
    have v : w .vf ∘ take .vf = (Fin.elim0 : Fin 0 → K) := Subsingleton.elim _ _
    rw [Set.mem_inter_iff,Set.mem_iInter]
    change ((Fin.elim0,(w .rv ∘ Sum.inl) ∘ idxC.symm) ∈ C.carrier ∧
        (w .rv ∘ Sum.inr) ∘ idxB.symm = (w .rv ∘ Sum.inl) ∘ idxC.symm ∘ ι) ↔
      ((w .vf ∘ take .vf,w .rv ∘ take .rv) ∈ C.carrier ∧
        ∀ i, w .rv (Sum.inr (idxB.symm i)) = w .rv (Sum.inl (idxC.symm (ι i))))
    rw [v]
    exact and_congr Iff.rfl ⟨fun h i => congrFun h i,fun h => funext h⟩
  refine C.terminalGradedClass_of_label_relation B idxC idxB R defR (fun _ _ h => h.1) ?_ ?_ ?_ ?_ ?_
    (Equiv.refl _) zero hz ?_
  · intro s s' h
    change (Fin.elim0,s' ∘ idxB.symm) ∈ B.carrier
    rw [h.2]
    exact restrict _ h.1
  · intro s hs
    refine ⟨(s ∘ idxC.symm ∘ ι) ∘ idxB,hs,?_⟩
    funext i
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  · intro s' hs'
    obtain ⟨t,ht,e⟩ := extend (s' ∘ idxB.symm) hs'
    have back : (t ∘ idxC) ∘ idxC.symm = t := by
      funext i
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
    refine ⟨t ∘ idxC,?_,?_⟩
    · change (Fin.elim0,(t ∘ idxC) ∘ idxC.symm) ∈ C.carrier
      rw [back]
      exact ht
    · change s' ∘ idxB.symm = ((t ∘ idxC) ∘ idxC.symm) ∘ ι
      rw [back,e]
  · intro s s₁ s₂ h₁ h₂
    have e : s₁ ∘ idxB.symm = s₂ ∘ idxB.symm := h₁.2.trans h₂.2.symm
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun e (idxB i)
  · intro s₁ s₂ s' h₁ h₂
    have e := inj _ _ h₁.1 h₂.1 (h₁.2.symm.trans h₂.2)
    funext i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun e (idxC i)
  · intro s s' h i
    have e : s (C.terminalSelect idxC i) = s' (B.terminalSelect idxB i) := by
      change (s ∘ idxC.symm) (C.select i) = (s' ∘ idxB.symm) (B.select i)
      rw [selected _ h.1 i,h.2]
      rfl
    rw [e]
    rfl

end Restriction

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
variable (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (neg : rv O (-1) ∈ S.carrier .rv)
  {n k l a b c d : ℕ}

local notation "Q" => (gradedBlowupCongruence O hO power S neg)

section Relations

variable {S neg}

theorem terminalCommonBlowup.trans {A B C : RetainedFieldFamily 𝓜 S 0 k}
    {ia : Fin a ≃ A.tags} {ib : Fin b ≃ B.tags} {ic : Fin c ≃ C.tags}
    (h : terminalCommonBlowup S neg A B ia ib) (g : terminalCommonBlowup S neg B C ib ic) :
    terminalCommonBlowup S neg A C ia ic :=
  (commonBlowup_equivalence (ElementaryClassStep O hO power S neg)
    (fun {_ _ _} => elementaryClassStep_diamond O hO power S neg)).trans h g

theorem terminalCommonBlowup.symm {A B : RetainedFieldFamily 𝓜 S 0 k}
    {ia : Fin a ≃ A.tags} {ib : Fin b ≃ B.tags}
    (h : terminalCommonBlowup S neg A B ia ib) : terminalCommonBlowup S neg B A ib ia :=
  (commonBlowup_equivalence (ElementaryClassStep O hO power S neg)
    (fun {_ _ _} => elementaryClassStep_diamond O hO power S neg)).symm h

theorem fieldwiseCommonBlowup.trans {A B C : RetainedFieldFamily 𝓜 S n k}
    {ia : Fin a ≃ A.tags} {ib : Fin b ≃ B.tags} {ic : Fin c ≃ C.tags}
    (h : fieldwiseCommonBlowup S neg A B ia ib) (g : fieldwiseCommonBlowup S neg B C ib ic) :
    fieldwiseCommonBlowup S neg A C ia ic :=
  fun p => terminalCommonBlowup.trans (h p) (g p)

theorem fieldwiseCommonBlowup.symm {A B : RetainedFieldFamily 𝓜 S n k}
    {ia : Fin a ≃ A.tags} {ib : Fin b ≃ B.tags}
    (h : fieldwiseCommonBlowup S neg A B ia ib) : fieldwiseCommonBlowup S neg B A ib ia :=
  fun p => terminalCommonBlowup.symm (h p)

theorem fieldwiseCommonBlowup.refl (A : RetainedFieldFamily 𝓜 S n k) (ia : Fin a ≃ A.tags) :
    fieldwiseCommonBlowup S neg A A ia ia :=
  fun _ => ⟨_,0,0,rfl,rfl⟩

end Relations

/-- The zero center is definable from the field terms. -/
theorem zero_center_definable (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F) (n : ℕ) :
    DefinableRelation 𝓜 S.carrier (fun (a : fieldAssignment n Z) (b : fieldAssignment 1 Z) =>
      (fun _ : Fin n → K => (0 : K)) (a .vf) = b .vf 0) := by
  let W := SumVariables (MixedVariables n Empty) (MixedVariables 1 Empty)
  let x : SortedTerm L E (WithBase S.carrier W) .vf := .var (.inr (.inr 0))
  have h := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := W)
    .vf (.inr 0) (subVF F x x)
  unfold DefinableRelation
  convert h using 1
  ext w
  have eval : (subVF F x x).realize 𝓜 (fun s => Sum.elim Subtype.val (w s)) =
      w .vf (.inr 0) - w .vf (.inr 0) := by
    rw [eval_subVF O hO power F minusOne hm hF]
    rfl
  change (0 : K) = w .vf (.inr 0) ↔ w .vf (.inr 0) = (subVF F x x).realize 𝓜 (fun s => Sum.elim Subtype.val (w s))
  rw [eval,sub_self]
  exact eq_comm

namespace TaggedHeadContractionData

/-- The plain regularization of the lifted family, an ordinary head step. -/
@[expose] def liftedHead {A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S (n+1) k}
    (H : TaggedHeadContractionData A)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F) :
    HeadContractionData H.lifted :=
  HeadContractionData.ofTranslation O hO power S H.lifted F minusOne hm hF (fun _ => 0)
    (zero_center_definable S F minusOne hm hF n) (by
      intro b x y t h
      rw [sub_zero,sub_zero] at h
      change ((b,t) ∈ H.target.carrier ∧ rv O x = t (.inl (lastIndex H.length))) ↔
        ((b,t) ∈ H.target.carrier ∧ rv O y = t (.inl (lastIndex H.length)))
      rw [h])

theorem liftedHead_target_mem {A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S (n+1) k}
    (H : TaggedHeadContractionData A)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F) (b : Fin n → K)
    (t : (H.liftedHead S F minusOne hm hF).target.tags → RV0 O) :
    (b,t) ∈ (H.liftedHead S F minusOne hm hF).target.carrier ↔
      (b,t ∘ Sum.inr) ∈ H.target.carrier ∧
        t (Sum.inl (lastIndex 0)) = t (Sum.inr (Sum.inl (lastIndex H.length))) := by
  change (∃ x, ((b,t ∘ Sum.inr) ∈ H.target.carrier ∧ rv O x = t (Sum.inr (Sum.inl (lastIndex H.length)))) ∧
    ULift.up (rv O (x - 0)) = ULift.up (t (Sum.inl (lastIndex 0)))) ↔ _
  constructor
  · rintro ⟨x,⟨hb,hx⟩,hl⟩
    rw [sub_zero] at hl
    exact ⟨hb,(congrArg ULift.down hl).symm.trans hx⟩
  · rintro ⟨hb,he⟩
    obtain ⟨x,hx⟩ := rv_surjective O (t (Sum.inl (lastIndex 0)))
    refine ⟨x,⟨hb,hx.trans he⟩,?_⟩
    rw [sub_zero,hx]

/-- The plain regularization of the lifted family recovers the target of
the tagged step, up to a duplicated leading term. -/
theorem liftedHead_fieldwise {A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S (n+1) k}
    (H : TaggedHeadContractionData A)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (idxJ : Fin a ≃ (H.liftedHead S F minusOne hm hF).target.tags)
    (idxH : Fin b ≃ H.target.tags) :
    fieldwiseCommonBlowup S neg (H.liftedHead S F minusOne hm hF).target H.target idxJ idxH := by
  intro p
  let J := H.liftedHead S F minusOne hm hF
  let T := (𝓜).termGenerated (namedTuple S p)
  have mem (t : J.target.tags → RV0 O) := H.liftedHead_target_mem S F minusOne hm hF (p .vf) t
  have eq : (J.target.atFieldTuple p).terminalGradedClass idxJ (baseRVZero T) rfl =
      (H.target.atFieldTuple p).terminalGradedClass idxH (baseRVZero T) rfl := by
    refine RetainedFieldFamily.terminalGradedClass_of_tag_restriction (H.target.atFieldTuple p)
      (J.target.atFieldTuple p) Sum.inr idxH idxJ ?_ ?_ ?_ ?_ (baseRVZero T) rfl
    · intro t ht
      exact ((mem t).1 ht).1
    · intro u hu
      refine ⟨Sum.elim (fun _ => u (Sum.inl (lastIndex H.length))) u,(mem _).2 ⟨hu,rfl⟩,rfl⟩
    · intro t t' ht ht' e
      funext i
      rcases i with i | i
      · exact ((mem t).1 ht).2.trans ((congrFun e _).trans ((mem t').1 ht').2.symm)
      · exact congrFun e i
    · intro t ht i
      change t (J.target.select i) = t (Sum.inr (H.target.select i))
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [J.target_select_last,H.target_select_last]
        exact ((mem t).1 ht).2
      · rw [J.target_select_castSucc,H.target_select_castSucc]
        rfl
  exact ⟨_,0,0,eq,rfl⟩

end TaggedHeadContractionData

/-- **Comparison of a tagged and an ordinary head step on the same family.**
The targets have pointwise common blowups over every remaining field tuple. -/
theorem tagged_ordinary_headTarget_fieldwise
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A : RetainedFieldFamily 𝓜 S (n+1) k} (H : TaggedHeadContractionData A) (G : HeadContractionData A)
    (idxH : Fin a ≃ H.target.tags) (idxG : Fin b ≃ G.target.tags) :
    fieldwiseCommonBlowup S neg H.target G.target idxH idxG := by
  obtain ⟨f,hf⟩ := H.exists_liftIso
  let J := H.liftedHead S head.fieldTerms head.minusOne head.minusOne_realizes head.fieldTerms_realize
  let : Finite J.target.tags := J.target.finiteTags
  let idxJ : Fin (Nat.card J.target.tags) ≃ J.target.tags := (Finite.equivFin _).symm
  have fixTail (x : {a : SortedAssignment Z (MixedVariables (n+1) A.tags) | mixedTuple a ∈ A.carrier}) :
      (f.equiv x).val .vf ∘ Fin.succ = x.val .vf ∘ Fin.succ :=
    congrArg (fun q => q.1 ∘ Fin.succ) (hf x)
  have fixSelected (x : {a : SortedAssignment Z (MixedVariables (n+1) A.tags) | mixedTuple a ∈ A.carrier}) :
      (f.equiv x).val .rv ∘ H.lifted.select = x.val .rv ∘ A.select :=
    congrArg (fun q => q.2 ∘ Sum.inr ∘ A.select) (hf x)
  have one := relativelyUnary_headTarget_commonBlowup S neg hyp G J idxG idxJ f fixTail fixSelected
  have two := H.liftedHead_fieldwise S neg head.fieldTerms head.minusOne head.minusOne_realizes
    head.fieldTerms_realize idxJ idxH
  exact (one.trans two).symm

private theorem ordinary_head_exists (head : HeadPreparationHypotheses O hO power S)
    (A : RetainedFieldFamily 𝓜 S (n+1) k) : Nonempty (HeadContractionData A) :=
  head_contraction_data_exists hO power S head.minusOne head.minusOne_realizes head.fieldTerms
    head.fieldTerms_realize A (head.saturated n A.tags A.finiteTags) (head.immediate n)

/-- **The head step of Lemma 5.36 with tag-dependent foci.** Pointwise
common blowups of two families pass to the targets of arbitrary tagged
head steps. -/
theorem tagged_headTarget_fieldwiseCommonBlowup
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A B : RetainedFieldFamily 𝓜 S (n+1) k} {idxA : Fin a ≃ A.tags} {idxB : Fin b ≃ B.tags}
    (H : TaggedHeadContractionData A) (J : TaggedHeadContractionData B)
    (idxH : Fin c ≃ H.target.tags) (idxJ : Fin d ≃ J.target.tags)
    (common : fieldwiseCommonBlowup S neg A B idxA idxB) :
    fieldwiseCommonBlowup S neg H.target J.target idxH idxJ := by
  obtain ⟨G⟩ := ordinary_head_exists S head A
  obtain ⟨G'⟩ := ordinary_head_exists S head B
  let : Finite G.target.tags := G.target.finiteTags
  let : Finite G'.target.tags := G'.target.finiteTags
  let ig : Fin (Nat.card G.target.tags) ≃ G.target.tags := (Finite.equivFin _).symm
  let ig' : Fin (Nat.card G'.target.tags) ≃ G'.target.tags := (Finite.equivFin _).symm
  have x := tagged_ordinary_headTarget_fieldwise S neg hyp head H G idxH ig
  have y := headTarget_fieldwiseCommonBlowup S neg hyp G G' ig ig' common
  have z := tagged_ordinary_headTarget_fieldwise S neg hyp head J G' idxJ ig'
  exact x.trans (y.trans z.symm)

set_option maxHeartbeats 900000 in
/-- **Lemma 5.36 for standard contractions with tag-dependent foci.** If two
families with the same field coordinates have pointwise common blowups,
then any two tagged contraction runs of them in the same order have common
blowups of their terminal classes. The head start is arbitrary. -/
theorem tagged_fieldwise_contraction_runs_common_blowup
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A B : RetainedFieldFamily 𝓜 S n k} {U V : RetainedFieldFamily 𝓜 S 0 l}
    (runA : TaggedHeadContractionRun A U) (runB : TaggedHeadContractionRun B V)
    (idxA : Fin a ≃ A.tags) (idxB : Fin b ≃ B.tags)
    (idxU : Fin c ≃ U.tags) (idxV : Fin d ≃ V.tags)
    (common : fieldwiseCommonBlowup S neg A B idxA idxB) :
    terminalCommonBlowup S neg U V idxU idxV := by
  induction runA generalizing a b with
  | done =>
    cases runB
    exact terminalCommonBlowup_reindex S neg idxA idxB idxU idxV (terminalCommonBlowup_of_fieldwise_zero S neg common)
  | next H rest ih =>
    cases runB with
    | next J rest' =>
      let := H.target.finiteTags
      let := J.target.finiteTags
      let fy := Fintype.ofFinite H.target.tags
      let fz := Fintype.ofFinite J.target.tags
      let idxH := (@Fintype.equivFin H.target.tags fy).symm
      let idxJ := (@Fintype.equivFin J.target.tags fz).symm
      have step := tagged_headTarget_fieldwiseCommonBlowup S neg hyp head H J idxH idxJ common
      exact ih rest' idxH idxJ idxU idxV step

/-- **A tagged run and an ordinary run of the same family have common
blowups of their terminal classes.** -/
theorem tagged_ordinary_runs_commonBlowup
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A : RetainedFieldFamily 𝓜 S n k} {U V : RetainedFieldFamily 𝓜 S 0 l}
    (runU : TaggedHeadContractionRun A U) (runV : HeadContractionRun A V)
    (idxU : Fin c ≃ U.tags) (idxV : Fin d ≃ V.tags) :
    terminalCommonBlowup S neg U V idxU idxV := by
  let : Finite A.tags := A.finiteTags
  let ia : Fin (Nat.card A.tags) ≃ A.tags := (Finite.equivFin _).symm
  exact tagged_fieldwise_contraction_runs_common_blowup S neg hyp head runU runV.toTagged ia ia idxU idxV
    (fieldwiseCommonBlowup.refl A ia)

/-- **The head step of Corollary 5.37 with tag-dependent foci.** A relatively
unary bijection in the head coordinate that keeps the old head start gives
pointwise common blowups of the targets of arbitrary tagged head steps. -/
theorem tagged_relativelyUnary_headTarget_commonBlowup
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A B : RetainedFieldFamily 𝓜 S (n+1) k} (H : TaggedHeadContractionData A) (J : TaggedHeadContractionData B)
    (idxH : Fin a ≃ H.target.tags) (idxJ : Fin b ≃ J.target.tags)
    (f : MixedGraphIso 𝓜 S
      {x : SortedAssignment Z (MixedVariables (n+1) A.tags) | mixedTuple x ∈ A.carrier}
      {y : SortedAssignment Z (MixedVariables (n+1) B.tags) | mixedTuple y ∈ B.carrier})
    (fixTail : ∀ x, (f.equiv x).val .vf ∘ Fin.succ = x.val .vf ∘ Fin.succ)
    (fixSelected : ∀ x, (f.equiv x).val .rv ∘ B.select = x.val .rv ∘ A.select) :
    fieldwiseCommonBlowup S neg H.target J.target idxH idxJ := by
  obtain ⟨G⟩ := ordinary_head_exists S head A
  obtain ⟨G'⟩ := ordinary_head_exists S head B
  let : Finite G.target.tags := G.target.finiteTags
  let : Finite G'.target.tags := G'.target.finiteTags
  let ig : Fin (Nat.card G.target.tags) ≃ G.target.tags := (Finite.equivFin _).symm
  let ig' : Fin (Nat.card G'.target.tags) ≃ G'.target.tags := (Finite.equivFin _).symm
  have x := tagged_ordinary_headTarget_fieldwise S neg hyp head H G idxH ig
  have y := relativelyUnary_headTarget_commonBlowup S neg hyp G G' ig ig' f fixTail fixSelected
  have z := tagged_ordinary_headTarget_fieldwise S neg hyp head J G' idxJ ig'
  exact x.trans (y.trans z.symm)

/-- **Corollary 5.37 for standard contractions with tag-dependent foci.**
Contract the coordinate moved by a relatively unary bijection first, by
arbitrary tagged head steps, and continue by arbitrary tagged runs in the
same order. The terminal classes have common blowups. -/
theorem tagged_relativelyUnary_contraction_runs_commonBlowup
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A B : RetainedFieldFamily 𝓜 S (n+1) k} (H : TaggedHeadContractionData A) (J : TaggedHeadContractionData B)
    (idxH : Fin a ≃ H.target.tags) (idxJ : Fin b ≃ J.target.tags)
    {U V : RetainedFieldFamily 𝓜 S 0 l}
    (runH : TaggedHeadContractionRun H.target U) (runJ : TaggedHeadContractionRun J.target V)
    (idxU : Fin c ≃ U.tags) (idxV : Fin d ≃ V.tags)
    (f : MixedGraphIso 𝓜 S
      {x : SortedAssignment Z (MixedVariables (n+1) A.tags) | mixedTuple x ∈ A.carrier}
      {y : SortedAssignment Z (MixedVariables (n+1) B.tags) | mixedTuple y ∈ B.carrier})
    (fixTail : ∀ x, (f.equiv x).val .vf ∘ Fin.succ = x.val .vf ∘ Fin.succ)
    (fixSelected : ∀ x, (f.equiv x).val .rv ∘ B.select = x.val .rv ∘ A.select) :
    terminalCommonBlowup S neg U V idxU idxV :=
  tagged_fieldwise_contraction_runs_common_blowup S neg hyp head runH runJ idxH idxJ idxU idxV
    (tagged_relativelyUnary_headTarget_commonBlowup S neg hyp head H J idxH idxJ f fixTail fixSelected)

/-- **Lemma 5.34 with tag-dependent foci, one field coordinate and any head
start.** Tagged unary contractions of two families that are definably
bijective by a map keeping the old head start have common blowups of their
terminal classes. -/
theorem tagged_unary_head_terminal_classes_common_blowup_of_iso
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A B : RetainedFieldFamily 𝓜 S 1 k}
    (H : TaggedHeadContractionData (n := 0) A) (J : TaggedHeadContractionData (n := 0) B)
    (tagsH : Fin a ≃ H.target.tags) (tagsJ : Fin b ≃ J.target.tags)
    (e : MixedGraphIso 𝓜 S
      {x : SortedAssignment Z (MixedVariables 1 A.tags) | mixedTuple x ∈ A.carrier}
      {y : SortedAssignment Z (MixedVariables 1 B.tags) | mixedTuple y ∈ B.carrier})
    (preserve : ∀ x, (e.equiv x).val .rv ∘ B.select = x.val .rv ∘ A.select) :
    terminalCommonBlowup S neg H.target J.target tagsH tagsJ :=
  terminalCommonBlowup_of_fieldwise_zero S neg
    (tagged_relativelyUnary_headTarget_commonBlowup S neg hyp head H J tagsH tagsJ e
      (fun _ => Subsingleton.elim _ _) preserve)

/-- **Lemma 5.36 for outputs in a common order.** Tagged standard
contractions of two families in the same order, with pointwise common
blowups of the families, have common blowups of their terminal classes. -/
theorem tagged_same_order_outputs_commonBlowup
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    {A B : RetainedFieldFamily 𝓜 S n k} (idxA : Fin a ≃ A.tags) (idxB : Fin b ≃ B.tags)
    {order : Equiv.Perm (Fin n)} (U : TaggedStandardHeadOutput A order) (V : TaggedStandardHeadOutput B order)
    (h : fieldwiseCommonBlowup S neg A B idxA idxB) :
    terminalCommonBlowup S neg U.terminal V.terminal U.tags V.tags :=
  tagged_fieldwise_contraction_runs_common_blowup S neg hyp head U.run V.run idxA idxB U.tags V.tags
    (fieldwiseCommonBlowup_permute S neg idxA idxB order h)

/-- **Lemma 5.38 for standard contractions with tag-dependent foci, extended
to any two orders.** Any two tagged standard contractions of a family, in
arbitrary orders, have common blowups of their terminal classes. -/
theorem tagged_standard_output_order_independent
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (pair : TwoCoordinateComparisonAtFieldBases S neg)
    {A : RetainedFieldFamily 𝓜 S n k} {p q : Equiv.Perm (Fin n)}
    (U : TaggedStandardHeadOutput A p) (V : TaggedStandardHeadOutput A q) :
    terminalCommonBlowup S neg U.terminal V.terminal U.tags V.tags := by
  obtain ⟨U'⟩ := standard_head_output_exists head A p
  obtain ⟨V'⟩ := standard_head_output_exists head A q
  have x := tagged_ordinary_runs_commonBlowup S neg hyp head U.run U'.run U.tags U'.tags
  have y := standard_output_order_independent S neg hyp head pair U' V'
  have z := tagged_ordinary_runs_commonBlowup S neg hyp head V.run V'.run V.tags V'.tags
  exact x.trans (y.trans z.symm)

/-- **Corollary 5.37 for tagged standard contractions in arbitrary orders at
the two ends.** -/
theorem tagged_relativelyUnary_outputs_of_arbitrary_orders
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (pair : TwoCoordinateComparisonAtFieldBases S neg)
    {A B : RetainedFieldFamily 𝓜 S (n+1) k}
    {p q : Equiv.Perm (Fin (n+1))} (U : TaggedStandardHeadOutput A p) (V : TaggedStandardHeadOutput B q)
    (f : MixedGraphIso 𝓜 S
      {x : SortedAssignment Z (MixedVariables (n+1) A.tags) | mixedTuple x ∈ A.carrier}
      {y : SortedAssignment Z (MixedVariables (n+1) B.tags) | mixedTuple y ∈ B.carrier})
    (i : Fin (n+1))
    (fixed : ∀ x j, j ≠ i → (f.equiv x).val .vf j = x.val .vf j)
    (keep : ∀ x, (f.equiv x).val .rv ∘ B.select = x.val .rv ∘ A.select) :
    terminalCommonBlowup S neg U.terminal V.terminal U.tags V.tags := by
  obtain ⟨U'⟩ := standard_head_output_exists head A p
  obtain ⟨V'⟩ := standard_head_output_exists head B q
  have x := tagged_ordinary_runs_commonBlowup S neg hyp head U.run U'.run U.tags U'.tags
  have y := relativelyUnary_outputs_of_arbitrary_orders S neg hyp head pair U' V' f i fixed keep
  have z := tagged_ordinary_runs_commonBlowup S neg hyp head V.run V'.run V.tags V'.tags
  exact x.trans (y.trans z.symm)

/-- The value of a family modulo common blowups is the terminal class of any
tagged contraction run of it. -/
theorem contractionValue_of_tagged_run
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (A : RetainedFieldFamily 𝓜 S n k) (B : RetainedFieldFamily 𝓜 S 0 l)
    (run : TaggedHeadContractionRun A B) (idx : Fin a ≃ B.tags) :
    contractionValue S neg head A = ((Q).mk') (B.terminalGradedClass idx (baseRVZero S) rfl) := by
  have count := run.selected_count
  subst l
  exact Quotient.sound (tagged_ordinary_runs_commonBlowup S neg hyp head run
    (chosenHeadOutput_run S head A) idx (chosenHeadOutput S head A).tags).symm

/-- The value of a family modulo common blowups is the terminal class of any
tagged standard contraction of it, in any order. -/
theorem TaggedStandardHeadOutput.contractionValue_eq
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (pair : TwoCoordinateComparisonAtFieldBases S neg)
    {A : RetainedFieldFamily 𝓜 S n k} {order : Equiv.Perm (Fin n)} (U : TaggedStandardHeadOutput A order) :
    contractionValue S neg head A = ((Q).mk') (U.terminal.terminalGradedClass U.tags (baseRVZero S) rfl) :=
  Quotient.sound (tagged_standard_output_order_independent S neg hyp head pair
    (TaggedStandardHeadOutput.ofStandard (chosenHeadOutput S head A)) U)

/-- **Lemma 5.34 for any number of field coordinates.** Let `A` and `B` be
definable sets with the same number of field coordinates, finitely many RV
coordinates and finite RV fibers, and let `f` be a definable bijection
between them (an isomorphism in `VF[d]`, for instance in `VF[1]`). Any two
standard contractions of `A` and `B` with head start zero, with foci that may
depend on the RV tags and in arbitrary orders, have common blowups of their
terminal classes. -/
theorem tagged_standard_contractions_commonBlowup_of_iso
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (pair : TwoCoordinateComparisonAtFieldBases S neg) (recovery : UnaryRecoveryHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (basePoint : S.carrier .vf)
    {I J : Type} [Finite I] [Finite J]
    {A : MixedCarrier Z (n+1) I} {B : MixedCarrier Z (n+1) J} (f : MixedGraphIso 𝓜 S A B)
    (da : SortedDefinableOver 𝓜 S.carrier A) (db : SortedDefinableOver 𝓜 S.carrier B)
    (fa : HasFiniteFieldFibers A) (fb : HasFiniteFieldFibers B)
    {p q : Equiv.Perm (Fin (n+1))}
    (U : TaggedStandardHeadOutput (RetainedFieldFamily.ofFiniteMixedCarrier A da fa) p)
    (V : TaggedStandardHeadOutput (RetainedFieldFamily.ofFiniteMixedCarrier B db fb) q) :
    terminalCommonBlowup S neg U.terminal V.terminal U.tags V.tags := by
  have e := mixedContractionValue_of_iso S neg hyp head pair recovery he small basePoint f da db fa fb
  unfold mixedContractionValue at e
  rw [U.contractionValue_eq S neg hyp head pair,V.contractionValue_eq S neg hyp head pair] at e
  exact Quotient.exact e

end GeneralizedEuler.Section5
