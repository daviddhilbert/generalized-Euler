module

public import Section5.TaggedStandardContractions
public import Section5.TwoHeadRefinements
public import Section5.TaggedHeadTranslations
public import Section5.IdentityOnHead

/-! Tagged translation heads and the class-level comparison.

A tagged head contraction whose preparation is a translation of the head
coordinate by a fixed-base definable function of the remaining field tuple
and the RV tags, followed by regularization, is the composite of the
relatively unary translation `TaggedHeadTranslations` and the regularizing
head `IdentityOnHead`. Two such steps on a family with two field coordinates
therefore form a `TwoHeadRefinement`, with the same terminal family. By
`TwoHeadRefinement.compare` its terminal graded class agrees with that of
every ordinary run up to the common-blowup congruence. This connects the
standard contractions of Definition 5.22 with tag-dependent foci to the
comparison of contraction runs used for the main theorem. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {n k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- A centripetal translation of the head coordinate by a fixed-base
definable function of the remaining field tuple and the RV tags. The fiber
condition depends only on the leading term after translation, and every
remaining field tuple has finitely many centers. -/
structure TaggedTranslationHead (A : RetainedFieldFamily 𝓜 S (n+1) k) where
  center : (Fin n → K) → (A.tags → RV0 O) → K
  centerDef : DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (MixedVariables n A.tags))
    (b : fieldAssignment 1 Z) => center (a .vf) (a .rv) = b .vf 0)
  finite : ∀ b, (Set.range (center b)).Finite
  stable : ∀ b t x y, rv O (x - center b t) = rv O (y - center b t) →
    ((x,b,t) ∈ A.verticalCarrier ↔ (y,b,t) ∈ A.verticalCarrier)

namespace TaggedTranslationHead

variable {S} {A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S (n+1) k}
  (H : TaggedTranslationHead S A)

/-- The tagged head contraction given by the translation. -/
@[expose] def toTagged (head : HeadPreparationHypotheses O hO power S) : TaggedHeadContractionData A :=
  .ofTranslation hO power S A head.fieldTerms head.minusOne head.minusOne_realizes head.fieldTerms_realize
    H.center H.centerDef H.finite H.stable

theorem toTagged_target_mem (head : HeadPreparationHypotheses O hO power S)
    (b : Fin n → K) (t : Unit ⊕ A.tags → RV0 O) :
    (b,t) ∈ (H.toTagged head).target.carrier ↔
      ∃ x, (x,b,t ∘ Sum.inr) ∈ A.verticalCarrier ∧ rv O (x - H.center b (t ∘ Sum.inr)) = t (.inl ()) :=
  TaggedHeadContractionData.ofTranslation_target_mem hO power S A head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize H.center H.centerDef H.finite H.stable b t

end TaggedTranslationHead

/-- Two tagged translation heads on a family with two field coordinates
form a two-head refinement with the same terminal family. Hence the terminal
graded class of this standard contraction agrees with the terminal graded
class of every ordinary run up to the common-blowup congruence. -/
theorem TaggedTranslationHead.refinement_commonBlowup
    (neg : rv O (-1) ∈ S.carrier .rv)
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (zero : S.carrier .vf) (hz : zero.val = 0)
    {A : RetainedFieldFamily 𝓜 S 2 k} (H₁ : TaggedTranslationHead S A)
    (H₂ : TaggedTranslationHead S (H₁.toTagged head).target)
    {U : RetainedFieldFamily 𝓜 S 0 (k+2)} (run : HeadContractionRun A U)
    {a b : ℕ} (iu : Fin a ≃ U.tags) (ix : Fin b ≃ (H₂.toTagged head).target.tags) :
    terminalCommonBlowup S neg U (H₂.toTagged head).target iu ix := by
  let F := head.fieldTerms
  let minusOne := head.minusOne
  let hm := head.minusOne_realizes
  let hF := head.fieldTerms_realize
  let X₁ := (H₁.toTagged head).target
  let X₂ := (H₂.toTagged head).target
  let P := A.taggedTranslatedHead O hO power S H₁.center F minusOne hm hF H₁.centerDef H₁.finite
  have vertP (x : K) (p : Fin 1 → K) (t : A.tags → RV0 O) :
      (x,p,t) ∈ P.verticalCarrier ↔ (x + H₁.center p t,p,t) ∈ A.verticalCarrier := Iff.rfl
  have back (x c : K) (p : Fin 1 → K) (q : A.tags → RV0 O) (h : (x,p,q) ∈ A.verticalCarrier) :
      (x - c + c,p,q) ∈ A.verticalCarrier := by
    rw [sub_add_cancel]
    exact h
  have same₁ : ∀ p x y t, rv O x = rv O y → ((x,p,t) ∈ P.verticalCarrier ↔ (y,p,t) ∈ P.verticalCarrier) := by
    intro p x y t e
    have e' : rv O (x + H₁.center p t - H₁.center p t) = rv O (y + H₁.center p t - H₁.center p t) := by
      rw [add_sub_cancel_right,add_sub_cancel_right,e]
    exact (vertP x p t).trans ((H₁.stable p t _ _ e').trans (vertP y p t).symm)
  let Hf := HeadContractionData.identityOnHead O hO power S P F minusOne hm hF zero hz same₁
  have carrier₁ : Hf.target.carrier = X₁.carrier := by
    ext ⟨p,t⟩
    refine (HeadContractionData.identityOnHead_target_mem O hO power S P F minusOne hm hF zero hz same₁ p t).trans
      (Iff.trans ?_ (H₁.toTagged_target_mem head p t).symm)
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x + H₁.center p (t ∘ Sum.inr),(vertP _ _ _).1 hx,
        (congrArg (rv O) (add_sub_cancel_right x _)).trans e⟩
    · rintro ⟨x,hx,e⟩
      exact ⟨x - H₁.center p (t ∘ Sum.inr),(vertP _ _ _).2 (back _ _ _ _ hx),e⟩
  have stable₂ : ∀ p t x y, rv O (x - H₂.center p t) = rv O (y - H₂.center p t) →
      ((x,p,t) ∈ Hf.target.verticalCarrier ↔ (y,p,t) ∈ Hf.target.verticalCarrier) := by
    intro p t x y e
    change (Fin.cons x p,t) ∈ Hf.target.carrier ↔ (Fin.cons y p,t) ∈ Hf.target.carrier
    rw [carrier₁]
    exact H₂.stable p t x y e
  let Q := Hf.target.taggedTranslatedHead O hO power S H₂.center F minusOne hm hF H₂.centerDef H₂.finite
  have vertQ (y : K) (p : Fin 0 → K) (t : Hf.target.tags → RV0 O) :
      (y,p,t) ∈ Q.verticalCarrier ↔ (y + H₂.center p t,p,t) ∈ Hf.target.verticalCarrier := Iff.rfl
  have same₂ : ∀ p x y t, rv O x = rv O y → ((x,p,t) ∈ Q.verticalCarrier ↔ (y,p,t) ∈ Q.verticalCarrier) := by
    intro p x y t e
    have e' : rv O (x + H₂.center p t - H₂.center p t) = rv O (y + H₂.center p t - H₂.center p t) := by
      rw [add_sub_cancel_right,add_sub_cancel_right,e]
    exact (vertQ x p t).trans ((stable₂ p t _ _ e').trans (vertQ y p t).symm)
  let Hs := HeadContractionData.identityOnHead O hO power S Q F minusOne hm hF zero hz same₂
  let : Finite Hs.target.tags := Hs.target.finiteTags
  have firstEval := A.taggedTranslatedHead_iso_apply O hO power S H₁.center F minusOne hm hF
    H₁.centerDef H₁.finite
  have secondEval := Hf.target.taggedTranslatedHead_iso_apply O hO power S H₂.center F minusOne hm hF
    H₂.centerDef H₂.finite
  let R : TwoHeadRefinement A :=
    { positioned := P
      first := Hf
      centered := Q
      second := Hs
      firstIso := A.taggedTranslatedHead_iso O hO power S H₁.center F minusOne hm hF H₁.centerDef H₁.finite
      firstTail := fun x => congrArg (fun y => y .vf ∘ Fin.succ) (firstEval x)
      firstSelected := fun x => congrArg (fun y => y .rv ∘ A.select) (firstEval x)
      secondIso := Hf.target.taggedTranslatedHead_iso O hO power S H₂.center F minusOne hm hF
        H₂.centerDef H₂.finite
      secondSelected := fun x => congrArg (fun y => y .rv ∘ Hf.target.select) (secondEval x)
      arity := Nat.card Hs.target.tags
      enumerate := (Finite.equivFin _).symm }
  have cmp := R.compare S neg hyp head run iu
  have back₂ (y c : K) (p : Fin 0 → K) (q : Hf.target.tags → RV0 O) (h : (y,p,q) ∈ X₁.verticalCarrier) :
      (y - c + c,p,q) ∈ Hf.target.verticalCarrier := by
    change (Fin.cons (y - c + c) p,q) ∈ Hf.target.carrier
    rw [carrier₁,sub_add_cancel]
    exact h
  have fwd₂ (y : K) (p : Fin 0 → K) (q : Hf.target.tags → RV0 O) (h : (y,p,q) ∈ Hf.target.verticalCarrier) :
      (y,p,q) ∈ X₁.verticalCarrier := by
    change (Fin.cons y p,q) ∈ Hf.target.carrier at h
    rw [carrier₁] at h
    exact h
  have carrier₂ : Hs.target.carrier = X₂.carrier := by
    ext ⟨p,t⟩
    refine (HeadContractionData.identityOnHead_target_mem O hO power S Q F minusOne hm hF zero hz same₂ p t).trans
      (Iff.trans ?_ (H₂.toTagged_target_mem head p t).symm)
    constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨y + H₂.center p (t ∘ Sum.inr),fwd₂ _ _ _ ((vertQ _ _ _).1 hy),
        (congrArg (rv O) (add_sub_cancel_right y _)).trans e⟩
    · rintro ⟨y,hy,e⟩
      exact ⟨y - H₂.center p (t ∘ Sum.inr),(vertQ _ _ _).2 (back₂ _ _ _ _ hy),e⟩
  have e₁ : Hs.target.terminalGradedClass R.enumerate (baseRVZero S) rfl =
      Hs.target.terminalGradedClass ix (baseRVZero S) rfl :=
    Hs.target.terminalGradedClass_reindex _ _ _ _
  have e₂ : Hs.target.terminalGradedClass ix (baseRVZero S) rfl =
      X₂.terminalGradedClass ix (baseRVZero S) rfl := by
    apply Hs.target.terminalGradedClass_congr X₂ ix ix (baseRVZero S) rfl
    · ext s
      change (Fin.elim0,s ∘ ix.symm) ∈ Hs.target.carrier ↔ (Fin.elim0,s ∘ ix.symm) ∈ X₂.carrier
      rw [carrier₂]
      exact Iff.rfl
    · rfl
  unfold terminalCommonBlowup at cmp ⊢
  rw [← e₂,← e₁]
  exact cmp

end GeneralizedEuler.Section5
