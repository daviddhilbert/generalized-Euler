module

public import Section4.FixedBaseFiberPartition
public import Section4.FixedBaseTupleReduction
public import Section2.RVMonomials
import all Section4.Objects
import all Section4.FixedBaseFiberPartition
import all Section4.FixedBaseTupleReduction
import all Section4.SignedRectangleFactors
import all Section2.RVSplitCoordinates

/-! Lemma 4.17 over a tuple `α` of signed values. The set `A ⊆ RV₀ᵏ × Γˡ`
is `α`-definable: its RV pullback is the common slice, at every `w ∈ α♯`,
of one family definable over the base. The pieces of the partition are
`α`-definable in the same sense, so `α` may lie outside the value group of
the base.

The proof follows the manuscript. By residue--value separation with value
factors definable over the base (stable embeddedness of the value group), a
`Γ`-fiber `A_x` is the slice at the signed values of `(w, x)` of one of
finitely many base-definable label sets. The finitely many signed value
tuples of the projection are named by their rank in the lexicographic
order, counted with a base-definable formula. A piece collects the tuples
of a fixed rank whose fiber is a fixed label set. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder

set_option backward.isDefEq.respectTransparency false

/-- A finite union of rectangles, listed. -/
theorem separatedSets_exists_fin {A B : Type*} {P : Set A → Prop} {Q : Set B → Prop}
    {D : Set (A × B)} (h : SeparatedSets P Q D) :
    ∃ (n : ℕ) (G : Fin n → Set A) (R : Fin n → Set B), (∀ m, P (G m)) ∧ D = ⋃ m, G m ×ˢ R m := by
  induction h with
  | empty => exact ⟨0,Fin.elim0,Fin.elim0,fun m => m.elim0,by simp⟩
  | @insert U V D hU _ _ ih =>
    obtain ⟨n,G,R,hG,rfl⟩ := ih
    refine ⟨n+1,Fin.cons U G,Fin.cons V R,fun m => Fin.cases hU hG m,?_⟩
    ext q
    simp only [Set.mem_union,Set.mem_iUnion,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]

variable {K : Type*} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "lab" => signedLabel O hO
local notation "sv" => signedValue O hO
local notation "code" => RVValueSection.valueCoordinate

/-- The nonzero tuples whose unsigned values lie in a given set. -/
@[expose] def nonzeroValuePullback {I : Type} (G : Set (I → O.ValueGroupˣ)) : Set (I → RV0 O) :=
  {z | (∀ i, z i ≠ 0) ∧ (fun i => code (z i)) ∈ G}

section Basic

private theorem zero_mem_base : (0 : RV0 O) ∈ S.carrier .rv :=
  S.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)

private theorem one_mem_base : (1 : RV0 O) ∈ S.carrier .rv :=
  S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)

private theorem isRVSet_coordinate_eq_base {I : Type} (a : I) (c : RV0 O) (hc : c ∈ S.carrier .rv) :
    isRVSet N S {z : I → RV0 O | z a = c} :=
  SortedDefinableOver.coordinate_eq_parameter (M := N) (A := S.carrier) (Var := RVVariables I) .rv a ⟨c,hc⟩

private theorem isRVSet_coordinate_eq {I : Type} (a b : I) : isRVSet N S {z : I → RV0 O | z a = z b} :=
  SortedDefinableOver.coordinate_eq (M := N) (A := S.carrier) (Var := RVVariables I) .rv a b

theorem isRVSet_signedValue_eq {I : Type} (a b : I) :
    isRVSet N S {z : I → RV0 O | sv (z a) = sv (z b)} := by
  let Var := fun s => (S.carrier s : Type _) ⊕ RVVariables I s
  let x : SortedTerm L E Var .rv := .var (.inr a)
  let y : SortedTerm L E Var .rv := .var (.inr b)
  refine ⟨rvSameSignedValueFormula x y,fun z => ?_⟩
  have h := realize_rvSameSignedValueFormula (L := L) O hO power x y (fun s => Sum.elim Subtype.val (z s))
  dsimp only at h
  exact h.symm

theorem isRVSet_signedValue_lt {I : Type} (a b : I) :
    isRVSet N S {z : I → RV0 O | (signedValueLinearOrder O hO).lt (sv (z a)) (sv (z b))} := by
  let Var := fun s => (S.carrier s : Type _) ⊕ RVVariables I s
  let x : SortedTerm L E Var .rv := .var (.inr a)
  let y : SortedTerm L E Var .rv := .var (.inr b)
  refine ⟨rvSignedValueLTFormula x y,fun z => ?_⟩
  have h := realize_rvSignedValueLTFormula (L := L) O hO power x y (fun s => Sum.elim Subtype.val (z s))
  dsimp only at h
  exact h.symm

theorem isRVSet_zero_lt_signedValue {I : Type} (a : I) :
    isRVSet N S {z : I → RV0 O | (signedValueLinearOrder O hO).lt (sv 0) (sv (z a))} := by
  let Var := fun s => (S.carrier s : Type _) ⊕ RVVariables I s
  let zero : SortedTerm L E Var .rv := rvZeroTerm
  let x : SortedTerm L E Var .rv := .var (.inr a)
  refine ⟨rvSignedValueLTFormula zero x,fun z => ?_⟩
  have h := realize_rvSignedValueLTFormula (L := L) O hO power zero x
    (fun s => Sum.elim Subtype.val (z s))
  have hz : zero.realize N (fun s => Sum.elim Subtype.val (z s)) = 0 :=
    realize_rvZeroTerm (L := L) O hO power _
  dsimp only at h
  rw [hz] at h
  exact h.symm

private theorem isRVSet_iInter_of_finite {I J : Type} [Finite J] {D : J → Set (I → RV0 O)}
    (hd : ∀ j, isRVSet N S (D j)) : isRVSet N S (⋂ j, D j) := by
  unfold isRVSet
  convert SortedDefinableOver.iInter hd using 1
  ext x
  simp

private theorem isRVSet_compl_of {I : Type} {A : Set (I → RV0 O)} (ha : isRVSet N S A) :
    isRVSet N S Aᶜ := ha.compl

private theorem isRVSet_union_of {I : Type} {A B : Set (I → RV0 O)} (ha : isRVSet N S A)
    (hb : isRVSet N S B) : isRVSet N S (A ∪ B) := ha.union hb

private theorem isRVSet_iff_of {I : Type} {A B : Set (I → RV0 O)} (ha : isRVSet N S A)
    (hb : isRVSet N S B) : isRVSet N S {x | x ∈ A ↔ x ∈ B} := by
  have h : isRVSet N S ((A ∩ B) ∪ (Aᶜ ∩ Bᶜ)) := (isRVSet_inter ha hb).union (isRVSet_inter ha.compl hb.compl)
  convert h using 1
  ext x
  change (_ ↔ _) ↔ (x ∈ A ∧ x ∈ B) ∨ (x ∉ A ∧ x ∉ B)
  tauto

end Basic

section Labels

omit [L.Structure K] [L.Structure (Residue O)]

theorem valueCoordinate_one_rv : code (1 : RV0 O) = 1 :=
  Units.ext (by rw [RVValueSection.coe_valueCoordinate ((isPositiveRV_one O).ne_zero O), map_one, Units.val_one])

theorem valueCoordinate_eq_of_signedValue_eq {t t' : RV0 O} (h : sv t = sv t') : code t = code t' := by
  rw [valueCoordinate_eq_signedLabel O hO t,valueCoordinate_eq_signedLabel O hO t']
  unfold signedLabel
  rw [h]

/-- The sign of a nonzero leading term is read from the signed value order. -/
theorem signedLabel_sign_eq_one_iff {t : RV0 O} (ht : t ≠ 0) :
    (lab t).1 = 1 ↔ (signedValueLinearOrder O hO).lt (sv 0) (sv t) := by
  let := rvLinearOrder O hO
  rw [signedLabel_pos O hO ht,isPositiveRV_iff_pos O hO,signedValue_lt_iff O hO]
  have hne : sv 0 ≠ sv t := by
    rw [map_zero]
    exact ((map_ne_zero _).mpr ht).symm
  exact ⟨fun h => ⟨h.le,hne⟩,fun h => lt_of_le_of_ne h.1 (fun e => ht e.symm)⟩

end Labels

section Pullbacks

/-- The full pullback of a value set, with the dummy value one at zero. -/
theorem isRVSet_valueCoordinates_mem {I : Type} [Finite I] {G : Set (I → O.ValueGroupˣ)}
    (hG : isRVSet N S (nonzeroValuePullback O G)) :
    isRVSet N S {z : I → RV0 O | (fun i => code (z i)) ∈ G} := by
  classical
  let R : Set (I ⊕ I → RV0 O) := {v | ∀ i, (v (.inl i) = 0 ∧ v (.inr i) = 1) ∨
    (v (.inl i) ≠ 0 ∧ v (.inr i) = v (.inl i))}
  have hR : isRVSet N S R := by
    have z0 (i : I) := isRVSet_coordinate_eq_base O hO power S (Sum.inl i : I ⊕ I) 0 (zero_mem_base O hO power S)
    have o1 (i : I) := isRVSet_coordinate_eq_base O hO power S (Sum.inr i : I ⊕ I) 1 (one_mem_base O hO power S)
    have eq (i : I) := isRVSet_coordinate_eq O hO power S (Sum.inr i : I ⊕ I) (Sum.inl i)
    have h := isRVSet_iInter_of_finite O hO power S (fun i : I =>
      isRVSet_union_of O hO power S (isRVSet_inter (z0 i) (o1 i))
        (isRVSet_inter (isRVSet_compl_of O hO power S (z0 i)) (eq i)))
    convert h using 1
    ext v
    simp only [R,Set.mem_iInter,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_ofPred_eq]
  have h := isRVSet_project (isRVSet_inter hR (isRVSet_precomp (Sum.inr : I → I ⊕ I) hG))
  convert h using 1
  ext z
  have one_ne : (1 : RV0 O) ≠ 0 := (isPositiveRV_one O).ne_zero O
  constructor
  · intro hz
    refine ⟨fun i => if z i = 0 then 1 else z i,fun i => ?_,fun i => ?_,?_⟩
    · by_cases h0 : z i = 0
      · exact Or.inl ⟨h0,by simp [h0]⟩
      · exact Or.inr ⟨h0,by simp [h0]⟩
    · change (if z i = 0 then 1 else z i) ≠ 0
      split
      · exact one_ne
      · assumption
    · change (fun i => code (if z i = 0 then 1 else z i)) ∈ G
      change (fun i => code (z i)) ∈ G at hz
      have e : (fun i => code (if z i = 0 then 1 else z i)) = (fun i => code (z i)) := by
        funext i
        split
        · next h0 => rw [h0,valueCoordinate_one_rv,RVValueSection.valueCoordinate_zero]
        · rfl
      rw [e]
      exact hz
  · rintro ⟨u,hu,-,hG⟩
    change (fun i => code (u i)) ∈ G at hG
    change (fun i => code (z i)) ∈ G
    have e : (fun i => code (z i)) = (fun i => code (u i)) := by
      funext i
      rcases hu i with ⟨h0,h1⟩ | ⟨-,h1⟩
      · change z i = 0 at h0
        change u i = 1 at h1
        rw [h0,h1,valueCoordinate_one_rv,RVValueSection.valueCoordinate_zero]
      · change u i = z i at h1
        rw [h1]
    rw [e]
    exact hG

/-- The tuples of nonzero leading terms with a given sign pattern. -/
theorem isRVSet_signPattern {l : ℕ} (ε : Fin l → SignTypeˣ) :
    isRVSet N S {y : Fin l → RV0 O | ∀ j, y j ≠ 0 ∧ (lab (y j)).1 = ε j} := by
  classical
  let D (j : Fin l) : Set (Fin l → RV0 O) :=
    if ε j = 1 then {y | (signedValueLinearOrder O hO).lt (sv 0) (sv (y j))}
    else {y | y j = 0}ᶜ ∩ {y | (signedValueLinearOrder O hO).lt (sv 0) (sv (y j))}ᶜ
  have hD (j) : isRVSet N S (D j) := by
    simp only [D]
    split
    · exact isRVSet_zero_lt_signedValue O hO power S j
    · exact isRVSet_inter
        (isRVSet_compl_of O hO power S (isRVSet_coordinate_eq_base O hO power S j 0 (zero_mem_base O hO power S)))
        (isRVSet_compl_of O hO power S (isRVSet_zero_lt_signedValue O hO power S j))
  convert isRVSet_iInter_of_finite O hO power S hD using 1
  ext y
  simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  apply forall_congr'
  intro j
  simp only [D]
  split
  · next h1 =>
    rw [h1]
    constructor
    · rintro ⟨nz,h⟩
      exact (signedLabel_sign_eq_one_iff O hO nz).mp h
    · intro h
      have nz : y j ≠ 0 := by
        rintro h0
        change (signedValueLinearOrder O hO).lt (sv 0) (sv (y j)) at h
        rw [h0] at h
        exact absurd h (@lt_irrefl _ (signedValueLinearOrder O hO).toPreorder _)
      exact ⟨nz,(signedLabel_sign_eq_one_iff O hO nz).mpr h⟩
  · next h1 =>
    have hε : ε j = -1 := (signTypeUnits_cases (ε j)).resolve_left h1
    change _ ↔ y j ≠ 0 ∧ ¬ _
    constructor
    · rintro ⟨nz,h⟩
      refine ⟨nz,fun hlt => ?_⟩
      have := (signedLabel_sign_eq_one_iff O hO nz).mpr hlt
      rw [h,hε] at this
      exact absurd this (by decide)
    · rintro ⟨nz,h⟩
      refine ⟨nz,?_⟩
      rcases signTypeUnits_cases (lab (y j)).1 with h' | h'
      · exact absurd ((signedLabel_sign_eq_one_iff O hO nz).mp h') h
      · rw [h',hε]

end Pullbacks

section Patterns

variable {p k l M : ℕ}

/-- The label sets of the proof: membership of `(w, x, y)` depends only on
the signed values. For the sign pattern `ε` of `y`, the unsigned values of
`(w, x, y)` lie in one of the value factors `G m` with `m ∈ π ε`. -/
def labelPatternSet (G : Fin M → Set (Fin p ⊕ (Fin k ⊕ Fin l) → O.ValueGroupˣ))
    (π : (Fin l → SignTypeˣ) → Set (Fin M)) : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O) :=
  {z | (∀ j, z (.inr (.inr j)) ≠ 0) ∧
    ∃ m ∈ π (fun j => (lab (z (.inr (.inr j)))).1), (fun i => code (z i)) ∈ G m}

omit [L.Structure K] [L.Structure (Residue O)] in
theorem labelPatternSet_congr (G : Fin M → Set (Fin p ⊕ (Fin k ⊕ Fin l) → O.ValueGroupˣ))
    (π : (Fin l → SignTypeˣ) → Set (Fin M)) {z z' : Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O}
    (hc : (fun i => code (z i)) = (fun i => code (z' i)))
    (hy : ∀ j, z (.inr (.inr j)) = z' (.inr (.inr j))) :
    z ∈ labelPatternSet O hO G π ↔ z' ∈ labelPatternSet O hO G π := by
  simp only [labelPatternSet,Set.mem_ofPred_eq,hc,hy]

theorem isRVSet_labelPatternSet (G : Fin M → Set (Fin p ⊕ (Fin k ⊕ Fin l) → O.ValueGroupˣ))
    (hG : ∀ m, isRVSet N S (nonzeroValuePullback O (G m))) (π : (Fin l → SignTypeˣ) → Set (Fin M)) :
    isRVSet N S (labelPatternSet O hO G π) := by
  classical
  have : Finite SignTypeˣ := Finite.of_injective _ Units.val_injective
  let Q := {q : (Fin l → SignTypeˣ) × Fin M // q.2 ∈ π q.1}
  let D (q : Q) : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O) :=
    {z | z ∘ (Sum.inr ∘ Sum.inr) ∈ {y : Fin l → RV0 O | ∀ j, y j ≠ 0 ∧ (lab (y j)).1 = q.val.1 j}} ∩
      {z | (fun i => code (z i)) ∈ G q.val.2}
  have hD (q : Q) : isRVSet N S (D q) :=
    isRVSet_inter (isRVSet_precomp _ (isRVSet_signPattern O hO power S q.val.1))
      (isRVSet_valueCoordinates_mem O hO power S (hG q.val.2))
  convert isRVSet_iUnion hD using 1
  ext z
  simp only [labelPatternSet,D,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Function.comp_apply]
  constructor
  · rintro ⟨nz,m,hm,hg⟩
    exact ⟨⟨(_,m),hm⟩,fun j => ⟨nz j,rfl⟩,hg⟩
  · rintro ⟨⟨⟨ε,m⟩,hm⟩,hs,hg⟩
    have signs : (fun j => (lab (z (.inr (.inr j)))).1) = ε := funext fun j => (hs j).2
    exact ⟨fun j => (hs j).1,m,signs ▸ hm,hg⟩

end Patterns

section Ranks

omit [L.Structure K] [L.Structure (Residue O)]

variable {k : ℕ}

/-- The lexicographic order of the tuples of signed values. -/
def signedLexBelow (x x' : Fin k → RV0 O) : Prop :=
  ∃ i, (∀ j < i, sv (x j) = sv (x' j)) ∧ (signedValueLinearOrder O hO).lt (sv (x i)) (sv (x' i))

theorem signedLexBelow_iff_toLex (x x' : Fin k → RV0 O) :
    signedLexBelow O hO x x' ↔
      @LT.lt (Lex (Fin k → WithZero (SignedValueGroup O)))
        (@Pi.instLTLexForall (Fin k) (fun _ => WithZero (SignedValueGroup O)) _
          (fun _ => (signedValueLinearOrder O hO).toLT))
        (toLex (fun i => sv (x i))) (toLex (fun i => sv (x' i))) :=
  Iff.rfl

theorem signedLexBelow_trans {x y z : Fin k → RV0 O} (h : signedLexBelow O hO x y) (h' : signedLexBelow O hO y z) :
    signedLexBelow O hO x z := by
  obtain ⟨i,hi,lt⟩ := h
  obtain ⟨j,hj,lt'⟩ := h'
  rcases lt_trichotomy i j with ij | rfl | ji
  · refine ⟨i,fun m hm => (hi m hm).trans (hj m (hm.trans ij)),?_⟩
    rw [← hj i ij]
    exact lt
  · exact ⟨i,fun m hm => (hi m hm).trans (hj m hm),
      @lt_trans _ (signedValueLinearOrder O hO).toPreorder _ _ _ lt lt'⟩
  · refine ⟨j,fun m hm => (hi m (hm.trans ji)).trans (hj m hm),?_⟩
    rw [hi j ji]
    exact lt'

theorem signedLexBelow_ne {x y : Fin k → RV0 O} (h : signedLexBelow O hO x y) :
    (fun i => sv (x i)) ≠ (fun i => sv (y i)) := by
  obtain ⟨i,-,lt⟩ := h
  intro e
  rw [congrFun e i] at lt
  exact absurd lt (@lt_irrefl _ (signedValueLinearOrder O hO).toPreorder _)

theorem signedLexBelow_total {x y : Fin k → RV0 O} (h : (fun i => sv (x i)) ≠ (fun i => sv (y i))) :
    signedLexBelow O hO x y ∨ signedLexBelow O hO y x := by
  let := signedValueLinearOrder O hO
  rw [signedLexBelow_iff_toLex,signedLexBelow_iff_toLex]
  exact lt_or_gt_of_ne (α := Lex (Fin k → WithZero (SignedValueGroup O))) (fun e => h (toLex.injective e))

/-- At least `n` distinct signed value tuples of points of `D` lie
lexicographically below that of `x`. -/
def signedRankAtLeast (D : Set (Fin k → RV0 O)) (x : Fin k → RV0 O) (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin k → RV0 O, (∀ a b, a ≠ b → (fun i => sv (f a i)) ≠ (fun i => sv (f b i))) ∧
    ∀ a, f a ∈ D ∧ signedLexBelow O hO (f a) x

theorem signedRankAtLeast_zero (D : Set (Fin k → RV0 O)) (x : Fin k → RV0 O) : signedRankAtLeast O hO D x 0 :=
  ⟨Fin.elim0,fun a => a.elim0,fun a => a.elim0⟩

theorem signedRankAtLeast_of_succ {D : Set (Fin k → RV0 O)} {x : Fin k → RV0 O} {n : ℕ}
    (h : signedRankAtLeast O hO D x (n+1)) : signedRankAtLeast O hO D x n := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨fun a => f a.castSucc,fun a b ne => hf _ _ (fun e => ne (Fin.castSucc_injective _ e)),fun a => hm _⟩

theorem not_signedRankAtLeast_card {D : Set (Fin k → RV0 O)}
    (fin : ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' D).Finite) (x : Fin k → RV0 O) :
    ¬ signedRankAtLeast O hO D x (Nat.card ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' D) + 1) := by
  rintro ⟨f,hf,hm⟩
  have := fin.to_subtype
  let g : Fin _ → ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' D) :=
    fun a => ⟨fun i => sv (f a i),f a,(hm a).1,rfl⟩
  have inj : Function.Injective g := by
    intro a b e
    by_contra ne
    exact hf a b ne (congrArg Subtype.val e)
  let := fin.fintype
  have h1 := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card] at h1
  omega

theorem signedRankAtLeast_succ_of_signedLexBelow {D : Set (Fin k → RV0 O)} {x x' : Fin k → RV0 O} {n : ℕ}
    (hx : x ∈ D) (lt : signedLexBelow O hO x x') (h : signedRankAtLeast O hO D x n) :
    signedRankAtLeast O hO D x' (n+1) := by
  obtain ⟨f,hf,hm⟩ := h
  refine ⟨Fin.cons x f,?_,?_⟩
  · intro a b ne
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl ne
      | succ b =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact fun e => signedLexBelow_ne O hO (hm b).2 e.symm
    | succ a =>
      induction b using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact signedLexBelow_ne O hO (hm a).2
      | succ b =>
        simp only [Fin.cons_succ]
        exact hf a b (fun e => ne (congrArg Fin.succ e))
  · intro a
    induction a using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact ⟨hx,lt⟩
    | succ a =>
      simp only [Fin.cons_succ]
      exact ⟨(hm a).1,signedLexBelow_trans O hO (hm a).2 lt⟩

/-- Two points of `D` of the same rank have the same signed values. -/
theorem signedValues_eq_of_signedRank {D : Set (Fin k → RV0 O)} {x x' : Fin k → RV0 O} {n : ℕ}
    (hx : x ∈ D) (hx' : x' ∈ D) (h : signedRankAtLeast O hO D x n) (h' : ¬ signedRankAtLeast O hO D x (n+1))
    (g : signedRankAtLeast O hO D x' n) (g' : ¬ signedRankAtLeast O hO D x' (n+1)) :
    (fun i => sv (x i)) = (fun i => sv (x' i)) := by
  by_contra ne
  rcases signedLexBelow_total O hO ne with lt | lt
  · exact g' (signedRankAtLeast_succ_of_signedLexBelow O hO hx lt h)
  · exact h' (signedRankAtLeast_succ_of_signedLexBelow O hO hx' lt g)

theorem exists_signedRank {D : Set (Fin k → RV0 O)}
    (fin : ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' D).Finite) (x : Fin k → RV0 O) :
    ∃ n ≤ Nat.card ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' D),
      signedRankAtLeast O hO D x n ∧ ¬ signedRankAtLeast O hO D x (n+1) := by
  classical
  have ex : ∃ n, ¬ signedRankAtLeast O hO D x (n+1) := ⟨_,not_signedRankAtLeast_card O hO fin x⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (not_signedRankAtLeast_card O hO fin x),?_,Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | m
  · exact signedRankAtLeast_zero O hO D x
  · have := Nat.find_min ex (show m < Nat.find ex by omega)
    exact not_not.mp this

theorem finite_signedValue_image {l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (values : (Set.range fun x : {x // ∃ γ, (x,γ) ∈ A} => lab ∘ x.val).Finite) :
    ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' {x | ∃ γ, (x,γ) ∈ A}).Finite := by
  classical
  let F (q : (Fin k → SignedValueGroup O) × Set (Fin k)) : Fin k → WithZero (SignedValueGroup O) :=
    fun i => if i ∈ q.2 then 0 else ((q.1 i : SignedValueGroup O) : WithZero (SignedValueGroup O))
  apply ((values.prod (Set.finite_univ : (Set.univ : Set (Set (Fin k))).Finite)).image F).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(lab ∘ x,{i | x i = 0}),⟨⟨⟨x,hx⟩,rfl⟩,trivial⟩,?_⟩
  funext i
  by_cases h : x i = 0
  · simp [F,h]
  · simp [F,h,signedLabel_coe O hO h]

end Ranks

section RankDefinability

variable {k : ℕ}

theorem isRVSet_signedLexBelow {I : Type} (a b : Fin k → I) :
    isRVSet N S {v : I → RV0 O | signedLexBelow O hO (fun i => v (a i)) (fun i => v (b i))} := by
  let D (i : Fin k) : Set (I → RV0 O) := {v | (∀ j < i, sv (v (a j)) = sv (v (b j))) ∧
    (signedValueLinearOrder O hO).lt (sv (v (a i))) (sv (v (b i)))}
  have hD (i) : isRVSet N S (D i) := by
    have h1 := isRVSet_iInter_of_finite O hO power S (fun j : {j : Fin k // j < i} =>
      isRVSet_signedValue_eq O hO power S (a j.val) (b j.val))
    have h := isRVSet_inter h1 (isRVSet_signedValue_lt O hO power S (a i) (b i))
    convert h using 1
    ext v
    simp only [D,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,Subtype.forall]
  convert isRVSet_iUnion hD using 1
  ext v
  rw [Set.mem_iUnion]
  exact Iff.rfl

theorem isRVSet_signedRankAtLeast {p : ℕ} {Dm : Set (Fin p ⊕ Fin k → RV0 O)} (hD : isRVSet N S Dm) (n : ℕ) :
    isRVSet N S {v : Fin p ⊕ Fin k → RV0 O |
      signedRankAtLeast O hO {x | Sum.elim (v ∘ Sum.inl) x ∈ Dm} (v ∘ Sum.inr) n} := by
  let J := Fin n × Fin k
  let pairs := {q : Fin n × Fin n // q.1 ≠ q.2}
  let distinct (q : pairs) : Set ((Fin p ⊕ Fin k) ⊕ J → RV0 O) :=
    ⋃ i : Fin k, {u | sv (u (.inr (q.val.1,i))) = sv (u (.inr (q.val.2,i)))}ᶜ
  let member (a : Fin n) : Set ((Fin p ⊕ Fin k) ⊕ J → RV0 O) :=
    {u | Sum.elim (fun j => u (.inl (.inl j))) (fun i => u (.inr (a,i))) ∈ Dm}
  let below (a : Fin n) : Set ((Fin p ⊕ Fin k) ⊕ J → RV0 O) :=
    {u | signedLexBelow O hO (fun i => u (.inr (a,i))) (fun i => u (.inl (.inr i)))}
  have hdist (q : pairs) : isRVSet N S (distinct q) := isRVSet_iUnion fun i =>
    isRVSet_compl_of O hO power S (isRVSet_signedValue_eq O hO power S _ _)
  have hmem (a : Fin n) : isRVSet N S (member a) := by
    let f : Fin p ⊕ Fin k → (Fin p ⊕ Fin k) ⊕ J := Sum.elim (fun j => Sum.inl (Sum.inl j)) (fun i => Sum.inr (a,i))
    have h := isRVSet_precomp f hD
    convert h using 1
    ext u
    change _ ↔ u ∘ f ∈ Dm
    rw [show u ∘ f = Sum.elim (fun j => u (.inl (.inl j))) (fun i => u (.inr (a,i))) from
      funext fun i => by cases i <;> rfl]
    rfl
  have hbelow (a : Fin n) : isRVSet N S (below a) :=
    isRVSet_signedLexBelow O hO power S (fun i => Sum.inr (a,i)) (fun i => Sum.inl (Sum.inr i))
  have hX := isRVSet_inter (isRVSet_iInter_of_finite O hO power S hdist)
    (isRVSet_iInter_of_finite O hO power S fun a => isRVSet_inter (hmem a) (hbelow a))
  have h := isRVSet_project hX
  convert h using 1
  ext v
  constructor
  · rintro ⟨f,hf,hm⟩
    refine ⟨fun q => f q.1 q.2,Set.mem_iInter.mpr fun q => Set.mem_iUnion.mpr ?_,
      Set.mem_iInter.mpr fun a => ⟨(hm a).1,(hm a).2⟩⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hf _ _ q.property)
    exact ⟨i,hi⟩
  · rintro ⟨y,hd,hm⟩
    refine ⟨fun a i => y (a,i),fun a b ne => ?_,fun a => (Set.mem_iInter.mp hm a)⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hd ⟨(a,b),ne⟩)
    exact fun e => hi (congrFun e i)

end RankDefinability

section Pieces

variable {p k l M : ℕ}

/-- Reassociate the coordinates `p ⊕ (k ⊕ l)` as `(p ⊕ k) ⊕ l`. -/
abbrev reassocIndex (p k l : ℕ) : Fin p ⊕ (Fin k ⊕ Fin l) → (Fin p ⊕ Fin k) ⊕ Fin l :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [L.Structure (Residue O)] in
theorem elim_comp_reassocIndex {α : Type*} (v : Fin p ⊕ Fin k → α) (y : Fin l → α) :
    Sum.elim v y ∘ reassocIndex p k l = Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr) y) := by
  funext i
  rcases i with i | i | i <;> rfl

/-- The projection of the slice of a family at `w`. -/
def parameterSliceDomain (Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O)) (w : Fin p → RV0 O) :
    Set (Fin k → RV0 O) :=
  {x | ∃ y, Sum.elim w (Sum.elim x y) ∈ Ã}

/-- The condition defining a piece over `w`: `x` lies in the projection of
the slice, has rank `i` there, and its fiber is the slice of the label set
for `π`. -/
def parameterFiberMatches (Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O))
    (G : Fin M → Set (Fin p ⊕ (Fin k ⊕ Fin l) → O.ValueGroupˣ)) (i : ℕ)
    (π : (Fin l → SignTypeˣ) → Set (Fin M)) (w : Fin p → RV0 O) (x : Fin k → RV0 O) : Prop :=
  x ∈ parameterSliceDomain O Ã w ∧ signedRankAtLeast O hO (parameterSliceDomain O Ã w) x i ∧
    ¬ signedRankAtLeast O hO (parameterSliceDomain O Ã w) x (i+1) ∧
    ∀ y, (Sum.elim w (Sum.elim x y) ∈ Ã ↔ Sum.elim w (Sum.elim x y) ∈ labelPatternSet O hO G π)

theorem isRVSet_parameterSliceDomain {Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O)} (hÃ : isRVSet N S Ã) :
    isRVSet N S {v : Fin p ⊕ Fin k → RV0 O | v ∘ Sum.inr ∈ parameterSliceDomain O Ã (v ∘ Sum.inl)} := by
  have h := isRVSet_project (isRVSet_precomp (reassocIndex p k l) hÃ)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq,elim_comp_reassocIndex]
  rfl

theorem isRVSet_parameterFiberMatches {Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O)} (hÃ : isRVSet N S Ã)
    {G : Fin M → Set (Fin p ⊕ (Fin k ⊕ Fin l) → O.ValueGroupˣ)}
    (hG : ∀ m, isRVSet N S (nonzeroValuePullback O (G m))) (i : ℕ) (π : (Fin l → SignTypeˣ) → Set (Fin M)) :
    isRVSet N S {v : Fin p ⊕ Fin k → RV0 O | parameterFiberMatches O hO Ã G i π (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
  have hD := isRVSet_parameterSliceDomain O hO power S hÃ
  have hr (n : ℕ) := isRVSet_signedRankAtLeast O hO power S hD n
  have hF : isRVSet N S {v : Fin p ⊕ Fin k → RV0 O | ∀ y : Fin l → RV0 O,
      (Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr) y) ∈ Ã ↔
        Sum.elim (v ∘ Sum.inl) (Sum.elim (v ∘ Sum.inr) y) ∈ labelPatternSet O hO G π)} := by
    have h := isRVSet_forall (isRVSet_iff_of O hO power S (isRVSet_precomp (reassocIndex p k l) hÃ)
      (isRVSet_precomp (reassocIndex p k l) (isRVSet_labelPatternSet O hO power S G hG π)))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq,elim_comp_reassocIndex]
  have h := isRVSet_inter hD (isRVSet_inter (hr i) (isRVSet_inter (isRVSet_compl_of O hO power S (hr (i+1))) hF))
  convert h using 1
  ext v
  exact Iff.rfl

end Pieces

section Main

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO power) S D →
    SeparatedSets (fun G : Set (I → O.ValueGroupˣ) =>
        isRVSet (canonicalStructure (L := L) O hO power) S (nonzeroValuePullback O G))
      (fun _ => True) {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include separate in
/-- Lemma 4.17 over a tuple `α` of signed values. Let `A ⊆ RV₀ᵏ × Γˡ` be
`α`-definable: its RV pullback is the slice at every `w ∈ α♯` of one family
`Ã` definable over the base. If the projection `U` of `A` has finitely many
signed value tuples, then `U` has a finite partition into `α`-definable
pieces `U i`, each the slice at every `w ∈ α♯` of a family `Ũ i` definable
over the base, such that the fibers `A_x` are constant on each piece. The
tuple `α` need not consist of values of base points. -/
theorem value_parameter_fiber_partition {p k l : ℕ} (α : Fin p → SignedValueGroup O)
    (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 O)) (hÃ : isRVSet N S Ã)
    (family : ∀ w ∈ labelFiber O hO α, {t | Sum.elim w t ∈ Ã} = mixedValuePullback O hO A)
    (values : (Set.range fun x : {x // ∃ γ, (x,γ) ∈ A} => lab ∘ x.val).Finite) :
    ∃ (n : ℕ) (U : Fin n → Set (Fin k → RV0 O)) (Ũ : Fin n → Set (Fin p ⊕ Fin k → RV0 O)),
      (∀ i, isRVSet N S (Ũ i)) ∧ (∀ i, ∀ w ∈ labelFiber O hO α, {x | Sum.elim w x ∈ Ũ i} = U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (⋃ i, U i) = {x | ∃ γ, (x,γ) ∈ A} ∧
      ∀ i, ∀ x ∈ U i, ∀ x' ∈ U i, ∀ γ, (x,γ) ∈ A ↔ (x',γ) ∈ A := by
  classical
  have finSigns : Finite SignTypeˣ := Finite.of_injective _ Units.val_injective
  -- residue--value separation of the family, with base-definable value factors
  obtain ⟨M,G,R,hG,hW⟩ := separatedSets_exists_fin (separate Ã hÃ)
  obtain ⟨rb,-,hrep⟩ := exists_signed_representatives O hO T
  let Pr := {x : Fin k → RV0 O | ∃ γ, (x,γ) ∈ A}
  -- the slices over `α♯`
  have slice (w : Fin p → RV0 O) (hw : w ∈ labelFiber O hO α) (x : Fin k → RV0 O) (y : Fin l → RV0 O) :
      Sum.elim w (Sum.elim x y) ∈ Ã ↔ (∀ j, y j ≠ 0) ∧ (x,lab ∘ y) ∈ A := by
    rw [← mem_mixedValuePullback O hO A x y,← family w hw]
    rfl
  have domain (w : Fin p → RV0 O) (hw : w ∈ labelFiber O hO α) : parameterSliceDomain O Ã w = Pr := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨_,((slice w hw x y).mp hy).2⟩
    · rintro ⟨γ,hγ⟩
      choose t nt ht using fun j => signedLabel_rep O hO (γ j)
      have labels : lab ∘ t = γ := funext ht
      exact ⟨t,(slice w hw x t).mpr ⟨nt,labels ▸ hγ⟩⟩
  have codes (w : Fin p → RV0 O) (hw : w ∈ labelFiber O hO α) :
      (fun j => code (w j)) = (fun j => (α j).2) :=
    funext fun j => (valueCoordinate_eq_signedLabel O hO (w j)).trans (congrArg Prod.snd (hw j).2)
  -- the label set determined by the residue pattern of `(w, x)`
  let pattern (w : Fin p → RV0 O) (x : Fin k → RV0 O) (ε : Fin l → SignTypeˣ) : Set (Fin M) :=
    {m | Sum.elim (fun j => T.residueCoordinate (w j))
      (Sum.elim (fun i => T.residueCoordinate (x i)) (fun j => rb (ε j))) ∈ R m}
  have key (w : Fin p → RV0 O) (hw : w ∈ labelFiber O hO α) (x : Fin k → RV0 O) (y : Fin l → RV0 O) :
      Sum.elim w (Sum.elim x y) ∈ Ã ↔ Sum.elim w (Sum.elim x y) ∈ labelPatternSet O hO G (pattern w x) := by
    let y' : Fin l → RV0 O := fun j => T.join (lab (y j)).2 (rb (lab (y j)).1)
    have ly' : lab ∘ y' = lab ∘ y := funext fun j => (hrep (lab (y j))).2
    have hcodes : (fun i => code (Sum.elim w (Sum.elim x y') i)) =
        (fun i => code (Sum.elim w (Sum.elim x y) i)) := by
      funext i
      rcases i with i | i | j
      · rfl
      · rfl
      · change code (y' j) = code (y j)
        rw [valueCoordinate_eq_signedLabel O hO,valueCoordinate_eq_signedLabel O hO]
        exact congrArg Prod.snd (congrFun ly' j)
    have hres : (fun i => T.residueCoordinate (Sum.elim w (Sum.elim x y') i)) =
        Sum.elim (fun j => T.residueCoordinate (w j))
          (Sum.elim (fun i => T.residueCoordinate (x i)) (fun j => rb (lab (y j)).1)) := by
      funext i
      rcases i with i | i | j
      · rfl
      · rfl
      · exact T.residueCoordinate_join _ _
    have inW : Sum.elim w (Sum.elim x y') ∈ Ã ↔
        ∃ m, (fun i => code (Sum.elim w (Sum.elim x y') i)) ∈ G m ∧
          (fun i => T.residueCoordinate (Sum.elim w (Sum.elim x y') i)) ∈ R m := by
      have e := Set.ext_iff.mp hW ((fun i => code (Sum.elim w (Sum.elim x y') i)),
        (fun i => T.residueCoordinate (Sum.elim w (Sum.elim x y') i)))
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_prod,RVValueSection.join_coordinates] at e
      exact e
    have hA : (x,lab ∘ y) ∈ A ↔ Sum.elim w (Sum.elim x y') ∈ Ã := by
      rw [slice w hw x y',ly']
      exact ⟨fun h => ⟨fun j => (hrep _).1,h⟩,fun h => h.2⟩
    rw [slice w hw x y,hA,inW,hcodes,hres]
    constructor
    · rintro ⟨nz,m,hg,hr⟩
      exact ⟨nz,m,hr,hg⟩
    · rintro ⟨nz,m,hr,hg⟩
      exact ⟨nz,m,hg,hr⟩
  -- the ranks of the signed value tuples of the projection
  have hfin := finite_signedValue_image O hO A values
  let B := Nat.card ((fun x : Fin k → RV0 O => fun i => sv (x i)) '' Pr)
  let ι := Fin (B+1) × ((Fin l → SignTypeˣ) → Set (Fin M))
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let fm (c : Fin n) (w : Fin p → RV0 O) (x : Fin k → RV0 O) : Prop :=
    parameterFiberMatches O hO Ã G ((e.symm c).1 : ℕ) (e.symm c).2 w x
  let Ũ (c : Fin n) : Set (Fin p ⊕ Fin k → RV0 O) :=
    {v | fm c (v ∘ Sum.inl) (v ∘ Sum.inr) ∧ ∀ c' < c, ¬ fm c' (v ∘ Sum.inl) (v ∘ Sum.inr)}
  obtain ⟨b,hb⟩ : ∃ w, w ∈ labelFiber O hO α := by
    choose w nw hw using fun j => signedLabel_rep O hO (α j)
    exact ⟨w,fun j => ⟨nw j,hw j⟩⟩
  let U (c : Fin n) : Set (Fin k → RV0 O) := {x | Sum.elim b x ∈ Ũ c}
  have Udef (c : Fin n) (x : Fin k → RV0 O) : x ∈ U c ↔ fm c b x ∧ ∀ c' < c, ¬ fm c' b x := Iff.rfl
  have inv (c : Fin n) (w : Fin p → RV0 O) (hw : w ∈ labelFiber O hO α) (x : Fin k → RV0 O) :
      fm c w x ↔ fm c b x := by
    simp only [fm,parameterFiberMatches,domain w hw,domain b hb]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    rw [slice w hw,slice b hb]
    apply iff_congr Iff.rfl
    apply labelPatternSet_congr O hO
    · funext i
      rcases i with i | i | j
      · exact congrFun ((codes w hw).trans (codes b hb).symm) i
      · rfl
      · rfl
    · intro j
      rfl
  refine ⟨n,U,Ũ,fun c => ?_,fun c w hw => ?_,?_,?_,?_⟩
  · -- each family is definable over the base
    have hm (c' : Fin n) := isRVSet_parameterFiberMatches O hO power S hÃ hG ((e.symm c').1 : ℕ) (e.symm c').2
    have h := isRVSet_inter (hm c) (isRVSet_iInter_of_finite O hO power S
      (fun c' : {c' : Fin n // c' < c} => isRVSet_compl_of O hO power S (hm c'.val)))
    convert h using 1
    ext v
    simp only [Ũ,fm,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Set.mem_ofPred_eq,Subtype.forall]
  · -- the slices at all points of `α♯` agree
    ext x
    change (fm c w x ∧ ∀ c' < c, ¬ fm c' w x) ↔ (fm c b x ∧ ∀ c' < c, ¬ fm c' b x)
    simp only [inv _ w hw x]
  · -- the pieces are disjoint
    intro c c' ne
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Udef] at hx hx'
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact hx'.2 c lt hx.1
    · exact hx.2 c' lt hx'.1
  · -- they cover the projection
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c,hc⟩
      have hx : x ∈ parameterSliceDomain O Ã b := ((Udef c x).mp hc).1.1
      rw [domain b hb] at hx
      exact hx
    · intro hx
      obtain ⟨r,hr,ge,lt⟩ := exists_signedRank O hO hfin x
      let c₀ := e (⟨r,Nat.lt_succ_of_le hr⟩,pattern b x)
      have m₀ : fm c₀ b x := by
        show parameterFiberMatches O hO Ã G ((e.symm c₀).1 : ℕ) (e.symm c₀).2 b x
        simp only [c₀,Equiv.symm_apply_apply]
        refine ⟨?_,?_,?_,key b hb x⟩
        · rw [domain b hb]
          exact hx
        · rw [domain b hb]
          exact ge
        · rw [domain b hb]
          exact lt
      let C := Finset.univ.filter (fun c => fm c b x)
      have hC : C.Nonempty := ⟨c₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m₀⟩⟩
      refine ⟨C.min' hC,(Udef _ x).mpr ⟨(Finset.mem_filter.mp (C.min'_mem hC)).2,fun c' lt' h' => ?_⟩⟩
      exact absurd (C.min'_le c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)) (not_le.mpr lt')
  · -- the fibers are constant on each piece
    intro c x hx x' hx' γ
    obtain ⟨⟨d,r1,r2,f⟩,-⟩ := (Udef c x).mp hx
    obtain ⟨⟨d',r1',r2',f'⟩,-⟩ := (Udef c x').mp hx'
    have svEq := signedValues_eq_of_signedRank O hO d d' r1 r2 r1' r2'
    have codeEq : (fun i => code (x i)) = (fun i => code (x' i)) :=
      funext fun i => valueCoordinate_eq_of_signedValue_eq O hO (congrFun svEq i)
    choose t nt ht using fun j => signedLabel_rep O hO (γ j)
    have labels : lab ∘ t = γ := funext ht
    have h1 : (x,γ) ∈ A ↔ Sum.elim b (Sum.elim x t) ∈ labelPatternSet O hO G (e.symm c).2 := by
      rw [← f t,slice b hb x t,labels]
      exact ⟨fun h => ⟨nt,h⟩,fun h => h.2⟩
    have h2 : (x',γ) ∈ A ↔ Sum.elim b (Sum.elim x' t) ∈ labelPatternSet O hO G (e.symm c).2 := by
      rw [← f' t,slice b hb x' t,labels]
      exact ⟨fun h => ⟨nt,h⟩,fun h => h.2⟩
    rw [h1,h2]
    apply labelPatternSet_congr O hO
    · funext i
      rcases i with i | i | j
      · rfl
      · exact congrFun codeEq i
      · rfl
    · intro j
      rfl

end Main

end GeneralizedEuler.Section4
