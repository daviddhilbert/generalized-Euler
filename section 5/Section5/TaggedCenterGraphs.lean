module

public import Section5.TerminalGradedIsomorphism
public import Section5.DefinableRelations
public import Section5.FiberProductTests

/-! Graph calculus for field-valued functions of RV tags, and a terminal
class comparison from a definable relation between terminal labels. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}

local notation "Z" => CanonicalSort O

section Graphs

variable {I J : Type}

/-- A function of the tags read through a reindexing of the tags, as a
function of mixed tuples. -/
theorem tag_function_mixed_graph {n : ℕ} (c : (I → RV0 O) → K) (p : I → J)
    (hc : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (RVVariables I))
      (b : fieldAssignment 1 Z) => c (a .rv) = b .vf 0)) :
    DefinableRelation M S.carrier (fun (a : SortedAssignment Z (MixedVariables n J))
      (b : fieldAssignment 1 Z) => c (a .rv ∘ p) = b .vf 0) := by
  unfold DefinableRelation at hc ⊢
  let f : ∀ s, SumVariables (RVVariables I) (MixedVariables 1 Empty) s →
      SumVariables (MixedVariables n J) (MixedVariables 1 Empty) s
    | .vf => Sum.elim PEmpty.elim Sum.inr
    | .rv => Sum.elim (Sum.inl ∘ p) Sum.inr
  convert hc.pullback_relabel f using 1
  ext a
  exact Iff.rfl

/-- The tags whose center lies in a definable mixed family. -/
theorem tag_center_mem_definable (c : (I → RV0 O) → K)
    (hc : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (RVVariables I))
      (b : fieldAssignment 1 Z) => c (a .rv) = b .vf 0))
    (D : Set (K × (I → RV0 O)))
    (hD : SortedDefinableOver M S.carrier {a : SortedAssignment Z (MixedVariables 1 I) | (a .vf 0,a .rv) ∈ D}) :
    SortedDefinableOver M S.carrier {a : SortedAssignment Z (RVVariables I) | (c (a .rv),a .rv) ∈ D} := by
  let T := SumVariables (RVVariables I) (MixedVariables 1 Empty)
  let f : ∀ s, MixedVariables 1 I s → T s
    | .vf => fun _ => .inr 0
    | .rv => Sum.inl
  unfold DefinableRelation at hc
  convert definable_project_mixed (hc.inter (hD.pullback_relabel f)) using 1
  ext a
  change (c (a .rv),a .rv) ∈ D ↔ ∃ y : fieldAssignment 1 Z, c (a .rv) = y .vf 0 ∧ (y .vf 0,a .rv) ∈ D
  exact ⟨fun h => ⟨fieldTupleAssignment (fun _ => c (a .rv)),rfl,h⟩,fun ⟨y,e,h⟩ => e ▸ h⟩

/-- Substitute a function of the tags into the field argument of a
function of a field coordinate and the tags. -/
theorem tag_compose_graph (c : (I → RV0 O) → K) (h : K → (I → RV0 O) → K)
    (hc : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (RVVariables I))
      (b : fieldAssignment 1 Z) => c (a .rv) = b .vf 0))
    (hh : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (MixedVariables 1 I))
      (b : fieldAssignment 1 Z) => h (a .vf 0) (a .rv) = b .vf 0)) :
    DefinableRelation M S.carrier (fun (a : SortedAssignment Z (RVVariables I))
      (b : fieldAssignment 1 Z) => h (c (a .rv)) (a .rv) = b .vf 0) := by
  let V := SumVariables (RVVariables I) (MixedVariables 1 Empty)
  let T := SumVariables V (MixedVariables 1 Empty)
  let fc : ∀ s, SumVariables (RVVariables I) (MixedVariables 1 Empty) s → T s
    | .vf => Sum.elim PEmpty.elim (fun _ => .inr 0)
    | .rv => Sum.elim (Sum.inl ∘ Sum.inl) Empty.elim
  let fh : ∀ s, SumVariables (MixedVariables 1 I) (MixedVariables 1 Empty) s → T s
    | .vf => Sum.elim (fun _ => .inr 0) (fun _ => .inl (.inr 0))
    | .rv => Sum.elim (Sum.inl ∘ Sum.inl) Empty.elim
  unfold DefinableRelation at hc hh ⊢
  convert definable_project_mixed ((hc.pullback_relabel fc).inter (hh.pullback_relabel fh)) using 1
  ext a
  change h (c (a .rv ∘ Sum.inl)) (a .rv ∘ Sum.inl) = a .vf (.inr 0) ↔
    ∃ y : fieldAssignment 1 Z, c (a .rv ∘ Sum.inl) = y .vf 0 ∧
      h (y .vf 0) (a .rv ∘ Sum.inl) = a .vf (.inr 0)
  exact ⟨fun e => ⟨fieldTupleAssignment (fun _ => c (a .rv ∘ Sum.inl)),rfl,e⟩,fun ⟨y,e,h'⟩ => e ▸ h'⟩

/-- A definable case distinction of two definable relations. -/
theorem DefinableRelation.piecewise {U V : TCsort → Type}
    {P : Set (SortedAssignment Z U)} (hP : SortedDefinableOver M S.carrier P)
    {R₁ R₂ : SortedAssignment Z U → SortedAssignment Z V → Prop}
    (h₁ : DefinableRelation M S.carrier R₁) (h₂ : DefinableRelation M S.carrier R₂) :
    DefinableRelation M S.carrier (fun a b => (a ∈ P ∧ R₁ a b) ∨ (a ∉ P ∧ R₂ a b)) := by
  have u := (h₁.inter_left hP).union (h₂.inter_left hP.compl)
  exact u.congr (fun a b => or_congr and_comm and_comm)

/-- The graph of a field-valued function defined by a definable case
distinction. -/
theorem DefinableRelation.ite_graph {U : TCsort → Type}
    {P : Set (SortedAssignment Z U)} (hP : SortedDefinableOver M S.carrier P)
    (f g : SortedAssignment Z U → K)
    (hf : DefinableRelation M S.carrier (fun a (b : fieldAssignment 1 Z) => f a = b .vf 0))
    (hg : DefinableRelation M S.carrier (fun a (b : fieldAssignment 1 Z) => g a = b .vf 0)) :
    DefinableRelation M S.carrier (fun a (b : fieldAssignment 1 Z) =>
      (by classical exact if a ∈ P then f a else g a) = b .vf 0) := by
  classical
  apply (DefinableRelation.piecewise hP hf hg).congr
  intro a b
  by_cases h : a ∈ P
  · simp only [h,true_and,not_true_eq_false,false_and,or_false,ite_true]
  · simp only [h,false_and,not_false_eq_true,true_and,false_or,ite_false]

/-- The graph of a field-valued function which agrees with two definable
functions on a definable set and on its complement. -/
theorem DefinableRelation.cases_graph {U : TCsort → Type}
    {P : Set (SortedAssignment Z U)} (hP : SortedDefinableOver M S.carrier P)
    (c f g : SortedAssignment Z U → K)
    (hf : DefinableRelation M S.carrier (fun a (b : fieldAssignment 1 Z) => f a = b .vf 0))
    (hg : DefinableRelation M S.carrier (fun a (b : fieldAssignment 1 Z) => g a = b .vf 0))
    (on : ∀ a ∈ P, c a = f a) (off : ∀ a ∉ P, c a = g a) :
    DefinableRelation M S.carrier (fun a (b : fieldAssignment 1 Z) => c a = b .vf 0) := by
  apply (DefinableRelation.piecewise hP hf hg).congr
  intro a b
  by_cases h : a ∈ P
  · rw [on a h]
    exact ⟨fun e => e.elim (fun e => e.2) (fun e => (e.1 h).elim),fun e => .inl ⟨h,e⟩⟩
  · rw [off a h]
    exact ⟨fun e => e.elim (fun e => (h e.1).elim) (fun e => e.2),fun e => .inr ⟨h,e⟩⟩

end Graphs

/-- A definable relation which is a bijection between the terminal labels
and preserves the selected zero pattern up to a permutation gives exact
equality of graded classes. -/
theorem RetainedFieldFamily.terminalGradedClass_of_label_relation {k a b : ℕ}
    (A B : RetainedFieldFamily M S 0 k) (idx : Fin a ≃ A.tags) (idy : Fin b ≃ B.tags)
    (R : (Fin a → RV0 O) → (Fin b → RV0 O) → Prop)
    (defR : SortedDefinableOver M S.carrier
      {w : SortedAssignment Z (RVVariables (Fin a ⊕ Fin b)) | R (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)})
    (left : ∀ s s', R s s' → s ∈ A.terminalLabels idx)
    (right : ∀ s s', R s s' → s' ∈ B.terminalLabels idy)
    (total : ∀ s ∈ A.terminalLabels idx, ∃ s', R s s')
    (onto : ∀ s' ∈ B.terminalLabels idy, ∃ s, R s s')
    (func : ∀ s s₁ s₂, R s s₁ → R s s₂ → s₁ = s₂)
    (inj : ∀ s₁ s₂ s', R s₁ s' → R s₂ s' → s₁ = s₂)
    (order : Equiv.Perm (Fin k))
    (zero : S.carrier .rv) (hz : zero.val = M.funMap .rvZero (fun j => j.elim0))
    (preserved : ∀ s s', R s s' → ∀ i,
      s (A.terminalSelect idx i) ≠ zero.val ↔ s' (B.terminalSelect idy (order i)) ≠ zero.val) :
    A.terminalGradedClass idx zero hz = B.terminalGradedClass idy zero hz := by
  classical
  let F (s : A.terminalLabels idx) : B.terminalLabels idy :=
    ⟨(total s.val s.property).choose,right _ _ (total s.val s.property).choose_spec⟩
  have spec (s : A.terminalLabels idx) : R s.val (F s).val := (total s.val s.property).choose_spec
  have bij : Function.Bijective F := by
    refine ⟨fun x y e => Subtype.ext (inj _ _ _ (spec x) (e ▸ spec y)),fun y => ?_⟩
    obtain ⟨s,hs⟩ := onto y.val y.property
    exact ⟨⟨s,left _ _ hs⟩,Subtype.ext (func _ _ _ (spec _) hs)⟩
  let e := Equiv.ofBijective F bij
  have graph : SortedDefinableOver M S.carrier (rvGraph fun t => (e t).val) := by
    convert defR using 1
    ext w
    constructor
    · rintro ⟨s,hs,he⟩
      change (e s).val = w .rv ∘ Sum.inr at he
      change R (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)
      rw [← hs,← he]
      exact spec s
    · intro h
      let s : A.terminalLabels idx := ⟨w .rv ∘ Sum.inl,left _ _ h⟩
      exact ⟨s,rfl,func _ _ _ (spec s) h⟩
  exact A.terminalGradedClass_of_label_iso B idx idy e graph order zero hz
    (fun t i => preserved _ _ (spec t) i)

end GeneralizedEuler.Section5
