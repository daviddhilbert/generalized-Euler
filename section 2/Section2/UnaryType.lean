module

public import Section2.SortedSyntax

/-! Unary types over field parameters and arbitrary RV parameters. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder

universe z

variable {L : Language} {E : Type*} {X : TCsort → Type z} {M : SortedStructure L E X}
  {B D : Set (X .vf)} {a b : X .vf}

/-- Replacing occurrences of one field point preserves truth over the indicated
field parameters and arbitrary fixed RV parameters. -/
@[expose] def SameUnaryType (M : SortedStructure L E X) (B : Set (X .vf)) (a b : X .vf) : Prop :=
  ∀ {W : TCsort → Type z} (φ : SortedFormula L E W) (v w : ∀ s, W s → X s),
    (∀ i, (v .vf i = a ∧ w .vf i = b) ∨ (v .vf i = w .vf i ∧ v .vf i ∈ B)) →
    v .rv = w .rv → (φ.realize M v ↔ φ.realize M w)

theorem SameUnaryType.mono (h : SameUnaryType M B a b) (hDB : D ⊆ B) : SameUnaryType M D a b :=
  fun φ v w hv hr => h φ v w (fun i => (hv i).imp_right fun hi => ⟨hi.1, hDB hi.2⟩) hr

theorem SameUnaryType.of_extend
    (h : ∀ {W : TCsort → Type z} (φ : SortedFormula L E (AddSortedVar W .vf)) (v : ∀ s, W s → X s),
      (∀ i, v .vf i ∈ B) →
      (φ.realize M (extendSortedAssignment v a) ↔ φ.realize M (extendSortedAssignment v b))) :
    SameUnaryType M B a b := by
  classical
  intro W φ v w hv hrv
  let P : TCsort → Type z
    | .vf => {i : W .vf // v .vf i = w .vf i ∧ v .vf i ∈ B}
    | .rv => W .rv
  let p (s : TCsort) : P s → X s :=
    match s with | .vf => fun i => v .vf i.val | .rv => v .rv
  let ρ (s : TCsort) : W s → AddSortedVar P .vf s :=
    match s with
    | .vf => fun i =>
        if hi : v .vf i = w .vf i ∧ v .vf i ∈ B then .inl ⟨i, hi⟩ else .inr ⟨rfl⟩
    | .rv => Sum.inl
  have eva : (fun s => extendSortedAssignment p a s ∘ ρ s) = v := by
    funext s i
    cases s with
    | rv => rfl
    | vf =>
      change (extendSortedAssignment p a .vf) (ρ .vf i) = v .vf i
      by_cases hi : v .vf i = w .vf i ∧ v .vf i ∈ B
      · simp only [ρ, dite_eq_left hi, extendSortedAssignment, p]
      · rw [show ρ .vf i = .inr ⟨rfl⟩ by simp only [ρ, dite_eq_right hi] ]
        exact ((hv i).resolve_right hi).1.symm
  have evb : (fun s => extendSortedAssignment p b s ∘ ρ s) = w := by
    funext s i
    cases s with
    | rv => exact congrFun hrv i
    | vf =>
      change (extendSortedAssignment p b .vf) (ρ .vf i) = w .vf i
      by_cases hi : v .vf i = w .vf i ∧ v .vf i ∈ B
      · simpa only [ρ, dite_eq_left hi, extendSortedAssignment, p] using hi.1
      · rw [show ρ .vf i = .inr ⟨rfl⟩ by simp only [ρ, dite_eq_right hi] ]
        exact ((hv i).resolve_right hi).2.symm
  have eq := h (φ.relabel ρ) p (fun i => i.property.2)
  rwa [SortedFormula.realize_relabel, SortedFormula.realize_relabel, eva, evb] at eq

end GeneralizedEuler.Section2
