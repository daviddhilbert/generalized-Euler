module

public import Section2.SortedSyntax

public section

namespace GeneralizedEuler.Section2

open FirstOrder

universe a b z

variable {L : Language} {E : Type*}

/-- Substitute terms for free sorted variables, keeping quantified variables bound. -/
def substituteSortedTerms : {U : TCsort → Type a} → {V : TCsort → Type b} →
    (∀ s, U s → SortedTerm L E V s) → SortedFormula L E U → SortedFormula L E V
  | _, _, _, .falsum => .falsum
  | _, _, r, .equal t u => .equal (t.subst r) (u.subst r)
  | _, _, r, .rel q ts => .rel q (fun i => (ts i).subst r)
  | _, _, r, .imp φ ψ => .imp (substituteSortedTerms r φ) (substituteSortedTerms r ψ)
  | _, _, r, .all s φ => .all s (substituteSortedTerms
    (fun t => Sum.elim (fun i => (r t i).relabel (fun _ => Sum.inl)) (fun j => .var (.inr j))) φ)

theorem realize_substituteSortedTerms {X : TCsort → Type z} (M : SortedStructure L E X)
    {U : TCsort → Type a} (φ : SortedFormula L E U) :
    ∀ {V : TCsort → Type b} (r : ∀ s, U s → SortedTerm L E V s) (v : ∀ s, V s → X s),
      (substituteSortedTerms r φ).realize M v ↔ φ.realize M (fun s i => (r s i).realize M v) := by
  induction φ with
  | falsum => intros; rfl
  | equal x y =>
    intros
    simp only [substituteSortedTerms,SortedFormula.realize,SortedTerm.realize_subst]
  | rel q ts =>
    intros
    simp only [substituteSortedTerms,SortedFormula.realize,SortedTerm.realize_subst]
  | imp φ ψ hφ hψ =>
    intros
    simp only [substituteSortedTerms,SortedFormula.realize,hφ,hψ]
  | all s φ ih =>
    intro V r v
    simp only [substituteSortedTerms,SortedFormula.realize]
    apply forall_congr'
    intro x
    rw [ih]
    apply iff_of_eq
    congr 1
    funext t i
    rcases i with i | ⟨e⟩
    · change ((r t i).relabel (fun _ => Sum.inl)).realize M (extendSortedAssignment v x) =
        (r t i).realize M v
      rw [SortedTerm.realize_relabel]
      rfl
    · cases e
      rfl

end GeneralizedEuler.Section2
