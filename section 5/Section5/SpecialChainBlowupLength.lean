module

public import Section5.SpecialChains
public import Section5.BlowupIteration

/-! Special bijections with their length, the number of centripetal
transformations, and the induction behind Lemma 5.33 in every field
arity: one blowup step for each centripetal transformation and no
step for a regularization gives a blowup of exactly that length. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2

universe u v w

variable {K : Type u} [Field K] (O : ValuationSubring K) (F : Type v)

/-- A special chain together with its length. Regularizations and
reindexings of the retained RV coordinates have length zero. -/
inductive SpecialChainOfLength :
    ℕ → {I J : Type} → Set (PreparationPoint O F I) →
      (PreparationPoint O F I → PreparationPoint O F J) → Prop
  | id {I : Type} (A : Set (PreparationPoint O F I)) : SpecialChainOfLength 0 A id
  | translation {I : Type} (A : Set (PreparationPoint O F I)) (C : CoordinatePreparation O F I)
      (valid : C.ValidOn O A) : SpecialChainOfLength 1 A C.map
  | regularization {I J : Type} (A : Set (PreparationPoint O F I)) (source : J → F ⊕ I)
      (recover : ∀ a ∈ A, ∀ b ∈ A,
        preparationLabel (regularizeBy O source a) = preparationLabel (regularizeBy O source b) →
          a.2 = b.2) :
      SpecialChainOfLength 0 A (regularizeBy O source)
  | append {m n : ℕ} {I J T : Type} {A : Set (PreparationPoint O F I)}
      {f : PreparationPoint O F I → PreparationPoint O F J}
      {g : PreparationPoint O F J → PreparationPoint O F T}
      (first : SpecialChainOfLength m A f) (last : SpecialChainOfLength n (f '' A) g) :
      SpecialChainOfLength (m + n) A (g ∘ f)
  | congr {n : ℕ} {I J : Type} {A : Set (PreparationPoint O F I)}
      {f g : PreparationPoint O F I → PreparationPoint O F J}
      (hf : SpecialChainOfLength n A f) (he : Set.EqOn f g A) : SpecialChainOfLength n A g

variable {O F}

theorem SpecialChainOfLength.toChain {n : ℕ} {I J : Type} {A : Set (PreparationPoint O F I)}
    {f : PreparationPoint O F I → PreparationPoint O F J}
    (h : SpecialChainOfLength O F n A f) : SpecialChain O F A f := by
  induction h with
  | id A => exact .id A
  | translation A C valid => exact .translation A C valid
  | regularization A source recover => exact .regularization A source recover
  | append _ _ ihf ihg => exact .append ihf ihg
  | congr _ he ih => exact .congr ih he

/-- Every special chain has a length. -/
theorem SpecialChain.exists_length {I J : Type} {A : Set (PreparationPoint O F I)}
    {f : PreparationPoint O F I → PreparationPoint O F J}
    (h : SpecialChain O F A f) : ∃ n, SpecialChainOfLength O F n A f := by
  induction h with
  | id A => exact ⟨0, .id A⟩
  | translation A C valid => exact ⟨1, .translation A C valid⟩
  | regularization A source recover => exact ⟨0, .regularization A source recover⟩
  | append _ _ ihf ihg =>
    obtain ⟨m, hm⟩ := ihf
    obtain ⟨n, hn⟩ := ihg
    exact ⟨m + n, .append hm hn⟩
  | congr _ he ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, .congr hn he⟩

/-- A length-indexed chain restricts to every subset with the same length. -/
theorem SpecialChainOfLength.restrict {n : ℕ} {I J : Type} {A B : Set (PreparationPoint O F I)}
    {f : PreparationPoint O F I → PreparationPoint O F J}
    (h : SpecialChainOfLength O F n A f) (hB : B ⊆ A) : SpecialChainOfLength O F n B f := by
  induction h with
  | id => exact .id B
  | translation _ C valid =>
    refine .translation B C ?_
    intro p hp hl
    exact valid p (Set.image_mono hB hp) hl
  | regularization _ source recover =>
    exact .regularization B source (fun a ha b hb => recover a (hB ha) b (hB hb))
  | append _ _ ihf ihg => exact .append (ihf hB) (ihg (Set.image_mono hB))
  | congr _ he ih => exact .congr (ih hB) (fun _ hx => he (hB hx))

/-- **Induction for Lemma 5.33.** Let `Good` be an invariant of sets of
prepared points and `cl` a class attached to them. Suppose that every
centripetal transformation on a good set gives a good image and one
step between the classes, and that every regularization gives a good
image with the same class. Then a special chain of length `n` on a good
set gives a good image whose class is reached in exactly `n` steps. -/
theorem SpecialChainOfLength.blowupSteps {X : Type w} (step : X → X → Prop)
    (Good : ∀ {I : Type}, Set (PreparationPoint O F I) → Prop)
    (cl : ∀ {I : Type}, Set (PreparationPoint O F I) → X)
    (translation : ∀ {I : Type} (A : Set (PreparationPoint O F I)) (C : CoordinatePreparation O F I),
      C.ValidOn O A → Good A → Good (C.map '' A) ∧ step (cl A) (cl (C.map '' A)))
    (regularization : ∀ {I J : Type} (A : Set (PreparationPoint O F I)) (source : J → F ⊕ I),
      (∀ a ∈ A, ∀ b ∈ A,
        preparationLabel (regularizeBy O source a) = preparationLabel (regularizeBy O source b) →
          a.2 = b.2) →
      Good A → Good (regularizeBy O source '' A) ∧ cl (regularizeBy O source '' A) = cl A)
    {n : ℕ} {I J : Type} {A : Set (PreparationPoint O F I)}
    {f : PreparationPoint O F I → PreparationPoint O F J}
    (h : SpecialChainOfLength O F n A f) (hA : Good A) :
    Good (f '' A) ∧ BlowupSteps step n (cl A) (cl (f '' A)) := by
  induction h with
  | id A =>
    rw [Set.image_id]
    exact ⟨hA, rfl⟩
  | translation A C valid =>
    obtain ⟨good, hs⟩ := translation A C valid hA
    exact ⟨good, cl (C.map '' A), hs, rfl⟩
  | regularization A source recover =>
    obtain ⟨good, hc⟩ := regularization A source recover hA
    exact ⟨good, hc.symm⟩
  | @append m n _ _ _ A f g _ _ ihf ihg =>
    obtain ⟨goodF, hF⟩ := ihf hA
    obtain ⟨goodG, hG⟩ := ihg goodF
    rw [Set.image_comp]
    exact ⟨goodG, blowupSteps_trans step hF hG⟩
  | congr _ he ih =>
    rw [← he.image_eq]
    exact ih hA

/-- The lift of an RV object, written as prepared points. The RV tuple is
the point of the object and the field coordinates represent its
structure map. -/
@[expose] def liftPreparationPoints {k a : ℕ} (D : Set (Fin a → RV0 O))
    (label : D → Fin k → RV0 O) : Set (PreparationPoint O (Fin k) (Fin a)) :=
  {p | ∃ u : D, u.val = p.2 ∧ label u = rv O ∘ p.1}

/-- A lift is an RV-pullback. -/
theorem liftPreparationPoints_hull {k a : ℕ} (D : Set (Fin a → RV0 O))
    (label : D → Fin k → RV0 O) :
    preparationHull O (liftPreparationPoints D label) = liftPreparationPoints D label := by
  refine Set.Subset.antisymm ?_
    (fun p hp => (⟨p, hp, rfl⟩ : preparationLabel p ∈ preparationLabel '' _))
  rintro p ⟨q, ⟨u, hu, hl⟩, he⟩
  have h₁ : (preparationLabel q).1 = (preparationLabel p).1 := congrArg Prod.fst he
  have h₂ : (preparationLabel q).2 = (preparationLabel p).2 := congrArg Prod.snd he
  exact ⟨u, hu.trans h₂, hl.trans h₁⟩

end GeneralizedEuler.Section5
