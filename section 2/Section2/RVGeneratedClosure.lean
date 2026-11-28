module

public import Section2.GeneratedSubstructure
public import Section2.RVReduct
public import Section2.RVAgreement
public import Mathlib.Order.Closure

/-! Relative term closure on the RV sort of a two-sorted structure. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder Set

variable {L : Language} {E : Type*} {X : TCsort → Type*}
  {M : SortedStructure L E X}

namespace SortedSubstructure

@[expose] def rvNames (S : SortedSubstructure M) (R : Set (X .rv)) :
    ∀ s, ((S.carrier s : Type _) ⊕ RVVariables R s) → X s :=
  fun s => Sum.elim Subtype.val (rvTermAssignment Subtype.val s)

/-- Adjoin only auxiliary parameters, leaving the choice of their field
representatives out of the generators. -/
@[expose] def adjoinRV (S : SortedSubstructure M) (R : Set (X .rv)) : SortedSubstructure M :=
  M.termGenerated (S.rvNames R)

theorem subset_adjoinRV (S : SortedSubstructure M) (R : Set (X .rv)) :
    ∀ s, S.carrier s ⊆ (S.adjoinRV R).carrier s :=
  fun s x hx => (M.termGeneratedAssignment (S.rvNames R) s (.inl ⟨x, hx⟩)).property

theorem subset_adjoinRV_rv (S : SortedSubstructure M) (R : Set (X .rv)) :
    R ⊆ (S.adjoinRV R).carrier .rv :=
  fun x hx => (M.termGeneratedAssignment (S.rvNames R) .rv (.inr ⟨x, hx⟩)).property

theorem adjoinRV_le {S B : SortedSubstructure M} {R : Set (X .rv)}
    (hS : ∀ s, S.carrier s ⊆ B.carrier s) (hR : R ⊆ B.carrier .rv) :
    ∀ s, (S.adjoinRV R).carrier s ⊆ B.carrier s := by
  let x (s : TCsort) (i : (S.carrier s : Type _) ⊕ RVVariables R s) : B.carrier s :=
    ⟨S.rvNames R s i, by
      rcases i with i | i
      · exact hS s i.property
      · cases s
        · exact i.elim
        · exact hR i.property⟩
  exact M.termGenerated_le B x

theorem adjoinRV_mono (S : SortedSubstructure M) {R U : Set (X .rv)} (h : R ⊆ U) :
    ∀ s, (S.adjoinRV R).carrier s ⊆ (S.adjoinRV U).carrier s :=
  adjoinRV_le (S.subset_adjoinRV U) (h.trans (S.subset_adjoinRV_rv U))

theorem adjoinRV_insert (S : SortedSubstructure M) (R : Set (X .rv)) (t : X .rv) (s : TCsort) :
    (S.adjoinRV (insert t R)).carrier s = ((S.adjoinRV R).adjoinRV {t}).carrier s := by
  refine (adjoinRV_le ?_ ?_ s).antisymm (adjoinRV_le ?_ ?_ s)
  · exact fun j => (S.subset_adjoinRV R j).trans ((S.adjoinRV R).subset_adjoinRV {t} j)
  · intro x hx
    rcases hx with rfl | hx
    · exact (S.adjoinRV R).subset_adjoinRV_rv _ (mem_singleton _)
    · exact (S.adjoinRV R).subset_adjoinRV {t} .rv (S.subset_adjoinRV_rv R hx)
  · exact S.adjoinRV_mono (subset_insert _ _)
  · intro x hx
    obtain rfl := mem_singleton_iff.mp hx
    exact S.subset_adjoinRV_rv _ (mem_insert _ _)

theorem adjoinRV_range (S : SortedSubstructure M) {I : Type*} (p : I → X .rv) (s : TCsort) :
    (S.adjoinRV (range p)).carrier s =
      (M.termGenerated (fun j => Sum.elim (Subtype.val : S.carrier j → X j) (rvTermAssignment p j))).carrier s := by
  let names (j : TCsort) : (S.carrier j : Type _) ⊕ RVVariables I j → X j :=
    Sum.elim Subtype.val (rvTermAssignment p j)
  let C := M.termGenerated names
  let B := S.adjoinRV (range p)
  refine (adjoinRV_le ?_ ?_ s).antisymm ?_
  · exact fun j x hx => (M.termGeneratedAssignment names j (.inl ⟨x, hx⟩)).property
  · rintro x ⟨i, rfl⟩
    exact (M.termGeneratedAssignment names .rv (.inr i)).property
  let x (j : TCsort) (i : (S.carrier j : Type _) ⊕ RVVariables I j) : B.carrier j := ⟨names j i, by
    rcases i with i | i
    · exact S.subset_adjoinRV _ j i.property
    · cases j
      · exact i.elim
      · exact S.subset_adjoinRV_rv _ (mem_range_self i)⟩
  exact M.termGenerated_le B x s

@[expose] def rvClosure (S : SortedSubstructure M) : ClosureOperator (Set (X .rv)) where
  toFun R := (S.adjoinRV R).carrier .rv
  monotone' _ _ h := S.adjoinRV_mono h .rv
  le_closure' := S.subset_adjoinRV_rv
  idempotent' R := (adjoinRV_le (S.subset_adjoinRV R) Subset.rfl .rv).antisymm (S.subset_adjoinRV_rv _)

theorem rvClosure_finite (S : SortedSubstructure M) {R : Set (X .rv)} {r : X .rv}
    (hr : r ∈ S.rvClosure R) : ∃ U ⊆ R, U.Finite ∧ r ∈ S.rvClosure U := by
  obtain ⟨t, rfl⟩ := hr
  suffices full : ∀ {s} (t : SortedTerm L E (fun s => (S.carrier s : Type _) ⊕ RVVariables R s) s),
      ∃ U ⊆ R, U.Finite ∧ t.realize M (S.rvNames R) ∈ (S.adjoinRV U).carrier s from full t
  intro s t
  induction t with
  | @var s i =>
    rcases i with i | i
    · exact ⟨∅, empty_subset _, finite_empty, S.subset_adjoinRV ∅ _ i.property⟩
    · cases s
      · exact i.elim
      · exact ⟨{i.val}, singleton_subset_iff.mpr i.property, finite_singleton _, S.subset_adjoinRV_rv _ (mem_singleton _)⟩
  | app f ts ih =>
    choose U hUR hFin hMem using ih
    refine ⟨⋃ i, U i, iUnion_subset hUR, finite_iUnion hFin, ?_⟩
    exact (S.adjoinRV (⋃ i, U i)).closed f _ (fun i => S.adjoinRV_mono (subset_iUnion U i) _ (hMem i))

end SortedSubstructure

end GeneralizedEuler.Section2
