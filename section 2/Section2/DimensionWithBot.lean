module

public import Section2.Dimension
public import Mathlib.Order.WithBot
public import Mathlib.Topology.GDelta.Basic

public section

namespace GeneralizedEuler.Section2

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The dimension of an empty set is minus infinity. On nonempty sets
the natural number supplied by the projection or VF arity calculation
is the dimension. -/
noncomputable def dimensionWithBot {α : Type*} (D : Set α) (arity : ℕ) : WithBot ℕ := by
  classical
  exact if D.Nonempty then (arity : WithBot ℕ) else ⊥

@[simp] theorem dimensionWithBot_empty {α : Type*} (arity : ℕ) :
    dimensionWithBot (∅ : Set α) arity = ⊥ := by simp [dimensionWithBot]

theorem dimensionWithBot_of_nonempty {α : Type*} {D : Set α} (hD : D.Nonempty) (arity : ℕ) :
    dimensionWithBot D arity = (arity : WithBot ℕ) := by simp [dimensionWithBot,hD]

@[simp] theorem dimensionWithBot_eq_bot_iff {α : Type*} {D : Set α} {k : ℕ} :
    dimensionWithBot D k = ⊥ ↔ D = ∅ := by
  rcases D.eq_empty_or_nonempty with rfl | h
  · simp
  · simp [dimensionWithBot_of_nonempty h,h.ne_empty]

noncomputable abbrev projectionDimensionWithBot (D : Set (Fin n → X)) : WithBot ℕ :=
  dimensionWithBot D (projectionDimension D)

noncomputable abbrev vfDimensionWithBot {Y : Type*} (D : Set ((Fin n → X) × Y)) : WithBot ℕ :=
  dimensionWithBot D (vfDimension D)

/-- The projection formula in 2.25, including the empty set. -/
theorem projectionDimensionWithBot_eq_coe_iff {D : Set (Fin n → X)} {k : ℕ} :
    projectionDimensionWithBot D = (k : WithBot ℕ) ↔
      HasInteriorProjection (k := k) D ∧ projectionDimension D ≤ k := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [projectionDimensionWithBot,HasInteriorProjection]
  · rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hD, WithBot.coe_inj]
    constructor
    · rintro rfl
      exact ⟨hasInteriorProjection_projectionDimension hD,le_rfl⟩
    · rintro ⟨h,h'⟩
      exact h'.antisymm (le_projectionDimension h)

/-- A projected union can have interior only if one of its projected
pieces does, provided that empty-interior projections are nowhere dense. -/
theorem projectionDimensionWithBot_union_le {A B : Set (Fin n → X)}
    (tameA : ∀ k (p : Fin k ↪ Fin n), interior (coordinateProjection p '' A) = ∅ →
      IsNowhereDense (coordinateProjection p '' A))
    (tameB : ∀ k (p : Fin k ↪ Fin n), interior (coordinateProjection p '' B) = ∅ →
      IsNowhereDense (coordinateProjection p '' B)) :
    projectionDimensionWithBot (A ∪ B) ≤
      max (projectionDimensionWithBot A) (projectionDimensionWithBot B) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty (hA.mono Set.subset_union_left),
    projectionDimensionWithBot, dimensionWithBot_of_nonempty hA,
    projectionDimensionWithBot, dimensionWithBot_of_nonempty hB, ← WithBot.coe_max]
  apply WithBot.coe_le_coe.mpr
  apply projectionDimension_le_iff.mpr
  intro k p hk
  have emptyA : interior (coordinateProjection p '' A) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (projectionDimension_le_iff.mp (le_refl _) k p
      ((le_max_left _ _).trans_lt hk))
  have emptyB : interior (coordinateProjection p '' B) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (projectionDimension_le_iff.mp (le_refl _) k p
      ((le_max_right _ _).trans_lt hk))
  rw [Set.image_union]
  have h := (tameA k p emptyA).union (tameB k p emptyB)
  change interior (closure _) = ∅ at h
  exact Set.not_nonempty_iff_eq_empty.mpr
    (Set.eq_empty_of_subset_empty (h ▸ interior_mono subset_closure))

/-- For every finite dimension, an RV fiber attaining it exists. -/
theorem vfDimensionWithBot_attained {Y : Type*} {D : Set ((Fin n → X) × Y)} {k : ℕ}
    (h : vfDimensionWithBot D = (k : WithBot ℕ)) :
    ∃ y, projectionDimensionWithBot (sortedFiber D y) = (k : WithBot ℕ) := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp [vfDimensionWithBot] at h
  rw [vfDimensionWithBot,dimensionWithBot_of_nonempty hD,WithBot.coe_inj] at h
  obtain ⟨y,hy,he⟩ := exists_nonempty_fiber_projectionDimension_eq_vfDimension hD
  exact ⟨y,(dimensionWithBot_of_nonempty hy _).trans (congrArg _ (he.trans h))⟩

end GeneralizedEuler.Section2
