module

public import Section2.DimensionWithBot

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 Set

/-- The dimension of the largest RV fiber, with the empty set in
dimension minus infinity. -/
def mixedRVFiberDimension {F V : Type*} [TopologicalSpace V] {m : ℕ}
    (A : Set (F × (Fin m → V))) : WithBot ℕ :=
  sSup (Set.range fun a : F => projectionDimensionWithBot {t | (a,t) ∈ A})

private theorem projectionDimensionWithBot_le_ambient {V : Type*} [TopologicalSpace V]
    {m : ℕ} (D : Set (Fin m → V)) : projectionDimensionWithBot D ≤ (m : WithBot ℕ) := by
  rcases D.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [projectionDimensionWithBot,dimensionWithBot_of_nonempty h]
    apply WithBot.coe_le_coe.mpr
    apply projectionDimension_le_iff.mpr
    intro d p hd
    have hp : d ≤ m := by simpa using Fintype.card_le_of_injective p p.injective
    exact (hd.not_ge hp).elim

theorem isLUB_rvFiberDimension {F V : Type*} [Nonempty F] [TopologicalSpace V] {m : ℕ}
    (A : Set (F × (Fin m → V))) :
    IsLUB (range fun a : F => projectionDimensionWithBot {t | (a,t) ∈ A})
      (mixedRVFiberDimension A) :=
  isLUB_csSup (range_nonempty _) ⟨m,by
    rintro _ ⟨a,rfl⟩
    exact projectionDimensionWithBot_le_ambient _⟩

end GeneralizedEuler.Section4
