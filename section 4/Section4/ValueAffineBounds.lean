module

public import Section4.AffineLifts
public import Mathlib.Algebra.Order.Module.Basic

/-! Affine maps in an ordered exponent module carry bounded sets to
bounded sets. The bound uses the coefficients and a bound on the input. -/

public section

namespace GeneralizedEuler.Section4

open Set

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  {I J : Type*} [Fintype I] [Fintype J]

/-- Uniform order boundedness of all entries of all tuples. -/
@[expose] def ValueTupleBounded (D : Set (I → V)) : Prop :=
  ∃ b : V, 0 ≤ b ∧ ∀ x ∈ D, ∀ i, |x i| ≤ b

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [Fintype I] [Fintype J] in
theorem ValueTupleBounded.image_reindex {D : Set (I → V)} (hD : ValueTupleBounded D) (p : J → I) :
    ValueTupleBounded ((fun x => x ∘ p) '' D) := by
  obtain ⟨b, hb, h⟩ := hD
  refine ⟨b, hb, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i
  exact h x hx (p i)

omit [Fintype J] in
/-- A single affine row sends a bounded set into a bounded interval. -/
theorem affine_row_bounds (a : I → F) (s : V) (D : Set (I → V)) (hD : ValueTupleBounded D) :
    ∃ b : V, 0 ≤ b ∧ ∀ x ∈ D, |(∑ i, a i • x i) + s| ≤ b := by
  obtain ⟨b,hb,bound⟩ := hD
  refine ⟨(∑ i, |a i| • b) + |s|, add_nonneg (Finset.sum_nonneg fun _ _ => smul_nonneg (abs_nonneg _) hb)
    (abs_nonneg _), fun x hx => ?_⟩
  calc
    |(∑ i, a i • x i) + s| ≤ |∑ i, a i • x i| + |s| := abs_add_le _ _
    _ ≤ (∑ i, |a i| • b) + |s| := by
      apply add_le_add _ le_rfl
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_smul]
      exact smul_le_smul_of_nonneg_left (bound x hx i) (abs_nonneg _)

theorem ValueTupleBounded.image_affine {D : Set (I → V)} (hD : ValueTupleBounded D)
    (A : Matrix J I F) (s : J → V) : ValueTupleBounded ((fun x => actRows A x + s) '' D) := by
  classical
  choose bound nonnegative works using fun j => affine_row_bounds (A j) (s j) D hD
  refine ⟨∑ j, bound j, Finset.sum_nonneg fun j _ => nonnegative j, ?_⟩
  rintro y ⟨x,hx,rfl⟩ j
  exact (works j x hx).trans (Finset.single_le_sum (fun i _ => nonnegative i) (Finset.mem_univ j))

end GeneralizedEuler.Section4
