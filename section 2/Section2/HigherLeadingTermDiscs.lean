module

public import Section2.HigherLeadingTerm
public import Section2.DiscCodes
import all Section2.DiscCodes

/-! Notation 2.34 for the quotients RVγ. Their fibers are discs, so RVγ
is a subset of the disc codes, and RVγ inherits a linear order from the
field. A disc 𝔟 with a point b and rad(𝔟) ≤ v(b) + γ is a union of
rvγ fibers.

Radii are multiplicative, as in `ValuativeDisc`. The additive radius γ ≥ 0
is the multiplicative `r` with `r ≠ 0` and `r ≤ 1`. A disc of
multiplicative radius `s` has additive radius at most v(b) + γ exactly when
`r * O.valuation b ≤ s`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

variable {K : Type*} [Field K] (O : ValuationSubring K)

theorem higherRv_radius_ne_zero {r : O.ValueGroup} (hr : r ≠ 0) {x : K} (hx : x ≠ 0) :
    r * O.valuation x ≠ 0 :=
  mul_ne_zero hr ((map_ne_zero O.valuation).mpr hx)

section Codes

variable {r : O.ValueGroup} (hr : r ≠ 0) (hr₁ : r ≤ 1)

/-- The fiber of rvγ through a nonzero point is the open disc of
additive radius v(x) + γ about it. -/
theorem higherRv_fiber_eq_openDisc {x : K} (hx : x ≠ 0) :
    higherRv O r hr hr₁ ⁻¹' {higherRv O r hr hr₁ x} = openDisc O x (r * O.valuation x) := by
  ext y
  exact higherRv_eq_iff O hr hr₁ hx

/-- The augmented value rvγ(0) = 0 has the singleton fiber. -/
theorem higherRv_fiber_zero : higherRv O r hr hr₁ ⁻¹' {0} = {0} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, higherRv_eq_zero_iff]

/-- The value is constant on the fibers of rvγ. -/
theorem valuation_eq_of_higherRv_eq {x y : K}
    (h : higherRv O r hr hr₁ x = higherRv O r hr hr₁ y) : O.valuation x = O.valuation y := by
  by_cases hy : y = 0
  · subst y
    rw [map_zero, higherRv_eq_zero_iff] at h
    rw [h]
  have hxy : O.valuation (x - y) < r * O.valuation y := (higherRv_eq_iff O hr hr₁ hy).mp h
  exact O.valuation.map_eq_of_sub_lt (hxy.trans_le (mul_le_of_le_one_left zero_le hr₁))

/-- The disc rvγ⁻¹(rvγ(a)) presented from a representative `a`. -/
@[expose]
def higherRvDiscCodeOf (a : K) : DiscCode O := by
  classical
  exact if ha : a = 0 then closedDiscCode O 0 0
    else openDiscCode O a (r * O.valuation a) (higherRv_radius_ne_zero O hr ha)

theorem higherRvDiscCodeOf_points (a : K) :
    DiscCode.points O (higherRvDiscCodeOf O hr a) =
      higherRv O r hr hr₁ ⁻¹' {higherRv O r hr hr₁ a} := by
  classical
  by_cases h0 : a = 0
  · rw [higherRvDiscCodeOf, dite_eq_left h0, closedDiscCode_zero_points, h0, map_zero,
      higherRv_fiber_zero]
  · rw [higherRvDiscCodeOf, dite_eq_right h0, openDiscCode_points,
      higherRv_fiber_eq_openDisc O hr hr₁ h0]

/-- The code in DC of an rvγ fiber. A nonzero class is the open disc of
additive radius v(a) + γ about any representative `a`. The class of zero
is the point zero, a closed disc of radius ∞. -/
@[expose]
def higherRvDiscCode (q : HigherRV0 O r hr hr₁) : DiscCode O :=
  higherRvDiscCodeOf O hr (Classical.choose (higherRv_surjective O hr hr₁ q))

/-- The code of a class has exactly the class as its points. -/
theorem higherRvDiscCode_points (q : HigherRV0 O r hr hr₁) :
    DiscCode.points O (higherRvDiscCode O hr hr₁ q) = higherRv O r hr hr₁ ⁻¹' {q} := by
  rw [higherRvDiscCode, higherRvDiscCodeOf_points O hr hr₁,
    Classical.choose_spec (higherRv_surjective O hr hr₁ q)]

theorem higherRvDiscCode_higherRv {x : K} (hx : x ≠ 0) :
    higherRvDiscCode O hr hr₁ (higherRv O r hr hr₁ x) =
      openDiscCode O x (r * O.valuation x) (higherRv_radius_ne_zero O hr hx) := by
  apply DiscCode.points_injective O
  rw [higherRvDiscCode_points, openDiscCode_points, higherRv_fiber_eq_openDisc O hr hr₁ hx]

theorem higherRvDiscCode_zero :
    higherRvDiscCode O hr hr₁ 0 = closedDiscCode O 0 0 := by
  apply DiscCode.points_injective O
  rw [higherRvDiscCode_points, closedDiscCode_zero_points, higherRv_fiber_zero]

/-- RVγ is a subset of DC. -/
theorem higherRvDiscCode_injective : Function.Injective (higherRvDiscCode O hr hr₁) := by
  intro q q' h
  have hp := congrArg (DiscCode.points O) h
  rw [higherRvDiscCode_points, higherRvDiscCode_points] at hp
  obtain ⟨x, rfl⟩ := higherRv_surjective O hr hr₁ q
  have hx : x ∈ higherRv O r hr hr₁ ⁻¹' {higherRv O r hr hr₁ x} := rfl
  rw [hp] at hx
  exact hx

theorem mem_higherRvDiscCode_iff {q : HigherRV0 O r hr hr₁} {x : K} :
    x ∈ DiscCode.points O (higherRvDiscCode O hr hr₁ q) ↔ higherRv O r hr hr₁ x = q := by
  rw [higherRvDiscCode_points]
  rfl

end Codes

section Order

variable [LinearOrder K] [IsStrictOrderedRing K] {r : O.ValueGroup} (hr : r ≠ 0) (hr₁ : r ≤ 1)

/-- The fibers of rvγ are order-convex, since each is a disc. -/
theorem higherRv_fiber_ordConnected (hO : IsOrderConvex O) (q : HigherRV0 O r hr hr₁) :
    Set.OrdConnected (higherRv O r hr hr₁ ⁻¹' {q}) := by
  obtain ⟨y, rfl⟩ := higherRv_surjective O hr hr₁ q
  by_cases hy : y = 0
  · subst y
    rw [map_zero, higherRv_fiber_zero]
    exact Set.ordConnected_singleton
  rw [higherRv_fiber_eq_openDisc O hr hr₁ hy]
  exact valuativeDisc_ordConnected O hO y (Set.Iio (r * O.valuation y))
    (fun {_ _} hab hb => lt_of_le_of_lt hab hb)

private theorem higherRvQuotient_fiber_ordConnected (hO : IsOrderConvex O)
    (q : Quotient (Setoid.ker (higherRv O r hr hr₁))) :
    Set.OrdConnected (Quotient.mk _ ⁻¹' {q}) := by
  induction q using Quotient.inductionOn with
  | h y =>
    have hset : Quotient.mk (Setoid.ker (higherRv O r hr hr₁)) ⁻¹' {⟦y⟧} =
        higherRv O r hr hr₁ ⁻¹' {higherRv O r hr hr₁ y} := by
      ext x
      exact Quotient.eq
    rw [hset]
    exact higherRv_fiber_ordConnected O hr hr₁ hO _

private abbrev higherRvQuotientEquiv :
    Quotient (Setoid.ker (higherRv O r hr hr₁)) ≃ HigherRV0 O r hr hr₁ :=
  Setoid.quotientKerEquivOfSurjective (higherRv O r hr hr₁) (higherRv_surjective O hr hr₁)

/-- The ordering of RVγ inherited from VF in Notation 2.34. The class of
zero lies between the classes of negative and positive elements. -/
@[instance_reducible]
def higherRvLinearOrder (hO : IsOrderConvex O) : LinearOrder (HigherRV0 O r hr hr₁) := by
  classical
  letI := higherRvQuotient_fiber_ordConnected O hr hr₁ hO
  exact LinearOrder.lift' (higherRvQuotientEquiv O hr hr₁).symm
    (higherRvQuotientEquiv O hr hr₁).symm.injective

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem higherRvQuotientEquiv_symm (x : K) :
    (higherRvQuotientEquiv O hr hr₁).symm (higherRv O r hr hr₁ x) = ⟦x⟧ :=
  (higherRvQuotientEquiv O hr hr₁).symm_apply_eq.mpr rfl

theorem higherRv_le_higherRv_iff (hO : IsOrderConvex O) {x y : K} :
    letI := higherRvLinearOrder O hr hr₁ hO
    higherRv O r hr hr₁ x ≤ higherRv O r hr hr₁ y ↔
      x ≤ y ∨ higherRv O r hr hr₁ x = higherRv O r hr hr₁ y := by
  classical
  let h := higherRvQuotient_fiber_ordConnected O hr hr₁ hO
  change (higherRvQuotientEquiv O hr hr₁).symm (higherRv O r hr hr₁ x) ≤
    (higherRvQuotientEquiv O hr hr₁).symm (higherRv O r hr hr₁ y) ↔ _
  rw [higherRvQuotientEquiv_symm, higherRvQuotientEquiv_symm]
  exact @Quotient.mk_le_mk _ _ _ h _ _

theorem higherRv_lt_higherRv_iff (hO : IsOrderConvex O) {x y : K} :
    letI := higherRvLinearOrder O hr hr₁ hO
    higherRv O r hr hr₁ x < higherRv O r hr hr₁ y ↔
      x < y ∧ higherRv O r hr hr₁ x ≠ higherRv O r hr hr₁ y := by
  classical
  let h := higherRvQuotient_fiber_ordConnected O hr hr₁ hO
  change (higherRvQuotientEquiv O hr hr₁).symm (higherRv O r hr hr₁ x) <
    (higherRvQuotientEquiv O hr hr₁).symm (higherRv O r hr hr₁ y) ↔ _
  rw [higherRvQuotientEquiv_symm, higherRvQuotientEquiv_symm]
  exact @Quotient.mk_lt_mk _ _ _ h _ _

/-- The strict order of RVγ compares all representatives of two classes. -/
theorem higherRv_lt_iff_all_representatives (hO : IsOrderConvex O)
    {q q' : HigherRV0 O r hr hr₁} :
    letI := higherRvLinearOrder O hr hr₁ hO
    q < q' ↔ ∀ x y : K, higherRv O r hr hr₁ x = q → higherRv O r hr hr₁ y = q' → x < y := by
  constructor
  · intro h x y hx hy
    exact ((higherRv_lt_higherRv_iff O hr hr₁ hO).mp (hx ▸ hy ▸ h)).1
  · intro h
    obtain ⟨x, rfl⟩ := higherRv_surjective O hr hr₁ q
    obtain ⟨y, rfl⟩ := higherRv_surjective O hr hr₁ q'
    exact (higherRv_lt_higherRv_iff O hr hr₁ hO).mpr
      ⟨h x y rfl rfl, fun heq => (lt_irrefl x) (h x x rfl heq)⟩

/-- The embedding of RVγ in DC is ordered as in VF: one class is below
another exactly when every point of its disc is below every point of the
other disc. -/
theorem higherRvDiscCode_lt_iff (hO : IsOrderConvex O) {q q' : HigherRV0 O r hr hr₁} :
    letI := higherRvLinearOrder O hr hr₁ hO
    q < q' ↔ ∀ x ∈ DiscCode.points O (higherRvDiscCode O hr hr₁ q),
      ∀ y ∈ DiscCode.points O (higherRvDiscCode O hr hr₁ q'), x < y := by
  simp only [mem_higherRvDiscCode_iff]
  refine (higherRv_lt_iff_all_representatives O hr hr₁ hO).trans ?_
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩

end Order

section Unions

variable {r : O.ValueGroup} (hr : r ≠ 0) (hr₁ : r ≤ 1)

private theorem fiber_step {r : O.ValueGroup} (hr₁ : r ≤ 1) {b x y : K} {s : O.ValueGroup}
    (hy : O.valuation (y - x) < r * O.valuation x) (hs : r * O.valuation b ≤ s)
    (hxb : O.valuation b < O.valuation x → O.valuation x ≤ s) :
    O.valuation (y - x) ≤ s := by
  rcases le_or_gt (O.valuation x) (O.valuation b) with hle | hlt
  · exact (hy.trans_le (mul_le_mul_right hle r)).le.trans hs
  · exact (hy.trans_le (mul_le_of_le_one_left zero_le hr₁)).le.trans (hxb hlt)

private theorem fiber_step_lt {r : O.ValueGroup} (hr₁ : r ≤ 1) {b x y : K} {s : O.ValueGroup}
    (hy : O.valuation (y - x) < r * O.valuation x) (hs : r * O.valuation b ≤ s)
    (hxb : O.valuation b < O.valuation x → O.valuation x < s) :
    O.valuation (y - x) < s := by
  rcases le_or_gt (O.valuation x) (O.valuation b) with hle | hlt
  · exact (hy.trans_le (mul_le_mul_right hle r)).trans_le hs
  · exact (hy.trans_le (mul_le_of_le_one_left zero_le hr₁)).trans (hxb hlt)

/-- Notation 2.34 for a closed disc: if b ∈ 𝔟 and rad(𝔟) ≤ v(b) + γ, every
rvγ fiber meeting 𝔟 lies in 𝔟. -/
theorem closedDisc_union_higherRv_fibers {b c : K} {s : O.ValueGroup}
    (hb : b ∈ closedDisc O c s) (hs : r * O.valuation b ≤ s) {x : K}
    (hx : x ∈ closedDisc O c s) :
    {y | higherRv O r hr hr₁ y = higherRv O r hr hr₁ x} ⊆ closedDisc O c s := by
  intro y hy
  change higherRv O r hr hr₁ y = higherRv O r hr hr₁ x at hy
  by_cases hx0 : x = 0
  · subst x
    rw [map_zero, higherRv_eq_zero_iff] at hy
    rwa [hy]
  have hyx : O.valuation (y - x) < r * O.valuation x := (higherRv_eq_iff O hr hr₁ hx0).mp hy
  have hx' : O.valuation (x - c) ≤ s := hx
  have hb' : O.valuation (b - c) ≤ s := hb
  have step : O.valuation (y - x) ≤ s := by
    refine fiber_step O hr₁ hyx hs (fun hlt => ?_)
    have hxb : O.valuation (x - b) = O.valuation x :=
      O.valuation.map_eq_of_sub_lt (by
        rw [sub_sub_cancel_left, O.valuation.map_neg]
        exact hlt)
    rw [← hxb, ← sub_sub_sub_cancel_right x b c]
    exact (O.valuation.map_sub _ _).trans (max_le hx' hb')
  change O.valuation (y - c) ≤ s
  rw [← sub_add_sub_cancel y x c]
  exact (O.valuation.map_add _ _).trans (max_le step hx')

/-- Notation 2.34 for an open disc. -/
theorem openDisc_union_higherRv_fibers {b c : K} {s : O.ValueGroup}
    (hb : b ∈ openDisc O c s) (hs : r * O.valuation b ≤ s) {x : K}
    (hx : x ∈ openDisc O c s) :
    {y | higherRv O r hr hr₁ y = higherRv O r hr hr₁ x} ⊆ openDisc O c s := by
  intro y hy
  change higherRv O r hr hr₁ y = higherRv O r hr hr₁ x at hy
  by_cases hx0 : x = 0
  · subst x
    rw [map_zero, higherRv_eq_zero_iff] at hy
    rwa [hy]
  have hyx : O.valuation (y - x) < r * O.valuation x := (higherRv_eq_iff O hr hr₁ hx0).mp hy
  have hx' : O.valuation (x - c) < s := hx
  have hb' : O.valuation (b - c) < s := hb
  have step : O.valuation (y - x) < s := by
    refine fiber_step_lt O hr₁ hyx hs (fun hlt => ?_)
    have hxb : O.valuation (x - b) = O.valuation x :=
      O.valuation.map_eq_of_sub_lt (by
        rw [sub_sub_cancel_left, O.valuation.map_neg]
        exact hlt)
    rw [← hxb, ← sub_sub_sub_cancel_right x b c]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hx' hb')
  change O.valuation (y - c) < s
  rw [← sub_add_sub_cancel y x c]
  exact (O.valuation.map_add _ _).trans_lt (max_lt step hx')

/-- A set containing the rvγ fiber of each of its points is the union of
the discs coded by the classes it meets. -/
theorem eq_iUnion_higherRvDiscCode_of_saturated {S : Set K}
    (hS : ∀ x ∈ S, {y | higherRv O r hr hr₁ y = higherRv O r hr hr₁ x} ⊆ S) :
    S = ⋃ q ∈ higherRv O r hr hr₁ '' S, DiscCode.points O (higherRvDiscCode O hr hr₁ q) := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, mem_higherRvDiscCode_iff, exists_prop]
  constructor
  · intro hy
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hyx⟩
    exact hS x hx hyx

/-- Notation 2.34. If ⌜𝔟⌝ ∈ DC, b ∈ 𝔟 and rad(𝔟) ≤ v(b) + γ, then 𝔟 is a
union of discs rvγ⁻¹(⌜𝔞⌝) with ⌜𝔞⌝ ∈ RVγ. The hypothesis is read off a
description `d` of the code. -/
theorem DiscDescription.eq_iUnion_higherRvDiscCode (d : DiscDescription O) {b : K}
    (hb : b ∈ d.points) (hs : r * O.valuation b ≤ d.radius) :
    d.points = ⋃ q ∈ higherRv O r hr hr₁ '' d.points,
      DiscCode.points O (higherRvDiscCode O hr hr₁ q) := by
  apply eq_iUnion_higherRvDiscCode_of_saturated O hr hr₁
  intro x hx
  cases d with
  | openDisc c s hne => exact openDisc_union_higherRv_fibers O hr hr₁ hb hs hx
  | closedDisc c s => exact closedDisc_union_higherRv_fibers O hr hr₁ hb hs hx

/-- The same criterion stated for the code of the disc. -/
theorem DiscCode.exists_higherRv_union (d : DiscDescription O) {b : K}
    (hb : b ∈ DiscCode.points O (Quotient.mk _ d)) (hs : r * O.valuation b ≤ d.radius) :
    ∃ Q : Set (HigherRV0 O r hr hr₁), DiscCode.points O (Quotient.mk _ d) =
      ⋃ q ∈ Q, DiscCode.points O (higherRvDiscCode O hr hr₁ q) :=
  ⟨_, DiscDescription.eq_iUnion_higherRvDiscCode O hr hr₁ d hb hs⟩

end Unions

end GeneralizedEuler.Section2
