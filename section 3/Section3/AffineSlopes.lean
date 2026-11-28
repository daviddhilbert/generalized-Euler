module

public import Section2.DiscCodes
public import Section3.Monotonicity

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- Definition 3.35, with the nonzero slope in RV. -/
def RVAffineOn (A : Set K) (f : K → K) (t : RV O) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, rv O (f a - f b) = (t : RV0 O) * rv O (a - b)

def ValAffineOn (A : Set K) (f : K → K) (s : O.ValueGroup) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, O.valuation (f a - f b) = s * O.valuation (a - b)

theorem RVAffineOn.toValAffine {A : Set K} {f : K → K} {t : RV O}
    (h : RVAffineOn O A f t) : ValAffineOn O A f (unsignedValueUnit O t) := by
  intro a ha b hb
  simpa using congrArg (unsignedValue O) (h a ha b hb)

/-- An affine map with the intermediate value property on an open disc
fills the open disc at the radius prescribed by its slope. -/
theorem RVAffineOn.image_openDisc [LinearOrder K] [IsStrictOrderedRing K]
    (hO : IsOrderConvex O) {a : K} {r : O.ValueGroup} (hr : r ≠ 0) {f : K → K} {t : RV O}
    (h : RVAffineOn O (openDisc O a r) f t)
    (ivt : ∀ x ∈ openDisc O a r, ∀ y ∈ openDisc O a r, ∀ w ∈ Set.uIcc (f x) (f y),
      ∃ z ∈ Set.uIcc x y, f z = w) :
    f '' openDisc O a r = openDisc O (f a) (unsignedValueUnit O t * r) := by
  let := rvLinearOrder O hO
  let s := unsignedValueUnit O t
  have hs : 0 < s := (pos_iff_ne_zero).mpr ((Group.isUnit t).map (unsignedValueUnit O)).ne_zero
  have ha := mem_openDisc_center O hr a
  have conv := image_ordConnected_of_intermediate_values
    (valuativeDisc_ordConnected O hO a (Set.Iio r) (fun _ _ hab hb => hab.trans_lt hb)) ivt
  have ha' := Set.mem_image_of_mem f ha
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change O.valuation (f x - f a) < s * r
    rw [h.toValAffine O x hx a ha]
    exact mul_lt_mul_of_pos_left hx hs
  · intro y hy
    by_cases eq : y = f a
    · exact eq.symm ▸ ha'
    let d := y - f a
    have hd : d ≠ 0 := sub_ne_zero.mpr eq
    obtain ⟨u, hu⟩ := rv_surjective O (t : RV0 O)
    have hu0 : u ≠ 0 := (rv_eq_zero_iff O).not.mp (hu.trans_ne WithZero.coe_ne_zero)
    have hsu : O.valuation u = s := by simpa [s] using congrArg (unsignedValue O) hu
    let x := a + (d + d) / u
    have dx : x - a = (d + d) / u := add_sub_cancel_left _ _
    have twice : O.valuation (d + d) ≤ O.valuation d := by simpa using O.valuation.map_add d d
    have hx : x ∈ openDisc O a r := by
      change O.valuation (x - a) < r
      rw [dx, map_div₀, hsu, div_lt_iff₀ hs, mul_comm]
      exact twice.trans_lt hy
    have out := Set.mem_image_of_mem f hx
    have leading : rv O (f x - f a) = rv O (d + d) := by
      rw [h x hx a ha, ← hu, ← map_mul, dx, mul_comm, div_mul_cancel₀ _ hu0]
    have hdd : rv O (d + d) ≠ rv O d := by
      intro agree
      have small := (rv_eq_rv_iff_valuation O hd).mp agree
      rw [add_sub_cancel_right] at small
      exact lt_irrefl _ small
    rcases lt_or_gt_of_ne hd with neg | pos
    · have cmp : rv O (d + d) < rv O d := (rv_lt_rv_iff O hO).mpr ⟨add_lt_of_neg_right d neg, hdd⟩
      rw [← leading] at cmp
      have step := ((rv_lt_rv_iff O hO).mp cmp).1
      exact conv.out out ha' ⟨by dsimp [d] at step; linarith, sub_neg.mp neg |>.le⟩
    · have cmp : rv O d < rv O (d + d) := (rv_lt_rv_iff O hO).mpr ⟨lt_add_of_pos_right d pos, hdd.symm⟩
      rw [← leading] at cmp
      have step := ((rv_lt_rv_iff O hO).mp cmp).1
      exact conv.out ha' out ⟨sub_pos.mp pos |>.le, by dsimp [d] at step; linarith⟩

theorem RVAffineOn.unique {A : Set K} (hA : A.Nontrivial) {f : K → K} {s t : RV O}
    (hs : RVAffineOn O A f s) (ht : RVAffineOn O A f t) : s = t := by
  obtain ⟨a, ha, b, hb, hab⟩ := hA
  have h := (hs a ha b hb).symm.trans (ht a ha b hb)
  rw [mul_comm (G := RV0 O) (s : RV0 O), mul_comm (G := RV0 O) (t : RV0 O)] at h
  exact WithZero.coe_inj.mp (rv_mul_left_cancel O (by simpa using sub_ne_zero.mpr hab) h)

theorem ValAffineOn.unique {A : Set K} (hA : A.Nontrivial) {f : K → K}
    {s t : O.ValueGroup} (hs : ValAffineOn O A f s) (ht : ValAffineOn O A f t) : s = t := by
  obtain ⟨a, ha, b, hb, hab⟩ := hA
  exact mul_right_cancel₀ ((map_ne_zero O.valuation).mpr (sub_ne_zero.mpr hab))
    ((hs a ha b hb).symm.trans (ht a ha b hb))

/-- Value differences in an open disc exhaust the strict initial segment.
The center is fixed, so no definable choice of centers is needed. -/
theorem openDisc_difference_values (c : K) (r : O.ValueGroup) :
    (fun x => O.valuation (x - c)) '' openDisc O c r = Set.Iio r := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hv
    obtain ⟨x, rfl⟩ := O.valuation_surjective v
    exact ⟨x + c, by simpa [openDisc] using hv, by simp⟩

/-- Surjectivity identifies the two radii in 3.36. In multiplicative
notation the target radius is the source radius times the shift. -/
theorem radius_eq_shift_mul {a b : K} {r s k : O.ValueGroup} (hr : r ≠ 0)
    (hk : k ≠ 0) {f : K → K} (hf : f '' openDisc O a r = openDisc O b s)
    (hv : ValAffineOn O (openDisc O a r) f k) : s = k * r := by
  have ha := mem_openDisc_center O hr a
  have hb : f a ∈ openDisc O b s := hf ▸ Set.mem_image_of_mem f ha
  have h := openDisc_difference_values O (f a) s
  rw [openDisc_change_center O hb, ← hf, Set.image_image] at h
  have hmap : (fun x => O.valuation (f x - f a)) '' openDisc O a r =
      (fun v => k * v) '' Set.Iio r := by
    rw [← openDisc_difference_values O a r, Set.image_image]
    exact Set.image_congr (fun x hx => hv x hx a ha)
  have he := h.symm.trans hmap
  have hmem (v : O.ValueGroup) : v < s ↔ v < k * r := by
    change v ∈ Set.Iio s ↔ _
    rw [he]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mul_lt_mul_of_pos_left hw (pos_iff_ne_zero.mpr hk)
    · intro hv'
      refine ⟨v / k, (div_lt_iff₀ (pos_iff_ne_zero.mpr hk)).mpr ?_, ?_⟩
      · simpa [mul_comm] using hv'
      · exact mul_div_cancel₀ _ hk
  exact le_antisymm (le_of_not_gt (fun hlt => (lt_irrefl _ ((hmem _).mp hlt))))
    (le_of_not_gt (fun hlt => (lt_irrefl _ ((hmem _).mpr hlt))))

/-- The mean-value step in 3.36. Use the definable mean value theorem on
each segment of the single field branch chosen on the atomic disc. -/
theorem rvAffine_of_mean_value {A : Set K} {f d : K → K} {t : RV O}
    (hder : ∀ x ∈ A, rv O (d x) = (t : RV0 O))
    (hmvt : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ c ∈ A, f a - f b = d c * (a - b)) :
    RVAffineOn O A f t := by
  intro a ha b hb
  by_cases he : a = b
  · simp [he, mul_zero (M₀ := RV0 O)]
  obtain ⟨c, hc, h⟩ := hmvt a ha b hb he
  rw [h, map_mul, hder c hc]

/-- Lemma 3.36 after choosing the differentiable branch and showing its derivative
has constant leading term. Injectivity on one pair forces that term to be nonzero.
Surjectivity then recovers the target radius from the same slope. -/
theorem affine_openDisc_of_constant_derivative_rv {a b : K} {r s : O.ValueGroup}
    (hr : r ≠ 0) (hA : (openDisc O a r).Nontrivial) {f d : K → K}
    (hinj : Set.InjOn f (openDisc O a r)) (himage : f '' openDisc O a r = openDisc O b s)
    {u : RV0 O} (hder : ∀ x ∈ openDisc O a r, rv O (d x) = u)
    (hmvt : ∀ x ∈ openDisc O a r, ∀ y ∈ openDisc O a r, x ≠ y →
      ∃ c ∈ openDisc O a r, f x - f y = d c * (x - y)) :
    ∃ t : RV O, (t : RV0 O) = u ∧ RVAffineOn O (openDisc O a r) f t ∧
      s = (unsignedValueUnit O t : O.ValueGroup) * r := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hA
  obtain ⟨c, hc, hsec⟩ := hmvt x hx y hy hxy
  have hdc : d c ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsec
    exact hxy (hinj hx hy (sub_eq_zero.mp hsec))
  have hu : u ≠ 0 := hder c hc ▸ (rv_eq_zero_iff O).not.mpr hdc
  obtain ⟨t, rfl⟩ := WithZero.ne_zero_iff_exists.mp hu
  have haff := rvAffine_of_mean_value O hder hmvt
  have hk : unsignedValueUnit O t ≠ 0 := (Group.isUnit t).map (unsignedValueUnit O) |>.ne_zero
  exact ⟨t, rfl, haff, radius_eq_shift_mul O hr hk himage
    (haff.toValAffine O)⟩

end GeneralizedEuler.Section3
