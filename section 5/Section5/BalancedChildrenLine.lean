module

public import Section5.BalancedCells
import all Section3.AffineSlopes
import all Section2.ValuativeDisc

/-! The slope of a balanced bijection and the line it traces on the
maximal open children of the two closed discs. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The leading term of a point on the shell of radius `r`, with zero
inside the open disc of that radius. -/
@[expose] def shellTerm (r : O.ValueGroup) (p : K) : RV0 O := by
  classical
  exact if O.valuation p < r then 0 else rv O p

/-- Two points of the closed disc of radius `r` about zero have the
same shell term exactly when they lie in the same maximal open subdisc. -/
theorem shellTerm_eq_iff {r : O.ValueGroup} (hr : r ≠ 0) {p s : K}
    (hp : O.valuation p ≤ r) (hs : O.valuation s ≤ r) :
    shellTerm O r p = shellTerm O r s ↔ O.valuation (p - s) < r := by
  classical
  have nonzero {q : K} (hq : O.valuation q = r) : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact hr hq.symm
  by_cases hp' : O.valuation p < r <;> by_cases hs' : O.valuation s < r
  · simp only [shellTerm, hp', hs', ↓reduceIte, true_iff]
    exact (O.valuation.map_sub p s).trans_lt (max_lt hp' hs')
  · have s0 := nonzero (le_antisymm hs (not_lt.mp hs'))
    simp only [shellTerm, hp', hs', ↓reduceIte]
    constructor
    · intro h
      exact absurd h.symm ((rv_eq_zero_iff O).not.mpr s0)
    · intro h
      have : O.valuation s < r := by
        rw [show s = p - (p - s) by ring]
        exact (O.valuation.map_sub _ _).trans_lt (max_lt hp' h)
      exact absurd this hs'
  · have p0 := nonzero (le_antisymm hp (not_lt.mp hp'))
    simp only [shellTerm, hp', hs', ↓reduceIte]
    constructor
    · intro h
      exact absurd h ((rv_eq_zero_iff O).not.mpr p0)
    · intro h
      have : O.valuation p < r := by
        rw [show p = (p - s) + s by ring]
        exact (O.valuation.map_add _ _).trans_lt (max_lt h hs')
      exact absurd this hp'
  · have hsr : O.valuation s = r := le_antisymm hs (not_lt.mp hs')
    simp only [shellTerm, hp', hs', ↓reduceIte]
    rw [rv_eq_rv_iff_valuation O (nonzero hsr), hsr]

/-- Remark 2.35's translation from `tor(⌜o⌝)` to `tor(r)` for the open
disc `o = openDisc c r`. A maximal open subdisc of `closedDisc c r` goes
to the leading term of its difference from `c`, and `o` itself goes to
zero. -/
@[expose] def childOffset (c : K) {r : O.ValueGroup} (hr : r ≠ 0) :
    DiscChildren O c r hr → RV0 O :=
  Quotient.lift (fun x : closedDisc O c r => shellTerm O r ((x : K) - c)) (by
    intro x y h
    have hxy : O.valuation ((x : K) - y) < r :=
      (openChildSetoid_fiber O c hr x y).mp (Quotient.sound h)
    exact (shellTerm_eq_iff O hr x.property y.property).mpr (by rwa [sub_sub_sub_cancel_right]))

theorem childOffset_mk (c : K) {r : O.ValueGroup} (hr : r ≠ 0) (x : closedDisc O c r) :
    childOffset O c hr ⟦x⟧ = shellTerm O r ((x : K) - c) :=
  rfl

/-- The translation is injective, so it identifies `tor(⌜o⌝)` with its
image in `tor(r)`. -/
theorem childOffset_injective (c : K) {r : O.ValueGroup} (hr : r ≠ 0) :
    Function.Injective (childOffset O c hr) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      apply (openChildSetoid_fiber O c hr x y).mpr
      have := (shellTerm_eq_iff O hr x.property y.property).mp h
      rwa [sub_sub_sub_cancel_right] at this

theorem childOffset_eq_zero_iff (c : K) {r : O.ValueGroup} (hr : r ≠ 0) (x : closedDisc O c r) :
    childOffset O c hr ⟦x⟧ = 0 ↔ (x : K) ∈ openDisc O c r := by
  have hc : O.valuation (c - c) ≤ r := by rw [sub_self, map_zero]; exact zero_le
  have h := shellTerm_eq_iff O hr x.property hc
  have zero : shellTerm O r (c - c) = 0 := by
    simp only [shellTerm, sub_self, map_zero, pos_iff_ne_zero.mpr hr, ↓reduceIte]
  rw [zero, sub_sub_sub_cancel_right] at h
  exact h

/-- The values of the translation are zero or leading terms of value `r`,
that is, elements of `tor(r)`. -/
theorem childOffset_mem_tor (c : K) {r : O.ValueGroup} (hr : r ≠ 0) (x : DiscChildren O c r hr) :
    childOffset O c hr x = 0 ∨ unsignedValue O (childOffset O c hr x) = r := by
  classical
  induction x using Quotient.inductionOn with
  | h x =>
    rw [childOffset_mk]
    by_cases hx : O.valuation ((x : K) - c) < r
    · exact Or.inl (by simp only [shellTerm, hx, ↓reduceIte])
    · refine Or.inr ?_
      simp only [shellTerm, hx, ↓reduceIte, unsignedValue_rv]
      exact le_antisymm x.property (not_lt.mp hx)

/-- Remark 5.18, first part. Suppose `f` is RV-affine with slope `u` and
the paradigm `t₁` satisfies its defining property in Definition 5.17 at
one point `a`, namely `f⁻¹(t₂^♯ + f(a)) = a - t₁^♯`. Then `t₁` is the
opposite paradigm, the two paradigms vanish together, and if they are
nonzero the slope of `f` is `-t₂/t₁`. Negation of a leading term is
multiplication by `rv(-1)`. -/
theorem paradigm_of_preimage_fiber {D : Set K} {f : K → K} {u : RV O} {t₁ t₂ : RV0 O}
    (hf : RVAffineOn O D f u) {a : K} (ha : a ∈ D)
    (fiber : {x ∈ D | rv O (f x - f a) = t₂} = {x | rv O (a - x) = t₁}) :
    t₁ = oppositeParadigm O t₂ u ∧ (t₁ = 0 ↔ t₂ = 0) ∧
      (t₂ ≠ 0 → (u : RV0 O) = rv O (-1) * (t₂ / t₁)) := by
  obtain ⟨z, hz⟩ := rv_surjective O t₁
  have mem : a - z ∈ {x | rv O (a - x) = t₁} := by
    change rv O (a - (a - z)) = t₁
    rwa [sub_sub_cancel]
  rw [← fiber] at mem
  obtain ⟨hx, hfx⟩ := mem
  have e := (affine_fiber_iff O hf hx ha t₂).mp hfx
  rw [sub_sub_cancel, hz] at e
  have neg : rv O (-1) ≠ 0 := (rv_eq_zero_iff O).not.mpr (neg_ne_zero.mpr one_ne_zero)
  have unit : (u : RV0 O) ≠ 0 := WithZero.coe_ne_zero
  have zero_iff : t₁ = 0 ↔ t₂ = 0 := by
    rw [e, oppositeParadigm]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h neg
      · exact (div_eq_zero_iff (G₀ := RV0 O)).mp h |>.resolve_right unit
    · intro h
      rw [h, zero_div (G₀ := RV0 O), mul_zero (M₀ := RV0 O)]
  refine ⟨e, zero_iff, fun h₂ => ?_⟩
  have h₁ : t₁ ≠ 0 := fun h => h₂ (zero_iff.mp h)
  rw [← mul_div_assoc (G := RV0 O), eq_div_iff (G₀ := RV0 O) h₁, e, oppositeParadigm,
    mul_left_comm (G := RV0 O), mul_div_cancel₀ (G₀ := RV0 O) _ unit]

/-- The fiber `t₂^♯ + f(a)` is the open disc of radius `|t₂|` about any
of its points. -/
theorem positioned_fiber_eq_openDisc {f : K → K} {a y₀ : K} {t₂ : RV0 O}
    (ht₂ : t₂ ≠ 0) (hy₀ : rv O (y₀ - f a) = t₂) :
    {y | rv O (y - f a) = t₂} = openDisc O y₀ (unsignedValue O t₂) := by
  have q0 : y₀ - f a ≠ 0 := fun h => ht₂ (hy₀ ▸ (rv_eq_zero_iff O).mpr h)
  ext y
  change rv O (y - f a) = t₂ ↔ O.valuation (y - y₀) < unsignedValue O t₂
  rw [← hy₀, rv_eq_rv_iff_valuation O q0, unsignedValue_rv, sub_sub_sub_cancel_right]

omit [Field K] in
private theorem valueGroup_mul_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {c x y : Γ}
    (hc : c ≠ 0) (h : x < y) : c * x < c * y :=
  mul_lt_mul_of_pos_left h (pos_iff_ne_zero.mpr hc)

omit [Field K] in
private theorem valueGroup_mul_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {c x y : Γ}
    (h : x ≤ y) : c * x ≤ c * y :=
  mul_le_mul_of_nonneg_left h zero_le

/-- Remark 5.18, the line. Let `f` be RV-affine on `D` with paradigms
`t₁, t₂` (both nonzero), as witnessed at `a ∈ D` by the defining
property of Definition 5.17. Let `b₁ = closedDisc a |t₁| ⊆ D` and let
`o₁ = openDisc a |t₁|` be its maximal open subdisc through `a`. Let
`o₂ = A_a = t₂^♯ + f(a)`, which by `positioned_fiber_eq_openDisc` is
`openDisc y₀ |t₂|` for any `y₀ ∈ o₂`, and let `b₂ = closedDisc y₀ |t₂|`.
Think of `b₁, b₂` as `tor(⌜o₁⌝), tor(⌜o₂⌝)`, the types of their maximal
open subdiscs, and write `x₁ - ⌜o₁⌝`, `x₂ - ⌜o₂⌝` for the translations
`childOffset` into `tor(|t₁|)`, `tor(|t₂|)`. Then for `x ∈ b₁` and
`y ∈ b₂` the point `(x, y)` lies in `A = positionedCell D f t₂` exactly
when the children of `x` and `y` satisfy
`x₂ - ⌜o₂⌝ = -(t₂/t₁)(x₁ - ⌜o₁⌝)`, the line of slope `-t₂/t₁` through
`(⌜o₁⌝, ⌜o₂⌝)`. -/
theorem balanced_children_line {D : Set K} {f : K → K} {u : RV O} {t₁ t₂ : RV0 O}
    (hf : RVAffineOn O D f u) {a : K} (ha : a ∈ D)
    (fiber : {x ∈ D | rv O (f x - f a) = t₂} = {x | rv O (a - x) = t₁})
    (hr₁ : unsignedValue O t₁ ≠ 0) (hr₂ : unsignedValue O t₂ ≠ 0)
    (sub : closedDisc O a (unsignedValue O t₁) ⊆ D)
    {y₀ : K} (hy₀ : rv O (y₀ - f a) = t₂)
    (x : closedDisc O a (unsignedValue O t₁)) (y : closedDisc O y₀ (unsignedValue O t₂)) :
    ((x : K), (y : K)) ∈ positionedCell O D f t₂ ↔
      childOffset O y₀ hr₂ ⟦y⟧ = rv O (-1) * (t₂ / t₁) * childOffset O a hr₁ ⟦x⟧ := by
  classical
  have t₂0 : t₂ ≠ 0 := fun h => hr₂ (by rw [h, map_zero])
  obtain ⟨opp, _, slope⟩ := paradigm_of_preimage_fiber O hf ha fiber
  rw [← slope t₂0, childOffset_mk, childOffset_mk]
  have w0 : unsignedValueUnit O u ≠ 0 := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  have radius : unsignedValue O t₂ = unsignedValueUnit O u * unsignedValue O t₁ := by
    rw [opp, unsignedValue_oppositeParadigm, mul_div_cancel₀ _ w0]
  have q0 : y₀ - f a ≠ 0 := fun h => t₂0 (hy₀ ▸ (rv_eq_zero_iff O).mpr h)
  have qv : O.valuation (y₀ - f a) = unsignedValue O t₂ := by rw [← unsignedValue_rv, hy₀]
  have hx : (x : K) ∈ D := sub x.property
  have xv : O.valuation ((x : K) - a) ≤ unsignedValue O t₁ := x.property
  have yv : O.valuation ((y : K) - y₀) ≤ unsignedValue O t₂ := y.property
  -- The RV-affine relation between the two coordinates.
  have affine : rv O (f x - f a) = (u : RV0 O) * rv O ((x : K) - a) := hf x hx a ha
  have sv : O.valuation (f x - f a) = unsignedValueUnit O u * O.valuation ((x : K) - a) := by
    rw [← unsignedValue_rv, affine, map_mul, unsignedValue_rv, unsignedValue_coe]
  have sle : O.valuation (f x - f a) ≤ unsignedValue O t₂ := by
    rw [sv, radius]
    exact valueGroup_mul_le xv
  -- The slope carries the shell term of `x - a` to that of `f x - f a`.
  have carry : (u : RV0 O) * shellTerm O (unsignedValue O t₁) ((x : K) - a) =
      shellTerm O (unsignedValue O t₂) (f x - f a) := by
    by_cases hlt : O.valuation ((x : K) - a) < unsignedValue O t₁
    · have hlt' : O.valuation (f x - f a) < unsignedValue O t₂ := by
        rw [sv, radius]
        exact valueGroup_mul_lt w0 hlt
      simp only [shellTerm, hlt, hlt', ↓reduceIte]
      exact mul_zero (M₀ := RV0 O) _
    · have hge : ¬ O.valuation (f x - f a) < unsignedValue O t₂ := by
        rw [sv, radius, not_lt]
        exact valueGroup_mul_le (not_lt.mp hlt)
      simp only [shellTerm, hlt, hge, ↓reduceIte, affine]
  rw [carry, shellTerm_eq_iff O hr₂ yv sle]
  change ((x : K) ∈ D ∧ rv O ((y : K) - f x) = t₂) ↔ _
  rw [and_iff_right hx]
  have key : rv O ((y : K) - f x) = rv O (y₀ - f a) ↔
      O.valuation (((y : K) - f x) - (y₀ - f a)) < O.valuation (y₀ - f a) :=
    rv_eq_rv_iff_valuation O q0
  rw [hy₀, qv, show (y : K) - f x - (y₀ - f a) = ((y : K) - y₀) - (f x - f a) by ring] at key
  exact key

/-- The line passes through `(⌜o₁⌝, ⌜o₂⌝)`. Within `b₁ × b₂`, the
fiber of the cell over a point of `o₁` is `o₂`, and the fiber over a
point of `o₂` is `o₁`, as in the displayed symmetry of Remark 5.18. -/
theorem balanced_children_center {D : Set K} {f : K → K} {u : RV O} {t₁ t₂ : RV0 O}
    (hf : RVAffineOn O D f u) {a : K} (ha : a ∈ D)
    (fiber : {x ∈ D | rv O (f x - f a) = t₂} = {x | rv O (a - x) = t₁})
    (hr₁ : unsignedValue O t₁ ≠ 0) (hr₂ : unsignedValue O t₂ ≠ 0)
    (sub : closedDisc O a (unsignedValue O t₁) ⊆ D)
    {y₀ : K} (hy₀ : rv O (y₀ - f a) = t₂)
    (x : closedDisc O a (unsignedValue O t₁)) (y : closedDisc O y₀ (unsignedValue O t₂)) :
    ((x : K) ∈ openDisc O a (unsignedValue O t₁) →
      (((x : K), (y : K)) ∈ positionedCell O D f t₂ ↔
        (y : K) ∈ openDisc O y₀ (unsignedValue O t₂))) ∧
    ((y : K) ∈ openDisc O y₀ (unsignedValue O t₂) →
      (((x : K), (y : K)) ∈ positionedCell O D f t₂ ↔
        (x : K) ∈ openDisc O a (unsignedValue O t₁))) := by
  have line := balanced_children_line O hf ha fiber hr₁ hr₂ sub hy₀ x y
  have t₂0 : t₂ ≠ 0 := fun h => hr₂ (by rw [h, map_zero])
  have t₁0 : t₁ ≠ 0 := fun h => hr₁ (by rw [h, map_zero])
  have neg : rv O (-1) ≠ 0 := (rv_eq_zero_iff O).not.mpr (neg_ne_zero.mpr one_ne_zero)
  have coeff : rv O (-1) * (t₂ / t₁) ≠ 0 := mul_ne_zero neg (div_ne_zero (G₀ := RV0 O) t₂0 t₁0)
  constructor
  · intro hx
    rw [line, (childOffset_eq_zero_iff O a hr₁ x).mpr hx, mul_zero (M₀ := RV0 O),
      childOffset_eq_zero_iff]
  · intro hy
    rw [line, (childOffset_eq_zero_iff O y₀ hr₂ y).mpr hy, eq_comm, mul_eq_zero,
      or_iff_right coeff, childOffset_eq_zero_iff]

/-- A representative of a nonzero leading term has the corresponding value. -/
theorem valuation_eq_of_rv_eq {d : K} {t : RV0 O} (h : rv O d = t) :
    O.valuation d = unsignedValue O t := by
  rw [← unsignedValue_rv, h]

private theorem discChildrenChart_mk (c d : K) {r : O.ValueGroup} (hr : r ≠ 0) (hd : O.valuation d = r)
    (x : closedDisc O c r) (h : ((x : K) - c) / d ∈ O) :
    discChildrenChart O c d hr hd ⟦x⟧ = IsLocalRing.residue O ⟨((x : K) - c) / d, h⟩ :=
  rfl

/-- Remark 5.18, the line in the residue charts of Remark 2.35. Use the
charts `aff_{⌜o₁⌝, t₁}` and `aff_{⌜o₂⌝, t₂}` of `tor(⌜o₁⌝)` and
`tor(⌜o₂⌝)`, which divide by representatives `d₁ ∈ t₁^♯` and
`d₂ ∈ t₂^♯`. In these coordinates `A ∩ (b₁ × b₂)` is the line
`X₂ = -X₁` of the residue field, which is the line of slope `-t₂/t₁`
through `(⌜o₁⌝, ⌜o₂⌝)` after the rescalings by `t₁` and `t₂`. -/
theorem balanced_children_line_residue {D : Set K} {f : K → K} {u : RV O} {t₁ t₂ : RV0 O}
    (hf : RVAffineOn O D f u) {a : K} (ha : a ∈ D)
    (fiber : {x ∈ D | rv O (f x - f a) = t₂} = {x | rv O (a - x) = t₁})
    (hr₁ : unsignedValue O t₁ ≠ 0) (hr₂ : unsignedValue O t₂ ≠ 0)
    (sub : closedDisc O a (unsignedValue O t₁) ⊆ D)
    {y₀ : K} (hy₀ : rv O (y₀ - f a) = t₂)
    {d₁ d₂ : K} (hd₁ : rv O d₁ = t₁) (hd₂ : rv O d₂ = t₂)
    (x : closedDisc O a (unsignedValue O t₁)) (y : closedDisc O y₀ (unsignedValue O t₂)) :
    ((x : K), (y : K)) ∈ positionedCell O D f t₂ ↔
      discChildrenChart O y₀ d₂ hr₂ (valuation_eq_of_rv_eq O hd₂) ⟦y⟧ =
        -discChildrenChart O a d₁ hr₁ (valuation_eq_of_rv_eq O hd₁) ⟦x⟧ := by
  have t₂0 : t₂ ≠ 0 := fun h => hr₂ (by rw [h, map_zero])
  have t₁0 : t₁ ≠ 0 := fun h => hr₁ (by rw [h, map_zero])
  obtain ⟨opp, _, slope⟩ := paradigm_of_preimage_fiber O hf ha fiber
  have v₁ := valuation_eq_of_rv_eq O hd₁
  have v₂ := valuation_eq_of_rv_eq O hd₂
  have d₁0 : d₁ ≠ 0 := fun h => t₁0 (hd₁ ▸ (rv_eq_zero_iff O).mpr h)
  have d₂0 : d₂ ≠ 0 := fun h => t₂0 (hd₂ ▸ (rv_eq_zero_iff O).mpr h)
  have w0 : unsignedValueUnit O u ≠ 0 := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  have radius : unsignedValue O t₂ = unsignedValueUnit O u * unsignedValue O t₁ := by
    rw [opp, unsignedValue_oppositeParadigm, mul_div_cancel₀ _ w0]
  have q0 : y₀ - f a ≠ 0 := fun h => t₂0 (hy₀ ▸ (rv_eq_zero_iff O).mpr h)
  have qv : O.valuation (y₀ - f a) = unsignedValue O t₂ := by rw [← unsignedValue_rv, hy₀]
  have hx : (x : K) ∈ D := sub x.property
  have xv : O.valuation ((x : K) - a) ≤ unsignedValue O t₁ := x.property
  have yv : O.valuation ((y : K) - y₀) ≤ unsignedValue O t₂ := y.property
  have affine : rv O (f x - f a) = (u : RV0 O) * rv O ((x : K) - a) := hf x hx a ha
  have sv : O.valuation (f x - f a) = unsignedValueUnit O u * O.valuation ((x : K) - a) := by
    rw [← unsignedValue_rv, affine, map_mul, unsignedValue_rv, unsignedValue_coe]
  -- The point `-(x - a) d₂ / d₁` has the leading term of `f x - f a` on the
  -- shell, and both are small inside `o₁`.
  set q : K := -(((x : K) - a) * (d₂ / d₁)) with hq
  have qval : O.valuation q = unsignedValueUnit O u * O.valuation ((x : K) - a) := by
    rw [hq, O.valuation.map_neg, map_mul, map_div₀, v₁, v₂, radius,
      mul_div_cancel_right₀ _ hr₁, mul_comm]
  have key : O.valuation ((f x - f a) - q) < unsignedValue O t₂ := by
    by_cases hlt : O.valuation ((x : K) - a) < unsignedValue O t₁
    · have small : unsignedValueUnit O u * O.valuation ((x : K) - a) < unsignedValue O t₂ := by
        rw [radius]
        exact valueGroup_mul_lt w0 hlt
      exact (O.valuation.map_sub _ _).trans_lt (max_lt (sv ▸ small) (qval ▸ small))
    · have xa : O.valuation ((x : K) - a) = unsignedValue O t₁ := le_antisymm xv (not_lt.mp hlt)
      have xa0 : (x : K) - a ≠ 0 := fun h => hr₁ (by rw [← xa, h, map_zero])
      have q0' : q ≠ 0 := by
        rw [hq]
        exact neg_ne_zero.mpr (mul_ne_zero xa0 (div_ne_zero d₂0 d₁0))
      have same : rv O (f x - f a) = rv O q := by
        have hq' : q = (-1) * (((x : K) - a) * (d₂ * d₁⁻¹)) := by rw [hq]; ring
        rw [affine, slope t₂0, hq', map_mul, map_mul, map_mul, rv_inv, hd₁, hd₂,
          div_eq_mul_inv (G := RV0 O), mul_assoc (G := RV0 O),
          mul_comm (G := RV0 O) (t₂ * t₁⁻¹)]
      have := (rv_eq_rv_iff_valuation O q0').mp same
      rwa [qval, xa, ← radius] at this
  have mem₁ : ((x : K) - a) / d₁ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, v₁, div_le_one₀ (pos_iff_ne_zero.mpr hr₁)]
    exact xv
  have mem₂ : ((y : K) - y₀) / d₂ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, v₂, div_le_one₀ (pos_iff_ne_zero.mpr hr₂)]
    exact yv
  rw [discChildrenChart_mk O y₀ d₂ hr₂ _ y mem₂, discChildrenChart_mk O a d₁ hr₁ _ x mem₁,
    ← map_neg, residue_eq_iff_valuation_sub_lt_one]
  change ((x : K) ∈ D ∧ rv O ((y : K) - f x) = t₂) ↔
    O.valuation (((y : K) - y₀) / d₂ - -(((x : K) - a) / d₁)) < 1
  rw [and_iff_right hx]
  have chart : ((y : K) - y₀) / d₂ - -(((x : K) - a) / d₁) = (((y : K) - y₀) - q) / d₂ := by
    rw [hq]
    field_simp
  rw [chart, map_div₀, v₂, div_lt_one₀ (pos_iff_ne_zero.mpr hr₂)]
  have close : rv O ((y : K) - f x) = rv O (y₀ - f a) ↔
      O.valuation (((y : K) - f x) - (y₀ - f a)) < O.valuation (y₀ - f a) :=
    rv_eq_rv_iff_valuation O q0
  rw [hy₀, qv, show (y : K) - f x - (y₀ - f a) = ((y : K) - y₀) - (f x - f a) by ring] at close
  rw [close]
  constructor
  · intro h
    rw [show (y : K) - y₀ - q = ((y : K) - y₀ - (f x - f a)) + ((f x - f a) - q) by ring]
    exact (O.valuation.map_add _ _).trans_lt (max_lt h key)
  · intro h
    rw [show (y : K) - y₀ - (f x - f a) = ((y : K) - y₀ - q) - ((f x - f a) - q) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt h key)

end GeneralizedEuler.Section5
