module

public import Section4.EulerRing
public import Section4.GradedValues

/-! The rings of Remark 4.23 and the proof of Theorem 5.41.

`ℤ[X, Y^{(2)}]` is modelled by `valueRing`, the pairs of integer
polynomials with equal constant terms. The first coordinate is the
geometric Euler polynomial and the second the bounded one. The
generator `X` is `point = (X, X)` and `h = YX` is `ray = (-X, 0)`; they
generate the ring with the single relation `h² + Xh = 0`.
`ℤ^{(2)}[X]` is the quotient by `1 + 2YX + X`. It is isomorphic to
`ℤ[h]/(h(h+1))` and to `ℤ × ℤ`, and the two evaluations send `(X, h)`
to `(1, -1)` and `(-1, 0)`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section4 Polynomial

/-- The generator `X` of `ℤ[X, Y^{(2)}]`. -/
@[expose] def eulerX : valueRing := point

/-- The generator `h = YX` of `ℤ[X, Y^{(2)}]`. -/
@[expose] def eulerH : valueRing := ray

theorem eulerH_relation : eulerH ^ 2 + eulerX * eulerH = 0 := by
  rw [eulerH,eulerX,ray_square]
  ring

theorem diagonal_X : diagonal X = eulerX := rfl

/-- Every element is `a(X) + h b(X)`. -/
theorem valueRing_generators (p : valueRing) : ∃ a b : Poly, p = diagonal a + eulerH * diagonal b := by
  obtain ⟨⟨a,b⟩,h,_⟩ := normal_form p
  exact ⟨a,b,h⟩

theorem special_eq_generators : special = 1 + 2 * eulerH + eulerX := rfl

/-- `ℤ^{(2)}[X] = ℤ[X, Y^{(2)}] / (1 + 2YX + X)`. -/
abbrev TwoPointEulerRing := valueRing ⧸ Ideal.span {special}

/-- The identification `ℤ^{(2)}[X] ≅ ℤ × ℤ` by the two evaluations
(the same map as `quotientEulerEquiv`). -/
@[expose] def twoPointProd : TwoPointEulerRing ≃+* ℤ × ℤ :=
  (Ideal.quotEquivOfEq ker_evaluations.symm).trans
    (RingHom.quotientKerEquivOfSurjective evaluations_surjective)

theorem twoPointProd_mk (p : valueRing) :
    twoPointProd (Ideal.Quotient.mk _ p) = (p.val.1.eval 1,p.val.2.eval (-1)) := by
  change (RingHom.quotientKerEquivOfSurjective evaluations_surjective)
    ((Ideal.quotEquivOfEq ker_evaluations.symm) (Ideal.Quotient.mk _ p)) = _
  rw [Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- The geometric Euler map `ℤ^{(2)}[X] → ℤ`: `X ↦ 1`, `Y ↦ -1`. -/
@[expose] def geometricEvaluation : TwoPointEulerRing →+* ℤ := (RingHom.fst ℤ ℤ).comp twoPointProd.toRingHom

/-- The bounded Euler map `ℤ^{(2)}[X] → ℤ`: `X ↦ -1`, `Y ↦ 0`. -/
@[expose] def boundedEvaluation : TwoPointEulerRing →+* ℤ := (RingHom.snd ℤ ℤ).comp twoPointProd.toRingHom

theorem geometricEvaluation_mk (p : valueRing) :
    geometricEvaluation (Ideal.Quotient.mk _ p) = p.val.1.eval 1 := by
  change (twoPointProd (Ideal.Quotient.mk _ p)).1 = _
  rw [twoPointProd_mk]

theorem boundedEvaluation_mk (p : valueRing) :
    boundedEvaluation (Ideal.Quotient.mk _ p) = p.val.2.eval (-1) := by
  change (twoPointProd (Ideal.Quotient.mk _ p)).2 = _
  rw [twoPointProd_mk]

theorem geometricEvaluation_X : geometricEvaluation (Ideal.Quotient.mk _ eulerX) = 1 := by
  rw [geometricEvaluation_mk]
  change (X : Poly).eval 1 = 1
  simp

theorem geometricEvaluation_h : geometricEvaluation (Ideal.Quotient.mk _ eulerH) = -1 := by
  rw [geometricEvaluation_mk]
  change (-X : Poly).eval 1 = -1
  simp

theorem boundedEvaluation_X : boundedEvaluation (Ideal.Quotient.mk _ eulerX) = -1 := by
  rw [boundedEvaluation_mk]
  change (X : Poly).eval (-1) = -1
  simp

theorem boundedEvaluation_h : boundedEvaluation (Ideal.Quotient.mk _ eulerH) = 0 := by
  rw [boundedEvaluation_mk]
  change (0 : Poly).eval (-1) = 0
  simp

theorem twoPointProd_apply (x : TwoPointEulerRing) :
    twoPointProd x = (geometricEvaluation x,boundedEvaluation x) := rfl

/-- These are the only ring homomorphisms `ℤ^{(2)}[X] → ℤ`. -/
theorem twoPoint_ringHom (f : TwoPointEulerRing →+* ℤ) :
    f = geometricEvaluation ∨ f = boundedEvaluation := by
  rcases integer_character (f.comp twoPointProd.symm.toRingHom) with h | h
  · left
    apply RingHom.ext
    intro x
    have hx := DFunLike.congr_fun h (twoPointProd x)
    change f (twoPointProd.symm (twoPointProd x)) = (twoPointProd x).1 at hx
    rwa [RingEquiv.symm_apply_apply] at hx
  · right
    apply RingHom.ext
    intro x
    have hx := DFunLike.congr_fun h (twoPointProd x)
    change f (twoPointProd.symm (twoPointProd x)) = (twoPointProd x).2 at hx
    rwa [RingEquiv.symm_apply_apply] at hx

theorem geometricEvaluation_ne_bounded : geometricEvaluation ≠ boundedEvaluation := by
  intro h
  have := DFunLike.congr_fun h (Ideal.Quotient.mk _ eulerX)
  rw [geometricEvaluation_X,boundedEvaluation_X] at this
  omega

/-- Evaluation of a polynomial in `h` at `-1` and at `0`. -/
@[expose] def hEvaluations : Poly →+* ℤ × ℤ := (evalRingHom (-1)).prod (evalRingHom 0)

theorem hEvaluations_surjective : Function.Surjective hEvaluations := by
  rintro ⟨a,b⟩
  refine ⟨C b + C (b - a) * X,?_⟩
  change ((C b + C (b - a) * X).eval (-1),(C b + C (b - a) * X).eval 0) = (a,b)
  simp

theorem ker_hEvaluations : RingHom.ker hEvaluations = Ideal.span {(X * (X + 1) : Poly)} := by
  apply le_antisymm
  · intro p hp
    change (p.eval (-1),p.eval 0) = (0,0) at hp
    obtain ⟨a,ha⟩ := (dvd_iff_isRoot.mpr (congrArg Prod.fst hp) : X - C (-1 : ℤ) ∣ p)
    have a0 : a.IsRoot 0 := by
      have h0 := congrArg Prod.snd hp
      change p.eval 0 = 0 at h0
      rw [ha] at h0
      simpa using h0
    obtain ⟨b,hb⟩ := (dvd_iff_isRoot.mpr a0 : X - C (0 : ℤ) ∣ a)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b,?_⟩
    rw [ha,hb]
    simp only [map_neg,map_one,sub_neg_eq_add,map_zero,sub_zero]
    ring
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl : p = X * (X + 1) := hp
    change ((X * (X + 1) : Poly).eval (-1),(X * (X + 1) : Poly).eval 0) = (0,0)
    simp

/-- `ℤ[h]/(h(h+1)) ≅ ℤ × ℤ` by evaluation at `-1` and `0`. -/
@[expose] def hQuotientProd : (Poly ⧸ Ideal.span {(X * (X + 1) : Poly)}) ≃+* ℤ × ℤ :=
  (Ideal.quotEquivOfEq ker_hEvaluations.symm).trans
    (RingHom.quotientKerEquivOfSurjective hEvaluations_surjective)

theorem hQuotientProd_mk (p : Poly) :
    hQuotientProd (Ideal.Quotient.mk _ p) = (p.eval (-1),p.eval 0) := by
  change (RingHom.quotientKerEquivOfSurjective hEvaluations_surjective)
    ((Ideal.quotEquivOfEq ker_hEvaluations.symm) (Ideal.Quotient.mk _ p)) = _
  rw [Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- `ℤ^{(2)}[X] ≅ ℤ[h]/(h(h+1))`. -/
@[expose] def twoPointHPresentation : TwoPointEulerRing ≃+* (Poly ⧸ Ideal.span {(X * (X + 1) : Poly)}) :=
  twoPointProd.trans hQuotientProd.symm

theorem twoPointHPresentation_h :
    twoPointHPresentation (Ideal.Quotient.mk _ eulerH) = Ideal.Quotient.mk _ X := by
  apply hQuotientProd.injective
  change hQuotientProd (hQuotientProd.symm (twoPointProd _)) = _
  rw [RingEquiv.apply_symm_apply,twoPointProd_mk,hQuotientProd_mk]
  change ((-X : Poly).eval 1,(0 : Poly).eval (-1)) = _
  simp

theorem twoPointHPresentation_X :
    twoPointHPresentation (Ideal.Quotient.mk _ eulerX) = Ideal.Quotient.mk _ (-1 - 2 * X) := by
  apply hQuotientProd.injective
  change hQuotientProd (hQuotientProd.symm (twoPointProd _)) = _
  rw [RingEquiv.apply_symm_apply,twoPointProd_mk,hQuotientProd_mk]
  change ((X : Poly).eval 1,(X : Poly).eval (-1)) = _
  simp

/-- Under `ℤ^{(2)}[X] ≅ ℤ[h]/(h(h+1)) ≅ ℤ × ℤ` the geometric and bounded
evaluations are evaluation at `h = -1` and at `h = 0`. -/
theorem hQuotientProd_twoPointHPresentation (x : TwoPointEulerRing) :
    hQuotientProd (twoPointHPresentation x) = (geometricEvaluation x,boundedEvaluation x) := by
  change hQuotientProd (hQuotientProd.symm (twoPointProd x)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- The facts about `ℤ[X, Y^{(2)}]` and `ℤ^{(2)}[X]` used in the proof of
Theorem 5.41: the relation `h² + Xh = 0`, the generator
`1 + 2YX + X` of the ideal, `ℤ^{(2)}[X] ≅ ℤ[h]/(h(h+1)) ≅ ℤ × ℤ` with
`(X, h) ↦ (1, -1)` and `(-1, 0)` for the geometric and bounded
evaluations, and these are the only ring homomorphisms to `ℤ`. -/
@[expose] def TwoPointEulerFacts : Prop :=
  eulerH ^ 2 + eulerX * eulerH = 0 ∧ special = 1 + 2 * eulerH + eulerX ∧
  geometricEvaluation (Ideal.Quotient.mk _ eulerX) = 1 ∧ geometricEvaluation (Ideal.Quotient.mk _ eulerH) = -1 ∧
  boundedEvaluation (Ideal.Quotient.mk _ eulerX) = -1 ∧ boundedEvaluation (Ideal.Quotient.mk _ eulerH) = 0 ∧
  (∀ x : TwoPointEulerRing, twoPointProd x = (geometricEvaluation x,boundedEvaluation x)) ∧
  twoPointHPresentation (Ideal.Quotient.mk _ eulerH) = Ideal.Quotient.mk _ X ∧
  twoPointHPresentation (Ideal.Quotient.mk _ eulerX) = Ideal.Quotient.mk _ (-1 - 2 * X) ∧
  (∀ x : TwoPointEulerRing, hQuotientProd (twoPointHPresentation x) = (geometricEvaluation x,boundedEvaluation x)) ∧
  (∀ f : TwoPointEulerRing →+* ℤ, f = geometricEvaluation ∨ f = boundedEvaluation) ∧
  geometricEvaluation ≠ boundedEvaluation

theorem twoPointEulerFacts : TwoPointEulerFacts :=
  ⟨eulerH_relation,special_eq_generators,geometricEvaluation_X,geometricEvaluation_h,boundedEvaluation_X,
    boundedEvaluation_h,twoPointProd_apply,twoPointHPresentation_h,twoPointHPresentation_X,
    hQuotientProd_twoPointHPresentation,twoPoint_ringHom,geometricEvaluation_ne_bounded⟩

end GeneralizedEuler.Section5
