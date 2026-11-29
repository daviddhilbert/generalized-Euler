module

public import Section3.RegularOrientation
public import Section3.ExceptionalLabels
public import Section3.FixedBaseOrientation
public import Mathlib.Topology.Order.MonotoneContinuity
import all Section2.ResidueTopology
import all Section2.SortedStructure
import all Section3.RegularPoints
import all Section2.RecoveredValuedField

set_option linter.style.haveILetI false

/-! Remark 3.29 for maps between residue torsors. The residue field is
o-minimal by van den Dries's Theorem A, so the generic regularity of
o-minimal maps applies there. A torsor `tor(α)` is identified with the
residue field by multiplying with a chosen element of value `α`; the
regular locus is defined in such a chart, and different charts differ
by coordinatewise affine changes, which preserve regular loci and the
dimension bound. -/

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set Filter FirstOrder FirstOrder.Language
open scoped Topology

universe u

section Affine

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
  [TopologicalSpace k] [OrderTopology k] {n m : ℕ}

/-- A coordinatewise affine change of coordinates. -/
def coordAffine (a b : Fin n → k) (x : Fin n → k) : Fin n → k := fun i => a i * x i + b i

/-- The inverse of `coordAffine a b` when every `a i` is nonzero. -/
def coordAffineInv (a b : Fin n → k) (y : Fin n → k) : Fin n → k := fun i => (y i - b i) / a i

/-- Conjugation by coordinatewise affine changes in source and target. -/
def affineConj (a b : Fin n → k) (c e : Fin m → k) (f : (Fin n → k) → Fin m → k) :
    (Fin n → k) → Fin m → k :=
  fun y => coordAffine c e (f (coordAffineInv a b y))

omit [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
theorem coordAffineInv_coordAffine {a : Fin n → k} (ha : ∀ i, a i ≠ 0) (b x : Fin n → k) :
    coordAffineInv a b (coordAffine a b x) = x := by
  funext i
  simp only [coordAffineInv,coordAffine]
  field_simp [ha i]
  ring

omit [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
theorem coordAffine_coordAffineInv {a : Fin n → k} (ha : ∀ i, a i ≠ 0) (b y : Fin n → k) :
    coordAffine a b (coordAffineInv a b y) = y := by
  funext i
  simp only [coordAffineInv,coordAffine]
  field_simp [ha i]
  ring

omit [LinearOrder k] [IsStrictOrderedRing k] [OrderTopology k] in
theorem continuous_coordAffine [IsTopologicalRing k] (a b : Fin n → k) :
    Continuous (coordAffine a b) :=
  continuous_pi fun i => (continuous_const.mul (continuous_apply i)).add continuous_const

omit [LinearOrder k] [IsStrictOrderedRing k] [OrderTopology k] in
theorem continuous_coordAffineInv [IsTopologicalRing k] (a b : Fin n → k) :
    Continuous (coordAffineInv a b) :=
  continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _

/-- The affine change as a homeomorphism. -/
def affineHomeomorph [IsTopologicalRing k] {a : Fin n → k} (ha : ∀ i, a i ≠ 0) (b : Fin n → k) :
    (Fin n → k) ≃ₜ (Fin n → k) where
  toFun := coordAffine a b
  invFun := coordAffineInv a b
  left_inv := coordAffineInv_coordAffine ha b
  right_inv := coordAffine_coordAffineInv ha b
  continuous_toFun := continuous_coordAffine a b
  continuous_invFun := continuous_coordAffineInv a b

omit [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
theorem coordAffineInv_update {a : Fin n → k} (b x : Fin n → k) (i : Fin n) (t : k) :
    coordAffineInv a b (Function.update x i t) =
      Function.update (coordAffineInv a b x) i ((t - b i) / a i) := by
  funext l
  by_cases h : l = i
  · subst l
    simp [coordAffineInv]
  · simp [coordAffineInv,Function.update_of_ne h]

/-- Jets are carried along coordinatewise affine changes of source and
target, with each partial multiplied by the ratio of the scales. -/
theorem OrderJetOn.affineConj {f : (Fin n → k) → Fin m → k} {p : ℕ} {U : Set (Fin n → k)}
    (J : OrderJetOn f p U) {a : Fin n → k} (b : Fin n → k) {c : Fin m → k} (e : Fin m → k)
    (ha : ∀ i, a i ≠ 0) (hc : ∀ j, c j ≠ 0) :
    ∃ J' : OrderJetOn (affineConj a b c e f) p (coordAffineInv a b ⁻¹' U),
      ∀ x ∈ U, ∀ i j, J'.entry [i] (coordAffine a b x) j = c j / a i * J.entry [i] x j := by
  let scale (w : List (Fin n)) (j : Fin m) : k := c j * (w.map fun i => (a i)⁻¹).prod
  let shift (w : List (Fin n)) (j : Fin m) : k := if w = [] then e j else 0
  have scale_ne (w : List (Fin n)) (j : Fin m) : scale w j ≠ 0 := by
    refine mul_ne_zero (hc j) (List.prod_ne_zero ?_)
    simp only [List.mem_map,not_exists,not_and]
    intro i _ h
    exact inv_ne_zero (ha i) h
  let entry (w : List (Fin n)) (y : Fin n → k) (j : Fin m) : k :=
    shift w j + scale w j * J.entry w (coordAffineInv a b y) j
  have contInv := continuous_coordAffineInv (k := k) a b
  refine ⟨⟨entry,?_,?_,?_⟩,?_⟩
  · funext y j
    show entry [] y j = c j * f (coordAffineInv a b y) j + e j
    simp only [entry,shift,scale,↓reduceIte,List.map_nil,List.prod_nil,mul_one,J.base]
    ring
  · intro w hw
    apply continuousOn_pi.mpr
    intro j
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact (continuous_apply j).comp_continuousOn
      ((J.continuous w hw).comp contInv.continuousOn (fun y hy => hy))
  · intro w hw y hy i j
    have hd := J.derivative w hw (coordAffineInv a b y) hy i j
    have hch := hd.affine_change (a i) (scale w j) (b i) (shift w j) (ha i) (scale_ne w j)
    have point : b i + a i * coordAffineInv a b y i = y i := by
      simp only [coordAffineInv]
      field_simp [ha i]
      ring
    have fn : (fun t => entry w (Function.update y i t) j) =
        fun z => shift w j + scale w j *
          J.entry w (Function.update (coordAffineInv a b y) i ((z - b i) / a i)) j := by
      funext t
      simp only [entry,coordAffineInv_update]
    have val : entry (i :: w) y j = scale w j / a i * J.entry (i :: w) (coordAffineInv a b y) j := by
      simp only [entry,shift,scale,List.cons_ne_nil,↓reduceIte,zero_add,List.map_cons,List.prod_cons]
      field_simp [ha i]
    rw [fn,val,← point]
    simpa only [point] using hch
  · intro x _ i j
    change (if [i] = [] then e j else 0) + c j * ([i].map fun i => (a i)⁻¹).prod *
      J.entry [i] (coordAffineInv a b (coordAffine a b x)) j = _
    rw [coordAffineInv_coordAffine ha]
    simp only [List.cons_ne_nil,↓reduceIte,zero_add,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    field_simp [ha i]

/-- Regular points correspond under coordinatewise affine changes. -/
theorem mem_regularLocus_affineConj_of_mem [IsTopologicalRing k]
    {f : (Fin n → k) → Fin m → k} {a : Fin n → k} (b : Fin n → k) {c : Fin m → k} (e : Fin m → k)
    (ha : ∀ i, a i ≠ 0) (hc : ∀ j, c j ≠ 0) (p : ℕ) {x : Fin n → k} (hx : x ∈ regularLocus f p) :
    coordAffine a b x ∈ regularLocus (affineConj a b c e f) p := by
  cases p with
  | zero =>
    change ContinuousAt (fun y => coordAffine c e (f (coordAffineInv a b y))) (coordAffine a b x)
    have h1 : ContinuousAt (coordAffineInv a b) (coordAffine a b x) :=
      (continuous_coordAffineInv a b).continuousAt
    have h2 : ContinuousAt f (coordAffineInv a b (coordAffine a b x)) := by
      rw [coordAffineInv_coordAffine ha]
      exact hx
    exact (continuous_coordAffine c e).continuousAt.comp (h2.comp h1)
  | succ p =>
    obtain ⟨U,hU,hxU,J,hr⟩ := hx
    obtain ⟨J',hJ'⟩ := J.affineConj b e ha hc
    refine ⟨coordAffineInv a b ⁻¹' U,hU.preimage (continuous_coordAffineInv a b),?_,J',?_⟩
    · change coordAffineInv a b (coordAffine a b x) ∈ U
      rw [coordAffineInv_coordAffine ha]
      exact hxU
    · have eq : J'.jacobian (coordAffine a b x) =
          Matrix.diagonal c * J.jacobian x * Matrix.diagonal (fun i => (a i)⁻¹) := by
        ext j i
        rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
        change J'.entry [i] (coordAffine a b x) j = _
        rw [hJ' x hxU i j]
        change _ = c j * J.entry [i] x j * (a i)⁻¹
        ring
      have uc : IsUnit (Matrix.diagonal c).det := by
        rw [Matrix.det_diagonal]
        exact (Finset.prod_ne_zero_iff.mpr fun j _ => hc j).isUnit
      have ua : IsUnit (Matrix.diagonal (fun i => (a i)⁻¹)).det := by
        rw [Matrix.det_diagonal]
        exact (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ha i)).isUnit
      rw [eq,Matrix.rank_mul_eq_left_of_isUnit_det _ _ ua,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ uc]
      exact hr

omit [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
theorem coordAffineInv_inverse {a : Fin n → k} (b : Fin n → k) (ha : ∀ i, a i ≠ 0) (y : Fin n → k) :
    coordAffineInv a b (coordAffineInv (fun i => (a i)⁻¹) (fun i => -b i / a i) y) = y := by
  funext i
  simp only [coordAffineInv]
  field_simp [ha i]
  ring

omit [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
theorem affineConj_affineConj {a : Fin n → k} (b : Fin n → k) {c : Fin m → k} (e : Fin m → k)
    (ha : ∀ i, a i ≠ 0) (hc : ∀ j, c j ≠ 0) (f : (Fin n → k) → Fin m → k) :
    affineConj (fun i => (a i)⁻¹) (fun i => -b i / a i) (fun j => (c j)⁻¹) (fun j => -e j / c j)
      (affineConj a b c e f) = f := by
  funext y j
  change (c j)⁻¹ * (c j * f (coordAffineInv a b
    (coordAffineInv (fun i => (a i)⁻¹) (fun i => -b i / a i) y)) j + e j) + -e j / c j = f y j
  rw [coordAffineInv_inverse b ha]
  field_simp [hc j]
  ring

omit [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
theorem coordAffine_inverse {a : Fin n → k} (b : Fin n → k) (ha : ∀ i, a i ≠ 0) (x : Fin n → k) :
    coordAffine (fun i => (a i)⁻¹) (fun i => -b i / a i) (coordAffine a b x) = x := by
  funext i
  simp only [coordAffine]
  field_simp [ha i]
  ring

/-- Regular loci are carried exactly by coordinatewise affine changes. -/
theorem mem_regularLocus_affineConj_iff [IsTopologicalRing k]
    {f : (Fin n → k) → Fin m → k} {a : Fin n → k} (b : Fin n → k) {c : Fin m → k} (e : Fin m → k)
    (ha : ∀ i, a i ≠ 0) (hc : ∀ j, c j ≠ 0) (p : ℕ) (x : Fin n → k) :
    coordAffine a b x ∈ regularLocus (affineConj a b c e f) p ↔ x ∈ regularLocus f p := by
  refine ⟨fun h => ?_,mem_regularLocus_affineConj_of_mem b e ha hc p⟩
  have back := mem_regularLocus_affineConj_of_mem (fun i => -b i / a i) (fun j => -e j / c j)
    (fun i => inv_ne_zero (ha i)) (fun j => inv_ne_zero (hc j)) p h
  rwa [affineConj_affineConj b e ha hc,coordAffine_inverse b ha] at back

omit [LinearOrder k] [IsStrictOrderedRing k] [OrderTopology k] in
/-- The strict dimension bound is invariant under affine changes. -/
theorem interior_eq_empty_affine_image_iff [IsTopologicalRing k] {a : Fin n → k}
    (ha : ∀ i, a i ≠ 0) (b : Fin n → k) (D : Set (Fin n → k)) :
    interior (coordAffine a b '' D) = ∅ ↔ interior D = ∅ := by
  have h := (affineHomeomorph ha b).image_interior D
  change coordAffine a b '' interior D = interior (coordAffine a b '' D) at h
  rw [← h,image_eq_empty]

end Affine

section OMinimal

variable {N : Type*} [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [TopologicalSpace N] [OrderTopology N] (L : Language) [L.Structure N] {n : ℕ}

/-- Remark 3.29 in an o-minimal ordered field. The inputs are o-minimal
differentiability (generic smoothness on a dense definable open set) and
the constant rank theorem (van den Dries, *Tame topology*, Chapter 7). -/
theorem ominimal_generic_regularity
    (smooth : ∀ {m : ℕ} (p : ℕ) (g : (Fin n → N) → Fin m → N), (univ : Set N).DefinableMap L g →
      ∃ V : Set (Fin n → N), (univ : Set N).Definable L V ∧ IsOpen V ∧
        interior Vᶜ = ∅ ∧ Nonempty (OrderJetOn g p V))
    (rank : ∀ p (g : (Fin n → N) → Fin n → N), (univ : Set N).DefinableMap L g →
      ∀ W, IsOpen W → W.Nonempty → ∀ (J : OrderJetOn g (p+1) W) r, r < n →
        (∀ x ∈ W, (J.jacobian x).rank = r) → ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ g x = g y) :
    (∀ {m : ℕ} (p : ℕ) (g : (Fin n → N) → Fin m → N), (univ : Set N).DefinableMap L g →
      ∃ V : Set (Fin n → N), (univ : Set N).Definable L V ∧ IsOpen V ∧
        projectionDimensionWithBot Vᶜ < (n : WithBot ℕ) ∧ Nonempty (OrderJetOn g p V)) ∧
    (∀ p (g : (Fin n → N) → Fin n → N) (A : Set (Fin n → N)),
      (univ : Set N).DefinableMap L g → LocallyInjectiveOn g A →
      projectionDimensionWithBot (A \ regularLocus g (p+1)) < (n : WithBot ℕ) ∧
      projectionDimensionWithBot (A \ regularLocus g 0) < (n : WithBot ℕ)) := by
  refine ⟨fun p g dg => ?_,fun p g A dg inj => ?_⟩
  · obtain ⟨V,dV,oV,thin,J⟩ := smooth p g dg
    exact ⟨V,dV,oV,dimensionWithBot_lt_arity_iff.mpr thin,J⟩
  · refine dimension_singular_locus_of_smooth_patches A g inj p (fun B oB ne _ => ?_)
      (rank p g dg)
    obtain ⟨V,_,oV,thin,⟨J⟩⟩ := smooth (p+1) g dg
    have meet : (B ∩ V).Nonempty := by
      by_contra no
      obtain ⟨x,hx⟩ := ne
      have sub : B ⊆ interior Vᶜ :=
        interior_maximal (fun y hy hv => no ⟨y,hy,hv⟩) oB
      exact (thin ▸ sub hx : x ∈ (∅ : Set (Fin n → N)))
    exact ⟨B ∩ V,inter_subset_left,oB.inter oV,meet,⟨⟨J.entry,J.base,
      fun w hw => (J.continuous w hw).mono inter_subset_right,
      fun w hw x hx => J.derivative w hw x hx.2⟩⟩⟩

end OMinimal

section Torsor

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  {n m : ℕ}

/-- The product of torsors `tor(α i)`: zero or a leading term of value `α i`
in each coordinate (Notation 2.34). -/
def torsorSet (α : Fin n → O.ValueGroup) : Set (Fin n → RV0 O) :=
  {x | ∀ i, x i = 0 ∨ unsignedValue O (x i) = α i}

/-- The residue chart of `tor(α)` given by elements `t i` of value `α i`
(Remark 2.35): a residue `r` goes to `t r`. -/
noncomputable def torChart (t : Fin n → RV0 O) (r : Fin n → Residue O) : Fin n → RV0 O :=
  fun i => t i * residueRV O (r i)

/-- The inverse residue coordinates of the chart. -/
noncomputable def torCoord (t : Fin n → RV0 O) (x : Fin n → RV0 O) : Fin n → Residue O :=
  fun i => rvResidue O (x i / t i)

/-- A map of torsors read in residue charts of the source and target. -/
noncomputable def torConj (t : Fin n → RV0 O) (s : Fin m → RV0 O) (f : (Fin n → RV0 O) → Fin m → RV0 O) :
    (Fin n → Residue O) → Fin m → Residue O :=
  fun r => torCoord O s (f (torChart O t r))

variable {O}

/-- Charts for `tor(α)`: nonzero leading terms of the prescribed values. -/
def IsTorChart (α : Fin n → O.ValueGroup) (t : Fin n → RV0 O) : Prop :=
  ∀ i, t i ≠ 0 ∧ unsignedValue O (t i) = α i

theorem torChart_mem {α : Fin n → O.ValueGroup} {t : Fin n → RV0 O} (ht : IsTorChart α t)
    (r : Fin n → Residue O) : torChart O t r ∈ torsorSet O α := by
  intro i
  by_cases hr : r i = 0
  · left
    simp only [torChart,hr,residueRV_zero]
    exact mul_zero (M₀ := RV0 O) _
  · right
    simp only [torChart,map_mul,unsignedValue_residueRV_of_ne_zero O hr,mul_one,(ht i).2]

theorem div_mem_range_residueRV {α : Fin n → O.ValueGroup} {t : Fin n → RV0 O} (ht : IsTorChart α t)
    {x : Fin n → RV0 O} (hx : x ∈ torsorSet O α) (i : Fin n) :
    x i / t i ∈ range (residueRV O) := by
  rw [range_residueRV]
  rcases hx i with h | h
  · left
    rw [h,zero_div (G₀ := RV0 O)]
  · right
    have hα : α i ≠ 0 := by
      rw [← (ht i).2]
      exact (map_ne_zero (G₀ := RV0 O) (unsignedValue O)).mpr (ht i).1
    rw [map_div₀ (unsignedValue O) (x i) (t i),h,(ht i).2,div_self hα]

theorem torChart_torCoord {α : Fin n → O.ValueGroup} {t : Fin n → RV0 O} (ht : IsTorChart α t)
    {x : Fin n → RV0 O} (hx : x ∈ torsorSet O α) : torChart O t (torCoord O t x) = x := by
  funext i
  simp only [torChart,torCoord]
  rw [residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV ht hx i),
    mul_div_cancel₀ (G₀ := RV0 O) _ (ht i).1]

theorem torCoord_torChart {t : Fin n → RV0 O} (ht : ∀ i, t i ≠ 0) (r : Fin n → Residue O) :
    torCoord O t (torChart O t r) = r := by
  funext i
  simp only [torChart,torCoord]
  have h := ht i
  rw [show t i * residueRV O (r i) / t i = residueRV O (r i) by field_simp,rvResidue_residueRV]

/-- The residue of the ratio of two charts. -/
noncomputable def torRatio (t t' : Fin n → RV0 O) (i : Fin n) : Residue O := rvResidue O (t i / t' i)

theorem residueRV_torRatio {α : Fin n → O.ValueGroup} {t t' : Fin n → RV0 O}
    (ht : IsTorChart α t) (ht' : IsTorChart α t') (i : Fin n) :
    residueRV O (torRatio t t' i) = t i / t' i := by
  have mem : t ∈ torsorSet O α := fun i => Or.inr (ht i).2
  exact residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV ht' mem i)

theorem torRatio_ne_zero {α : Fin n → O.ValueGroup} {t t' : Fin n → RV0 O}
    (ht : IsTorChart α t) (ht' : IsTorChart α t') (i : Fin n) : torRatio t t' i ≠ 0 := by
  intro h
  have e := residueRV_torRatio ht ht' i
  rw [h,residueRV_zero] at e
  exact div_ne_zero (G₀ := RV0 O) (ht i).1 (ht' i).1 e.symm

/-- Changing the chart multiplies each residue coordinate by a nonzero
constant. -/
theorem torCoord_change {α : Fin n → O.ValueGroup} {t t' : Fin n → RV0 O}
    (ht : IsTorChart α t) (ht' : IsTorChart α t') {x : Fin n → RV0 O} (hx : x ∈ torsorSet O α) :
    torCoord O t' x = coordAffine (torRatio t t') 0 (torCoord O t x) := by
  funext i
  change rvResidue O (x i / t' i) = torRatio t t' i * rvResidue O (x i / t i) + 0
  have e : x i / t' i = residueRV O (torRatio t t' i * rvResidue O (x i / t i)) := by
    rw [residueRV_mul,residueRV_torRatio ht ht',
      residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV ht hx i)]
    have h₁ := (ht i).1
    have h₂ := (ht' i).1
    field_simp
  rw [e,rvResidue_residueRV,add_zero]

theorem torChart_change {α : Fin n → O.ValueGroup} {t t' : Fin n → RV0 O}
    (ht : IsTorChart α t) (ht' : IsTorChart α t') (r : Fin n → Residue O) :
    torChart O t' r = torChart O t (coordAffineInv (torRatio t t') 0 r) := by
  funext i
  change t' i * residueRV O (r i) = t i * residueRV O ((r i - 0) / torRatio t t' i)
  rw [sub_zero,div_eq_mul_inv,residueRV_mul,residueRV_inv,residueRV_torRatio ht ht']
  have h₁ := (ht i).1
  have h₂ := (ht' i).1
  field_simp

/-- Reading a map of torsors in other charts is an affine conjugation. -/
theorem torConj_change {α : Fin n → O.ValueGroup} {β : Fin m → O.ValueGroup}
    {f : (Fin n → RV0 O) → Fin m → RV0 O} (hf : MapsTo f (torsorSet O α) (torsorSet O β))
    {t t' : Fin n → RV0 O} {s s' : Fin m → RV0 O} (ht : IsTorChart α t) (ht' : IsTorChart α t')
    (hs : IsTorChart β s) (hs' : IsTorChart β s') :
    torConj O t' s' f = affineConj (torRatio t t') 0 (torRatio s s') 0 (torConj O t s f) := by
  funext r
  change torCoord O s' (f (torChart O t' r)) =
    coordAffine (torRatio s s') 0 (torCoord O s (f (torChart O t (coordAffineInv (torRatio t t') 0 r))))
  rw [torChart_change ht ht']
  exact torCoord_change hs hs' (hf (torChart_mem ht _))

section Topology

variable [hO : Fact (IsOrderConvex O)]

noncomputable local instance torResidueOrder : LinearOrder (Residue O) := residueLinearOrder O hO.out
local instance torResidueOrderedRing : IsOrderedRing (Residue O) := residue_isOrderedRing O hO.out
noncomputable local instance torResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out
local instance torResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩
noncomputable local instance torRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out
noncomputable local instance torRVTopology : TopologicalSpace (RV0 O) := rvOrderTopology O hO.out
local instance torRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

/-- The regular locus of a map of torsors (Remark 3.29 with
Definition 2.36), read in the charts `t` and `s`. -/
def torRegularLocus (t : Fin n → RV0 O) (s : Fin m → RV0 O)
    (f : (Fin n → RV0 O) → Fin m → RV0 O) (p : ℕ) : Set (Fin n → RV0 O) :=
  {x | torCoord O t x ∈ regularLocus (torConj O t s f) p}

/-- The regular locus does not depend on the charts. -/
theorem torRegularLocus_chart_independent {α : Fin n → O.ValueGroup} {β : Fin m → O.ValueGroup}
    {f : (Fin n → RV0 O) → Fin m → RV0 O} (hf : MapsTo f (torsorSet O α) (torsorSet O β))
    {t t' : Fin n → RV0 O} {s s' : Fin m → RV0 O} (ht : IsTorChart α t) (ht' : IsTorChart α t')
    (hs : IsTorChart β s) (hs' : IsTorChart β s') (p : ℕ) {x : Fin n → RV0 O}
    (hx : x ∈ torsorSet O α) :
    x ∈ torRegularLocus t' s' f p ↔ x ∈ torRegularLocus t s f p := by
  change torCoord O t' x ∈ regularLocus (torConj O t' s' f) p ↔
    torCoord O t x ∈ regularLocus (torConj O t s f) p
  rw [torCoord_change ht ht' hx,torConj_change hf ht ht' hs hs']
  exact mem_regularLocus_affineConj_iff 0 0 (torRatio_ne_zero ht ht') (torRatio_ne_zero hs hs') p _

/-- Multiplication by a positive leading term is a homeomorphism of RV. -/
noncomputable def rvScaleHomeomorph {t : RV0 O} (ht : 0 < t) : RV0 O ≃ₜ RV0 O :=
  (StrictMono.orderIsoOfSurjective (fun x : RV0 O => t * x) (rv_mul_left_strictMono O hO.out ht)
    (fun y => ⟨t⁻¹ * y,by
      change t * (t⁻¹ * y) = y
      rw [← mul_assoc (G := RV0 O),mul_inv_cancel₀ (G₀ := RV0 O) ht.ne',one_mul (M := RV0 O)]⟩)).toHomeomorph

/-- The strict dimension bound for a subset of `tor(α)` can be read in a
positive residue chart. -/
theorem torsor_interior_eq_empty_iff {α : Fin n → O.ValueGroup} {t : Fin n → RV0 O}
    (ht : IsTorChart α t) (pos : ∀ i, 0 < t i) {D : Set (Fin n → RV0 O)}
    (hD : D ⊆ torsorSet O α) :
    interior D = ∅ ↔ interior (torCoord O t '' D) = ∅ := by
  let H : (Fin n → RV0 O) ≃ₜ (Fin n → RV0 O) := Homeomorph.piCongrRight fun i => rvScaleHomeomorph (pos i)
  let E := torCoord O t '' D
  have hH (x : Fin n → RV0 O) : H x = fun i => t i * x i := by
    funext i
    rfl
  have eq : D = H '' embeddedResidueSet O E := by
    rw [embeddedResidueSet_eq_image,image_image]
    have fn : (fun x => H (residueRV O ∘ x)) = torChart O t := by
      funext x
      rw [hH]
      rfl
    rw [fn]
    ext x
    constructor
    · intro hx
      exact ⟨torCoord O t x,⟨x,hx,rfl⟩,torChart_torCoord ht (hD hx)⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      rwa [torChart_torCoord ht (hD hz)]
  have step : interior D = ∅ ↔ interior (embeddedResidueSet O E) = ∅ := by
    conv_lhs => rw [eq]
    rw [← H.image_interior,image_eq_empty]
  rw [step,← dimensionWithBot_lt_arity_iff,← dimensionWithBot_lt_arity_iff,
    embedded_projectionDimensionWithBot O hO.out E]

end Topology

end Torsor

section Definability

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] {E : Type u} (power : E → RV0 O → RV0 O) {n m : ℕ}

local notation "M₀" => canonicalStructure (L := L) O hO power

/-- A map of torsors whose coordinate graphs are definable in the two-sorted
structure (with any parameters) reads, in residue charts, as a definable
map of the residue field, by the induced residue structure. -/
theorem torConj_definableFun (induced : HasInducedResidueDefinability O M₀)
    {α : Fin n → O.ValueGroup} {β : Fin m → O.ValueGroup} {f : (Fin n → RV0 O) → Fin m → RV0 O}
    (hf : MapsTo f (torsorSet O α) (torsorSet O β)) {t : Fin n → RV0 O} {s : Fin m → RV0 O}
    (ht : IsTorChart α t) (hs : IsTorChart β s) (j : Fin m)
    (graph : SortedDefinableOver M₀ (fun _ => univ)
      {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort O s |
        w .rv ∘ some ∈ torsorSet O α ∧ w .rv none = f (w .rv ∘ some) j}) :
    (univ : Set (Residue O)).DefinableFun L (fun r => torConj O t s f r j) := by
  classical
  apply (induced _).mpr
  obtain ⟨φ,hφ⟩ := graph
  let V := fun s => ((univ : Set (CanonicalSort O s)) : Type u) ⊕ RVVariables (Option (Fin n)) s
  let sub : ∀ σ, ((univ : Set (CanonicalSort O σ)) : Type u) ⊕ RVVariables (Option (Fin n)) σ →
      SortedTerm L E V σ
    | _, .inl p => .var (.inl p)
    | .vf, .inr e => e.elim
    | .rv, .inr none => rvMulTerm (.var (.inl ⟨s j,mem_univ _⟩)) (.var (.inr none))
    | .rv, .inr (some i) => rvMulTerm (.var (.inl ⟨t i,mem_univ _⟩)) (.var (.inr (some i)))
  have dSub : SortedDefinableOver M₀ (fun _ => univ)
      {w : ∀ σ, RVVariables (Option (Fin n)) σ → CanonicalSort O σ |
        (fun i => t i * w .rv (some i)) ∈ torsorSet O α ∧
          s j * w .rv none = f (fun i => t i * w .rv (some i)) j} := by
    refine ⟨substituteSortedTerms sub φ,fun w => ?_⟩
    rw [realize_substituteSortedTerms]
    let w' : ∀ σ, RVVariables (Option (Fin n)) σ → CanonicalSort O σ
      | .vf => PEmpty.elim
      | .rv => fun o => o.elim (s j * w .rv none) (fun i => t i * w .rv (some i))
    have eq : (fun σ i => (sub σ i).realize M₀ (fun σ => Sum.elim Subtype.val (w σ))) =
        fun σ => Sum.elim Subtype.val (w' σ) := by
      funext σ i
      rcases i with q | i
      · cases σ <;> rfl
      · cases σ
        · exact i.elim
        · rcases i with _ | i
          · change (rvMulTerm (L := L) (E := E) (Var := V) (.var (Sum.inl ⟨s j,mem_univ _⟩))
              (.var (Sum.inr none))).realize M₀ _ = _
            rw [realize_rvMulTerm]
            rfl
          · change (rvMulTerm (L := L) (E := E) (Var := V) (.var (Sum.inl ⟨t i,mem_univ _⟩))
              (.var (Sum.inr (some i)))).realize M₀ _ = _
            rw [realize_rvMulTerm]
            rfl
    rw [eq,← hφ w']
    rfl
  have guard (o : Option (Fin n)) : SortedDefinableOver M₀ (fun _ => univ)
      {w : ∀ σ, RVVariables (Option (Fin n)) σ → CanonicalSort O σ |
        w .rv o ∈ range (residueRV O)} := by
    let x : SortedTerm L E V .rv := .var (.inr o)
    refine ⟨(SortedFormula.equal x rvZeroTerm).disjunction
      (.rel .residueNonzero (Fin.cases x (fun j => j.elim0))),fun w => ?_⟩
    rw [SortedFormula.realize_disjunction,range_residueRV]
    simp only [mem_ofPred_eq,SortedFormula.realize,realize_rvZeroTerm,x,SortedTerm.realize]
    rfl
  convert (SortedDefinableOver.iInter guard).inter dSub using 1
  ext w
  simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq,embeddedResidueSet_eq_image,mem_image]
  have back (r : Residue O) (x : Fin n → Residue O) :
      s j * residueRV O r = f (torChart O t x) j ↔ torConj O t s f x j = r := by
    have mem := hf (torChart_mem ht x) j
    constructor
    · intro h
      change rvResidue O (f (torChart O t x) j / s j) = r
      rw [← h]
      have h0 := (hs j).1
      rw [show s j * residueRV O r / s j = residueRV O r by field_simp,rvResidue_residueRV]
    · intro h
      rw [← h]
      exact congrFun (torChart_torCoord hs (hf (torChart_mem ht x))) j
  constructor
  · rintro ⟨v,hv,eq⟩
    refine ⟨fun o => ⟨v o,congrFun eq o⟩,?_,?_⟩
    · rw [← eq]
      exact torChart_mem ht _
    · rw [← eq]
      exact (back (v none) (v ∘ some)).mpr hv
  · rintro ⟨hg,hmem,hval⟩
    choose v hv using hg
    have weq : w .rv = residueRV O ∘ v := (funext hv).symm
    refine ⟨v,?_,weq.symm⟩
    rw [weq] at hval
    exact (back (v none) (v ∘ some)).mp hval

end Definability

/-- O-minimal differentiability: a definable map is `C^p` on a definable
dense open set (van den Dries, *Tame topology*, §7.3). -/
def HasOMinimalGenericSmoothness (L : Language) (N : Type*) [Field N] [LinearOrder N]
    [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N] [L.Structure N] : Prop :=
  ∀ {n m : ℕ} (p : ℕ) (g : (Fin n → N) → Fin m → N), (univ : Set N).DefinableMap L g →
    ∃ V : Set (Fin n → N), (univ : Set N).Definable L V ∧ IsOpen V ∧
      interior Vᶜ = ∅ ∧ Nonempty (OrderJetOn g p V)

/-- The constant rank theorem for definable maps: on an open set where a
square jet has deficient constant rank, two points share a value
(van den Dries, *Tame topology*, Chapter 7). -/
def HasConstantRankFibers (L : Language) (N : Type*) [Field N] [LinearOrder N]
    [IsStrictOrderedRing N] [TopologicalSpace N] [OrderTopology N] [L.Structure N] : Prop :=
  ∀ {n : ℕ} p (g : (Fin n → N) → Fin n → N), (univ : Set N).DefinableMap L g →
    ∀ W, IsOpen W → W.Nonempty → ∀ (J : OrderJetOn g (p+1) W) r, r < n →
      (∀ x ∈ W, (J.jacobian x).rank = r) → ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ g x = g y

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Remark 3.29 for maps of residue torsors, part one: a definable map
`tor(α) → tor(β)` (any parameters) is `C^p` off an RV-set of dimension
`< n`, read in residue charts. By Theorem A the residue field is a model of
`T`, so the o-minimal calculus inputs apply to it. -/
theorem canonical_torsor_generic_smoothness (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF)
    (calculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      haveI : OrderTopology N := ⟨rfl⟩
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
        HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    HasInducedResidueDefinability d.ring d.structureOn →
    ∀ {n m : ℕ} (α : Fin n → d.ring.ValueGroup) (β : Fin m → d.ring.ValueGroup)
      (f : (Fin n → RV0 d.ring) → Fin m → RV0 d.ring),
      MapsTo f (torsorSet d.ring α) (torsorSet d.ring β) →
      (∀ j, SortedDefinableOver d.structureOn (fun _ => univ)
        {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort d.ring s |
          w .rv ∘ some ∈ torsorSet d.ring α ∧ w .rv none = f (w .rv ∘ some) j}) →
      ∀ (t : Fin n → RV0 d.ring) (s : Fin m → RV0 d.ring),
        IsTorChart α t → (∀ i, 0 < t i) → IsTorChart β s →
      ∀ p : ℕ, ∃ U ⊆ torsorSet d.ring α, IsOpen (torCoord d.ring t '' U) ∧
        projectionDimensionWithBot (torsorSet d.ring α \ U) < (n : WithBot ℕ) ∧
        Nonempty (OrderJetOn (torConj d.ring t s f) p (torCoord d.ring t '' U)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro induced n m α β f hf graphs t s ht pos hs p
  have model : Residue d.ring ⊨ T := by
    letI := Preorder.topology K
    exact hd.1.residueModel
  obtain ⟨smooth,-⟩ := calculus (Residue d.ring) model (d.residueOrderedTerms hd)
  have dg : (univ : Set (Residue d.ring)).DefinableMap L (torConj d.ring t s f) := fun j =>
    torConj_definableFun d.ring d.convex d.rvPowers.pow induced hf ht hs j (graphs j)
  obtain ⟨V,-,oV,thin,⟨J⟩⟩ := smooth p (torConj d.ring t s f) dg
  have coordImage : torCoord d.ring t '' (torChart d.ring t '' V) = V := by
    rw [image_image]
    simp only [torCoord_torChart (fun i => (ht i).1),image_id']
  refine ⟨torChart d.ring t '' V,?_,?_,?_,?_⟩
  · rintro _ ⟨r,_,rfl⟩
    exact torChart_mem ht r
  · rw [coordImage]
    exact oV
  · apply dimensionWithBot_lt_arity_iff.mpr
    apply (torsor_interior_eq_empty_iff ht pos sdiff_subset).mpr
    apply eq_empty_of_subset_empty
    refine (interior_mono ?_).trans thin.subset
    rintro _ ⟨x,⟨hx,hn⟩,rfl⟩ hv
    exact hn ⟨_,hv,torChart_torCoord ht hx⟩
  · rw [coordImage]
    exact ⟨J⟩

/-- Remark 3.29 for maps of residue torsors, part two: for a definable
map `tor(α)^n → tor(β)^n` that is locally injective (in residue charts)
on `A`, the complements in `A` of the regular loci have RV-dimension
`< n`. The regular locus does not depend on the charts
(`torRegularLocus_chart_independent`). -/
theorem canonical_torsor_regular_locus (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF)
    (calculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      haveI : OrderTopology N := ⟨rfl⟩
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
        HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasInducedResidueDefinability d.ring d.structureOn →
    ∀ {n : ℕ} (α β : Fin n → d.ring.ValueGroup) (f : (Fin n → RV0 d.ring) → Fin n → RV0 d.ring),
      MapsTo f (torsorSet d.ring α) (torsorSet d.ring β) →
      (∀ j, SortedDefinableOver d.structureOn (fun _ => univ)
        {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort d.ring s |
          w .rv ∘ some ∈ torsorSet d.ring α ∧ w .rv none = f (w .rv ∘ some) j}) →
      ∀ (t s : Fin n → RV0 d.ring), IsTorChart α t → (∀ i, 0 < t i) → IsTorChart β s →
      ∀ A ⊆ torsorSet d.ring α, LocallyInjectiveOn (torConj d.ring t s f) (torCoord d.ring t '' A) →
      ∀ p : ℕ,
        projectionDimensionWithBot (A \ torRegularLocus t s f (p+1)) < (n : WithBot ℕ) ∧
        projectionDimensionWithBot (A \ torRegularLocus t s f 0) < (n : WithBot ℕ) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro induced n α β f hf graphs t s ht pos hs A hA inj p
  have model : Residue d.ring ⊨ T := by
    letI := Preorder.topology K
    exact hd.1.residueModel
  obtain ⟨smooth,rank⟩ := calculus (Residue d.ring) model (d.residueOrderedTerms hd)
  have dg : (univ : Set (Residue d.ring)).DefinableMap L (torConj d.ring t s f) := fun j =>
    torConj_definableFun d.ring d.convex d.rvPowers.pow induced hf ht hs j (graphs j)
  obtain ⟨dim₁,dim₀⟩ := (ominimal_generic_regularity L (@smooth n) (@rank n)).2 p
    (torConj d.ring t s f) (torCoord d.ring t '' A) dg inj
  have transfer (q : ℕ) (h : projectionDimensionWithBot (torCoord d.ring t '' A \
      regularLocus (torConj d.ring t s f) q) < (n : WithBot ℕ)) :
      projectionDimensionWithBot (A \ torRegularLocus t s f q) < (n : WithBot ℕ) := by
    apply dimensionWithBot_lt_arity_iff.mpr
    apply (torsor_interior_eq_empty_iff ht pos (sdiff_subset.trans hA)).mpr
    apply eq_empty_of_subset_empty
    refine (interior_mono ?_).trans (dimensionWithBot_lt_arity_iff.mp h).subset
    rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hn⟩
  exact ⟨transfer _ dim₁,transfer _ dim₀⟩

end Canonical

end GeneralizedEuler.Section3
