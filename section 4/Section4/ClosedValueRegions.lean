module

public import Section4.ValueAffineBounds
public import Section4.LinearSignTransfer
import all Section4.LinearSignTransfer

/-! Eliminate the final coordinate of a finite system of weak affine
inequalities. Bounded fibers are closed intervals, including points. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4.Polyhedral

open Set

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]

/-- A closed affine polyhedron in an ordered exponent module. -/
structure ClosedValueRegion (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) where
  count : ℕ
  row : Fin count → Fin n → F
  bound : Fin count → V

namespace ClosedValueRegion

def carrier {n} (P : ClosedValueRegion F V n) : Set (Fin n → V) :=
  {x | ∀ i, linearTest (P.row i) x ≤ P.bound i}

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V] in
theorem mem_carrier {n} (P : ClosedValueRegion F V n) (x : Fin n → V) :
    x ∈ P.carrier ↔ ∀ i, linearTest (P.row i) x ≤ P.bound i := Iff.rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V] in
theorem exists_intersection {n} (P Q : ClosedValueRegion F V n) :
    ∃ R : ClosedValueRegion F V n, R.carrier = P.carrier ∩ Q.carrier := by
  let e := finSumFinEquiv (m := P.count) (n := Q.count)
  let R : ClosedValueRegion F V n := ⟨_, Sum.elim P.row Q.row ∘ e.symm, Sum.elim P.bound Q.bound ∘ e.symm⟩
  refine ⟨R, Set.ext fun x => ?_⟩
  rw [R.mem_carrier, mem_inter_iff, P.mem_carrier, Q.mem_carrier]
  constructor
  · intro h
    exact ⟨fun i => by simpa [R] using h (e (.inl i)), fun j => by simpa [R] using h (e (.inr j))⟩
  · rintro ⟨hp,hq⟩ i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => simpa [R] using hp j
    | inr j => simpa [R] using hq j

/-- The box of all tuples with coordinates between `-b` and `b`. -/
def truncation {n} (b : V) : ClosedValueRegion F V n := by
  let e := finSumFinEquiv (m := n) (n := n)
  exact ⟨_, Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j (-1)) ∘ e.symm, fun _ => b⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F V] in
theorem truncation_mem {n} (b : V) (x : Fin n → V) :
    x ∈ (truncation (F := F) (n := n) b).carrier ↔ ∀ i, |x i| ≤ b := by
  classical
  let e := finSumFinEquiv (m := n) (n := n)
  have pos (j : Fin n) : linearTest (Pi.single j (1 : F)) x = x j := by
    simp [linearTest, Pi.single_apply, ite_smul]
  have neg (j : Fin n) : linearTest (Pi.single j (-1 : F)) x = -x j := by
    simp [linearTest, Pi.single_apply, ite_smul]
  rw [mem_carrier]
  constructor
  · intro h j
    apply abs_le.mpr
    have hp : x j ≤ b := by simpa only [truncation, e, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, pos] using h (e (.inl j))
    have hn : -x j ≤ b := by simpa only [truncation, e, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, neg] using h (e (.inr j))
    exact ⟨neg_le.mp hn, hp⟩
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => simpa only [truncation, e, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, pos] using (abs_le.mp (h j)).2
    | inr j => simpa only [truncation, e, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, neg] using neg_le.mpr (abs_le.mp (h j)).1

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F V] in
/-- Substituting an affine map into each inequality preserves the
closed-polyhedron description, with no injectivity requirement. -/
theorem exists_affine_preimage {n m} (P : ClosedValueRegion F V m) (A : Matrix (Fin m) (Fin n) F)
    (u : Fin m → V) : ∃ Q : ClosedValueRegion F V n, Q.carrier = (fun x => actRows A x + u) ⁻¹' P.carrier := by
  let Q : ClosedValueRegion F V n := ⟨P.count,fun i j => ∑ t, P.row i t * A t j,
    fun i => P.bound i - linearTest (P.row i) u⟩
  refine ⟨Q, Set.ext fun x => ?_⟩
  rw [Q.mem_carrier, mem_preimage, P.mem_carrier]
  apply forall_congr'
  intro i
  have calcRow : linearTest (P.row i) (actRows A x + u) =
      linearTest (Q.row i) x + linearTest (P.row i) u := by
    simp only [Q, linearTest, Pi.add_apply, smul_add, Finset.sum_add_distrib, actRows, Finset.smul_sum,
      Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  rw [calcRow, le_sub_iff_add_le]

section Elimination

variable {I : Type*} [Fintype I] (c : I → F) (r : I → V)

omit [IsStrictOrderedRing F] [IsOrderedAddMonoid V] in
private theorem smul_bound_iff {a : F} (ha : 0 < a) (y b : V) :
    a • y ≤ b ↔ y ≤ a⁻¹ • b := by
  exact (le_inv_smul_iff_of_pos ha).symm

private theorem bound_smul_iff {a : F} (ha : a < 0) (y b : V) :
    a • y ≤ b ↔ a⁻¹ • b ≤ y := by
  calc
    a • y ≤ b ↔ a • y ≤ a • (a⁻¹ • b) := by rw [smul_inv_smul₀ ha.ne]
    _ ↔ a⁻¹ • b ≤ y := smul_le_smul_iff_of_neg_left ha

theorem exists_satisfies_iff :
    (∃ y : V, ∀ i, c i • y ≤ r i) ↔
      (∀ i, c i = 0 → 0 ≤ r i) ∧
      (∀ i j, c i < 0 → 0 < c j → (c i)⁻¹ • r i ≤ (c j)⁻¹ • r j) := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i hi => by simpa only [hi, zero_smul] using hy i, fun i j hi hj => ?_⟩
    exact ((bound_smul_iff hi _ _).mp (hy i)).trans ((smul_bound_iff hj _ _).mp (hy j))
  · rintro ⟨zero, pair⟩
    let lo := (Finset.univ.filter (fun i => c i < 0)).image (fun i => (c i)⁻¹ • r i)
    let hi := (Finset.univ.filter (fun i => 0 < c i)).image (fun i => (c i)⁻¹ • r i)
    by_cases hl : lo.Nonempty
    · have covers (i : I) (h : c i < 0) : (c i)⁻¹ • r i ∈ lo :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp (Finset.max'_mem lo hl)
      exact ⟨lo.max' hl, fun i => by
        rcases lt_trichotomy (c i) 0 with h | h | h
        · exact (bound_smul_iff h _ _).mpr (Finset.le_max' _ _ (covers i h))
        · simpa only [h, zero_smul] using zero i h
        · exact (smul_bound_iff h _ _).mpr (eq ▸ pair j i (Finset.mem_filter.mp hj).2 h)⟩
    · have noLower (i : I) : ¬ c i < 0 := fun h => hl
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      by_cases hu : hi.Nonempty
      · exact ⟨hi.min' hu, fun i => by
          rcases eq_or_lt_of_le (le_of_not_gt (noLower i)) with h | h
          · simpa only [h.symm, zero_smul] using zero i h.symm
          · apply (smul_bound_iff h _ _).mpr
            exact Finset.min'_le hi _ (Finset.mem_image_of_mem (fun j : I => (c j)⁻¹ • r j)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))⟩
      · exact ⟨0, fun i => by
          have noUpper : ¬ 0 < c i := fun h => hu
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          have eq : c i = 0 := le_antisymm (le_of_not_gt noUpper) (le_of_not_gt (noLower i))
          simpa only [eq, zero_smul] using zero i eq⟩

theorem satisfies_eq_Icc [NoMinOrder V] [NoMaxOrder V]
    (nonempty : {y : V | ∀ i, c i • y ≤ r i}.Nonempty)
    (bounded : ∃ b : V, ∀ y : V, (∀ i, c i • y ≤ r i) → |y| ≤ b) :
    ∃ a b : V, a ≤ b ∧ {y : V | ∀ i, c i • y ≤ r i} = Icc a b := by
  classical
  obtain ⟨y, hy⟩ := nonempty
  obtain ⟨b, hb⟩ := bounded
  have hzero : ∀ i, c i = 0 → 0 ≤ r i :=
    ((exists_satisfies_iff c r).mp ⟨y, hy⟩).1
  let lo := (Finset.univ.filter (fun i => c i < 0)).image (fun i => (c i)⁻¹ • r i)
  let hi := (Finset.univ.filter (fun i => 0 < c i)).image (fun i => (c i)⁻¹ • r i)
  have lower : lo.Nonempty := by
    by_contra none
    obtain ⟨w, hw⟩ := exists_lt (min y (-b))
    have test (i : I) : c i • w ≤ r i := by
      rcases lt_trichotomy (c i) 0 with h | h | h
      · exact (none ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩).elim
      · simpa only [h, zero_smul] using hzero i h
      · exact (smul_bound_iff h _ _).mpr ((hw.le.trans (min_le_left _ _)).trans ((smul_bound_iff h _ _).mp (hy i)))
    exact (not_le_of_gt (hw.trans_le (min_le_right _ _))) (abs_le.mp (hb w test)).1
  have upper : hi.Nonempty := by
    by_contra none
    obtain ⟨w, hw⟩ := exists_gt (max y b)
    have test (i : I) : c i • w ≤ r i := by
      rcases lt_trichotomy (c i) 0 with h | h | h
      · exact (bound_smul_iff h _ _).mpr (((bound_smul_iff h _ _).mp (hy i)).trans ((le_max_left _ _).trans hw.le))
      · simpa only [h, zero_smul] using hzero i h
      · exact (none ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩).elim
    exact (not_le_of_gt ((le_max_right y b).trans_lt hw)) (abs_le.mp (hb w test)).2
  let a := lo.max' lower
  let d := hi.min' upper
  have eq : {y : V | ∀ i, c i • y ≤ r i} = Icc a d := by
    ext w
    constructor
    · intro h
      obtain ⟨i, hi', li⟩ := Finset.mem_image.mp (Finset.max'_mem lo lower)
      obtain ⟨j, hj', uj⟩ := Finset.mem_image.mp (Finset.min'_mem hi upper)
      change lo.max' lower ≤ w ∧ w ≤ hi.min' upper
      exact ⟨li ▸ (bound_smul_iff (Finset.mem_filter.mp hi').2 _ _).mp (h i),
        uj ▸ (smul_bound_iff (Finset.mem_filter.mp hj').2 _ _).mp (h j)⟩
    · intro h i
      rcases lt_trichotomy (c i) 0 with lt | same | gt
      · apply (bound_smul_iff lt _ _).mpr
        exact (Finset.le_max' lo _ (Finset.mem_image_of_mem (fun j : I => (c j)⁻¹ • r j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt⟩))).trans h.1
      · simpa only [same, zero_smul] using hzero i same
      · apply (smul_bound_iff gt _ _).mpr
        exact h.2.trans (Finset.min'_le hi _ (Finset.mem_image_of_mem (fun j : I => (c j)⁻¹ • r j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, gt⟩)))
  exact ⟨a, d, nonempty_Icc.mp (eq ▸ ⟨y, hy⟩), eq⟩

end Elimination

section Projection

variable {n : ℕ} (P : ClosedValueRegion F V (n+1))

def fiber (x : Fin n → V) : Set V := {y | Fin.cons y x ∈ P.carrier}

private def residual (x : Fin n → V) (i : Fin P.count) :=
  P.bound i - linearTest (fun j => P.row i j.succ) x

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F V] in
private theorem fiber_iff (x : Fin n → V) (y : V) :
    y ∈ P.fiber x ↔ ∀ i, P.row i 0 • y ≤ P.residual x i := by
  simp only [fiber, mem_ofPred_eq, mem_carrier, linearTest, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    residual, le_sub_iff_add_le]

theorem fiber_interval [NoMinOrder V] [NoMaxOrder V] (x : Fin n → V)
    (bounded : ValueTupleBounded P.carrier) (nonempty : (P.fiber x).Nonempty) :
    ∃ a b : V, a ≤ b ∧ P.fiber x = Icc a b := by
  have eq : P.fiber x = {y | ∀ i, P.row i 0 • y ≤ P.residual x i} := Set.ext (P.fiber_iff x)
  change ∃ c : V, 0 ≤ c ∧ ∀ t ∈ P.carrier, ∀ i, |t i| ≤ c at bounded
  obtain ⟨c, _, hc⟩ := bounded
  rw [eq] at nonempty ⊢
  apply satisfies_eq_Icc _ _ nonempty
  exact ⟨c, fun y hy => by simpa only [Fin.cons_zero] using hc (Fin.cons y x) ((P.fiber_iff x y).mpr hy) 0⟩

/-- Projection of a closed polyhedron is given by the zero rows and
the comparisons of every lower bound with every upper bound. -/
theorem exists_projection : ∃ Q : ClosedValueRegion F V n,
    Q.carrier = (fun x : Fin (n+1) → V => x ∘ Fin.succ) '' P.carrier := by
  classical
  let Z := {i : Fin P.count // P.row i 0 = 0}
  let L := {i : Fin P.count // P.row i 0 < 0}
  let U := {i : Fin P.count // 0 < P.row i 0}
  let α i := (P.row i 0)⁻¹
  let rest i (j : Fin n) := P.row i j.succ
  let row : Z ⊕ (L × U) → Fin n → F := Sum.elim (fun i => rest i.val)
    (fun t j => α t.2.val * rest t.2.val j - α t.1.val * rest t.1.val j)
  let bound : Z ⊕ (L × U) → V := Sum.elim (fun i => P.bound i.val)
    (fun t => α t.2.val • P.bound t.2.val - α t.1.val • P.bound t.1.val)
  let e := (Fintype.equivFin (Z ⊕ (L × U))).symm
  let Q : ClosedValueRegion F V n := ⟨_, row ∘ e, bound ∘ e⟩
  refine ⟨Q, Set.ext fun x => ?_⟩
  have image : x ∈ (fun t : Fin (n+1) → V => t ∘ Fin.succ) '' P.carrier ↔ ∃ y, y ∈ P.fiber x := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t 0, ?_⟩
      change Fin.cons (t 0) (Fin.tail t) ∈ P.carrier
      simpa only [Fin.cons_self_tail] using ht
    · rintro ⟨y, hy⟩
      exact ⟨Fin.cons y x, hy, funext (fun i => by simp)⟩
  rw [image, Q.mem_carrier]
  simp only [P.fiber_iff]
  rw [exists_satisfies_iff]
  change (∀ i, linearTest (row (e i)) x ≤ bound (e i)) ↔ _
  rw [← e.surjective.forall (p := fun i => linearTest (row i) x ≤ bound i), Sum.forall, Prod.forall]
  apply and_congr
  · exact ⟨fun h i hi => sub_nonneg.mpr (h ⟨i,hi⟩), fun h i => sub_nonneg.mp (h i.val i.property)⟩
  · have eq (i : L) (j : U) : linearTest (row (.inr (i,j))) x ≤ bound (.inr (i,j)) ↔
        α i.val • P.residual x i.val ≤ α j.val • P.residual x j.val := by
      change (∑ k, (α j.val * rest j.val k - α i.val * rest i.val k) • x k) ≤
        α j.val • P.bound j.val - α i.val • P.bound i.val ↔ _
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, residual, smul_sub, linearTest]
      rw [← sub_nonneg, ← sub_nonneg (a := α j.val • P.bound j.val - α j.val • ∑ k, rest j.val k • x k)]
      simp only [rest]
      abel_nf
    exact ⟨fun h i j hi hj => (eq ⟨i,hi⟩ ⟨j,hj⟩).mp (h _ _),
      fun h i j => (eq i j).mpr (h i.val j.val i.property j.property)⟩

end Projection

end ClosedValueRegion

end GeneralizedEuler.Section4.Polyhedral
