module

public import Section4.SemilinearBoxDecomposition
public import Section4.ValueAffineCompletion
import all Section4.LinearSignTransfer

/-! An injective coordinate projection of an affine graph piece has
full rank on the direction space. An independent point cannot lie on
a nontrivial affine test over the base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4.Polyhedral

open Set

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [NoMaxOrder V] {G : Submodule F V} {n : ℕ}

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder V] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMaxOrder V] in
private theorem test_zero_of_independence (z : Fin n → V) (h : LinearIndependent F (G.mkQ ∘ z))
    (a : Fin n → F) (b : G) (zero : linearTest a z + b.val = 0) : a = 0 := by
  have e := congrArg G.mkQ zero
  have hb : G.mkQ b.val = 0 := (Submodule.Quotient.mk_eq_zero G).mpr b.property
  have e' : ∑ i, a i • (G.mkQ ∘ z) i = 0 := by
    simpa only [map_add, linearTest, map_sum, map_smul, hb, add_zero, map_zero, Function.comp_apply] using e
  exact funext ((Fintype.linearIndependent_iff.mp h) a e')

omit [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder V] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMaxOrder V] in
private theorem test_perturb (a : Fin n → F) (z : Fin n → V) (q : Fin n → F) (t : V) :
    linearTest a (fun i => z i + q i • t) = linearTest a z + (∑ i, a i * q i) • t := by
  simp [linearTest, smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_smul]

/-- At an independent point, every coefficient direction admits a
nonzero perturbation that stays in the semilinear set. -/
theorem SemilinearOver.exists_perturbation {D : Set (Fin n → V)} (semi : SemilinearOver G D)
    (z : Fin n → V) (hz : z ∈ D) (independent : LinearIndependent F (G.mkQ ∘ z)) (q : Fin n → F) :
    ∃ t : V, 0 < t ∧ (fun i => z i + q i • t) ∈ D := by
  classical
  obtain ⟨r,a,b,accept,law⟩ := semi.affine_tests
  let margin (i : Fin r) := linearTest (a i) z + (b i : V)
  let speed (i : Fin r) : F := ∑ j, a i j * q j
  have localSafe (i : Fin r) : ∃ d : V, 0 < d ∧ ∀ t : V, 0 < t → t < d →
      (0 ≤ margin i + speed i • t ↔ 0 ≤ margin i) := by
    by_cases vanishes : margin i = 0
    · obtain ⟨d,hd⟩ := exists_gt (0 : V)
      have zero := test_zero_of_independence z independent (a i) (b i) vanishes
      have noSpeed : speed i = 0 := by simp [speed,zero]
      exact ⟨d,hd,fun t ht htd => by simp [noSpeed]⟩
    · let c : F := |speed i| + 1
      have hc : 0 < c := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
      let d := c⁻¹ • |margin i|
      have hd : 0 < d := smul_pos (inv_pos.mpr hc) (abs_pos.mpr vanishes)
      refine ⟨d,hd,fun t ht htd => ?_⟩
      have scaled : c • t < |margin i| := (lt_inv_smul_iff_of_pos hc).mp htd
      have bound : |speed i • t| < |margin i| := by
        rw [abs_smul, abs_of_pos ht]
        exact (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le).trans_lt scaled
      rcases lt_or_gt_of_ne vanishes with neg | pos
      · have hi : speed i • t < -margin i :=
          (le_abs_self _).trans_lt (by simpa only [abs_of_neg neg] using bound)
        have hsum : margin i + speed i • t < 0 := by
          rw [← lt_sub_iff_add_lt', zero_sub]
          exact hi
        exact ⟨fun h => (not_le_of_gt hsum h).elim, fun h => (not_le_of_gt neg h).elim⟩
      · have hi : -margin i < speed i • t := by
          rw [← neg_lt_neg_iff]
          exact (neg_le_abs _).trans_lt (by simpa only [neg_neg,abs_of_pos pos] using bound)
        have hsum : 0 < margin i + speed i • t := by
          rw [← sub_lt_iff_lt_add', zero_sub]
          exact hi
        exact ⟨fun _ => pos.le, fun _ => hsum.le⟩
  choose radius positive safe using localSafe
  obtain ⟨d,hd⟩ := exists_gt (0 : V)
  let S := insert d (Finset.univ.image radius)
  have nonempty : S.Nonempty := ⟨d,Finset.mem_insert_self _ _⟩
  have minPos : 0 < S.min' nonempty := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S nonempty) with same | h
    · rwa [same]
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
      rw [← eq]
      exact positive i
  let t := (1 / 2 : F) • S.min' nonempty
  have ht : 0 < t := smul_pos (by norm_num) minPos
  have below (i : Fin r) : t < radius i := by
    have small : t < S.min' nonempty := by
      simpa [t] using smul_lt_smul_of_pos_right (by norm_num : (1 / 2 : F) < 1) minPos
    exact small.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨t,ht,(law _).mpr ?_⟩
  have eq : (fun i => decide (0 ≤ linearTest (a i) (fun j => z j + q j • t) + (b i : V))) =
      (fun i => decide (0 ≤ linearTest (a i) z + (b i : V))) := by
    funext i
    apply Bool.decide_congr
    rw [test_perturb, add_right_comm]
    exact safe i t ht (below i)
  rw [eq]
  exact (law z).mp hz

/-- Full rank of an affine parametrization follows from injectivity on
one semilinear piece containing an independent point. -/
theorem SemilinearOver.injective_coefficients {m} {D : Set (Fin n → V)} (semi : SemilinearOver G D)
    (z : Fin n → V) (hz : z ∈ D) (independent : LinearIndependent F (G.mkQ ∘ z))
    (A : Matrix (Fin m) (Fin n) F) (s : Fin m → V)
    (inj : InjOn (fun x => actRows A x + s) D) : Function.Injective A.mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro q hq
  obtain ⟨t,ht,mem⟩ := semi.exists_perturbation z hz independent q
  have image : actRows A (fun i => z i + q i • t) + s = actRows A z + s := by
    funext j
    have hj : ∑ i, A j i * q i = 0 := congrFun (LinearMap.mem_ker.mp hq) j
    change linearTest (A j) (fun i => z i + q i • t) + s j = linearTest (A j) z + s j
    rw [test_perturb,hj,zero_smul,add_zero]
  have same := inj mem hz image
  funext i
  have zero : q i • t = 0 := add_left_cancel (show z i + q i • t = z i + 0 from (congrFun same i).trans (add_zero _).symm)
  exact (smul_eq_zero.mp zero).resolve_right ht.ne'

end GeneralizedEuler.Section4.Polyhedral
