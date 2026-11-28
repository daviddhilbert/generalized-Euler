module

public import Section4.AffineLifts
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import all Section4.AffineLifts

/-! Complete an isomorphism between two parametrized affine subspaces
to an invertible affine map of the full coordinate space. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open LinearMap

variable {F : Type*} [Field F] {I H : Type*} [Fintype I] [Fintype H]

omit [Fintype I] in
private theorem exists_linearEquiv_intertwine (A B : (I → F) →ₗ[F] (H → F))
    (ha : Function.Injective A) (hb : Function.Injective B) :
    ∃ C : (H → F) ≃ₗ[F] (H → F), ∀ x, C (A x) = B x := by
  obtain ⟨P,hP⟩ := Submodule.exists_isCompl A.range
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl B.range
  let e₁ := LinearEquiv.ofInjective A ha
  let e₂ := LinearEquiv.ofInjective B hb
  have rank : Module.finrank F P = Module.finrank F Q := by
    have a := Submodule.finrank_add_eq_of_isCompl hP
    have b := Submodule.finrank_add_eq_of_isCompl hQ
    rw [LinearMap.finrank_range_of_inj ha] at a
    rw [LinearMap.finrank_range_of_inj hb] at b
    omega
  let h := LinearEquiv.ofFinrankEq P Q rank
  let p := Submodule.prodEquivOfIsCompl A.range P hP
  let q := Submodule.prodEquivOfIsCompl B.range Q hQ
  let middle := (e₁.symm.trans e₂).prodCongr h
  refine ⟨p.symm.trans (middle.trans q), fun x => ?_⟩
  have eq : p (e₁ x, 0) = A x := by
    change A x + (0 : H → F) = A x
    exact add_zero _
  rw [← eq]
  simp [middle,q,e₂]

variable [DecidableEq H]

set_option linter.style.haveILetI false in
/-- An injective column matrix determines a frame. An invertible matrix
can send any such frame to a second one in the same coordinate space. -/
theorem exists_matrixUnit_mul_eq (A B : Matrix H I F) (ha : Function.Injective A.mulVecLin)
    (hb : Function.Injective B.mulVecLin) :
    ∃ C : (Matrix H H F)ˣ, C.val * A = B := by
  obtain ⟨C,hC⟩ := exists_linearEquiv_intertwine A.mulVecLin B.mulVecLin ha hb
  let U : (Matrix H H F)ˣ := Units.map
    (LinearMap.toMatrixAlgEquiv' (R := F) (n := H)).toRingEquiv.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv C)
  refine ⟨U, ?_⟩
  haveI : DecidableEq I := Classical.decEq _
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  change (U.val * A).mulVec x = B.mulVec x
  rw [← Matrix.mulVec_mulVec]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' C.toLinearMap) (A.mulVec x) = B.mulVec x
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact hC x

variable {V : Type*} [AddCommGroup V] [Module F V]

theorem exists_affineLift_intertwine (G : Submodule F V) (A B : Matrix H I F)
    (a b : H → G) (ha : Function.Injective A.mulVecLin) (hb : Function.Injective B.mulVecLin) :
    ∃ (C : (Matrix H H F)ˣ) (u : H → G), ∀ x : I → V,
      affineLift C (Subtype.val ∘ u) (actRows A x + Subtype.val ∘ a) = actRows B x + Subtype.val ∘ b := by
  obtain ⟨C,hC⟩ := exists_matrixUnit_mul_eq A B ha hb
  let u := b - actRows C.val a
  refine ⟨C,u,fun x => ?_⟩
  have add (y z : H → V) : actRows C.val (y+z) = actRows C.val y + actRows C.val z := by
    funext i
    simp [actRows,smul_add,Finset.sum_add_distrib]
  have coords : Subtype.val ∘ actRows C.val a = actRows C.val (Subtype.val ∘ a) :=
    actRows_map G.subtype C.val a
  rw [show affineLift C (Subtype.val ∘ u) (actRows A x + Subtype.val ∘ a) =
    actRows C.val (actRows A x + Subtype.val ∘ a) + Subtype.val ∘ u from rfl]
  rw [add, ← actRows_mul, hC, ← coords]
  funext j
  change actRows B x j + (actRows C.val a j).val + (b j - actRows C.val a j : G).val = _
  push_cast
  change actRows B x j + (actRows C.val a j).val + ((b j).val - (actRows C.val a j).val) =
    actRows B x j + (b j).val
  abel

end GeneralizedEuler.Section4
