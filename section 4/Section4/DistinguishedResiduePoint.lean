module

public import Section4.PositivePresentations
public import Section4.RVParameterSlices
public import Section4.ResidueScissors
public import Section4.RVProducts
public import Section4.ValueFactorMap
import all Section4.PositivePresentations
import all Section4.Objects
import all Section4.Factors
import all Section4.Scissors
import all Section2.SortedStructure

/-! The residue singleton with identity label in degree one. -/
public section
noncomputable section
namespace GeneralizedEuler.Section4
set_option backward.isDefEq.respectTransparency false
open FirstOrder GeneralizedEuler.Section2
variable {F K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {J : Language} [J.Structure K] (O : ValuationSubring K) [J.Structure (Residue O)] (hO : IsOrderConvex O)
  (P : F → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := J) O hO P))
local notation "M" => canonicalStructure (L := J) O hO P

def residueTuplePointObject (k : ℕ) : RVObject M S k :=
  identityRVObject ({1} : Set (Fin k → RV0 O))
    (oldTuple_definable _ (fun _ => S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)))
    (by rintro _ rfl j; change (1 : RV0 O) ≠ 0; simpa only [map_one] using (rv_eq_zero_iff O).not.mpr (one_ne_zero : (1 : K) ≠ 0))

def residuePointObject : RVObject M S 1 := residueTuplePointObject O hO P S 1

theorem residueTuplePoint_finite {Γ : Type*} (v : RV0 O → Γ) (k : ℕ) : (residueTuplePointObject O hO P S k).IsResidue M S v := by
  unfold RVObject.IsResidue
  apply Set.Finite.subset (Set.finite_singleton (v ∘ (1 : Fin k → RV0 O)))
  rintro _ ⟨x,rfl⟩
  exact congrArg (v ∘ ·) (show x.val=(1 : Fin k → RV0 O) from x.property)

theorem residuePoint_finite {Γ : Type*} (v : RV0 O → Γ) : (residuePointObject O hO P S).IsResidue M S v :=
  residueTuplePoint_finite O hO P S v 1

theorem residueTuplePoint_power {Γ : Type*} (v : RV0 O → Γ) (k : ℕ) :
    residueClass (residueTuplePointObject O hO P S k) (residueTuplePoint_finite O hO P S v k) =
      (residueClass (residuePointObject O hO P S) (residuePoint_finite O hO P S v)) ^ k := by
  let U := residueTuplePointObject O hO P S
  induction k with
  | zero =>
    rw [pow_zero]
    exact residue_class_one _ _ ⟨1,rfl⟩
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply residue_class_product
    let e := finSumFinEquiv (m := n) (n := 1)
    let A := productSet (U n).carrier (U 1).carrier
    have dA := rv_product_definable (U n).definable (U 1).definable
    have iso := rv_reindex_equivalent M S e.symm A dA
    have law : {x : Fin (n+1) → RV0 O | x ∘ e ∈ A} = (U (n+1)).carrier := by
      ext x
      change (x ∘ e ∘ Sum.inl = 1 ∧ x ∘ e ∘ Sum.inr = 1) ↔ x = 1
      constructor
      · rintro ⟨h₁,h₂⟩
        funext j
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i => exact congrFun h₁ i
        | inr i => exact congrFun h₂ i
      · rintro rfl
        exact ⟨rfl,rfl⟩
    exact law ▸ iso

end GeneralizedEuler.Section4
