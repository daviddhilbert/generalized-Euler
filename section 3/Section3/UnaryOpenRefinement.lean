module

public import Section2.ContinuousDefinitions
import all Section2.ContinuousDefinitions
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open FirstOrder Set GeneralizedEuler.Section2

private theorem cell_cut_test {k : Type*} [LinearOrder k] {C : Set k}
    (cell : IsUnaryCell C) :
    ∃ F : Finset k, ∀ x y : k, x ∉ F → y ∉ F →
      (∀ a ∈ F, x < a ↔ y < a) → (x ∈ C ↔ y ∈ C) := by
  classical
  rcases cell with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,rfl⟩
  · exact ⟨∅,fun _ _ _ _ _ => by simp⟩
  · refine ⟨{a},fun x y hx hy _ => ?_⟩
    simpa using iff_of_false (by simpa using hx) (by simpa using hy)
  · exact ⟨{a},fun x y _ _ h => h a (by simp)⟩
  · refine ⟨{a},fun x y hx hy h => ?_⟩
    have le (z : k) (hz : z ∉ ({a} : Finset k)) : (a < z) ↔ ¬ z < a := by
      exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) (fun e => hz (by simp [e]))⟩
    exact (le x hx).trans ((not_congr (h a (by simp))).trans (le y hy).symm)
  · refine ⟨{a,b},fun x y hx hy h => ?_⟩
    have neX : x ≠ a := fun e => hx (e ▸ Finset.mem_insert_self a {b})
    have neY : y ≠ a := fun e => hy (e ▸ Finset.mem_insert_self a {b})
    change (a < x ∧ x < b) ↔ a < y ∧ y < b
    have one (z : k) (ne : z ≠ a) : a < z ↔ ¬ z < a :=
      ⟨fun h => not_lt_of_gt h,fun h => lt_of_le_of_ne (le_of_not_gt h) ne.symm⟩
    rw [one x neX,one y neY]
    exact (not_congr (h a (by simp))).and (h b (by simp))

/-- A common open-interval refinement of finitely many unary definable
sets. Only the finitely many cell endpoints are discarded. -/
theorem finite_compatible_open_intervals {k : Type*} [Field k] [LinearOrder k]
    [TopologicalSpace k] [OrderTopology k] {L : Language} [L.Structure k]
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := k) F)
    (omin : IsOMinimal (K := k) L) {I : Type*} [Finite I]
    (A : Set k) (D : I → Set k) (defA : (univ : Set k).Definable₁ L A)
    (defD : ∀ i, (univ : Set k).Definable₁ L (D i)) :
    ∃ (E : Set k) (m : ℕ) (U : Fin m → Set k),
      E ⊆ A ∧ E.Finite ∧ (∀ x ∈ A \ E, ∃! i, x ∈ U i) ∧
      ∀ i, (U i).Nonempty ∧ U i ⊆ A \ E ∧ IsOpen (U i) ∧ (U i).OrdConnected ∧ (univ : Set k).Definable₁ L (U i) ∧
        ∀ j, U i ⊆ D j ∨ Disjoint (U i) (D j) := by
  classical
  let D' : Option I → Set k := fun j => j.elim A D
  have defs (j : Option I) : (univ : Set k).Definable₁ L (D' j) := by cases j with | none => exact defA | some i => exact defD i
  choose cells hc cover using fun j => omin (D' j) (defs j)
  choose ends test using fun (j : Option I) (C : cells j) => cell_cut_test (hc j C.val C.property)
  let J := (j : Option I) × (C : cells j) × (ends j C)
  letI (j : Option I) (C : cells j) : Fintype (ends j C) := FinsetCoe.fintype _
  letI : Fintype I := Fintype.ofFinite I
  letI : Fintype J := inferInstanceAs (Fintype ((j : Option I) × (C : cells j) × (ends j C)))
  let E : Set k := range (fun a : J => a.2.2.val)
  have fe : E.Finite := finite_range _
  let code (x : k) (a : J) : Bool := decide (x < a.2.2.val)
  let U (p : J → Bool) : Set k := ⋂ a, if p a then Iio a.2.2.val else Ioi a.2.2.val
  have assign (x : k) (hx : x ∉ E) : x ∈ U (code x) := by
    apply mem_iInter.mpr
    intro a
    by_cases h : x < a.2.2.val
    · simp [code,h,mem_Iio]
    · have ne : x ≠ a.2.2.val := fun e => hx ⟨a,e.symm⟩
      simp [code,h,mem_Ioi,lt_of_le_of_ne (le_of_not_gt h) ne.symm]
  have extract (p : J → Bool) {x : k} (hx : x ∈ U p) : x ∉ E ∧ code x = p := by
    have h (a : J) := mem_iInter.mp hx a
    refine ⟨?_,?_⟩
    · rintro ⟨a,eq⟩
      cases hp : p a <;> simpa [hp,←eq] using h a
    · funext a
      cases hp : p a
      · have ht : a.2.2.val < x := by simpa [hp] using h a
        simp [code,not_lt_of_gt ht]
      · have ht : x < a.2.2.val := by simpa [hp] using h a
        simp [code,ht]
  have same (p : J → Bool) {x y : k} (hx : x ∈ U p) (hy : y ∈ U p) (j : Option I) :
      x ∈ D' j ↔ y ∈ D' j := by
    rw [cover j]
    simp only [mem_iUnion]
    apply exists_congr
    intro C
    apply exists_congr
    intro hC
    let F := ends j ⟨C,hC⟩
    have out (z : k) (hz : z ∉ E) : z ∉ F := fun h => hz ⟨⟨j,⟨C,hC⟩,⟨z,h⟩⟩,rfl⟩
    apply test j ⟨C,hC⟩ x y (out x (extract p hx).1) (out y (extract p hy).1)
    intro a ha
    have h := congrFun (((extract p hx).2).trans (extract p hy).2.symm) ⟨j,⟨C,hC⟩,⟨a,ha⟩⟩
    simpa [code,decide_eq_decide] using h
  let P := {p : J → Bool // (A ∩ U p).Nonempty}
  letI : Fintype P := Fintype.ofFinite P
  let e := Fintype.equivFin P
  refine ⟨A ∩ E,_,fun i => U (e.symm i).val,inter_subset_left,(fe.inter_of_right A),?_,?_⟩
  · intro x hx
    have no : x ∉ E := fun he => hx.2 ⟨hx.1,he⟩
    let p : P := ⟨code x,⟨x,hx.1,assign x no⟩⟩
    refine ⟨e p,by simpa [p] using assign x no,fun i hi => ?_⟩
    rw [← e.apply_symm_apply i]
    exact congrArg e (Subtype.ext (extract _ hi).2.symm)
  · intro i
    let p := e.symm i
    obtain ⟨x,hA,hx⟩ := p.property
    refine ⟨⟨x,hx⟩,fun y hy => ⟨(same _ hx hy none).mp hA,fun h => (extract _ hy).1 h.2⟩,?_,?_,?_,?_⟩
    · exact isOpen_iInter_of_finite (fun a => by cases p.val a <;> simp [isOpen_Iio,isOpen_Ioi])
    · exact ordConnected_iInter (fun a => by cases p.val a <;> simp [ordConnected_Iio,ordConnected_Ioi])
    · let S (a : J) := if p.val a then Iio a.2.2.val else Ioi a.2.2.val
      have dS (a : J) : (univ : Set k).Definable₁ L (S a) := by
        let z := L.definableFun_const (Fin 1) (Set.mem_univ a.2.2.val)
        unfold S
        cases p.val a
        · exact definable_lt_of_definableFunctions F hF z (Set.DefinableFun.proj L)
        · exact definable_lt_of_definableFunctions F hF (Set.DefinableFun.proj L) z
      change (univ : Set k).Definable L {x : Fin 1 → k | x 0 ∈ ⋂ a, S a}
      convert Set.definable_iInter_of_finite dS using 1
      ext x
      simp
    · intro j
      by_cases h : x ∈ D j
      · exact Or.inl (fun _ hy => (same _ hx hy (some j)).mp h)
      · exact Or.inr (disjoint_left.mpr (fun _ hy hd => h ((same _ hx hy (some j)).mpr hd)))

end GeneralizedEuler.Section3
