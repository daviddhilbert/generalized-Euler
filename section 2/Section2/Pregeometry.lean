module

public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Order.Closure

/-! Construct the finitary matroid of a closure operator with exchange. -/

public section

namespace GeneralizedEuler.Section2

open Set

variable {X : Type*} (cl : ClosureOperator (Set X))

private def closureIndependent (I : Set X) : Prop :=
  ∀ x ∈ I, x ∉ cl (I \ {x})

private theorem closureIndependent_mono {I J : Set X} (hJ : closureIndependent cl J) (hIJ : I ⊆ J) :
    closureIndependent cl I :=
  fun x hx h => hJ x (hIJ hx) (cl.monotone (sdiff_subset_sdiff_left hIJ) h)

variable (exchange : ∀ (A : Set X) (a b : X), a ∈ cl (insert b A) → a ∉ cl A → b ∈ cl (insert a A))

include exchange in
private theorem closureIndependent_insert {I : Set X} (hI : closureIndependent cl I) {x : X}
    (hx : x ∉ I) : closureIndependent cl (insert x I) ↔ x ∉ cl I := by
  classical
  constructor
  · intro h hc
    have hsub : I ⊆ insert x I \ {x} :=
      fun y hy => ⟨mem_insert_of_mem _ hy, fun he => hx (mem_singleton_iff.mp he ▸ hy)⟩
    exact h x (mem_insert _ _) (cl.monotone hsub hc)
  · intro h y hy hmem
    rcases hy with hy | hy
    · subst y
      exact h (cl.monotone (fun z hz => (mem_insert_iff.mp hz.1).resolve_left
        (fun h => hz.2 (mem_singleton_iff.mpr h))) hmem)
    · have sub : insert x I \ {y} ⊆ insert x (I \ {y}) := by
        rintro z ⟨hz, hz'⟩
        rcases hz with rfl | hz
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨hz, hz'⟩
      have hex := exchange (I \ {y}) y x (cl.monotone sub hmem) (hI y hy)
      exact h (cl.monotone (insert_subset hy sdiff_subset) hex)

include exchange in
private theorem closureIndependent_augment {I B : Set X} (hI : closureIndependent cl I)
    (hImax : ¬ Maximal (closureIndependent cl) I) (hB : Maximal (closureIndependent cl) B) :
    ∃ x ∈ B \ I, closureIndependent cl (insert x I) := by
  by_contra! h
  have hBI : B ⊆ cl I := by
    intro x hx
    by_contra hn
    have nI : x ∉ I := fun h => hn (cl.le_closure I h)
    exact h x ⟨hx, nI⟩ ((closureIndependent_insert cl exchange hI nI).mpr hn)
  have hBSpan : ∀ x, x ∈ cl B := by
    intro x
    by_contra hn
    have nB : x ∉ B := fun h => hn (cl.le_closure B h)
    exact hB.not_prop_of_ssuperset (ssubset_insert nB)
      ((closureIndependent_insert cl exchange hB.prop nB).mpr hn)
  apply hImax
  refine ⟨hI, fun J hJ hIJ x hx => ?_⟩
  by_contra nx
  have h' := closureIndependent_mono cl hJ (insert_subset hx hIJ)
  exact ((closureIndependent_insert cl exchange hI nx).mp h') (cl.le_closure_iff.mp hBI (hBSpan x))

variable (finite : ∀ (U : Set X) (x : X), x ∈ cl U → ∃ V ⊆ U, V.Finite ∧ x ∈ cl V)

/-- The independent sets of a finitary closure operator with exchange
form a matroid on the entire sort. -/
def matroidOfExchangeClosure : Matroid X :=
  (IndepMatroid.ofFinitary univ (closureIndependent cl)
    (fun _ h => h.elim) (by
      intro I J hJ hIJ
      exact closureIndependent_mono cl hJ hIJ)
    (by
      intro I B hI hImax hB
      exact closureIndependent_augment cl exchange hI hImax hB)
    (by
      intro I h x hx hxcl
      obtain ⟨J, hJI, hJ, hcl⟩ := finite (I \ {x}) x hxcl
      have sub : insert x J ⊆ I := insert_subset hx (hJI.trans sdiff_subset)
      have sub' : J ⊆ insert x J \ {x} :=
        fun _ hy => ⟨mem_insert_of_mem _ hy, (hJI hy).2⟩
      apply h (insert x J) sub (hJ.insert _) x (mem_insert _ _)
      exact cl.monotone sub' hcl)
    (fun _ _ => subset_univ _)).matroid

theorem matroidOfExchangeClosure_ground : (matroidOfExchangeClosure cl exchange finite).E = univ := by
  unfold matroidOfExchangeClosure
  rfl

theorem matroidOfExchangeClosure_closure (A : Set X) :
    (matroidOfExchangeClosure cl exchange finite).closure A = cl A := by
  let B := matroidOfExchangeClosure cl exchange finite
  have ground : B.E = univ := matroidOfExchangeClosure_ground cl exchange finite
  have indep (I : Set X) : B.Indep I ↔ closureIndependent cl I := IndepMatroid.matroid_indep_iff
  obtain ⟨I, hI⟩ := B.exists_isBasis A (by rw [ground]; exact subset_univ _)
  have equal : B.closure I = cl I := by
    ext x
    by_cases hx : x ∈ I
    · exact iff_of_true (B.subset_closure I hI.indep.subset_ground hx) (cl.le_closure I hx)
    · apply not_iff_not.mp
      rw [hI.indep.notMem_closure_iff_of_notMem hx (ground.symm ▸ mem_univ x), indep,
        closureIndependent_insert cl exchange ((indep I).mp hI.indep) hx]
  have sub : A ⊆ cl I := by rw [← equal, hI.closure_eq_closure]; exact B.subset_closure A hI.subset_ground
  change B.closure A = cl A
  rw [← hI.closure_eq_closure, equal]
  exact (cl.monotone hI.subset).antisymm (cl.le_closure_iff.mp sub)

end GeneralizedEuler.Section2
