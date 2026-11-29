module

public import Section4.FiniteScissors
import all Section4.Objects
import all Section4.FiniteScissors

/-! Objects of one degree whose carriers are pairwise disjoint sets of
tuples of one length glue to a single object of that degree, and its
class is the sum of the classes of the pieces. This combines the
summands of one degree in a simultaneous blowup. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {L : Language} {E : Type*} {Z : TCsort → Type z}
  {M : SortedStructure L E Z} {S : SortedSubstructure M}

/-- Finitely many pairwise disjoint definable sets of tuples of the same
length, each with a definable finite-to-one structure map of degree `d`
with nonzero values, form one object of degree `d`. Its class is the sum
of the classes of any objects with definably equivalent carriers. -/
theorem exists_glued_object {a d : ℕ} {I : Type} [Fintype I]
    (C : I → Set (Fin a → Z .rv)) (lab : I → (Fin a → Z .rv) → Fin d → Z .rv)
    (hC : ∀ l, isRVSet M S (C l)) (disj : Pairwise fun l l' => Disjoint (C l) (C l'))
    (graph : ∀ l, SortedDefinableOver M S.carrier
      {v : ∀ s, RVVariables (Fin a ⊕ Fin d) s → Z s |
        v .rv ∘ Sum.inl ∈ C l ∧ lab l (v .rv ∘ Sum.inl) = v .rv ∘ Sum.inr})
    (nonzero : ∀ l, ∀ x ∈ C l, ∀ r, lab l x r ≠ M.funMap .rvZero (fun i => i.elim0))
    (fin : ∀ l y, {x | x ∈ C l ∧ lab l x = y}.Finite)
    (V : I → RVObject M S d) (hV : ∀ l, RVDefinablyEquivalent M S.carrier (C l) (V l).carrier) :
    ∃ W : RVObject M S d, objectClass M S ⟨d, W⟩ = ∑ l, objectClass M S ⟨d, V l⟩ := by
  classical
  have mem (x : ↥(⋃ l, C l)) : ∃ l, x.val ∈ C l := Set.mem_iUnion.1 x.property
  let pick (x : ↥(⋃ l, C l)) : I := (mem x).choose
  have pick_mem (x : ↥(⋃ l, C l)) : x.val ∈ C (pick x) := (mem x).choose_spec
  have pick_eq (x : ↥(⋃ l, C l)) {l : I} (h : x.val ∈ C l) : pick x = l := by
    by_contra ne
    exact Set.disjoint_left.1 (disj ne) (pick_mem x) h
  let W : RVObject M S d :=
    { arity := a
      carrier := ⋃ l, C l
      definable := isRVSet_iUnion hC
      label := fun x => lab (pick x) x.val
      graph := by
        convert SortedDefinableOver.iUnion graph using 1
        ext v
        simp only [rvGraph, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hx, hl⟩
          refine ⟨pick x, ?_, ?_⟩
          · rw [← hx]
            exact pick_mem x
          · rw [← hx]
            exact hl
        · rintro ⟨l, hv, hl⟩
          let x : ↥(⋃ l, C l) := ⟨_, Set.mem_iUnion.2 ⟨l, hv⟩⟩
          refine ⟨x, rfl, ?_⟩
          rw [pick_eq x hv]
          exact hl
      nonzero := fun x r => nonzero _ _ (pick_mem x) r
      finiteFibers := fun y => by
        have hf := Set.finite_iUnion (fun l => fin l y)
        refine (hf.preimage Subtype.val_injective.injOn).subset ?_
        intro x hx
        exact Set.mem_iUnion.2 ⟨pick x, pick_mem x, hx⟩ }
  refine ⟨W, ?_⟩
  rw [objectClass_partition W C hC disj rfl]
  refine Finset.sum_congr rfl fun l _ => ?_
  apply scissors_sound M S
  apply RVRelation.iso
  exact hV l

end GeneralizedEuler.Section5
