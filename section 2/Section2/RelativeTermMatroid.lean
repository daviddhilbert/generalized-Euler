module

public import Section2.Pregeometry
public import Mathlib.ModelTheory.Substructures
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! The pregeometry of term closure relative to a fixed parameter set. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

variable {K : Type*} (L : Language) [L.Structure K] (B : Set K)

@[expose] def relativeTermClosure : ClosureOperator (Set K) where
  toFun C := Substructure.closure L (B ∪ C)
  monotone' _ _ sub := Substructure.closure_mono (Set.union_subset_union_right B sub)
  le_closure' C := Set.subset_union_right.trans Substructure.subset_closure
  idempotent' C := by
    apply le_antisymm
    · change Substructure.closure L (B ∪ (Substructure.closure L (B ∪ C) : Set K)) ≤
        Substructure.closure L (B ∪ C)
      exact Substructure.closure_le.mpr
        (Set.union_subset (Set.subset_union_left.trans Substructure.subset_closure) Set.Subset.rfl)
    · exact Set.subset_union_right.trans Substructure.subset_closure

theorem relativeTermClosure_finite (C : Set K) (x : K) (mem : x ∈ relativeTermClosure L B C) :
    ∃ D ⊆ C, D.Finite ∧ x ∈ relativeTermClosure L B D := by
  classical
  obtain ⟨t,ht⟩ := Substructure.mem_closure_iff_exists_term.mp mem
  let U : Set ↥(B ∪ C : Set K) := ↑t.varFinset ∩ (Subtype.val ⁻¹' C)
  let D : Set K := Subtype.val '' U
  have sub : D ⊆ C := fun _ ⟨i,hi,eq⟩ => eq ▸ hi.2
  have finite : D.Finite := (t.varFinset.finite_toSet.inter_of_left _).image _
  let rename (i : t.varFinset) : ↥(B ∪ D : Set K) :=
    ⟨i.val.val,by
      rcases i.val.property with hi | hi
      · exact Or.inl hi
      · exact Or.inr ⟨i.val, ⟨i.property,hi⟩,rfl⟩⟩
  refine ⟨D,sub,finite,Substructure.mem_closure_iff_exists_term.mpr ⟨t.restrictVar rename,?_⟩⟩
  exact (Term.realize_restrictVar (f := rename) Subtype.val (fun _ => rfl)).trans ht

variable (exchange : ∀ (A : Set K) (x y : K), y ∈ Substructure.closure L (insert x A) →
    y ∉ Substructure.closure L A → x ∈ Substructure.closure L (insert y A))

include exchange in
private theorem relativeTermClosure_exchange (A : Set K) (x y : K) :
    x ∈ relativeTermClosure L B (insert y A) → x ∉ relativeTermClosure L B A →
    y ∈ relativeTermClosure L B (insert x A) := by
  have eq (t : K) : B ∪ insert t A = insert t (B ∪ A) := by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff]
    tauto
  change x ∈ Substructure.closure L (B ∪ insert y A) → x ∉ Substructure.closure L (B ∪ A) →
    y ∈ Substructure.closure L (B ∪ insert x A)
  rw [eq, eq]
  exact exchange (B ∪ A) y x

def relativeTermMatroid : Matroid K :=
  matroidOfExchangeClosure (relativeTermClosure L B) (relativeTermClosure_exchange L B exchange)
    (relativeTermClosure_finite L B)

theorem relativeTermMatroid_closure (A : Set K) :
    (relativeTermMatroid L B exchange).closure A = Substructure.closure L (B ∪ A) :=
  matroidOfExchangeClosure_closure _ _ _ _

theorem relativeTermMatroid_ground : (relativeTermMatroid L B exchange).E = Set.univ :=
  matroidOfExchangeClosure_ground _ _ _

theorem relativeTermMatroid_eRk_eq {C D : Set K}
    (eq : Substructure.closure L (B ∪ C) = Substructure.closure L (B ∪ D)) :
    (relativeTermMatroid L B exchange).eRk C = (relativeTermMatroid L B exchange).eRk D := by
  rw [← Matroid.eRk_closure_eq _ C, ← Matroid.eRk_closure_eq _ D,
    relativeTermMatroid_closure, relativeTermMatroid_closure, eq]

end GeneralizedEuler.Section2
