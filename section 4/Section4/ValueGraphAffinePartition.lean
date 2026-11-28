module

public import Section4.ValueGraphRank
public import Section4.DefinableValueFrames
public import Section4.ValueScissors
import all Section4.ValueFrames
import all Section4.ValueStratification

/-! A semilinear graph with injective projections has a finite affine
partition. All its intercepts and definable pieces use the original base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder Set Polyhedral ValueObject

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [NoMaxOrder V] {J : Language} [J.Structure V] {G : Submodule F V}

/-- The graph is partitioned by graphs of restrictions of invertible
affine maps to fixed-base definable sets. -/
structure ValueGraphAffinePartition {k : ℕ} (T : Set (Fin k ⊕ Fin k → V)) where
  count : ℕ
  domain : Fin count → Set (Fin k → V)
  definable : ∀ i, (G : Set V).Definable J (domain i)
  matrix : Fin count → (Matrix (Fin k) (Fin k) F)ˣ
  intercept : Fin count → Fin k → G
  graph : ∀ x y, Sum.elim x y ∈ T ↔ ∃ i, x ∈ domain i ∧
    affineLift (matrix i) (Subtype.val ∘ intercept i) x = y
  disjoint : Pairwise (fun i j => Disjoint (domain i) (domain j))

variable (lang : ValueLanguage (J := J) G)
  (semi : ∀ {k} (D : Set (Fin k → V)), (G : Set V).Definable J D → SemilinearOver G D)
  (sat : RealizesAffineAvoidance G (fun _ D => (G : Set V).Definable J D))

include lang semi sat in
theorem valueGraph_affinePartition {k} (T : Set (Fin k ⊕ Fin k → V)) (dT : (G : Set V).Definable J T)
    (injectLeft : InjOn (fun w => w ∘ Sum.inl) T) (injectRight : InjOn (fun w => w ∘ Sum.inr) T) :
    Nonempty (ValueGraphAffinePartition (J := J) (G := G) T) := by
  let idx := finSumFinEquiv (m := k) (n := k)
  let U := (fun x : Fin (k+k) → V => x ∘ idx) ⁻¹' T
  obtain ⟨l,a,covers⟩ := stratify_values (G := G) (fun _ D => (G : Set V).Definable J D)
    (fun p D i h => lang.cut p D i h) sat U (dT.preimage_comp idx)
  let left (i : Fin l) (z : Fin (a i).rank → V) := (a i).frame.eval z ∘ idx ∘ Sum.inl
  let right (i : Fin l) (z : Fin (a i).rank → V) := (a i).frame.eval z ∘ idx ∘ Sum.inr
  have leftDef (i : Fin l) : (G : Set V).DefinableMap J (left i) :=
    fun j => lang.frame (a i).frame (idx (.inl j))
  have inT (i : Fin l) (z) (hz : z ∈ (a i).domain) : (a i).frame.eval z ∘ idx ∈ T :=
    ((covers ((a i).frame.eval z)).1.mpr ⟨i,z,hz,rfl⟩ : _ ∈ U)
  have injL (i : Fin l) : InjOn (left i) (a i).domain := by
    intro x hx y hy eq
    have eno := injectLeft (inT i x hx) (inT i y hy) eq
    exact (a i).frame.injective (funext fun j => by
      obtain ⟨p,rfl⟩ := idx.surjective j
      exact congrFun eno p)
  have injR (i : Fin l) : InjOn (right i) (a i).domain := by
    intro x hx y hy eq
    have eno := injectRight (inT i x hx) (inT i y hy) eq
    exact (a i).frame.injective (funext fun j => by
      obtain ⟨p,rfl⟩ := idx.surjective j
      exact congrFun eno p)
  have affine (i : Fin l) : ∃ (M : (Matrix (Fin k) (Fin k) F)ˣ) (s : Fin k → G), ∀ z,
      affineLift M (Subtype.val ∘ s) (left i z) = right i z := by
    obtain ⟨z,hz,ind⟩ := (a i).independent
    let A : Matrix (Fin k) (Fin (a i).rank) F := fun j => (a i).frame.rows (idx (.inl j))
    let B : Matrix (Fin k) (Fin (a i).rank) F := fun j => (a i).frame.rows (idx (.inr j))
    let u (j : Fin k) := (a i).frame.shift (idx (.inl j))
    let v (j : Fin k) := (a i).frame.shift (idx (.inr j))
    have sl := semi (a i).domain (a i).definable
    have la := sl.injective_coefficients z hz ind A (Subtype.val ∘ u) (injL i)
    have lb := sl.injective_coefficients z hz ind B (Subtype.val ∘ v) (injR i)
    exact exists_affineLift_intertwine G A B u v la lb
  choose M s eq using affine
  refine ⟨⟨l, fun i => left i '' (a i).domain,
    fun i => image_of_map _ (leftDef i) _ (a i).definable,M,s,?_,?_⟩⟩
  · intro x y
    constructor
    · intro h
      have hU : Sum.elim x y ∘ idx.symm ∈ U := by
        change (Sum.elim x y ∘ idx.symm) ∘ idx ∈ T
        simpa [Function.comp_def] using h
      obtain ⟨i,z,hz,ev⟩ := ((covers _).1.mp hU)
      have hleft : left i z = x := funext fun j => by
        change (a i).frame.eval z (idx (.inl j)) = x j
        simp [ev]
      have hright : right i z = y := funext fun j => by
        change (a i).frame.eval z (idx (.inr j)) = y j
        simp [ev]
      exact ⟨i,⟨z,hz,hleft⟩,hleft ▸ (eq i z).trans hright⟩
    · rintro ⟨i,⟨z,hz,rfl⟩,rfl⟩
      rw [eq]
      have he : Sum.elim (left i z) (right i z) = (a i).frame.eval z ∘ idx := by
        funext j
        cases j <;> rfl
      rw [he]
      exact inT i z hz
  · intro i j ne
    apply disjoint_left.mpr
    rintro x ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    have eqProj := injectLeft (inT i u hu) (inT j v hv) (eu.trans ev.symm)
    have eqGraph : (a i).frame.eval u = (a j).frame.eval v := by
      funext b
      obtain ⟨q,rfl⟩ := idx.surjective b
      exact congrFun eqProj q
    exact ne ((covers ((a i).frame.eval u)).2 i j ⟨u,hu,rfl⟩ ⟨v,hv,eqGraph.symm⟩)

end GeneralizedEuler.Section4
