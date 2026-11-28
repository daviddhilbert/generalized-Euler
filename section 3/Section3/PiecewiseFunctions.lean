module

public import Section3.FiniteAuxiliaryForm
public import Section3.OrderedBranches
import all Section3.DefinablePartitions

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u v w
variable {K : Type u} {L : Language} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] [L.Structure K] (O : ValuationSubring K)
    [L.Structure (Residue O)] (hO : IsOrderConvex O) (powers : E → RV0 O → RV0 O)
    {I J : Type v}

abbrev FunctionGraphVars (I J : Type v) : TCsort → Type v
  | .vf => Option I
  | .rv => J

abbrev graphAssignment (x : I → K) (t : J → RV0 O) (y : K) :
    ∀ s, FunctionGraphVars I J s → CanonicalSort O s
  | .vf => (Option.elim · y x)
  | .rv => t

/-- The pure field candidates for a singleton output fiber of a sorted
formula. In particular the formula need only define a function after
its parameters are fixed. -/
theorem pure_field_candidates_of_qe (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (φ : SortedFormula L E (FunctionGraphVars I J))
    (qe : ∃ ψ : SortedFormula L E (FunctionGraphVars I J), ψ.IsQF ∧
      ∀ v, ψ.realize (canonicalStructure (L := L) O hO powers) v ↔ φ.realize (canonicalStructure (L := L) O hO powers) v)
    {e : K} (he : 0 < e) (heO : O.valuation e < 1)
    (critical : ∀ T : Finset (L.Term (Option I)), ∃ (N : ℕ) (S : (I → K) → Finset K),
      (∅ : Set K).Definable L {v : Option I → K | v none ∈ S (v ∘ some)} ∧ (∀ a, (S a).card ≤ N) ∧
      ∀ a (j : T), criticalSet (fun y => j.val.realize (Option.elim · y a)) ⊆ S a) :
    ∃ (N : ℕ) (g : Fin N → (I → K) → K), (∀ i, (∅ : Set K).DefinableFun L (g i)) ∧
      ∀ x t y, (∀ z, φ.realize (canonicalStructure (L := L) O hO powers) (graphAssignment O x t z) ↔ z = y) →
        ∃ i, g i x = y := by
  obtain ⟨T,θ,_,hθ⟩ := finite_auxiliary_normal_form O hO powers F hF only φ qe
  let terms (i : T) (x : I → K) (y : K) := i.val.realize (Option.elim · y x)
  let M := canonicalStructure (L := L) O hO powers
  obtain ⟨N,S,dS,bound,cov⟩ := critical T
  obtain ⟨g,dg,cover⟩ := ordered_branches_of_finite_family F hF N S dS bound
  refine ⟨N,g,dg,?_⟩
  intro x t y unique
  have isolate (z : K) (same : ∀ i, rv O (terms i x z) = rv O (terms i x y)) : z = y := by
    let v := graphAssignment O x t z
    let v' := graphAssignment O x t y
    let args (a : K) : ∀ s, RVVariables (J ⊕ T) s → CanonicalSort O s
      | .vf => PEmpty.elim
      | .rv => Sum.elim t (fun j => rv O (terms j x a))
    have eqArgs : args z = args y := by
      funext s b
      cases s with
      | vf => exact b.elim
      | rv => cases b with
              | inl j => rfl
              | inr j => exact same j
    apply (unique z).mp
    apply (hθ v).mpr
    change θ.realize M (args z)
    rw [eqArgs]
    exact (hθ v').mp ((unique y).mpr rfl)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (isolated_output_mem_critical O hO he heO (fun i => terms i x) y isolate)
  exact cover x _ (cov x j hj)

/-- Lemma 3.3 with auxiliary arguments retained. The pure field
candidates for the output give a finite partition by the first branch
that agrees with the function. -/
theorem piecewise_field_functions_of_qe (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (f : (I → K) → (J → RV0 O) → K) (φ : SortedFormula L E (FunctionGraphVars I J))
    (graph : ∀ x t y, φ.realize (canonicalStructure (L := L) O hO powers) (graphAssignment O x t y) ↔ y = f x t)
    (qe : ∃ ψ : SortedFormula L E (FunctionGraphVars I J), ψ.IsQF ∧
      ∀ v, ψ.realize (canonicalStructure (L := L) O hO powers) v ↔ φ.realize (canonicalStructure (L := L) O hO powers) v)
    {e : K} (he : 0 < e) (heO : O.valuation e < 1)
    (critical : ∀ T : Finset (L.Term (Option I)), ∃ (N : ℕ) (S : (I → K) → Finset K),
      (∅ : Set K).Definable L {v : Option I → K | v none ∈ S (v ∘ some)} ∧ (∀ a, (S a).card ≤ N) ∧
      ∀ a (j : T), criticalSet (fun y => j.val.realize (Option.elim · y a)) ⊆ S a) :
    ∃ (N : ℕ) (g : Fin N → (I → K) → K), (∀ i, (∅ : Set K).DefinableFun L (g i)) ∧
      (∀ a t, ∃! i, f a t = g i a ∧ ∀ j < i, f a t ≠ g j a) ∧
      ∀ a, (range (f a)).Finite := by
  obtain ⟨N,g,dg,cover⟩ := pure_field_candidates_of_qe O hO powers F hF only φ qe he heO critical
  have member (a : I → K) (t : J → RV0 O) := cover a t (f a t) (graph a t)
  refine ⟨N,g,dg,fun a t => ?_,fun a => (finite_range (fun i => g i a)).subset (by
    rintro _ ⟨t,rfl⟩; exact member a t)⟩
  apply firstChoice_partition (fun _ : Unit => f a t) (fun i _ => g i a) _ ()
  intro _
  obtain ⟨i,hi⟩ := member a t
  exact ⟨i,hi.symm⟩

end GeneralizedEuler.Section3
