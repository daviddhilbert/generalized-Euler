module

public import Section3.SortedScalarFormulas
public import Section3.PureResidueLifts
import all Section2.SortedSyntax

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u a

abbrev ScalarVariables (s : TCsort) (I : Type a) (t : TCsort) := I × PLift (s = t)

@[expose] def namedScalarAssignment {Names Z : TCsort → Type u} {s : TCsort} {A : Type u} {I : Type a}
    (v : ∀ t, Names t → Z t) (ι : A ↪ Z s) (b : I → A) :
    ∀ t, (Names t ⊕ ScalarVariables s I t) → Z t
  | t, .inl p => v t p
  | _, .inr ⟨i,⟨h⟩⟩ => h ▸ ι (b i)

private inductive ScalarGraphRelation (n : ℕ) : ℕ → Type
  | graph : ScalarGraphRelation n (n + 1)

private abbrev graphLanguage (L : Language) (n : ℕ) :=
  L.sum ⟨fun _ => Empty,ScalarGraphRelation n⟩

@[instance_reducible] private def graphPredicate {A : Type u} {n : ℕ} (f : (Fin n → A) → A) :
    (⟨fun _ => Empty,ScalarGraphRelation n⟩ : Language).Structure A where
  funMap x := x.elim
  RelMap r a := match r with
    | .graph => a 0 = f (a ∘ Fin.succ)

private def graphOrderedTerms {L : Language} (F : OrderedFieldTerms L) (n : ℕ) :
    OrderedFieldTerms (graphLanguage L n) where
  zero := LHom.sumInl.onTerm F.zero
  one := LHom.sumInl.onTerm F.one
  mul := LHom.sumInl.onTerm F.mul
  sub := LHom.sumInl.onTerm F.sub
  inv := LHom.sumInl.onTerm F.inv
  le := .inl F.le

private theorem interprets_graphOrderedTerms {L : Language} {A : Type u}
    [Field A] [LinearOrder A] [L.Structure A] {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := A) F) {n : ℕ} (f : (Fin n → A) → A) :
    letI := graphPredicate f
    InterpretsOrderedFieldTerms (A := A) (graphOrderedTerms F n) := by
  letI := graphPredicate f
  letI : (LHom.sumInl : L →ᴸ graphLanguage L n).IsExpansionOn A := by
    refine ⟨fun _ _ => rfl,fun r x => ?_⟩
    rw [LHom.map_onRelation]
  refine ⟨⟨by simpa only [graphOrderedTerms,LHom.realize_onTerm] using hF.zero,
      fun a => by simpa only [graphOrderedTerms,LHom.realize_onTerm] using hF.sub a,
      fun a => by simpa only [graphOrderedTerms,LHom.realize_onTerm] using hF.mul a,
      fun a => by simpa only [graphOrderedTerms,LHom.realize_onTerm] using hF.inv a⟩,
    by simpa only [graphOrderedTerms,LHom.realize_onTerm] using hF.one,hF.le⟩

variable {L : Language.{u,u}} {E A : Type u}
  [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A]
  {Z : TCsort → Type u} {M : SortedStructure L E Z} {s : TCsort}
  {ι : A ↪ Z s} {Names : TCsort → Type u} {v₀ : ∀ t, Names t → Z t}
  {n : ℕ}

/-- The first-order secant tests for the partial derivative and for its
existence use precisely the names of the original graph. This applies
to a field graph and to a graph in the interpreted residue field. -/
theorem sorted_orderPartial_graph_formula
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := A) F)
    (funTerm : ∀ {V : TCsort → Type u} {k}, L.Functions k →
      (Fin k → SortedTerm L E V s) → SortedTerm L E V s)
    (functions : ∀ {V : TCsort → Type u} {k} (f : L.Functions k)
      (ts : Fin k → SortedTerm L E V s) (w : ∀ t, V t → Z t) (b : Fin k → A),
      (∀ i, (ts i).realize M w = ι (b i)) →
      (funTerm f ts).realize M w = ι (Structure.funMap f b))
    (domain : ∀ {V : TCsort → Type u} (x : SortedTerm L E V s), ∃ ψ : SortedFormula L E V,
      ∀ w, ψ.realize M w ↔ x.realize M w ∈ range ι)
    (relations : ∀ {V : TCsort → Type u} {k} (r : L.Relations k)
      (ts : Fin k → SortedTerm L E V s),
      ∃ ψ : SortedFormula L E V, ∀ w (b : Fin k → A),
        (∀ i, (ts i).realize M w = ι (b i)) → (ψ.realize M w ↔ Structure.RelMap r b))
    (f : (Fin n → A) → A)
    (G : SortedFormula L E (fun t => Names t ⊕ ScalarVariables s (Option (Fin n)) t))
    (defG : ∀ b : Option (Fin n) → A,
      G.realize M (namedScalarAssignment v₀ ι b) ↔ b none = f (b ∘ some)) (i : Fin n) :
    (∃ φ : SortedFormula L E (fun t => Names t ⊕ ScalarVariables s (Option (Fin n)) t),
      ∀ b : Option (Fin n) → A,
        φ.realize M (namedScalarAssignment v₀ ι b) ↔ b none = orderPartial i f (b ∘ some)) ∧
    (∃ φ : SortedFormula L E (fun t => Names t ⊕ ScalarVariables s (Fin n) t),
      ∀ b : Fin n → A, φ.realize M (namedScalarAssignment v₀ ι b) ↔
        ∃ y, HasOrderDerivativeAt (fun x => f (Function.update b i x)) (b i) y) := by
  letI := graphPredicate f
  let J := graphLanguage L n
  let T := graphOrderedTerms F n
  have hT : InterpretsOrderedFieldTerms (A := A) T := interprets_graphOrderedTerms hF f
  have df : (∅ : Set A).DefinableFun J f := by
    let args : Fin (n+1) → J.Term (Option (Fin n)) := Fin.cases (.var none) (fun k => .var (some k))
    refine Set.empty_definable_iff.mpr ⟨Relations.formula (.inr (ScalarGraphRelation.graph (n := n))) args,Set.ext fun x => ?_⟩
    change f (x ∘ some) = x none ↔ (args 0).realize x = f ((fun j => (args j).realize x) ∘ Fin.succ)
    have same : (fun j : Fin (n+1) => (args j).realize x) ∘ Fin.succ = x ∘ some := funext (fun _ => rfl)
    rw [same]
    exact eq_comm
  let op {V : TCsort → Type u} {k : ℕ} (g : J.Functions k) (ts : Fin k → SortedTerm L E V s) :
      SortedTerm L E V s := match g with
    | .inl g => funTerm g ts
    | .inr g => g.elim
  have op_eq {V : TCsort → Type u} {k : ℕ} (g : J.Functions k)
      (ts : Fin k → SortedTerm L E V s) (w : ∀ t, V t → Z t) (b : Fin k → A)
      (eq : ∀ j, (ts j).realize M w = ι (b j)) :
      (op g ts).realize M w = ι (Structure.funMap g b) := by
    cases g with
    | inl g => exact functions g ts w b eq
    | inr g => exact g.elim
  have rel {V : TCsort → Type u} {k : ℕ} (r : J.Relations k)
      (names : ∀ t, Names t → V t) (ts : Fin k → SortedTerm L E V s) :
      ∃ φ : SortedFormula L E V, ∀ w (b : Fin k → A),
        (∀ t, w t ∘ names t = v₀ t) → (∀ j, (ts j).realize M w = ι (b j)) →
        (φ.realize M w ↔ Structure.RelMap r b) := by
    cases r with
    | inl r =>
      obtain ⟨φ,hφ⟩ := relations r ts
      exact ⟨φ,fun w b _ hb => hφ w b hb⟩
    | inr r =>
      cases r
      let atCoord : Option (Fin n) → Fin (n+1) := fun j => j.elim 0 Fin.succ
      let sub (t : TCsort) :
          Names t ⊕ ScalarVariables s (Option (Fin n)) t → SortedTerm L E V t
        | .inl p => .var (names t p)
        | .inr ⟨j,⟨h⟩⟩ => h ▸ ts (atCoord j)
      refine ⟨substituteSortedTerms sub G,fun w b hw hb => ?_⟩
      rw [realize_substituteSortedTerms]
      have assigned : (fun t j => (sub t j).realize M w) =
          namedScalarAssignment v₀ ι (b ∘ atCoord) := by
        funext t j
        rcases j with p | ⟨j,⟨h⟩⟩
        · exact congrFun (hw t) p
        · cases h
          exact hb (atCoord j)
      rw [assigned,defG]
      rfl
  have transfer {I : Type} (φ : J.Formula I) :
      ∃ χ : SortedFormula L E (fun t => Names t ⊕ ScalarVariables s I t),
        ∀ b : I → A, χ.realize M (namedScalarAssignment v₀ ι b) ↔ φ.Realize b := by
    obtain ⟨χ,hχ⟩ := exists_sorted_scalar_formula (M := M) (ι := ι) (v₀ := v₀)
      @op @op_eq @domain @rel φ (V := fun t => Names t ⊕ ScalarVariables s I t) (fun _ => Sum.inl)
      (Sum.elim (fun j => .var (.inr ⟨j,⟨rfl⟩⟩)) Fin.elim0)
    refine ⟨χ,fun b => ?_⟩
    have h := hχ (namedScalarAssignment v₀ ι b) (Sum.elim b Fin.elim0)
      (fun _ => rfl) (fun j => by cases j with | inl j => rfl | inr j => exact j.elim0)
    rw [Formula.boundedFormula_realize_eq_realize] at h
    exact h
  obtain ⟨ψ,hψ⟩ := Set.empty_definable_iff.mp (definable_orderPartial T hT f df i)
  obtain ⟨φ,hφ⟩ := transfer ψ
  obtain ⟨q,hq⟩ := Set.empty_definable_iff.mp (definable_exists_orderPartial T hT f df i)
  obtain ⟨η,hη⟩ := transfer q
  refine ⟨⟨φ,fun a => ?_⟩,⟨η,fun a => ?_⟩⟩
  · exact (hφ a).trans ((Set.ext_iff.mp hψ a).symm.trans eq_comm)
  · exact (hη a).trans ((Set.ext_iff.mp hq a).symm)

end GeneralizedEuler.Section3
