module

public import Section2.SortedFormulaSubstitution
public import Section2.SortedDefinability
import all Section2.SortedSyntax

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u a

variable {L J : Language.{u,u}} {E A : Type u} [J.Structure A]
  {Z : TCsort → Type u} {M : SortedStructure L E Z} {s : TCsort}
  {ι : A ↪ Z s} {Names : TCsort → Type u} {v₀ : ∀ t, Names t → Z t}

private def interpretedScalarTerm
    (funTerm : ∀ {V : TCsort → Type u} {k}, J.Functions k →
      (Fin k → SortedTerm L E V s) → SortedTerm L E V s)
    {I : Type a} {V : TCsort → Type u} (a : I → SortedTerm L E V s) :
    J.Term I → SortedTerm L E V s
  | .var i => a i
  | .func f ts => funTerm f (fun i => interpretedScalarTerm funTerm a (ts i))

private theorem realize_interpretedScalarTerm
    (funTerm : ∀ {V : TCsort → Type u} {k}, J.Functions k →
      (Fin k → SortedTerm L E V s) → SortedTerm L E V s)
    (functions : ∀ {V : TCsort → Type u} {k} (f : J.Functions k)
      (ts : Fin k → SortedTerm L E V s) (w : ∀ t, V t → Z t) (b : Fin k → A),
      (∀ i, (ts i).realize M w = ι (b i)) →
      (funTerm f ts).realize M w = ι (Structure.funMap f b))
    {I : Type a} {V : TCsort → Type u} (v : ∀ t, V t → Z t)
    (a : I → SortedTerm L E V s) (b : I → A) (eq : ∀ i, (a i).realize M v = ι (b i))
    (t : J.Term I) : (interpretedScalarTerm funTerm a t).realize M v = ι (t.realize b) := by
  induction t with
  | var i => exact eq i
  | func f ts ih => exact functions f _ v (fun j => (ts j).realize b) ih

/-- A first-order scalar formula with definable primitives can be read
in one sort of the ambient structure. Its bound variables range over
the interpreted domain and its primitive relations keep the same names. -/
theorem exists_sorted_scalar_formula
    (funTerm : ∀ {V : TCsort → Type u} {k}, J.Functions k →
      (Fin k → SortedTerm L E V s) → SortedTerm L E V s)
    (functions : ∀ {V : TCsort → Type u} {k} (f : J.Functions k)
      (ts : Fin k → SortedTerm L E V s) (w : ∀ t, V t → Z t) (b : Fin k → A),
      (∀ i, (ts i).realize M w = ι (b i)) →
      (funTerm f ts).realize M w = ι (Structure.funMap f b))
    (domain : ∀ {V : TCsort → Type u} (x : SortedTerm L E V s), ∃ ψ : SortedFormula L E V,
      ∀ w, ψ.realize M w ↔ x.realize M w ∈ range ι)
    (relations : ∀ {V : TCsort → Type u} {k} (r : J.Relations k)
      (names : ∀ t, Names t → V t) (ts : Fin k → SortedTerm L E V s),
      ∃ ψ : SortedFormula L E V, ∀ w (b : Fin k → A),
        (∀ t, w t ∘ names t = v₀ t) → (∀ i, (ts i).realize M w = ι (b i)) →
        (ψ.realize M w ↔ Structure.RelMap r b))
    {I : Type a} {n : ℕ} (φ : J.BoundedFormula I n) :
    ∀ {V : TCsort → Type u} (names : ∀ t, Names t → V t)
      (a : I ⊕ Fin n → SortedTerm L E V s),
      ∃ ψ : SortedFormula L E V, ∀ v (b : I ⊕ Fin n → A),
        (∀ t, v t ∘ names t = v₀ t) → (∀ i, (a i).realize M v = ι (b i)) →
        (ψ.realize M v ↔ φ.Realize (b ∘ Sum.inl) (b ∘ Sum.inr)) := by
  induction φ with
  | falsum =>
    intro V names a
    exact ⟨.falsum,fun _ _ _ _ => Iff.rfl⟩
  | equal x y =>
    intro V names a
    refine ⟨.equal (interpretedScalarTerm funTerm a x) (interpretedScalarTerm funTerm a y),fun v b _ hb => ?_⟩
    have args : Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) = b := funext fun i => by cases i <;> rfl
    change ((interpretedScalarTerm funTerm a x).realize M v =
      (interpretedScalarTerm funTerm a y).realize M v) ↔
      x.realize (Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr)) = y.realize (Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr))
    simp only [args,
      realize_interpretedScalarTerm funTerm functions v a b hb,ι.injective.eq_iff]
  | rel r ts =>
    intro V names a
    obtain ⟨ψ,hψ⟩ := relations r names (fun i => interpretedScalarTerm funTerm a (ts i))
    refine ⟨ψ,fun v b hv hb => ?_⟩
    have args : Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) = b := funext fun i => by cases i <;> rfl
    change ψ.realize M v ↔ Structure.RelMap r (fun i => (ts i).realize (Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr)))
    rw [args]
    exact hψ _ _ hv (fun i => realize_interpretedScalarTerm funTerm functions v a b hb (ts i))
  | imp φ χ ihφ ihχ =>
    intro V names a
    obtain ⟨r,hr⟩ := ihφ names a
    obtain ⟨q,hq⟩ := ihχ names a
    exact ⟨.imp r q,fun w b hw hb => (hr w b hw hb).imp (hq w b hw hb)⟩
  | @all n φ ih =>
    intro V names a
    let var : SortedTerm L E (AddSortedVar V s) s := .var (.inr ⟨rfl⟩)
    let lift (t : SortedTerm L E V s) := t.relabel (fun _ => Sum.inl : ∀ r, V r → AddSortedVar V s r)
    let a' : I ⊕ Fin (n+1) → SortedTerm L E (AddSortedVar V s) s :=
      Sum.elim (fun i => lift (a (.inl i))) (Fin.lastCases var (fun i => lift (a (.inr i))))
    obtain ⟨q,hq⟩ := ih (fun t => Sum.inl ∘ names t) a'
    obtain ⟨c,hc⟩ := domain var
    refine ⟨.all s (.imp c q),fun v b hv hb => ?_⟩
    have eval (x : A) :
        q.realize M (extendSortedAssignment v (ι x)) ↔
          φ.Realize (b ∘ Sum.inl) (Fin.snoc (b ∘ Sum.inr) x) := by
      let b' := Sum.elim (b ∘ Sum.inl) (Fin.snoc (b ∘ Sum.inr) x)
      have term (t : SortedTerm L E V s) :
          (lift t).realize M (extendSortedAssignment v (ι x)) = t.realize M v := by
        rw [SortedTerm.realize_relabel]
        rfl
      have hts (i : I ⊕ Fin (n+1)) : (a' i).realize M (extendSortedAssignment v (ι x)) = ι (b' i) := by
        cases i with
        | inl i => exact (term (a (.inl i))).trans (hb (.inl i))
        | inr i =>
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [a',Sum.elim_inr,Fin.lastCases_last,b',Fin.snoc_last]
            rfl
          · simpa only [a',Sum.elim_inr,Fin.lastCases_castSucc,b',Fin.snoc_castSucc,Function.comp_apply] using
              (term (a (.inr j))).trans (hb (.inr j))
      exact hq _ b' hv hts
    change (∀ y : Z s, c.realize M (extendSortedAssignment v y) →
      q.realize M (extendSortedAssignment v y)) ↔ _
    rw [BoundedFormula.realize_all]
    constructor
    · intro h x
      exact (eval x).mp (h _ ((hc _).mpr ⟨x,rfl⟩))
    · intro h y hy
      obtain ⟨x,rfl⟩ := (hc (extendSortedAssignment v y)).mp hy
      exact (eval x).mpr (h x)

end GeneralizedEuler.Section3
