module

public import Section3.ResidueDerivativeErrors
public import Section3.IteratedReduction
public import Section2.ResidueMap
public import Section2.ContinuousDefinitions
public import Section2.ResidueTopology
public import Mathlib.ModelTheory.ElementaryMaps
import all Section2.ContinuousDefinitions
import all Section2.ResidueOrder
import all Section2.ResidueTopology
import all Section2.TorsorDerivative
import all Section3.IteratedReduction

public section

noncomputable section

namespace GeneralizedEuler.Section3

open FirstOrder FirstOrder.Language GeneralizedEuler.Section2 Set

universe u

private theorem elementary_graph_has_unique_value {L : Language} {A B : Type u}
    [L.Structure A] [L.Structure B] (e : A ↪ₑ[L] B)
    {P I : Type*} [Finite I] (names : P → A)
    (φ : L.Formula (P ⊕ Option I)) (g : (I → A) → A)
    (h : ∀ (x : I → A) (y : A), φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = g x) :
    ∀ x : I → B, ∃! y : B, φ.Realize (Sum.elim (e ∘ names) (fun i => i.elim y x)) := by
  let graph : L.Formula ((P ⊕ I) ⊕ Unit) := φ.relabel
    (Sum.elim (fun p => .inl (.inl p)) (fun i => i.elim (.inr ()) (fun j => .inl (.inr j))))
  let graphAt (j : Fin 2) : L.Formula ((P ⊕ I) ⊕ Fin 2) :=
    graph.relabel (Sum.elim Sum.inl (fun _ => .inr j))
  let unique : L.Formula (P ⊕ I) := ((graphAt 0 ⊓ graphAt 1).imp
    ((Term.var (.inr 0)).equal (.var (.inr 1)))).iAlls (Fin 2)
  let total := graph.iExs Unit
  let test : L.Formula P := (total ⊓ unique).iAlls I
  have test_eq {C : Type u} [L.Structure C] (params : P → C) :
      test.Realize params ↔ ∀ (x : I → C), ∃! y : C,
        φ.Realize (Sum.elim params (fun i => i.elim y x)) := by
    have first (x : I → C) (y : Unit → C) :
        graph.Realize (Sum.elim (Sum.elim params x) y) ↔
          φ.Realize (Sum.elim params (fun i => i.elim (y ()) x)) := by
      let rename : P ⊕ Option I → (P ⊕ I) ⊕ Unit :=
        Sum.elim (fun p => .inl (.inl p)) (fun i => i.elim (.inr ()) (fun j => .inl (.inr j)))
      have same : Sum.elim (Sum.elim params x) y ∘ rename =
          Sum.elim params (fun i : Option I => i.elim (y ()) x) :=
        funext (fun i => by rcases i with p | (_ | j) <;> rfl)
      change (φ.relabel rename).Realize _ ↔ _
      rw [Formula.realize_relabel,same]
    have pair (x : I → C) (y : Fin 2 → C) (j : Fin 2) :
        (graphAt j).Realize (Sum.elim (Sum.elim params x) y) ↔
          φ.Realize (Sum.elim params (fun i => i.elim (y j) x)) := by
      let rename : (P ⊕ I) ⊕ Unit → (P ⊕ I) ⊕ Fin 2 := Sum.elim Sum.inl (fun _ => .inr j)
      have same : Sum.elim (Sum.elim params x) y ∘ rename =
          Sum.elim (Sum.elim params x) (fun _ : Unit => y j) :=
        funext (fun i => by rcases i with i | ⟨⟩ <;> rfl)
      change (graph.relabel rename).Realize _ ↔ _
      rw [Formula.realize_relabel, same, first x (fun _ => y j)]
    simp only [test, Formula.realize_iAlls]
    apply forall_congr'
    intro x
    simp only [total, unique, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_equal, Term.realize_var, pair, first, Sum.elim_inr]
    constructor
    · rintro ⟨⟨y,hy⟩,un⟩
      refine ⟨y (),hy,fun z hz => ?_⟩
      exact un ![z,y ()] ⟨hz,hy⟩
    · rintro ⟨y,hy,un⟩
      exact ⟨⟨fun _ => y,hy⟩,fun a ha => (un _ ha.1).trans (un _ ha.2).symm⟩
  apply (test_eq (e ∘ names)).mp
  apply (e.map_formula test names).mpr
  exact (test_eq names).mpr (fun x =>
    ⟨g x,(h x _).mpr rfl,fun y hy => (h x y).mp hy⟩)

/-- A definable function on a model has a definable lift along an
elementary embedding. The same graph formula defines both functions
with the corresponding values of the named parameters. -/
theorem exists_pure_lift_of_definable_function {L : Language} {A B : Type u}
    [L.Structure A] [L.Structure B] (e : A ↪ₑ[L] B) {P : Set A} {I : Type*}
    [Finite I] (g : (I → A) → A) (hg : P.DefinableFun L g) :
    ∃ (f : (I → B) → B) (φ : L.Formula (P ⊕ Option I)),
      (∀ (x : I → A) (y : A), φ.Realize (Sum.elim Subtype.val (fun i => i.elim y x)) ↔ y = g x) ∧
      (∀ (x : I → B) (y : B), φ.Realize (Sum.elim (e ∘ Subtype.val) (fun i => i.elim y x)) ↔ y = f x) ∧
      ∀ x, f (e ∘ x) = e (g x) := by
  classical
  obtain ⟨φ,graph⟩ := definable_iff_exists_formula_sum.mp hg
  have source (x : I → A) (y : A) :
      φ.Realize (Sum.elim Subtype.val (fun i => i.elim y x)) ↔ y = g x := by
    have h := Set.ext_iff.mp graph (fun i : Option I => i.elim y x)
    change g ((fun i : Option I => i.elim y x) ∘ some) = y ↔
      φ.Realize (Sum.elim Subtype.val (fun i => i.elim y x)) at h
    have same : (fun i : Option I => i.elim y x) ∘ some = x := funext fun _ => rfl
    rw [same, eq_comm] at h
    exact h.symm
  choose f hf using fun x => elementary_graph_has_unique_value e Subtype.val φ g source x
  have target (x : I → B) (y : B) :
      φ.Realize (Sum.elim (e ∘ Subtype.val) (fun i => i.elim y x)) ↔ y = f x :=
    ⟨hf x |>.2 y,fun h => h.symm ▸ (hf x).1⟩
  refine ⟨f,φ,source,target,fun x => ?_⟩
  symm
  apply (target _ _).mp
  have same : e ∘ Sum.elim (Subtype.val : P → A) (fun i : Option I => i.elim (g x) x) =
      Sum.elim (e ∘ Subtype.val) (fun i => i.elim (e (g x)) (e ∘ x)) :=
    funext (fun i => by rcases i with p | (_ | j) <;> rfl)
  rw [← same]
  exact (e.map_formula _ _).mpr ((source _ _).mpr rfl)

section OrderedBoxes

variable {L : Language} {A B : Type u} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
  [Field B] [LinearOrder B] [IsStrictOrderedRing B] [L.Structure A] [L.Structure B]
  {I P : Type*} [Finite I] (F : OrderedFieldTerms L)

private def absSubLtFormula {V : Type*} (a b ε : L.Term V) : L.Formula V :=
  let d := F.sub.subst ![a,b]
  let neg := F.sub.subst ![F.zero.relabel Empty.elim,ε]
  (Relations.formula F.le ![d,neg]).not ⊓ (Relations.formula F.le ![ε,d]).not

private theorem realize_absSubLtFormula (hF : InterpretsOrderedFieldTerms (A := A) F)
    {V : Type*} (a b ε : L.Term V) (v : V → A) :
    (absSubLtFormula F a b ε).Realize v ↔ |a.realize v - b.realize v| < ε.realize v := by
  simp only [absSubLtFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_rel,
    hF.le, Term.realize_subst, Term.realize_relabel, hF.sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, not_le, abs_lt]
  rw [Subsingleton.elim (v ∘ Empty.elim) (Empty.elim : Empty → A), hF.zero, zero_sub]

private def boxTestFormula (φ : L.Formula (P ⊕ Option I)) : L.Formula ((P ⊕ I) ⊕ Fin 3) :=
  let V := (P ⊕ I) ⊕ Fin 3
  let place (i : I) : V ⊕ Option I := .inl (.inl (.inr i))
  let saved (i : Fin 3) : V ⊕ Option I := .inl (.inr i)
  let graph := φ.relabel (Sum.elim (fun p => .inl (.inl (.inl p))) Sum.inr)
  let window := Formula.iInf (fun i : I => absSubLtFormula F (.var (.inr (some i))) (.var (place i))
    (.var (saved 2)))
  ((window ⊓ graph).imp
    (absSubLtFormula F (.var (.inr none)) (.var (saved 0)) (.var (saved 1)))).iAlls (Option I)

private theorem realize_boxTestFormula (hF : InterpretsOrderedFieldTerms (A := A) F)
    (φ : L.Formula (P ⊕ Option I)) (names : P → A) (f : (I → A) → A)
    (df : ∀ (x : I → A) (y : A), φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = f x)
    (t : I → A) (value eps delta : A) :
    (boxTestFormula F φ).Realize (Sum.elim (Sum.elim names t) ![value,eps,delta]) ↔
      ∀ x : I → A, (∀ i, |x i - t i| < delta) → |f x - value| < eps := by
  classical
  simp only [boxTestFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iInf, realize_absSubLtFormula F hF, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Formula.realize_relabel]
  have assignment (a : Option I → A) :
      Sum.elim (Sum.elim (Sum.elim names t) ![value,eps,delta]) a ∘
        Sum.elim (fun p => .inl (.inl (.inl p))) Sum.inr =
      Sum.elim names (fun i : Option I => i.elim (a none) (a ∘ some)) := by
    funext i
    rcases i with p | (_ | j) <;> rfl
  simp only [assignment, df]
  constructor
  · intro h x hx
    exact h (fun i => i.elim (f x) x) ⟨hx,rfl⟩
  · intro h a ⟨hx,he⟩
    rw [he]
    exact h (a ∘ some) hx

/-- The neighborhood box test for a definable function is preserved by
an elementary embedding when both functions are given by the same graph. -/
theorem lift_box_test (hFA : InterpretsOrderedFieldTerms (A := A) F)
    (hFB : InterpretsOrderedFieldTerms (A := B) F)
    (e : A ↪ₑ[L] B) (φ : L.Formula (P ⊕ Option I)) (names : P → A)
    (f : (I → A) → A) (g : (I → B) → B)
    (df : ∀ (x : I → A) (y : A), φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = f x)
    (dg : ∀ (x : I → B) (y : B), φ.Realize (Sum.elim (e ∘ names) (fun i => i.elim y x)) ↔ y = g x)
    (t : I → A) (value eps delta : A)
    (box : ∀ x : I → A, (∀ i, |x i - t i| < delta) → |f x - value| < eps) :
    ∀ x : I → B, (∀ i, |x i - e (t i)| < e delta) → |g x - e value| < e eps := by
  apply (realize_boxTestFormula F hFB φ (e ∘ names) g dg (e ∘ t) (e value) (e eps) (e delta)).mp
  have same : e ∘ Sum.elim (Sum.elim names t) ![value,eps,delta] =
      Sum.elim (Sum.elim (e ∘ names) (e ∘ t)) ![e value,e eps,e delta] := by
    funext i
    rcases i with (p | i) | j
    · rfl
    · rfl
    · fin_cases j <;> rfl
  rw [← same, e.map_formula]
  exact (realize_boxTestFormula F hFA φ names f df t value eps delta).mpr box

private def positiveFormula {V : Type*} (t : L.Term V) : L.Formula V :=
  (Relations.formula F.le ![t,F.zero.relabel Empty.elim]).not

omit [IsStrictOrderedRing A] in
private theorem realize_positiveFormula (hF : InterpretsOrderedFieldTerms (A := A) F)
    {V : Type*} (t : L.Term V) (a : V → A) :
    (positiveFormula F t).Realize a ↔ 0 < t.realize a := by
  simp only [positiveFormula, Formula.realize_not, Formula.realize_rel, hF.le,
    Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_relabel, not_le]
  rw [Subsingleton.elim (a ∘ Empty.elim) (Empty.elim : Empty → A), hF.zero]

private def derivativeTestFormula [DecidableEq I] (φ : L.Formula (P ⊕ Option I)) (i : I) :
    L.Formula ((P ⊕ I) ⊕ Fin 2) :=
  let V := (P ⊕ I) ⊕ Fin 2
  let W := ((V ⊕ Unit) ⊕ Unit) ⊕ Fin 2
  let free (j : V) : W := .inl (.inl (.inl j))
  let eps : W := .inl (.inl (.inr ()))
  let delta : W := .inl (.inr ())
  let x := Term.var (L := L) (.inr 0 : W)
  let y := Term.var (L := L) (.inr 1 : W)
  let x₀ := Term.var (L := L) (free (.inl (.inr i)))
  let y₀ := Term.var (L := L) (free (.inr 0))
  let slope := Term.var (L := L) (free (.inr 1))
  let graph := φ.relabel
    (Sum.elim (fun p => free (.inl (.inl p))) (fun o =>
      o.elim (.inr 1) (fun j => if j = i then .inr 0 else free (.inl (.inr j)))))
  let numerator := F.sub.subst ![y,y₀]
  let denominator := F.sub.subst ![x,x₀]
  let quotient := F.mul.subst ![numerator,F.inv.subst ![denominator] ]
  let secant := ((x.equal x₀).not ⊓ (absSubLtFormula F x x₀ (.var delta) ⊓ graph)).imp
    (absSubLtFormula F quotient slope (.var eps))
  let radius := ((positiveFormula F (.var (.inr ()))) ⊓ secant.iAlls (Fin 2)).iExs Unit
  ((positiveFormula F (.var (.inr ()))).imp radius).iAlls Unit

omit [Finite I] in
private theorem realize_derivativeTestFormula (hF : InterpretsOrderedFieldTerms (A := A) F)
    (φ : L.Formula (P ⊕ Option I)) (names : P → A) (f : (I → A) → A)
    (df : ∀ (x : I → A) (y : A), φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = f x)
    [DecidableEq I] (i : I) (t : I → A) (d : A) :
    (derivativeTestFormula F φ i).Realize (Sum.elim (Sum.elim names t) ![f t,d]) ↔
      HasOrderDerivativeAt (fun x => f (Function.update t i x)) (t i) d := by
  classical
  let W := ((((P ⊕ I) ⊕ Fin 2) ⊕ Unit) ⊕ Unit) ⊕ Fin 2
  let ren : P ⊕ Option I → W := Sum.elim
    (fun p => .inl (.inl (.inl (.inl (.inl p))))) (fun o =>
      o.elim (.inr 1) (fun j => if j = i then .inr 0 else .inl (.inl (.inl (.inl (.inr j))))))
  have assignment (eps δ : Unit → A) (a : Fin 2 → A) :
      Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim names t) ![f t,d]) eps) δ) a ∘ ren =
      Sum.elim names (fun o : Option I => o.elim (a 1) (Function.update t i (a 0))) := by
    funext o
    rcases o with p | (_ | j)
    · rfl
    · rfl
    · by_cases h : j = i <;> simp [ren,Function.update,h, Function.comp_apply]
  simp only [derivativeTestFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_not, Formula.realize_equal, realize_positiveFormula F hF,
    realize_absSubLtFormula F hF, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Formula.realize_relabel,
    Term.realize_subst, hF.mul, hF.sub, hF.inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← div_eq_mul_inv]
  change (∀ eps : Unit → A, 0 < eps () → ∃ δ : Unit → A, 0 < δ () ∧
      ∀ a : Fin 2 → A, a 0 ≠ t i ∧ (|a 0 - t i| < δ () ∧
        φ.Realize (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim names t)
          ![f t,d]) eps) δ) a ∘ ren)) →
        |(a 1 - f t) / (a 0 - t i) - d| < eps ()) ↔ _
  simp only [assignment, df, HasOrderDerivativeAt]
  constructor
  · intro h eps heps
    obtain ⟨δ,hδ,test⟩ := h (fun _ => eps) heps
    refine ⟨δ (),hδ,fun h hh hsmall => ?_⟩
    have hx : t i + h ≠ t i := by simpa using hh
    have eval := test ![t i+h, f (Function.update t i (t i+h))]
      ⟨hx,by simpa using hsmall,rfl⟩
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_cancel_left,
      Function.update_eq_self] using eval
  · intro h eps hε
    obtain ⟨δ,hδ,test⟩ := h (eps ()) hε
    refine ⟨fun _ => δ,hδ,fun a ha => ?_⟩
    have eval := test (a 0 - t i) (sub_ne_zero.mpr ha.1) ha.2.1
    rw [add_sub_cancel, Function.update_eq_self, ← ha.2.2] at eval
    exact eval

private def derivativeGraphFormula [DecidableEq I] (φ : L.Formula (P ⊕ Option I)) (i : I) :
    L.Formula (P ⊕ Option I) :=
  let X := P ⊕ Option I
  let valueGraph : L.Formula (X ⊕ Unit) := φ.relabel
    (Sum.elim (fun p => .inl (.inl p)) (fun a => a.elim (.inr ()) (fun j => .inl (.inr (some j)))))
  let test := (derivativeTestFormula F φ i).relabel
    (Sum.elim (Sum.elim (fun p => Sum.inl (.inl p)) (fun j => Sum.inl (.inr (some j))))
      (Fin.cases (Sum.inr ()) (fun _ => Sum.inl (.inr none))))
  (valueGraph ⊓ test).iExs Unit

private def partialGraphFormula [DecidableEq I] (φ : L.Formula (P ⊕ Option I)) (i : I) :
    L.Formula (P ⊕ Option I) :=
  let X := P ⊕ Option I
  let defined := derivativeGraphFormula F φ i
  let newSlope : X → X ⊕ Unit := Sum.elim (fun p => .inl (.inl p))
    (fun a => a.elim (.inr ()) (fun j => .inl (.inr (some j))))
  let existsSlope := (defined.relabel newSlope).iExs Unit
  defined ⊔ (((Term.var (.inr none)).equal (F.zero.relabel Empty.elim)) ⊓ existsSlope.not)

private theorem realize_derivativeGraphFormula {n : ℕ} (hF : InterpretsOrderedFieldTerms (A := A) F)
    (φ : L.Formula (P ⊕ Option (Fin n))) (names : P → A) (f : (Fin n → A) → A)
    (df : ∀ (x : Fin n → A) (y : A), φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = f x)
    (i : Fin n) (t : Fin n → A) (d : A) :
    (derivativeGraphFormula F φ i).Realize (Sum.elim names (fun j => j.elim d t)) ↔
      HasOrderDerivativeAt (fun x => f (Function.update t i x)) (t i) d := by
  classical
  let X := P ⊕ Option (Fin n)
  let graphRe : X → X ⊕ Unit := Sum.elim (fun p => .inl (.inl p))
    (fun a => a.elim (.inr ()) (fun j => .inl (.inr (some j))))
  let testRe : ((P ⊕ Fin n) ⊕ Fin 2) → X ⊕ Unit :=
    Sum.elim (Sum.elim (fun p => Sum.inl (.inl p)) (fun j => Sum.inl (.inr (some j))))
      (Fin.cases (Sum.inr ()) (fun _ => Sum.inl (.inr none)))
  let defined : L.Formula X :=
    (φ.relabel graphRe ⊓ (derivativeTestFormula F φ i).relabel testRe).iExs Unit
  have graphAssignment (b : A) (y : Unit → A) :
      Sum.elim (Sum.elim names (fun j : Option (Fin n) => j.elim b t)) y ∘ graphRe =
        Sum.elim names (fun j : Option (Fin n) => j.elim (y ()) t) := by
    funext j
    rcases j with p | (_ | a) <;> rfl
  have testAssignment (b : A) (y : Unit → A) :
      Sum.elim (Sum.elim names (fun j : Option (Fin n) => j.elim b t)) y ∘ testRe =
        Sum.elim (Sum.elim names t) ![y (),b] := by
    funext j
    rcases j with (p | a) | j
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have derivative (b : A) :
      defined.Realize (Sum.elim names (fun j => j.elim b t)) ↔
        HasOrderDerivativeAt (fun x => f (Function.update t i x)) (t i) b := by
    simp only [defined, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      graphAssignment, testAssignment, df]
    exact ⟨fun ⟨y,hy,hd⟩ => (realize_derivativeTestFormula F hF φ names f df i t b).mp
      (by rwa [hy] at hd),
      fun h => ⟨fun _ => f t,rfl,(realize_derivativeTestFormula F hF φ names f df i t b).mpr h⟩⟩
  exact derivative d

private theorem realize_partialGraphFormula {n : ℕ} (hF : InterpretsOrderedFieldTerms (A := A) F)
    (φ : L.Formula (P ⊕ Option (Fin n))) (names : P → A) (f : (Fin n → A) → A)
    (df : ∀ (x : Fin n → A) (y : A), φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = f x)
    (i : Fin n) (t : Fin n → A) (d : A) :
    (partialGraphFormula F φ i).Realize (Sum.elim names (fun j => j.elim d t)) ↔
      d = orderPartial i f t := by
  classical
  let X := P ⊕ Option (Fin n)
  let graphRe : X → X ⊕ Unit := Sum.elim (fun p => .inl (.inl p))
    (fun a => a.elim (.inr ()) (fun j => .inl (.inr (some j))))
  let defined := derivativeGraphFormula F φ i
  have graphAssignment (b : A) (y : Unit → A) :
      Sum.elim (Sum.elim names (fun j : Option (Fin n) => j.elim b t)) y ∘ graphRe =
        Sum.elim names (fun j : Option (Fin n) => j.elim (y ()) t) := by
    funext j
    rcases j with p | (_ | a) <;> rfl
  have derivative (b : A) :
      defined.Realize (Sum.elim names (fun j => j.elim b t)) ↔
        HasOrderDerivativeAt (fun x => f (Function.update t i x)) (t i) b :=
    realize_derivativeGraphFormula F hF φ names f df i t b
  change (defined ⊔ (((Term.var (.inr none)).equal (F.zero.relabel Empty.elim)) ⊓
    ((defined.relabel graphRe).iExs Unit).not)).Realize _ ↔ _
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal, Term.realize_var,
    Term.realize_relabel, Formula.realize_not, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_inr, Option.elim_none, graphAssignment, derivative]
  rw [Subsingleton.elim (_ ∘ Empty.elim) (Empty.elim : Empty → A),hF.zero]
  unfold orderPartial
  split
  · rename_i existsDer
    have selected := existsDer.choose_spec
    refine ⟨fun h => ?_, fun h => Or.inl (h.symm ▸ selected)⟩
    rcases h with h | ⟨_,no⟩
    · exact h.unique selected
    · exact (no ⟨fun _ => _,selected⟩).elim
  · rename_i no
    exact ⟨fun h => h.elim (fun h => (no ⟨_,h⟩).elim) And.left,
      fun h => Or.inr ⟨h,fun ⟨b,hb⟩ => no ⟨b (),hb⟩⟩⟩

/-- Totalizing the first partial by zero preserves the original parameter
set. This also applies to an ordered valued-field language. -/
theorem definable_orderPartial {n : ℕ} {Q : Set A}
    (hF : InterpretsOrderedFieldTerms (A := A) F)
    (f : (Fin n → A) → A) (df : Q.DefinableFun L f) (i : Fin n) :
    Q.DefinableFun L (orderPartial i f) := by
  obtain ⟨φ,defφ⟩ := definable_iff_exists_formula_sum.mp df
  have source (x : Fin n → A) (y : A) :
      φ.Realize (Sum.elim Subtype.val (fun j => j.elim y x)) ↔ y = f x := by
    have h := Set.ext_iff.mp defφ (fun j : Option (Fin n) => j.elim y x)
    change f ((fun j : Option (Fin n) => j.elim y x) ∘ some) = y ↔
      φ.Realize (Sum.elim Subtype.val (fun j => j.elim y x)) at h
    have same : (fun j : Option (Fin n) => j.elim y x) ∘ some = x := funext fun _ => rfl
    rw [same,eq_comm] at h
    exact h.symm
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨partialGraphFormula F φ i,Set.ext (fun a => ?_)⟩
  rw [Set.mem_ofPred_eq]
  have same : (fun j : Option (Fin n) => j.elim (a none) (a ∘ some)) = a :=
    funext (fun j => by cases j <;> rfl)
  rw [← same]
  exact eq_comm.trans (realize_partialGraphFormula F hF φ Subtype.val f source i _ _).symm

/-- Existence of the actual partial derivative is a definable condition
over the field parameters of the original map. -/
theorem definable_exists_orderPartial {n : ℕ} {Q : Set A}
    (hF : InterpretsOrderedFieldTerms (A := A) F)
    (f : (Fin n → A) → A) (df : Q.DefinableFun L f) (i : Fin n) :
    Q.Definable L {t : Fin n → A | ∃ d, HasOrderDerivativeAt (fun x => f (Function.update t i x)) (t i) d} := by
  obtain ⟨φ,defφ⟩ := definable_iff_exists_formula_sum.mp df
  have source (x : Fin n → A) (y : A) :
      φ.Realize (Sum.elim Subtype.val (fun j => j.elim y x)) ↔ y = f x := by
    have h := Set.ext_iff.mp defφ (fun j : Option (Fin n) => j.elim y x)
    change f ((fun j : Option (Fin n) => j.elim y x) ∘ some) = y ↔
      φ.Realize (Sum.elim Subtype.val (fun j => j.elim y x)) at h
    have same : (fun j : Option (Fin n) => j.elim y x) ∘ some = x := funext fun _ => rfl
    rw [same,eq_comm] at h
    exact h.symm
  let ren : Q ⊕ Option (Fin n) → (Q ⊕ Fin n) ⊕ Unit :=
    Sum.elim (fun p => .inl (.inl p)) (fun j => j.elim (.inr ()) (fun k => .inl (.inr k)))
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨((derivativeGraphFormula F φ i).relabel ren).iExs Unit,Set.ext fun t => ?_⟩
  change (∃ d, HasOrderDerivativeAt _ _ d) ↔
    (((derivativeGraphFormula F φ i).relabel ren).iExs Unit).Realize (Sum.elim Subtype.val t)
  rw [Formula.realize_iExs]
  have same (y : Unit → A) : Sum.elim (Sum.elim Subtype.val t) y ∘ ren =
      Sum.elim Subtype.val (fun j : Option (Fin n) => j.elim (y ()) t) := by
    funext j
    rcases j with p | (_ | j) <;> rfl
  simp only [Formula.realize_relabel,same,realize_derivativeGraphFormula F hF φ Subtype.val f source i]
  exact ⟨fun ⟨d,h⟩ => ⟨fun _ => d,h⟩,fun ⟨d,h⟩ => ⟨d (),h⟩⟩

end OrderedBoxes

section ResidueLifts

open scoped Topology

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) [hO : Fact (IsOrderConvex O)] {L : Language}
  [L.Structure K] [L.Structure (Residue O)]

noncomputable local instance pureLiftResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out
local instance pureLiftResidueRing : IsOrderedRing (Residue O) := residue_isOrderedRing O hO.out
noncomputable local instance pureLiftResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out
local instance pureLiftResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-- A pure function given by the same graph over a residue section and
over the field reduces on the whole fiber at each continuity point
of the residue function. -/
theorem residue_of_continuous_pure_lift {I P : Type*} [Finite I] (F : OrderedFieldTerms L)
    (hFR : InterpretsOrderedFieldTerms (A := Residue O) F)
    (hFK : InterpretsOrderedFieldTerms (A := K) F)
    (e : Residue O ↪ₑ[L] K)
    (integral : ∀ r, e r ∈ O)
    (sectionEq : ∀ r, IsLocalRing.residue O ⟨e r, integral r⟩ = r)
    (φ : L.Formula (P ⊕ Option I)) (names : P → Residue O)
    (f : (I → Residue O) → Residue O) (g : (I → K) → K)
    (df : ∀ (x : I → Residue O) (y : Residue O),
      φ.Realize (Sum.elim names (fun i => i.elim y x)) ↔ y = f x)
    (dg : ∀ (x : I → K) (y : K),
      φ.Realize (Sum.elim (e ∘ names) (fun i => i.elim y x)) ↔ y = g x)
    (t : I → Residue O) (cont : ContinuousAt f t)
    (x : I → O) (hx : IsLocalRing.residue O ∘ x = t) :
    ∃ y : O, (y : K) = g (Subtype.val ∘ x) ∧ IsLocalRing.residue O y = f t := by
  let sectionLift (r : Residue O) : O := ⟨e r,integral r⟩
  apply residue_value_of_section_neighborhoods O sectionLift sectionEq g t (f t) x hx
  intro eps heps
  have openValue : Ioo (f t - eps) (f t + eps) ∈ 𝓝 (f t) :=
    Ioo_mem_nhds (sub_lt_self _ heps) (lt_add_of_pos_right _ heps)
  obtain ⟨δ,hδ,box⟩ := exists_box_subset_of_mem_nhds (cont.preimage_mem_nhds openValue)
  refine ⟨δ,hδ,lift_box_test F hFR hFK e φ names f g df dg t (f t) eps δ ?_⟩
  intro u hu
  obtain ⟨lo,hi⟩ := box (show ∀ j, |t j - u j| < δ from
    fun j => by rw [abs_sub_comm]; exact hu j)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Lift an ordinary residue function and its intrinsic first partials
with the same parameters. Each partial reduces at its continuity points,
on all field representatives of those points. -/
theorem exists_pure_lift_reducing_partials {n : ℕ} {P : Set (Residue O)}
    (F : OrderedFieldTerms L) (hFR : InterpretsOrderedFieldTerms (A := Residue O) F)
    (hFK : InterpretsOrderedFieldTerms (A := K) F)
    (e : Residue O ↪ₑ[L] K)
    (integral : ∀ r, e r ∈ O)
    (sectionEq : ∀ r, IsLocalRing.residue O ⟨e r, integral r⟩ = r)
    (f : (Fin n → Residue O) → Residue O) (df : P.DefinableFun L f) :
    ∃ g : (Fin n → K) → K,
      (Set.range (e ∘ (Subtype.val : P → Residue O))).DefinableFun L g ∧
      (∀ x : Fin n → O, ContinuousAt f (IsLocalRing.residue O ∘ x) →
        ∃ y : O, (y : K) = g (Subtype.val ∘ x) ∧
          IsLocalRing.residue O y = f (IsLocalRing.residue O ∘ x)) ∧
      ∀ i (x : Fin n → O), ContinuousAt (orderPartial i f) (IsLocalRing.residue O ∘ x) →
        ∃ y : O, (y : K) = orderPartial i g (Subtype.val ∘ x) ∧
          IsLocalRing.residue O y = orderPartial i f (IsLocalRing.residue O ∘ x) := by
  obtain ⟨g,φ,source,target,_⟩ := exists_pure_lift_of_definable_function e f df
  refine ⟨g,?_,fun x cont => ?_,fun i x cont => ?_⟩
  · let names (p : P) : Set.range (e ∘ (Subtype.val : P → Residue O)) := ⟨e p.val,⟨p,rfl⟩⟩
    apply definable_iff_exists_formula_sum.mpr
    refine ⟨φ.relabel (Sum.map names id),Set.ext (fun a => ?_)⟩
    rw [Set.mem_ofPred_eq, Formula.realize_relabel]
    have eq : Sum.elim Subtype.val a ∘ Sum.map names id = Sum.elim (e ∘ Subtype.val)
        (fun i : Option (Fin n) => i.elim (a none) (a ∘ some)) :=
      funext (fun i => by rcases i with p | (_ | j) <;> rfl)
    rw [eq,target]
    exact eq_comm
  · exact residue_of_continuous_pure_lift O F hFR hFK e integral sectionEq φ Subtype.val f g
      source target _ cont x rfl
  · exact residue_of_continuous_pure_lift O F hFR hFK e integral sectionEq (partialGraphFormula F φ i)
      Subtype.val (orderPartial i f) (orderPartial i g)
      (realize_partialGraphFormula F hFR φ Subtype.val f source i)
      (realize_partialGraphFormula F hFK φ (e ∘ Subtype.val) g target i) _ cont x rfl

end ResidueLifts

end GeneralizedEuler.Section3
