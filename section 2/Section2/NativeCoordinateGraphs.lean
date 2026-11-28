module

public import Section2.RVCoordinatePrimitives
public import Section2.ResiduePowerGraph
import all Section2.SplitDefinability

/-! The ordered-module value language and the ordinary residue language
interpret the coordinate graphs used in RV formula separation. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u

inductive ValueFunction (E : Type u) : ℕ → Type u
  | zero : ValueFunction E 0
  | add : ValueFunction E 2
  | neg : ValueFunction E 1
  | smul : E → ValueFunction E 1

inductive ValueRelation : ℕ → Type
  | lt : ValueRelation 2

@[expose] def orderedValueLanguage (E : Type u) : Language.{u,0} where
  Functions := ValueFunction E
  Relations := ValueRelation

instance orderedValueStructure {E V : Type*} [Semiring E] [AddCommGroup V] [LinearOrder V] [Module E V] :
    (orderedValueLanguage E).Structure V where
  funMap
    | .zero, _ => 0
    | .add, t => t 0 + t 1
    | .neg, t => -t 0
    | .smul s, t => s • t 0
  RelMap
    | .lt, t => t 0 < t 1

private theorem coordinateTermGraph_definable {J : Language} {V I : Type*} [J.Structure V]
    (A : Set V) (t : J.Term I) : A.Definable J (coordinateTermGraph t.realize) := by
  let φ := (t.relabel Sum.inl : J.Term (I ⊕ Unit)).equal (.var (.inr ()))
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel Sum.inr, ?_⟩
  ext x
  change x (.inr ()) = t.realize (x ∘ Sum.inl) ↔ (φ.relabel Sum.inr).Realize (Sum.elim Subtype.val x)
  rw [Formula.realize_relabel]
  simp only [φ, Formula.realize_equal, Term.realize_relabel, Term.realize_var, Function.comp_def, Sum.elim_inr]
  exact eq_comm

private theorem definable_realize {J : Language} {V I : Type*} [J.Structure V] (A : Set V)
    (φ : J.Formula I) : A.Definable J {x | φ.Realize x} := by
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel Sum.inr, Set.ext (fun x => ?_)⟩
  change φ.Realize x ↔ (φ.relabel Sum.inr).Realize (Sum.elim Subtype.val x)
  rw [Formula.realize_relabel]
  rfl

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field E]
  (O : ValuationSubring K) (hO : IsOrderConvex O) {L : Language} [L.Structure (Residue O)]
  [Module E (Additive O.ValueGroupˣ)]

instance orderedValuationStructure : (orderedValueLanguage E).Structure O.ValueGroupˣ :=
  inferInstanceAs ((orderedValueLanguage E).Structure (Additive O.ValueGroupˣ))

set_option linter.style.haveILetI false in
/-- Construct all coordinate formulas from the terms of the residue
model and the primitives of the ordered exponent module. -/
theorem nativeRVCoordinateDefinability {F : OrderedFieldTerms L}
    (A : Set O.ValueGroupˣ) (B : Set (Residue O)) (oneA : 1 ∈ A) (zeroB : 0 ∈ B) (oneB : 1 ∈ B)
    (P : E → RV0 O → RV0 O) (graph : E → L.Formula (Fin 2)) :
    letI := residueLinearOrder O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    (∀ e (r : Fin 2 → Residue O), (graph e).Realize r ↔ rvResidue O (P e (residueRV O (r 0))) = r 1) →
    RVCoordinateDefinability (L := L) (JG := orderedValueLanguage E) (JH := L) hO A B
      (fun e γ => (e • Additive.ofMul γ).toMul) P := by
  letI := residueLinearOrder O hO
  intro hF hPower
  let J := orderedValueLanguage E
  refine ⟨oneA, zeroB, oneB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact coordinateTermGraph_definable (J := J) A (Term.func ValueFunction.add Term.var)
  · exact coordinateTermGraph_definable (J := J) A (Term.func ValueFunction.neg (fun _ => .var ()))
  · exact definable_realize (J := J) A (Relations.formula ValueRelation.lt Term.var)
  · intro e
    exact coordinateTermGraph_definable (J := J) A (Term.func (ValueFunction.smul e) (fun _ => .var ()))
  · convert coordinateTermGraph_definable B F.mul using 1
    congr 1
    exact funext hF.mul |>.symm
  · let t : L.Term Unit := F.inv.relabel (fun _ => ())
    convert coordinateTermGraph_definable B t using 1
    congr 1
    funext x
    rw [Term.realize_relabel, hF.inv]
    rfl
  · let φ := (F.le.formula (![.var 1, .var 0] : Fin 2 → L.Term (Fin 2))).not
    convert definable_realize B φ using 1
    ext x
    simp [φ, Formula.realize_rel, hF.le, not_le]
  · let zero : L.Term Unit := F.zero.relabel Empty.elim
    let φ := (F.le.formula (![.var (), zero] : Fin 2 → L.Term Unit)).not
    convert definable_realize B φ using 1
    ext x
    have eq : zero.realize x = 0 := by
      change (F.zero.relabel Empty.elim).realize x = 0
      rw [Term.realize_relabel]
      exact (Subsingleton.elim (x ∘ Empty.elim) Empty.elim).symm ▸ hF.zero
    simp [φ, Formula.realize_rel, hF.le, eq, not_le]
  · let zero : L.Term Unit := F.zero.relabel Empty.elim
    let φ := (F.le.formula (![zero, .var ()] : Fin 2 → L.Term Unit)).not
    convert definable_realize B φ using 1
    ext x
    have eq : zero.realize x = 0 := by
      change (F.zero.relabel Empty.elim).realize x = 0
      rw [Term.realize_relabel]
      exact (Subsingleton.elim (x ∘ Empty.elim) Empty.elim).symm ▸ hF.zero
    simp [φ, Formula.realize_rel, hF.le, eq, not_le]
  · intro e
    let ρ : Fin 2 → Unit ⊕ Unit := ![.inl (), .inr ()]
    convert definable_realize B ((graph e).relabel ρ) using 1
    ext x
    change x (.inr ()) = rvResidue O (P e (residueRV O (x (.inl ())))) ↔ ((graph e).relabel ρ).Realize x
    rw [Formula.realize_relabel, hPower]
    exact eq_comm
  · intro n f
    exact coordinateTermGraph_definable B (Term.func f Term.var)

end GeneralizedEuler.Section2
