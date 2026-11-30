module

public import Mathlib.Basic.Real.Basic
public import Section2.FieldCellTransfer
import all Section2.FieldCellTransfer

/-! # A conditional example for `IsOMinimalFieldTheory`

Before commit dc3239d, `IsOMinimalFieldTheory T` asked for o-minimality in every field order on a
model of `T`, also in orders unrelated to the language, and no theory with a model satisfied it.
Now it asks only for models whose field operations and order are those named by ordered-field
terms of the language (`InterpretsOrderedFieldTerms`). This file checks on the simplest example
that the repaired predicate is no stronger than the textbook statement:

* `orderedFieldLanguage` is the language of ordered fields, with symbols `0`, `1`, `x⁻¹`,
  `x - y`, `x * y` and `≤`, and `realTheory` is the complete theory of the real field in it.
* `real_model`: `ℝ` with the usual interpretation is a model of `realTheory` whose operations
  and order are the ones named by `terms`. So the predicate below speaks about at least one model.
* `isOMinimalFieldTheory_realTheory`: Tarski's theorem that the theory of the real field is
  o-minimal, stated as the explicit hypothesis `RealFieldTheoryIsOMinimal` in its textbook form,
  implies `IsOMinimalFieldTheory realTheory`. Tarski's theorem is not proved here: it is not in
  Mathlib.
* `swappedStructure`: the counterexample to the old predicate. Transporting the structure of `ℝ`
  along the bijection `n ↦ -n` on the nonzero integers gives another model of `realTheory` on the
  ordered field `ℝ` (`swapped_model`). In it, the set defined by the formula `x ≤ 0` has every
  positive integer as an isolated point, so it is not o-minimal in the order of `ℝ`, which the old
  predicate demanded (this step is not formalized here). Its order symbol is not the order of
  `ℝ`, so it interprets no
  ordered-field terms (`not_interprets_swappedStructure`), and the repaired predicate says nothing
  about it.
-/

public section

namespace GeneralizedEuler.Section2.OMinimalFieldTheoryExample

open FirstOrder FirstOrder.Language

universe z

set_option linter.style.haveILetI false

/-- Function symbols of the language of ordered fields. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | inv : Func 1
  | sub : Func 2
  | mul : Func 2

/-- The relation symbol of the language of ordered fields. -/
inductive Rel : ℕ → Type
  | le : Rel 2

/-- The language of ordered fields: `0`, `1`, `x⁻¹`, `x - y`, `x * y` and `≤`. -/
abbrev orderedFieldLanguage : Language.{0, 0} := ⟨Func, Rel⟩

/-- The order symbol is the only binary relation symbol. -/
theorem rel_eq_le (r : orderedFieldLanguage.Relations 2) : r = Rel.le := by
  cases r
  rfl

/-- The usual interpretation of the symbols in a field with a linear order. -/
abbrev standardStructure (K : Type*) [Field K] [LinearOrder K] :
    orderedFieldLanguage.Structure K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .sub, x => x 0 - x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .le, x => x 0 ≤ x 1

/-- The terms naming the ordered-field operations: the symbols themselves. -/
def terms : OrderedFieldTerms orderedFieldLanguage where
  zero := .func Func.zero Fin.elim0
  sub := .func Func.sub .var
  mul := .func Func.mul .var
  inv := .func Func.inv .var
  one := .func Func.one Fin.elim0
  le := Rel.le

/-- In the usual interpretation, `terms` names the field operations and the order. -/
theorem interprets_standardStructure (K : Type*) [Field K] [LinearOrder K] :
    letI := standardStructure K
    InterpretsOrderedFieldTerms (A := K) terms := by
  letI := standardStructure K
  exact
    { zero := rfl
      sub := fun _ => rfl
      mul := fun _ => rfl
      inv := fun _ => rfl
      one := rfl
      le := fun _ => Iff.rfl }

/-- The complete theory of the real field in the language of ordered fields. -/
noncomputable def realTheory : orderedFieldLanguage.Theory :=
  letI := standardStructure ℝ
  orderedFieldLanguage.completeTheory ℝ

/-- `ℝ` with the usual interpretation is a model of `realTheory`, and its field operations and
order are those named by `terms`. -/
theorem real_model :
    letI := standardStructure ℝ
    ℝ ⊨ realTheory ∧ InterpretsOrderedFieldTerms (A := ℝ) terms := by
  letI := standardStructure ℝ
  exact ⟨(inferInstance : ℝ ⊨ orderedFieldLanguage.completeTheory ℝ),
    interprets_standardStructure ℝ⟩

/-- **Literature input (Tarski).** The theory of the real field is o-minimal: in every model of
`realTheory` whose order symbol is interpreted by a linear order, every set definable with
parameters is a finite union of points and open intervals. By Tarski, `realTheory` is the theory
of real closed fields, and quantifier elimination for real closed fields gives o-minimality; see
D. Marker, *Model Theory: An Introduction*, §3.3, or L. van den Dries, *Tame Topology and
O-minimal Structures*. This is a hypothesis here, not a theorem: it is not in Mathlib. -/
def RealFieldTheoryIsOMinimal : Prop :=
  ∀ (M : Type z) [LinearOrder M] [orderedFieldLanguage.Structure M] [M ⊨ realTheory],
    (∀ x : Fin 2 → M,
      Structure.RelMap (L := orderedFieldLanguage) Rel.le x ↔ x 0 ≤ x 1) →
      IsOMinimal (K := M) orderedFieldLanguage

/-- Tarski's theorem implies the repaired predicate for the theory of the real field. -/
theorem isOMinimalFieldTheory_realTheory (tarski : RealFieldTheoryIsOMinimal.{z}) :
    IsOMinimalFieldTheory.{0, 0, z} realTheory := by
  unfold IsOMinimalFieldTheory
  intro A _ _ _ _ _ F hF
  refine tarski A fun x => ?_
  have hle := hF.le x
  rwa [rel_eq_le F.le] at hle

/-- Under Tarski's theorem, the hypothesis `IsOMinimalFieldTheory` of the main theorems holds for a
theory that has a model whose operations and order are named by ordered-field terms. -/
theorem isOMinimalFieldTheory_with_model (tarski : RealFieldTheoryIsOMinimal.{0}) :
    IsOMinimalFieldTheory.{0, 0, 0} realTheory ∧
      ∃ (A : Type) (_ : Field A) (_ : LinearOrder A) (_ : IsStrictOrderedRing A)
        (_ : orderedFieldLanguage.Structure A),
        A ⊨ realTheory ∧ InterpretsOrderedFieldTerms (A := A) terms :=
  ⟨isOMinimalFieldTheory_realTheory tarski,
    ℝ, inferInstance, inferInstance, inferInstance, standardStructure ℝ, real_model⟩

/-! ### The counterexample to the old predicate -/

/-- The integers as a subset of `ℝ`. -/
def IsInt (x : ℝ) : Prop := ∃ n : ℤ, (n : ℝ) = x

theorem isInt_neg {x : ℝ} (h : IsInt x) : IsInt (-x) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨-n, by push_cast; rfl⟩

open Classical in
/-- `n ↦ -n` on the integers, the identity elsewhere. -/
noncomputable def swapFun (x : ℝ) : ℝ := if IsInt x then -x else x

theorem swapFun_involutive : Function.Involutive swapFun := by
  intro x
  by_cases h : IsInt x
  · simp [swapFun, h, isInt_neg h]
  · simp [swapFun, h]

/-- The swap `n ↔ -n` of the positive and negative integers, as a bijection of `ℝ`. -/
noncomputable def swap : ℝ ≃ ℝ := swapFun_involutive.toPerm

/-- The structure of `ℝ` transported along `swap`. -/
noncomputable abbrev swappedStructure : orderedFieldLanguage.Structure ℝ :=
  letI := standardStructure ℝ
  swap.inducedStructure

/-- The transported structure is still a model of `realTheory`, on the same ordered field `ℝ`. -/
theorem swapped_model :
    letI := swappedStructure
    ℝ ⊨ realTheory := by
  letI := standardStructure ℝ
  exact @StrongHomClass.theory_model orderedFieldLanguage ℝ ℝ _ swap.inducedStructure
    realTheory _ _ _ swap.inducedStructureEquiv
    (inferInstance : ℝ ⊨ orderedFieldLanguage.completeTheory ℝ)

/-- In the transported structure the order symbol holds of `(-1, 0)` only if `1 ≤ 0`. -/
theorem swapped_relMap_iff :
    letI := swappedStructure
    Structure.RelMap (L := orderedFieldLanguage) Rel.le ![(-1 : ℝ), 0] ↔ (1 : ℝ) ≤ 0 := by
  have h₁ : swapFun (-1) = 1 := by
    have : IsInt (-1) := ⟨-1, by push_cast; rfl⟩
    simp [swapFun, this]
  have h₀ : swapFun 0 = 0 := by simp [swapFun]
  change swapFun (-1) ≤ swapFun 0 ↔ _
  rw [h₁, h₀]

/-- The transported structure interprets no ordered-field terms on the ordered field `ℝ`: its order
symbol is not the order of `ℝ`. So `IsOMinimalFieldTheory realTheory` does not ask anything of it,
whereas the predicate before dc3239d asked it to be o-minimal. -/
theorem not_interprets_swappedStructure (F : OrderedFieldTerms orderedFieldLanguage) :
    letI := swappedStructure
    ¬ InterpretsOrderedFieldTerms (A := ℝ) F := by
  letI := swappedStructure
  intro hF
  have h := hF.le ![(-1 : ℝ), 0]
  rw [rel_eq_le F.le, swapped_relMap_iff] at h
  norm_num at h

end GeneralizedEuler.Section2.OMinimalFieldTheoryExample
