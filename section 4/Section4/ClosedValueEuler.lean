module

public import Section4.ClosedValueRegions
public import Section4.DefinableValueFrames
public import Section4.ValueDescent
public import Mathlib.Order.Filter.AtTopBot.Basic
import all Section4.ClosedValueRegions
import all Section4.LinearSignTransfer

/-! For bounded closed polyhedra every nonempty fiber of a coordinate
projection is a closed interval. Ordinary Euler integration then gives
weight one to each nonempty bounded closed polyhedron. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4.Polyhedral

open FirstOrder Set Filter ValueObject
open scoped Filter

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  {J : Language} [J.Structure V]

/-- The ordinary Euler characteristic and its projection formula in an
o-minimal structure, as in van den Dries, *Tame Topology*, Chapter 4.
Only the closed interval case of the projection formula is needed here. -/
structure ClosedIntervalEulerData (J : Language) [J.Structure V] where
  measure : PieceMeasure J (Set.univ : Set V) ℤ
  interval : ∀ a b, a ≤ b → ∀ (hd : (Set.univ : Set V).Definable J {x : Fin 1 → V | x 0 ∈ Icc a b}),
    measure.weight _ hd = 1
  projection : ∀ {n} (D : Set (Fin (n+1) → V)) (hd : (Set.univ : Set V).Definable J D)
    (P : Set (Fin n → V)) (hp : (Set.univ : Set V).Definable J P),
    (∀ x ∈ P, ∃ a b : V, a ≤ b ∧ {y | Fin.cons y x ∈ D} = Icc a b) →
    (∀ x ∉ P, {y | Fin.cons y x ∈ D} = ∅) →
    measure.weight D hd = measure.weight P hp

variable (arithmetic : ValueLanguage (J := J) (⊤ : Submodule F V))
  (order : (Set.univ : Set V).Definable J {x : Fin 2 → V | x 0 ≤ x 1})

include arithmetic order in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V] in
theorem ClosedValueRegion.definable {n} (P : ClosedValueRegion F V n) :
    (Set.univ : Set V).Definable J P.carrier := by
  have test (i : Fin P.count) : (Set.univ : Set V).Definable J {x : Fin n → V | linearTest (P.row i) x ≤ P.bound i} := by
    let f (x : Fin n → V) : Fin 2 → V := ![linearTest (P.row i) x, P.bound i]
    have hf : (Set.univ : Set V).DefinableMap J f := by
      intro j
      fin_cases j
      · exact arithmetic.row (P.row i)
      · exact J.definableFun_const _ (Set.mem_univ _)
    exact order.preimage_map hf
  have eq : P.carrier = ⋂ i, {x : Fin n → V | linearTest (P.row i) x ≤ P.bound i} := by
    ext x
    simp [P.mem_carrier]
  exact eq ▸ Set.definable_iInter_of_finite test

variable [NoMinOrder V] [NoMaxOrder V] (Euler : ClosedIntervalEulerData (V := V) J)

include arithmetic order in
theorem ClosedValueRegion.geometric_of_nonempty {n} (P : ClosedValueRegion F V n)
    (bounded : ValueTupleBounded P.carrier) (nonempty : P.carrier.Nonempty) :
    Euler.measure.weight P.carrier (P.definable arithmetic order) = 1 := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty
    have eq : P.carrier = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    convert Euler.measure.one using 2
  | succ n ih =>
    obtain ⟨Q, eq⟩ := P.exists_projection
    have inImage (x : Fin n → V) : x ∈ Q.carrier ↔ (P.fiber x).Nonempty := by
      rw [eq]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t 0, ?_⟩
        change Fin.cons (t 0) (Fin.tail t) ∈ P.carrier
        simpa only [Fin.cons_self_tail] using ht
      · rintro ⟨y, hy⟩
        exact ⟨Fin.cons y x, hy, by ext i; simp⟩
    rw [Euler.projection P.carrier (P.definable arithmetic order) Q.carrier (Q.definable arithmetic order)
      (fun x hx => P.fiber_interval x bounded ((inImage x).mp hx))
      (fun x hx => (not_nonempty_iff_eq_empty.mp (mt (inImage x).mpr hx) : P.fiber x = ∅))]
    apply ih Q
    · rw [eq]
      exact bounded.image_reindex Fin.succ
    · rw [eq]
      exact nonempty.image _

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
theorem ClosedValueRegion.geometric_of_empty {n} (P : ClosedValueRegion F V n)
    (hd : (Set.univ : Set V).Definable J P.carrier) (empty : P.carrier = ∅) :
    Euler.measure.weight P.carrier hd = 0 := by
  convert Euler.measure.empty n using 2

end GeneralizedEuler.Section4.Polyhedral
