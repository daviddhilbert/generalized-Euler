module

public import Section2.GeneratedSubstructure
public import Section2.ValuedFieldFormulas
public import Section2.ResidueOrder
public import Section2.ConvexLanguage
public import Mathlib.Topology.Order.Basic

/-! Definition 2.7: the axioms (Ax. 1)–(Ax. 10) of the theory TCVF of
T-convex valued fields, stated for an arbitrary two-sorted structure in
the language of §2.2.

The carriers of the two sorts carry their own field, order, and group
structures, and the first group of clauses says that the sorted symbols
are interpreted by these operations. The valuation ring of (Ax. 5) is a
given valuation subring, and (Ax. 5) identifies it with the ring defined
from `rv`, `≤` and `K`. The residue field of (Ax. 6) is identified with
the `K`-sort through an embedding into `RV₀`, together with the
`T`-structure that the `K`-sort carries. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z

section Arguments

variable {X : TCsort → Type z}

/-- A single argument of sort RV. -/
@[expose] def oneRV (t : X .rv) : SortedArgs X [.rv] :=
  Fin.cases t (fun i => i.elim0)

/-- Two arguments of sort RV. -/
@[expose] def twoRV (s t : X .rv) : SortedArgs X [.rv, .rv] :=
  Fin.cases s (Fin.cases t (fun i => i.elim0))

@[simp] theorem oneRV_zero (t : X .rv) : oneRV t 0 = t := rfl

@[simp] theorem twoRV_zero (s t : X .rv) : twoRV s t 0 = s := rfl

@[simp] theorem twoRV_one (s t : X .rv) : twoRV s t 1 = t := rfl

theorem oneRV_eta (a : SortedArgs X [.rv]) : oneRV (a 0) = a := by
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  rfl

theorem twoRV_eta (a : SortedArgs X [.rv, .rv]) : twoRV (a 0) (a 1) = a := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) i
  · rfl
  · rfl

end Arguments

variable {L : Language.{u, v}} {E : Type w} {X : TCsort → Type z}

/-- The unary predicate `K^×` of the RV sort. -/
@[expose] def SortedStructure.IsResidueUnit (M : SortedStructure L E X) (t : X .rv) : Prop :=
  M.relMap .residueNonzero (oneRV t)

/-- The symbol `P_λ : RV₀ → RV₀`. -/
@[expose] def SortedStructure.rvPower (M : SortedStructure L E X) (e : E) (t : X .rv) : X .rv :=
  M.funMap (.power e) (oneRV t)

theorem SortedStructure.funMap_power (M : SortedStructure L E X) (e : E)
    (a : SortedArgs X [.rv]) : M.funMap (.power e) a = M.rvPower e (a 0) := by
  rw [SortedStructure.rvPower, oneRV_eta]

theorem SortedStructure.relMap_residueNonzero (M : SortedStructure L E X)
    (a : SortedArgs X [.rv]) : M.relMap .residueNonzero a ↔ M.IsResidueUnit (a 0) := by
  rw [SortedStructure.IsResidueUnit, oneRV_eta]

variable [Field E] [LinearOrder E]
  [Field (X .vf)] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)] [L.Structure (X .vf)]
  [CommGroupWithZero (X .rv)] [LinearOrder (X .rv)]

set_option linter.style.haveILetI false in
/-- Definition 2.7. The axioms of the theory TCVF of *T-convex valued
fields* in the language `L_T^RV`, for a two-sorted structure `M` whose
field sort is an ordered field with an `L_T`-structure and whose RV sort
is an ordered commutative group with zero, and a valuation subring `O` of
the field sort. The `K`-sort of the paper is the subset `K^× ∪ {0}` of
`RV₀`; the clause `residueSort` records that it is a model of `T` and, as
a field, the residue field of `(VF, O)`. -/
structure TCVFAxioms (T : L.Theory) (F : OrderedFieldTerms L) (graph : E → L.Formula (Fin 2))
    (M : SortedStructure L E X) (O : ValuationSubring (X .vf)) : Prop where
  /-- The sort `VF` uses the language `L_T`: its function symbols. -/
  funMap_vf : ∀ {n} (f : L.Functions n) (a : SortedArgs X (List.replicate n .vf)),
    M.funMap (.vf f) a = Structure.funMap f (homogeneousArgs a)
  /-- The sort `VF` uses the language `L_T`: its relation symbols. -/
  relMap_vf : ∀ {n} (r : L.Relations n) (a : SortedArgs X (List.replicate n .vf)),
    M.relMap (.vf r) a ↔ Structure.RelMap r (homogeneousArgs a)
  /-- The constant symbol `0` of the RV sort, the middle element of `RV₀`. -/
  funMap_rvZero : ∀ a : SortedArgs X [], M.funMap .rvZero a = 0
  /-- The constant symbol `1` of the group `RV`. -/
  funMap_rvOne : ∀ a : SortedArgs X [], M.funMap .rvOne a = 1
  /-- The multiplication `×` of the group `RV`, augmented by `t × 0 = 0 × t = 0`. -/
  funMap_rvMul : ∀ s t : X .rv, M.funMap .rvMul (twoRV s t) = s * t
  /-- The inversion `⁻¹` of the group `RV`, augmented by `0⁻¹ = 0`. -/
  funMap_rvInv : ∀ t : X .rv, M.funMap .rvInv (oneRV t) = t⁻¹
  /-- The binary relation symbol `≤` in the RV sort. -/
  relMap_rvLE : ∀ s t : X .rv, M.relMap .rvLE (twoRV s t) ↔ s ≤ t
  /-- (Ax. 1) The `L_T`-reduct of the `VF`-sort is a model of `T`; its
  ordered field operations are those named by the terms `F`. -/
  orderedTerms : InterpretsOrderedFieldTerms (A := X .vf) F
  /-- (Ax. 1) The `L_T`-reduct of the `VF`-sort is a model of `T`. -/
  fieldModel : X .vf ⊨ T
  /-- (Ax. 2) The map `rv : VF^× → RV` is a group homomorphism. -/
  rv_mul : ∀ x y : X .vf, M.rvMap (x * y) = M.rvMap x * M.rvMap y
  /-- (Ax. 2) The map `rv` is augmented by `rv(0) = 0`, and only `0` goes to `0`. -/
  rv_eq_zero : ∀ x : X .vf, M.rvMap x = 0 ↔ x = 0
  /-- (Ax. 2) The map `rv : VF^× → RV` is surjective. -/
  rv_surjective : Function.Surjective M.rvMap
  /-- (Ax. 3) `≤` is a total ordering on `RV₀` such that, for all
  `t, t' ∈ RV₀`, `t < t'` if and only if `rv⁻¹(t) < rv⁻¹(t')`. -/
  rv_lt : ∀ s t : X .rv, s < t ↔ ∀ x y : X .vf, M.rvMap x = s → M.rvMap y = t → x < y
  /-- (Ax. 4) The set `K^×` is a subgroup of `RV`: it contains `1`. -/
  unit_one : M.IsResidueUnit 1
  /-- (Ax. 4) The set `K^×` is closed under multiplication. -/
  unit_mul : ∀ s t : X .rv, M.IsResidueUnit s → M.IsResidueUnit t → M.IsResidueUnit (s * t)
  /-- (Ax. 4) The set `K^×` is closed under inversion. -/
  unit_inv : ∀ t : X .rv, M.IsResidueUnit t → M.IsResidueUnit t⁻¹
  /-- (Ax. 4) The set `K^×` lies in `RV = RV₀ ∖ {0}`. -/
  not_unit_zero : ¬M.IsResidueUnit 0
  /-- (Ax. 4) The subgroup `K^×` is *nontrivial*. -/
  unit_nontrivial : ∃ t : X .rv, M.IsResidueUnit t ∧ t ≠ 1
  /-- (Ax. 4) The set `K^+ = K^× ∩ RV^+` forms a convex subgroup of `RV^+`. -/
  unit_convex : ∀ s t u : X .rv, 0 < s → s ≤ t → t ≤ u →
    M.IsResidueUnit s → M.IsResidueUnit u → M.IsResidueUnit t
  /-- (Ax. 5) The composition `VF → RV₀ → RV₀^+ → Γ₀^+` is a valuation with
  valuation ring `O = rv⁻¹(RV°₀)`; here `RV°₀` consists of the `t` with
  `|t|` bounded by an element of `K^+`. -/
  mem_ring : ∀ x : X .vf, x ∈ O ↔
    ∃ y : X .vf, M.IsResidueUnit (M.rvMap y) ∧ M.rvMap |x| ≤ M.rvMap |y|
  /-- (Ax. 5) The valuation is nontrivial. -/
  nontrivial : O.valuation.IsNontrivial
  /-- (Ax. 7) (`T`-convexity) Let `f : VF → VF` be a continuous function defined
  by a parameter-free `L_T`-formula. Then `f(O) ⊆ O`. The definition of
  T-convexity includes order convexity of `O`. -/
  tConvex : letI := Preorder.topology (X .vf); IsTConvex L O
  /-- (Ax. 6), (Ax. 8) and the last clause of (Ax. 10). The `K`-sort is a
  model of `T` and, as a field, is the residue field of `(VF, O)`: an
  embedding `ι` of the residue field onto `K` with `ι(res a) = rv(a)` for
  units `a`, a `T`-structure `S` on the residue field whose ordered field
  operations are the residue-field operations and the order of `RV`, and
  whose functions are the residue-field functions of `M`, extended by `0`
  off `K`. (Ax. 8): if a parameter-free `L_T`-formula defines a continuous
  function `f` on `VF^m`, it also defines a continuous function `f̄` on
  `K^m` and `res(f(a)) = f̄(res(a))` for `a ∈ O^m`. (Ax. 10): on `K^+`,
  `P_λ` agrees with the corresponding power of the residue-field
  `T`-structure. -/
  residueSort : ∃ (S : L.Structure (Residue O)) (ι : Residue O ↪ X .rv),
    letI := S
    letI := residueLinearOrder O (letI := Preorder.topology (X .vf); tConvex.isOrderConvex)
    letI := Preorder.topology (X .vf)
    letI := Preorder.topology (Residue O)
    ι 0 = 0 ∧
    (∀ t : X .rv, M.IsResidueUnit t ↔ t ∈ Set.range ι ∧ t ≠ 0) ∧
    (∀ x : O, IsLocalRing.residue O x ≠ 0 → ι (IsLocalRing.residue O x) = M.rvMap x) ∧
    Residue O ⊨ T ∧
    InterpretsOrderedFieldTerms (A := Residue O) F ∧
    (∀ r s : Residue O, Structure.RelMap F.le ![r, s] ↔ ι r ≤ ι s) ∧
    (∀ {n} (f : L.Functions n) (a : SortedArgs X (List.replicate n .rv)) (r : Fin n → Residue O),
      homogeneousArgs a = ι ∘ r → M.funMap (.residue f) a = ι (Structure.funMap f r)) ∧
    (∀ {n} (f : L.Functions n) (a : SortedArgs X (List.replicate n .rv)),
      (∃ i, homogeneousArgs a i ∉ Set.range ι) → M.funMap (.residue f) a = 0) ∧
    MatchesContinuousFunctions L O ∧
    (∀ (e : E) (r s : Residue O), 0 < ι r → (graph e).Realize ![r, s] →
      M.rvPower e (ι r) = ι s)
  /-- (Ax. 9) `P_λ(rv(x)) = rv(x^λ)` for `x > 0`, where `x^λ` is the fixed
  field power, defined by the formula `graph λ`. -/
  power_pos : ∀ (e : E) (x y : X .vf), 0 < x → (graph e).Realize ![x, y] →
    M.rvPower e (M.rvMap x) = M.rvMap y
  /-- (Ax. 9) `P_λ(t) = 0` for `t ≤ 0`. -/
  power_nonpos : ∀ (e : E) (t : X .rv), t ≤ 0 → M.rvPower e t = 0
  /-- (Ax. 10) On `RV^+` the `P_λ` take positive values. -/
  power_pos_of_pos : ∀ (e : E) (t : X .rv), 0 < t → 0 < M.rvPower e t
  /-- (Ax. 10) `P_0(t) = 1` for `t > 0`. -/
  power_zero : ∀ t : X .rv, 0 < t → M.rvPower 0 t = 1
  /-- (Ax. 10) `P_1(t) = t` for `t > 0`. -/
  power_one : ∀ t : X .rv, 0 < t → M.rvPower 1 t = t
  /-- (Ax. 10) `P_λ(st) = P_λ(s) P_λ(t)` for `s, t > 0`. -/
  power_mul : ∀ (e : E) (s t : X .rv), 0 < s → 0 < t →
    M.rvPower e (s * t) = M.rvPower e s * M.rvPower e t
  /-- (Ax. 10) `P_{λ+μ}(t) = P_λ(t) P_μ(t)` for `t > 0`. -/
  power_add : ∀ (e d : E) (t : X .rv), 0 < t →
    M.rvPower (e + d) t = M.rvPower e t * M.rvPower d t
  /-- (Ax. 10) `P_{λμ}(t) = P_λ(P_μ(t))` for `t > 0`. -/
  power_comp : ∀ (e d : E) (t : X .rv), 0 < t →
    M.rvPower (e * d) t = M.rvPower e (M.rvPower d t)
  /-- (Ax. 10) For `λ > 0`, `P_λ` preserves strict order on `RV^+`. -/
  power_strictMono : ∀ e : E, 0 < e → StrictMonoOn (M.rvPower e) (Set.Ioi 0)

end GeneralizedEuler.Section2
