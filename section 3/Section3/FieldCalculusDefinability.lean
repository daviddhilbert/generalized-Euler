module

public import Section3.PiecewiseOrderCalculus
public import Section3.DefinableBoundary
public import Section2.CanonicalRecovery
import all Section2.RecoveredValuedField
import all Section2.ContinuousDefinitions
import all Section2.ValuedFieldFormulas
import all Section3.DefinableBoundary

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u v w

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] {E : Type w} (power : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO power

/-- The quoted sorted graph of a field function gives a definable
function in the one-sorted valued field, with VF representatives
used for its named RV parameters. -/
theorem field_definableFun_of_sorted_graph {I : QuotientInterpretation (convexLanguage L) L E}
    {P J : Type v} {n : ℕ} (names : P → K) (labels : J → RV0 O) (f : (Fin n → K) → K)
    (φ : SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) J))
    (defφ : ∀ a y, φ.realize M (graphAssignment O (Sum.elim names a) labels y) ↔ y = f a) :
    letI := convexStructure O L
    ∀ (R : RealizesQuotientInterpretation I (A := K) M), (∀ x, R.rep .vf x = x) →
      (univ : Set K).DefinableFun (convexLanguage L) f := by
  letI := convexStructure O L
  intro R idVF
  choose rep hrep using fun j => R.surjective .rv (labels j)
  let ren : TaggedVar (FunctionGraphVars (P ⊕ Fin n) J) → (univ : Set K) ⊕ Option (Fin n)
    | ⟨.vf,none⟩ => .inr none
    | ⟨.vf,some (.inl p)⟩ => .inl ⟨names p,mem_univ _⟩
    | ⟨.vf,some (.inr i)⟩ => .inr (some i)
    | ⟨.rv,j⟩ => .inl ⟨rep j,mem_univ _⟩
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨(I.translate φ).relabel ren,Set.ext fun a => ?_⟩
  rw [mem_ofPred_eq, Formula.realize_relabel, R.realize_translate]
  have same : R.assignment (Sum.elim Subtype.val a ∘ ren) =
      graphAssignment O (Sum.elim names (a ∘ some)) labels (a none) := by
    funext s j
    cases s with
    | vf =>
      rw [RealizesQuotientInterpretation.assignment_apply,idVF]
      rcases j with _ | (p | i) <;> rfl
    | rv =>
      rw [RealizesQuotientInterpretation.assignment_apply]
      exact hrep j
  rw [same,defφ]
  exact eq_comm

/-- Lift a valued-field formula to a block formula for the canonical
structure, keeping its field parameters as field names. -/
theorem blockDefinable_vf_of_valued {P : Set K} {n : ℕ} {D : Set (Fin n → K)}
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    letI := convexStructure O L
    P.Definable (convexLanguage L) D →
    let V : TCsort → Type u := fun s => match s with | .vf => P | .rv => PEmpty
    let names (s : TCsort) : V s → CanonicalSort O s := match s with
      | .vf => Subtype.val
      | .rv => PEmpty.elim
    BlockDefinable M names .vf D := by
  letI := convexStructure O L
  intro defD
  obtain ⟨φ,hφ⟩ := definable_iff_exists_formula_sum.mp defD
  let V : TCsort → Type u := fun s => match s with | .vf => P | .rv => PEmpty
  let base (s : TCsort) : V s → CanonicalSort O s := match s with
    | .vf => Subtype.val
    | .rv => PEmpty.elim
  let terms : (P ⊕ Fin n) ⊕ Fin 0 → SortedTerm L E (AddSortedBlock V .vf n) .vf :=
    Sum.elim (Sum.elim (fun p => .var (.inl p)) (fun i => .var (.inr ⟨i,⟨rfl⟩⟩))) Fin.elim0
  change BlockDefinable M base .vf D
  refine ⟨liftValuedFormula F.minusOne φ terms,fun x => ?_⟩
  have recovers := recoveredValuedStructure_canonical_eq O hO power F.minusOne hF.realize_minusOne
  have test := realize_liftValuedFormula M F.minusOne φ terms (appendSortedBlock base x)
  rw [recovers] at test
  refine test.trans ?_
  have eval : (fun i : P ⊕ Fin n => (terms (.inl i)).realize M (appendSortedBlock base x)) =
      Sum.elim Subtype.val x := funext fun j => by cases j <;> rfl
  rw [eval, Subsingleton.elim (fun i : Fin 0 => (terms (.inr i)).realize M (appendSortedBlock base x)) default]
  rw [hφ]
  exact Iff.rfl

omit [L.Structure (Residue O)] [IsStrictOrderedRing K] in
/-- Valuation smaller than one is a definable test on any definable
field function, in the language of the convex pair. -/
theorem definable_valuation_lt_one {P : Set K} {I : Type*} {g : (I → K) → K}
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    letI := convexStructure O L
    P.DefinableFun (convexLanguage L) g →
    P.Definable (convexLanguage L) {x | O.valuation (g x) < 1} := by
  letI := convexStructure O L
  intro dg
  let T : FieldTerms (convexLanguage L) := F.valued.toFieldTerms
  have hT := (hF.valued O).toInterpretsFieldTerms
  let a : (convexLanguage L).Term (Fin 1) := .var 0
  have d : P.Definable (convexLanguage L) {x : Fin 1 → K | O.valuation (x 0) < 1} := by
    apply Set.Definable.mono (B := P) _ (empty_subset P)
    apply empty_definable_iff.mpr
    refine ⟨(a.equal (zeroTerm T)) ⊔ (valuationRingFormula (invTerm T a)).not,Set.ext fun x => ?_⟩
    change O.valuation (x 0) < 1 ↔
      ((a.equal (zeroTerm T)) ⊔ (valuationRingFormula (invTerm T a)).not).Realize x
    rw [Formula.realize_sup, Formula.realize_not, Formula.realize_equal,
      realize_valuationRingFormula, realize_zeroTerm O hT]
    change O.valuation (x 0) < 1 ↔ x 0 = 0 ∨ (invTerm T a).realize x ∉ O
    rw [invTerm, Term.realize_subst,hT.inv]
    change O.valuation (x 0) < 1 ↔ x 0 = 0 ∨ (x 0)⁻¹ ∉ O
    rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]
  exact d.preimage_map (fun _ => dg)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure (Residue O)] in
theorem definableMap_field_update {n : ℕ} (a : Fin n → K) (i : Fin n) :
    (univ : Set K).DefinableMap L (fun x : Fin 1 → K => Function.update a i (x 0)) := by
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact DefinableFun.proj L
  · simp only [Function.update_of_ne h]
    exact L.definableFun_const _ (mem_univ (a j))

section UnaryBranches

variable [TopologicalSpace K] [OrderTopology K]

/-- The unary convex decomposition in the valued-field language,
as supplied by weak o-minimality. -/
def HasValuedUnaryConvexity (L : Language) [L.Structure K] (O : ValuationSubring K) : Prop :=
  letI := convexStructure O L
  ∀ B : Set K, (univ : Set K).Definable₁ (convexLanguage L) B → FiniteConvexUnion B

omit [LinearOrder K] [IsStrictOrderedRing K] [L.Structure (Residue O)] [TopologicalSpace K] [OrderTopology K] in
private theorem pure_function_in_valued_language {g : (Fin 1 → K) → K}
    (defg : (univ : Set K).DefinableFun L g) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) g := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  exact Set.Definable.map_expansion defg LHom.sumInl

omit [L.Structure (Residue O)] in
/-- Decompose the agreement sets with the finitely many pure branches
into convex subsets of VF. Each end point of a resulting piece and
each pure singularity account for a possible failure of differentiability. -/
theorem finite_nondifferentiable_of_mixed_unary_branches
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
    (f : K → K) {J : Type*} [Finite J] (g : J → K → K)
    (defg : ∀ j, (univ : Set K).DefinableFun L (fun x : Fin 1 → K => g j (x 0)))
    (cover : ∀ x, ∃ j, g j x = f x) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) (fun x : Fin 1 → K => f (x 0)) →
    {x | ¬∃ d, HasOrderDerivativeAt f x d}.Finite := by
  letI := convexStructure O L
  intro df
  let A (j : J) := {x | f x = g j x}
  have defA (j : J) : (univ : Set K).Definable₁ (convexLanguage L) (A j) :=
    df.ofPred_eq (pure_function_in_valued_language O (defg j))
  choose m C conv eq using fun j => weak (A j) (defA j)
  let D (k : (j : J) × Fin (m j)) := C k.1 k.2
  have agree (k : (j : J) × Fin (m j)) : EqOn f (g k.1) (D k) := by
    intro x hx
    have sub : D k ⊆ A k.1 := (eq k.1).symm ▸ subset_iUnion (C k.1) k.2
    exact sub hx
  have all : (univ : Set K) ⊆ ⋃ k, D k := by
    intro x _
    obtain ⟨j,hj⟩ := cover x
    obtain ⟨k,h⟩ := mem_iUnion.mp ((eq j) ▸ (show x ∈ A j from hj.symm))
    exact mem_iUnion_of_mem ⟨j,k⟩ h
  simpa only [mem_univ,true_and] using finite_nondifferentiable_of_convex_branches D
    (fun k => g k.1) all (fun k => conv k.1 k.2) agree (fun k => (pure _ (defg k.1)).1)

omit [L.Structure (Residue O)] in
/-- A mixed unary map given by finitely many pure candidates cannot
have an infinitesimal value and a noninfinitesimal derivative on a
set with infinitely many residue labels. -/
theorem finite_residue_image_of_mixed_unary_branches
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
    (B : Set K) (inO : B ⊆ (O : Set K)) (f : K → K) {J : Type*} [Finite J] (g : J → K → K)
    (defg : ∀ j, (univ : Set K).DefinableFun L (fun x : Fin 1 → K => g j (x 0)))
    (cover : ∀ x ∈ B, ∃ j, g j x = f x)
    (small : ∀ x ∈ B, O.valuation (f x) < 1)
    (large : ∀ x ∈ B, ∀ d, HasOrderDerivativeAt f x d → 1 ≤ O.valuation d) :
    letI := convexStructure O L
    (univ : Set K).Definable₁ (convexLanguage L) B →
    (univ : Set K).DefinableFun (convexLanguage L) (fun x : Fin 1 → K => f (x 0)) →
    (IsLocalRing.residue O '' ((Subtype.val : O → K) ⁻¹' B)).Finite := by
  letI := convexStructure O L
  intro defB df
  let E := ⋃ j, {x : K | ¬∃ d, HasOrderDerivativeAt (g j) x d}
  let A (j : J) := {x ∈ B | f x = g j x ∧ ∃ d, HasOrderDerivativeAt (g j) x d}
  have defA (j : J) : (univ : Set K).Definable₁ (convexLanguage L) (A j) := by
    have eq := df.ofPred_eq (pure_function_in_valued_language O (defg j))
    have ex := definable_exists_orderPartial F.valued (hF.valued O)
      (fun a : Fin 1 → K => g j (a 0)) (pure_function_in_valued_language O (defg j)) 0
    change (univ : Set K).Definable (convexLanguage L) {x : Fin 1 → K | x 0 ∈ A j}
    convert defB.inter (eq.inter ex) using 1
    ext x
    simp only [A, mem_ofPred_eq,mem_inter_iff,Function.update_self]
  choose m C conv eq using fun j => weak (A j) (defA j)
  let toRes := IsLocalRing.residue O
  let tag (D : Set K) := toRes '' ((Subtype.val : O → K) ⁻¹' D)
  have finiteE : (tag E).Finite := by
    apply Set.Finite.image
    exact (finite_iUnion fun j => (pure _ (defg j)).1).preimage Subtype.val_injective.injOn
  have fin (j : J) (k : Fin (m j)) : (tag (C j k)).Finite := by
    have sub : C j k ⊆ A j := (eq j).symm ▸ subset_iUnion (C j) k
    exact finite_residue_image_on_pure_branch O pure f (g j) (conv j k)
      (fun x hx => inO (sub hx).1) (defg j) (fun _ hx => (sub hx).2.1)
      (fun x hx => small x (sub hx).1) (fun x hx => large x (sub hx).1)
      (fun _ hx => (sub hx).2.2)
  apply (finiteE.union (finite_iUnion fun j => finite_iUnion (fin j))).subset
  rintro _ ⟨x,hx,rfl⟩
  by_cases singular : (x : K) ∈ E
  · exact Or.inl ⟨x,singular,rfl⟩
  · obtain ⟨j,hj⟩ := cover _ hx
    have deriv : ∃ d, HasOrderDerivativeAt (g j) x.val d := by
      by_contra h
      exact singular (mem_iUnion_of_mem j h)
    obtain ⟨k,hk⟩ := mem_iUnion.mp ((eq j) ▸ (show x.val ∈ A j from ⟨hx,hj.symm,deriv⟩))
    exact Or.inr (mem_iUnion_of_mem j (mem_iUnion_of_mem k ⟨x,hk,rfl⟩))

end UnaryBranches

end GeneralizedEuler.Section3
