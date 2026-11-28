module

public import Section3.DiscParameters
public import Section3.CanonicalDiscParameters
public import Section5.ElementaryFieldChoice
public import Section5.LiftBoundaryDimension
public import Section5.NestedGeneratedBases
public import Section5.PositioningChartHypotheses
public import Section2.FieldReduct
public import Section2.SortedFormulaSubstitution
import all Section3.DiscParameters
import all Section3.AffineSlopes
import all Section2.RecoveredValuedField
import all Section5.PositioningChartHypotheses

/-! Remove finite-radius disc codes using elementary extensions of the
fixed base by their field representatives. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- Over a base whose field-generated extensions are elementary,
proper disc codes add no new definable field point. Both the centers
and representatives of the radii may range over entire discs. -/
theorem field_point_over_disc_codes_of_elementary [DenselyOrdered O.ValueGroup]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hK : μ < #K)
    (hL : #(Σ i, L.Functions i) ≤ μ) (hS : #(S.carrier .vf) ≤ μ)
    (exchange : ∀ (B : Set K) (a c : K), a ∈ Substructure.closure L (insert c B) →
      a ∉ Substructure.closure L B → c ∈ Substructure.closure L (insert a B))
    (elementary : ∀ k (p : fieldAssignment k Z),
      let B := (N).termGenerated (namedFieldAssignment S p)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val))
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (old : Fin n → K) (t : Fin n → RV0 O) (hr : ∀ i, unsignedValue O (t i) ≠ 0)
    (hrep : representsDiscTuple O closed D old t)
    {a : K} (defA : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 = a}) : a ∈ S.carrier .vf := by
  classical
  let B := vfReductOfSortedSubstructure O hO power S
  change a ∈ (B : Set K)
  rw [← Substructure.closure_eq B]
  have discSize (i : Fin n) : #((D i).points O) = #K := by
    rw [hrep i]
    exact card_finite_radius_disc O hO _ (hr i) _
  apply field_closure_of_all_center_choices hμ hK hL exchange _ discSize _ hS
  intro centers inside
  have rep : representsDiscTuple O closed D centers t := by
    intro i
    have hi := inside i
    rw [hrep i] at hi ⊢
    cases e : closed i <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at hi ⊢
    · exact (openDisc_change_center O hi).symm
    · exact (closedDisc_change_center O hi).symm
  let C := (S.carrier .vf) ∪ range centers
  have size : #C ≤ μ := (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hμ hS
    ((Cardinal.mk_lt_aleph0_iff.mpr (inferInstance : Finite (range centers))).le.trans hμ))
  let R (i : Fin n) := rv O ⁻¹' {t i}
  have radiusSize (i : Fin n) : #(R i) = #K := by
    obtain ⟨x,hx⟩ := rv_surjective O (t i)
    have nz : x ≠ 0 := fun h => hr i (by rw [← hx,h,map_zero,map_zero])
    change #(rv O ⁻¹' {t i}) = #K
    rw [← hx,rv_fiber_eq_openDisc O nz]
    exact card_openDisc O hO _ ((map_ne_zero O.valuation).mpr nz)
  apply field_closure_of_all_center_choices hμ hK hL exchange R radiusSize C size
  intro radii chosen
  let p : fieldAssignment (n+n) Z := fieldTupleAssignment (X := Z)
    (Sum.elim centers radii ∘ finSumFinEquiv.symm)
  let W := WithBase S.carrier (SumVariables (MixedVariables (n+n) Empty) (MixedVariables 1 Empty))
  let c (i : Fin n) := finSumFinEquiv (.inl i : Fin n ⊕ Fin n)
  let r (i : Fin n) := finSumFinEquiv (.inr i : Fin n ⊕ Fin n)
  obtain ⟨φ, truth⟩ := defA
  let replace : ∀ s, (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 1 Empty s) → SortedTerm L E W s
    | .vf => fun
      | .inl b => .var (.inl b)
      | .inr (.inl i) => .var (.inr (.inl (c i)))
      | .inr (.inr j) => .var (.inr (.inr j))
    | .rv => fun
      | .inl b => .var (.inl b)
      | .inr (.inl i) => .app .rv (Fin.cases (.var (.inr (.inl (r i)))) (fun j => j.elim0))
      | .inr (.inr j) => j.elim
  let relation (x : fieldAssignment (n+n) Z) (y : fieldAssignment 1 Z) :=
    φ.realize N (fun s => Sum.elim Subtype.val (Sum.elim
      (discAssignment O (fun i => x .vf (c i)) (fun i => rv O (x .vf (r i))) s) (y s)))
  have definable : DefinableRelation N S.carrier relation := by
    refine ⟨substituteSortedTerms replace φ,fun v => ?_⟩
    rw [realize_substituteSortedTerms]
    apply Iff.of_eq
    apply congrArg (φ.realize N)
    funext s i
    cases s <;> rcases i with b | (i | j)
    · rfl
    · rfl
    · rfl
    · rfl
    · let x := v .vf (.inl (r i))
      change rv O x = (N).funMap .rv (fun j => Fin.cases x (fun k => k.elim0) j)
      rw [SortedStructure.funMap_rv]
      exact (canonicalStructure_rvMap O hO power (L := L) x).symm
    · exact j.elim
  have eval (y : fieldAssignment 1 Z) : relation p y ↔ y .vf 0 = a := by
    have pc (i : Fin n) : p .vf (c i) = centers i := by
      change Sum.elim centers radii (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = centers i
      rw [Equiv.symm_apply_apply]
      rfl
    have pr (i : Fin n) : rv O (p .vf (r i)) = t i := by
      change rv O (Sum.elim centers radii (finSumFinEquiv.symm (finSumFinEquiv (.inr i)))) = t i
      rw [Equiv.symm_apply_apply]
      exact chosen i
    change φ.realize N (fun s => Sum.elim Subtype.val (Sum.elim
      (discAssignment O (fun i => p .vf (c i)) (fun i => rv O (p .vf (r i))) s) (y s))) ↔ _
    rw [funext pc,funext pr]
    exact (truth centers t rep y).symm
  obtain ⟨terms, hterms⟩ := field_term_witness_of_elementary definable p (elementary (n+n) p)
    ⟨fieldTupleAssignment (fun _ => a), (eval _).mpr rfl⟩
  have ea := (eval _).mp hterms
  let base := (N).termGenerated (namedFieldAssignment S p)
  have mem : a ∈ base.carrier .vf := ea ▸ ⟨terms 0,rfl⟩
  rw [vf_carrier_termGenerated_eq O hO power] at mem
  apply Substructure.closure_mono _ mem
  rintro _ ⟨i,rfl⟩
  rcases i with i | i
  · exact Or.inl (Or.inl i.property)
  · rcases h : finSumFinEquiv.symm i with j | j
    · refine Or.inl (Or.inr ⟨j,?_⟩)
      change centers j = Sum.elim centers radii (finSumFinEquiv.symm i)
      rw [h]
      rfl
    · refine Or.inr ⟨j,?_⟩
      change radii j = Sum.elim centers radii (finSumFinEquiv.symm i)
      rw [h]
      rfl

/-- Specialize a graph at a field input and remove its disc codes from
the definition of the unique output. -/
theorem field_graph_value_over_disc_codes [DenselyOrdered O.ValueGroup]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hK : μ < #K)
    (hL : #(Σ i, L.Functions i) ≤ μ) (hS : #(S.carrier .vf) ≤ μ)
    (exchange : ∀ (B : Set K) (a c : K), a ∈ Substructure.closure L (insert c B) →
      a ∉ Substructure.closure L B → c ∈ Substructure.closure L (insert a B))
    (elementary : ∀ k (p : fieldAssignment k Z),
      let B := (N).termGenerated (namedFieldAssignment S p)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val))
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (old : Fin n → K) (t : Fin n → RV0 O) (hr : ∀ i, unsignedValue O (t i) ≠ 0)
    (hrep : representsDiscTuple O closed D old t)
    {A : Set K} {f : K → K}
    (defGraph : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1})
    {x : K} (hx : x ∈ A) : f x ∈ Substructure.closure L (insert x (S.carrier .vf)) := by
  let p : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => x)
  let C := (N).termGenerated (namedFieldAssignment S p)
  let a := (N).termGeneratedAssignment (namedFieldAssignment S p) .vf (.inr 0)
  let oldName (s : TCsort) (b : S.carrier s) : C.carrier s :=
    (N).termGeneratedAssignment (namedFieldAssignment S p) s (.inl b)
  have names : range (namedFieldAssignment S p .vf) = insert x (S.carrier .vf) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl b => exact Or.inr b.property
      | inr i => exact Or.inl rfl
    · rintro (rfl | hy)
      · exact ⟨.inr 0,rfl⟩
      · exact ⟨.inl ⟨y,hy⟩,rfl⟩
  have field : C.carrier .vf = (Substructure.closure L (insert x (S.carrier .vf)) : Set K) := by
    rw [vf_carrier_termGenerated_eq O hO power,names]
  change f x ∈ (Substructure.closure L (insert x (S.carrier .vf)) : Set K)
  rw [← field]
  have size : #(C.carrier .vf) ≤ μ := by
    rw [field]
    exact card_fieldClosure_le hμ hL _ (Cardinal.mk_insert_le.trans
      (Cardinal.add_le_of_le hμ hS (one_le_aleph0.trans hμ)))
  have elem : ∀ k (q : fieldAssignment k Z),
      let B := (N).termGenerated (namedFieldAssignment C q)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val) := by
    intro k q
    change let B := (N).termGenerated (namedTuple ((N).termGenerated (namedTuple S p)) q)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val)
    let w : fieldAssignment (1+k) Z := fieldTupleAssignment (Sum.elim (p .vf) (q .vf) ∘ finSumFinEquiv.symm)
    let toField : ∀ s, WithBase S.carrier (SumVariables (MixedVariables 1 Empty) (MixedVariables k Empty)) s →
        WithBase S.carrier (MixedVariables (1+k) Empty) s
      | .vf => Sum.map id finSumFinEquiv
      | .rv => Sum.elim Sum.inl (Sum.elim Empty.elim Empty.elim)
    let fromField : ∀ s, WithBase S.carrier (MixedVariables (1+k) Empty) s →
        WithBase S.carrier (SumVariables (MixedVariables 1 Empty) (MixedVariables k Empty)) s
      | .vf => Sum.map id finSumFinEquiv.symm
      | .rv => Sum.elim Sum.inl Empty.elim
    have same : (N).termGenerated (namedTuple S (appendAssignments p q)) =
        (N).termGenerated (namedTuple S w) := by
      apply termGenerated_eq_of_generator_relabel _ _ toField fromField
      · intro s i
        cases s with
        | vf =>
          rcases i with b | j
          · rfl
          · change Sum.elim (p .vf) (q .vf) j =
              Sum.elim (p .vf) (q .vf) (finSumFinEquiv.symm (finSumFinEquiv j))
            rw [Equiv.symm_apply_apply]
        | rv => rcases i with b | (j | j); exacts [rfl,j.elim,j.elim]
      · intro s i
        cases s with
        | vf => cases i <;> rfl
        | rv => cases i with | inl b => rfl | inr j => exact j.elim
    rw [generated_base_append S p q,same]
    dsimp only
    intro W φ v
    exact elementary (1+k) w φ v
  apply field_point_over_disc_codes_of_elementary C hμ hK hL size exchange elem closed D old t hr hrep
  obtain ⟨φ,truth⟩ := defGraph
  let relabel : ∀ s, (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 2 Empty s) →
      (C.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 1 Empty s)
    | .vf => fun
      | .inl b => .inl (oldName .vf b)
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr j) => Fin.cases (.inl a) (fun _ => .inr (.inr 0)) j
    | .rv => fun
      | .inl b => .inl (oldName .rv b)
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr j) => j.elim
  refine ⟨φ.relabel relabel,fun c r rep y => ?_⟩
  rw [SortedFormula.realize_relabel]
  let w : fieldAssignment 2 Z := fieldTupleAssignment (Fin.cases x (fun _ => y .vf 0))
  have eval : (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c r s) (y s)) ∘ relabel s) =
      fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c r s) (w s)) := by
    funext s i
    cases s with
    | vf =>
      rcases i with b | (j | j)
      · rfl
      · rfl
      · exact Fin.cases rfl (fun _ => rfl) j
    | rv =>
      rcases i with b | (j | j)
      · rfl
      · rfl
      · exact j.elim
  rw [eval, ← truth c r rep w]
  exact ⟨fun he => ⟨hx,he.symm⟩,fun he => he.2.symm⟩

/-- A unary graph gives a uniquely definable point over the previous
names and the input. Closure for proper disc codes therefore gives a
term using just the field names and the input. -/
theorem field_graph_value_of_disc_parameter_closure
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (closure : ∀ x a : K,
      definableWithDiscParameters (L := L) O hO power
        (fun | .vf => insert x (S.carrier .vf) | .rv => S.carrier .rv) closed D
        {w : fieldAssignment 1 Z | w .vf 0 = a} →
      a ∈ Substructure.closure L (insert x (S.carrier .vf)))
    {A : Set K} {f : K → K}
    (defGraph : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1})
    {x : K} (hx : x ∈ A) : f x ∈ Substructure.closure L (insert x (S.carrier .vf)) := by
  apply closure
  obtain ⟨φ,truth⟩ := defGraph
  let P : ∀ s, Set (Z s) := fun | .vf => insert x (S.carrier .vf) | .rv => S.carrier .rv
  let lift : ∀ s, (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 2 Empty s) →
      (P s : Type u) ⊕ (Fin n ⊕ MixedVariables 1 Empty s)
    | .vf => fun
      | .inl b => .inl ⟨b.val,Or.inr b.property⟩
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr j) => Fin.cases (.inl ⟨x,Or.inl rfl⟩) (fun _ => .inr (.inr 0)) j
    | .rv => fun
      | .inl b => .inl b
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr j) => j.elim
  refine ⟨φ.relabel lift,fun c t rep y => ?_⟩
  rw [SortedFormula.realize_relabel]
  let w : fieldAssignment 2 Z := fieldTupleAssignment (Fin.cases x (fun _ => y .vf 0))
  have eval : (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (y s)) ∘ lift s) =
      fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s)) := by
    funext s i
    cases s with
    | vf => rcases i with b | (j | j); exacts [rfl,rfl,Fin.cases rfl (fun _ => rfl) j]
    | rv => rcases i with b | (j | j); exacts [rfl,rfl,j.elim]
  rw [eval, ← truth c t rep w]
  exact ⟨fun he => ⟨hx,he.symm⟩,fun he => he.2.symm⟩

/-- A pure term at one point of an atom gives a pure term on the whole
atom, since equality with the function is a test over the same names. -/
theorem field_term_on_atom_over_disc_codes_of_pointwise
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    {A : Set K} {f : K → K}
    (pointwise : ∀ x ∈ A, f x ∈ Substructure.closure L (insert x (S.carrier .vf)))
    (atom : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} A)
    (defGraph : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1}) :
    ∃ τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit),
      EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) f A := by
  classical
  obtain ⟨x,hx⟩ := atom.nonempty
  have mem := pointwise x hx
  obtain ⟨τ,ev⟩ := Substructure.mem_closure_iff_exists_term.mp mem
  let name (b : (insert x (S.carrier .vf) : Set K)) : (S.carrier .vf : Type u) ⊕ Unit :=
    if h : b.val ∈ S.carrier .vf then .inl ⟨b.val,h⟩ else .inr ()
  let rule := τ.relabel name
  let F (y : K) := rule.realize (Sum.elim Subtype.val (fun _ => y))
  have atX : F x = f x := by
    change (τ.relabel name).realize _ = _
    rw [Term.realize_relabel]
    convert ev using 2
    funext b
    by_cases h : b.val ∈ S.carrier .vf
    · simp [name,h]
    · have eq : b.val = x := (mem_insert_iff.mp b.property).resolve_right h
      change Sum.elim Subtype.val (fun _ : Unit => x)
        (if h' : b.val ∈ S.carrier .vf then .inl ⟨b.val,h'⟩ else .inr ()) = b.val
      rw [dite_eq_right h]
      exact eq.symm
  refine ⟨rule,?_⟩
  let U := {y ∈ A | f y = F y}
  have test : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U} := by
    obtain ⟨φ,truth⟩ := defGraph
    let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 1 Empty s)
    let fieldName : (S.carrier .vf : Type u) ⊕ Unit → SortedTerm L E W .vf :=
      Sum.elim (fun b => .var (.inl b)) (fun _ => .var (.inr (.inr 0)))
    let incl : L →ᴸ convexLanguage L := LHom.sumInl
    let out := liftValuedTerm fieldName (incl.onTerm rule)
    let replace : ∀ s, (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 2 Empty s) → SortedTerm L E W s
      | .vf => fun
        | .inl b => .var (.inl b)
        | .inr (.inl i) => .var (.inr (.inl i))
        | .inr (.inr j) => Fin.cases (.var (.inr (.inr 0))) (fun _ => out) j
      | .rv => fun
        | .inl b => .var (.inl b)
        | .inr (.inl i) => .var (.inr (.inl i))
        | .inr (.inr j) => j.elim
    refine ⟨substituteSortedTerms replace φ,fun c r rep v => ?_⟩
    rw [realize_substituteSortedTerms]
    let vals : ∀ s, W s → Z s := fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c r s) (v s))
    let w : fieldAssignment 2 Z := fieldTupleAssignment (Fin.cases (v .vf 0) (fun _ => F (v .vf 0)))
    have outEq : out.realize N vals = F (v .vf 0) := by
      let := valuedStructureOfSorted N (∅ : Set K)
      let : incl.IsExpansionOn K := valuedStructureOfSorted_expansion O hO power ∅
      change (liftValuedTerm fieldName (incl.onTerm rule)).realize N vals = _
      rw [realize_liftValuedTerm N (∅ : Set K), LHom.realize_onTerm]
      congr 1
      funext i
      cases i <;> rfl
    have eval : (fun s i => (replace s i).realize N vals) =
        fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c r s) (w s)) := by
      funext s i
      cases s with
      | vf =>
        rcases i with b | (j | j)
        · rfl
        · rfl
        · exact Fin.cases rfl (fun _ => outEq) j
      | rv =>
        rcases i with b | (j | j)
        · rfl
        · rfl
        · exact j.elim
    change _ ↔ φ.realize N (fun s i => (replace s i).realize N vals)
    rw [eval, ← truth c r rep w]
    rfl
  intro y hy
  exact ((atom.uniform U test x hx y hy).mp ⟨hx,atX.symm⟩).2.symm

/-- On an atom over a fixed base and finitely many proper disc codes,
one pure field term gives the whole definable map. -/
theorem field_term_on_atom_over_disc_codes [DenselyOrdered O.ValueGroup]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hK : μ < #K)
    (hL : #(Σ i, L.Functions i) ≤ μ) (hS : #(S.carrier .vf) ≤ μ)
    (exchange : ∀ (B : Set K) (a c : K), a ∈ Substructure.closure L (insert c B) →
      a ∉ Substructure.closure L B → c ∈ Substructure.closure L (insert a B))
    (elementary : ∀ k (p : fieldAssignment k Z),
      let B := (N).termGenerated (namedFieldAssignment S p)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val))
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (old : Fin n → K) (t : Fin n → RV0 O) (hr : ∀ i, unsignedValue O (t i) ≠ 0)
    (hrep : representsDiscTuple O closed D old t)
    {A : Set K} {f : K → K}
    (atom : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} A)
    (defGraph : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1}) :
    ∃ τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit),
      EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) f A := by
  apply field_term_on_atom_over_disc_codes_of_pointwise S closed D _ atom defGraph
  intro x hx
  exact field_graph_value_over_disc_codes S hμ hK hL hS exchange elementary closed D old t hr hrep defGraph hx

private theorem forget_disc_codes {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    {A : Set K}
    (atom : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} A) :
    GeneratesType (fixedBaseUnaryTests S) A := by
  apply atom.of_same_traces
  intro U hU
  refine ⟨U,?_,fun _ _ => Iff.rfl⟩
  obtain ⟨φ,truth⟩ := hU
  let lift (s : TCsort) : WithBase S.carrier (MixedVariables 1 Empty) s →
      (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 1 Empty s) :=
    Sum.map id Sum.inr
  refine ⟨φ.relabel lift,fun c t _ w => ?_⟩
  rw [SortedFormula.realize_relabel]
  have eq : (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s)) ∘ lift s) =
      fun s => Sum.elim Subtype.val (w s) := by
    funext s i
    cases i <;> rfl
  rw [eq]
  exact truth w

private theorem pure_field_term_graph (τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit)) :
    DefinableRelation N S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ (Set.univ : Set K) ∧ τ.realize (Sum.elim Subtype.val (fun _ => x .vf 0)) = y .vf 0) := by
  let V := SumVariables (MixedVariables 1 Empty) (MixedVariables 1 Empty)
  let fieldName : (S.carrier .vf : Type u) ⊕ Unit → SortedTerm L E (WithBase S.carrier V) .vf :=
    Sum.elim (fun b => .var (.inl b)) (fun _ => .var (.inr (.inl 0)))
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  let := valuedStructureOfSorted N (∅ : Set K)
  let : incl.IsExpansionOn K := valuedStructureOfSorted_expansion O hO power ∅
  refine ⟨.equal (liftValuedTerm fieldName (incl.onTerm τ)) (.var (.inr (.inr 0))),fun w => ?_⟩
  rw [SortedFormula.realize,realize_liftValuedTerm N (∅ : Set K),LHom.realize_onTerm]
  have eval : (fun i => (fieldName i).realize N (fun s => Sum.elim Subtype.val (w s))) =
      Sum.elim Subtype.val (fun _ => w .vf (.inl 0)) := by
    funext i
    cases i <;> rfl
  rw [eval]
  exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩

private theorem pure_unary_test (minusOne : L.Term Empty)
    (U : Set K) (d : (S.carrier .vf).Definable₁ L U) : U ∈ fixedBaseUnaryTests S := by
  obtain ⟨φ,hφ⟩ := Set.definable_iff_exists_formula_sum.mp d
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  let := valuedStructureOfSorted N (recoveredRing N minusOne)
  let : incl.IsExpansionOn K := valuedStructureOfSorted_expansion O hO power _
  let names : ((S.carrier .vf : Type u) ⊕ Fin 1) ⊕ Fin 0 →
      SortedTerm L E (WithBase S.carrier (MixedVariables 1 Empty)) .vf :=
    Sum.elim (fun i => .var i) Fin.elim0
  refine ⟨liftValuedFormula minusOne (incl.onFormula φ) names,fun w => ?_⟩
  rw [realize_liftValuedFormula,Formula.boundedFormula_realize_eq_realize,LHom.realize_onFormula]
  exact Set.ext_iff.mp hφ (w .vf)

private theorem pure_field_term_definable (τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit)) :
    (S.carrier .vf).DefinableFun L (fun v : Unit → K => τ.realize (Sum.elim Subtype.val v)) := by
  apply Set.definable_iff_exists_formula_sum.mpr
  let name : (S.carrier .vf : Type u) ⊕ Unit → (S.carrier .vf : Type u) ⊕ (Option Unit) :=
    Sum.map id some
  let out : L.Term ((S.carrier .vf : Type u) ⊕ Option Unit) := .var (.inr none)
  refine ⟨(τ.relabel name).equal out,?_⟩
  ext v
  rw [Set.mem_ofPred_eq,Formula.realize_equal,Term.realize_relabel]
  change τ.realize (Sum.elim Subtype.val (v ∘ some)) = v none ↔
    τ.realize (Sum.elim Subtype.val v ∘ name) = v none
  have eq : Sum.elim Subtype.val v ∘ name = Sum.elim Subtype.val (v ∘ some) := by
    funext i
    cases i <;> rfl
  rw [eq]

/-- An injective map that agrees with a pure field term on an atom
is strictly monotone in one direction. The ordinary monotonicity
pieces are tested using only the field base. -/
theorem strictMono_or_strictAnti_of_field_term_on_atom
    (minusOne : L.Term Empty)
    (calculus : ∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) →
      PureSmoothPartition S g)
    {A : Set K} {f : K → K}
    (atom : GeneratesType (fixedBaseUnaryTests S) A) (inj : InjOn f A)
    (τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit))
    (agrees : EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) f A) :
    StrictMonoOn f A ∨ StrictAntiOn f A := by
  let g (x : K) := τ.realize (Sum.elim Subtype.val (fun _ => x))
  obtain ⟨_,C,_,cover,pieces⟩ := calculus g (pure_field_term_definable S τ)
  obtain ⟨x,hx⟩ := atom.nonempty
  obtain ⟨i,hi,_⟩ := cover x
  have sub : A ⊆ C i := fun y hy => (atom.uniform (C i) (pure_unary_test S minusOne _ (pieces i).1) x hx y hy).mp hi
  rcases (pieces i).2.1 with const | increasing | decreasing
  · left
    intro a ha b hb lt
    have eq : f a = f b := (agrees ha).symm.trans ((const a (sub ha) b (sub hb)).trans (agrees hb))
    exact (lt.ne (inj ha hb eq)).elim
  · exact Or.inl (fun a ha b hb lt => (agrees ha) ▸ (agrees hb) ▸ increasing (sub ha) (sub hb) lt)
  · exact Or.inr (fun a ha b hb lt => (agrees ha) ▸ (agrees hb) ▸ decreasing (sub ha) (sub hb) lt)

private theorem pullback_term_over_disc_codes {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit)) {U : Set K}
    (defU : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}) :
    definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | τ.realize (Sum.elim Subtype.val (fun _ => w .vf 0)) ∈ U} := by
  obtain ⟨φ,truth⟩ := defU
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 1 Empty s)
  let names : (S.carrier .vf : Type u) ⊕ Unit → SortedTerm L E W .vf :=
    Sum.elim (fun b => .var (.inl b)) (fun _ => .var (.inr (.inr 0)))
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  let out := liftValuedTerm names (incl.onTerm τ)
  let replace : ∀ s, W s → SortedTerm L E W s
    | .vf => fun i => match i with
      | .inr (.inr _) => out
      | .inl b => .var (.inl b)
      | .inr (.inl j) => .var (.inr (.inl j))
    | .rv => .var
  refine ⟨substituteSortedTerms replace φ,fun c t rep v => ?_⟩
  rw [realize_substituteSortedTerms]
  let vals : ∀ s, W s → Z s := fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (v s))
  let y := τ.realize (Sum.elim Subtype.val (fun _ => v .vf 0))
  let w : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => y)
  have outEq : out.realize N vals = y := by
    let := valuedStructureOfSorted N (∅ : Set K)
    let : incl.IsExpansionOn K := valuedStructureOfSorted_expansion O hO power ∅
    change (liftValuedTerm names (incl.onTerm τ)).realize N vals = y
    rw [realize_liftValuedTerm N (∅ : Set K), LHom.realize_onTerm]
    congr 1
    funext i
    cases i <;> rfl
  have eval : (fun s i => (replace s i).realize N vals) =
      fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s)) := by
    funext s i
    cases s with
    | vf => rcases i with b | (j | j); exacts [rfl,rfl,outEq]
    | rv => rcases i with b | (j | j); exacts [rfl,rfl,j.elim]
  change _ ↔ φ.realize N (fun s i => (replace s i).realize N vals)
  rw [eval,← truth c t rep w]
  rfl

/-- A term on a unary atom has a point or open-disc image on every
open subdisc. The chart only uses the original field names. -/
theorem unary_image_on_atom_over_disc_codes_of_term [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S)
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    {U : Set K} {F : K → K}
    (atom : GeneratesType {C : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ C}} U)
    (τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit))
    (same : EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) F U)
    (c : K) (r : O.ValueGroup) (nz : r ≠ 0) (sub : openDisc O c r ⊆ U) :
    IsPointOrOpen O (F '' openDisc O c r) := by
  let pure (x : K) := τ.realize (Sum.elim Subtype.val (fun _ => x))
  obtain ⟨d,code,data,mvt,ivt⟩ := PositioningChartHypotheses.fixed_branches S chart Set.univ pure
    (pure_field_term_graph S τ)
  have image := unary_image_of_branch_data_on_disjoint_disc O hO power S chart.immediate
    Set.univ pure d code data mvt ivt nz (Set.subset_univ _)
    (disjoint_base_of_disc_in_atom S (forget_disc_codes S closed D atom) nz sub)
  have eq : pure '' openDisc O c r = F '' openDisc O c r :=
    Set.image_congr (fun x hx => same (sub hx))
  exact eq ▸ image

/-- Lemma 3.36 with named disc codes, once a field term has been chosen
on the source atom by Lemma 3.8. -/
theorem affine_on_open_atom_over_disc_codes_of_term [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S)
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    {a b : K} {r s : O.ValueGroup} (hr : r ≠ 0) {f : K → K}
    (atom : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} (openDisc O a r))
    (bij : BijOn f (openDisc O a r) (openDisc O b s))
    (τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit))
    (same : EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) f (openDisc O a r)) :
    ∃ u : RV O, RVAffineOn O (openDisc O a r) f u ∧
      ValAffineOn O (openDisc O a r) f (unsignedValueUnit O u) ∧
      s = (unsignedValueUnit O u : O.ValueGroup) * r := by
  let pure (x : K) := τ.realize (Sum.elim Subtype.val (fun _ => x))
  obtain ⟨d,code,data,mvt,_⟩ := PositioningChartHypotheses.fixed_branches S chart Set.univ pure
    (pure_field_term_graph S τ)
  have tags := affineData_eq_on_disjoint_disc O hO power S chart.immediate Set.univ d code data hr
    (Set.subset_univ _) (disjoint_base_of_disc_in_atom S (forget_disc_codes S closed D atom) hr Subset.rfl)
  have conv := valuativeDisc_ordConnected O hO a (Set.Iio r) (fun _ _ hab hb => hab.trans_lt hb)
  have inj : InjOn pure (openDisc O a r) := by
    intro x hx y hy eq
    exact bij.injOn hx hy ((same hx).symm.trans (eq.trans (same hy)))
  obtain ⟨u,_,aff⟩ := unary_affine_of_constant_data O Set.univ _ pure d code
    (Set.subset_univ _) conv (openDisc_nontrivial O a hr) inj a tags mvt
  have affine : RVAffineOn O (openDisc O a r) f u := by
    intro x hx y hy
    rw [← same hx,← same hy]
    exact aff x hx y hy
  exact ⟨u,affine,affine.toValAffine O,radius_eq_shift_mul O hr
    ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero bij.image_eq (affine.toValAffine O)⟩

/-- The disc-to-disc comparison for atoms with named proper disc
codes. The chart construction is applied to the pure terms, so its
parameters never include representatives of the codes. -/
theorem unary_comparison_over_disc_codes_of_terms [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S)
    (minusOne : L.Term Empty)
    (calculus : ∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) →
      PureSmoothPartition S g)
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (term : ∀ (A : Set K) (f : K → K),
      GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
        {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} A →
      definableWithDiscParameters (L := L) O hO power S.carrier closed D
        {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1} →
      ∃ τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit),
        EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) f A)
    {A B : Set K} {f g : K → K}
    (a : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} A)
    (forward : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1})
    (bij : BijOn f A B) (inv : InvOn g f A B) :
    DiscToDiscOn O A B f g ∧ (StrictMonoOn f A ∨ StrictAntiOn f A) := by
  obtain ⟨τ,same⟩ := term A f a forward
  let pure (x : K) := τ.realize (Sum.elim Subtype.val (fun _ => x))
  have b : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} B := by
    rw [← bij.image_eq, ← Set.EqOn.image_eq same]
    exact a.image pure (fun U dU => pullback_term_over_disc_codes S closed D τ dU)
  have back : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ B ∧ g (w .vf 0) = w .vf 1} := by
    obtain ⟨φ,hφ⟩ := forward
    let rename : ∀ s, (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 2 Empty s) →
        (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables 2 Empty s)
      | .vf => Sum.map id (Sum.map id (Fin.cases 1 (fun _ => 0)))
      | .rv => id
    refine ⟨φ.relabel rename,fun c t rep v => ?_⟩
    rw [SortedFormula.realize_relabel]
    let w : fieldAssignment 2 Z := fieldTupleAssignment (Fin.cases (v .vf 1) (fun _ => v .vf 0))
    have eval : (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (v s)) ∘ rename s) =
        fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s)) := by
      funext s i
      cases s with
      | vf =>
        rcases i with b | (i | j)
        · rfl
        · rfl
        · exact Fin.cases rfl (fun _ => rfl) j
      | rv => rcases i with b | (i | j); exacts [rfl,rfl,j.elim]
    rw [eval,← hφ c t rep w]
    change (v .vf 0 ∈ B ∧ g (v .vf 0) = v .vf 1) ↔
      (v .vf 1 ∈ A ∧ f (v .vf 1) = v .vf 0)
    constructor
    · rintro ⟨hv,he⟩
      obtain ⟨x,hx,h⟩ := bij.surjOn hv
      have eq : v .vf 1 = x := he.symm.trans (h ▸ inv.1 hx)
      exact ⟨eq ▸ hx,eq ▸ h⟩
    · rintro ⟨hv,he⟩
      exact ⟨he ▸ bij.mapsTo hv,he ▸ inv.1 hv⟩
  obtain ⟨υ,inverse⟩ := term B g b back
  have disc := discToDisc_refine O bij inv (S := Set.univ) (T := Set.univ)
    (fun c r nz sub => unary_image_on_atom_over_disc_codes_of_term S chart closed D a τ same c r nz (fun x hx => (sub hx).1))
    (fun c r nz sub => unary_image_on_atom_over_disc_codes_of_term S chart closed D b υ inverse c r nz (fun x hx => (sub hx).1))
  refine ⟨?_,strictMono_or_strictAnti_of_field_term_on_atom S minusOne calculus
    (forget_disc_codes S closed D a) bij.injOn τ same⟩
  simpa [bij.image_eq] using disc

/-- The disc-to-disc comparison for atoms with named proper disc
codes. The chart construction is applied to the pure terms, so its
parameters never include representatives of the codes. -/
theorem unary_comparison_over_disc_codes [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S)
    (minusOne : L.Term Empty)
    (calculus : ∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) →
      PureSmoothPartition S g)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hK : μ < #K)
    (hL : #(Σ i, L.Functions i) ≤ μ) (hS : #(S.carrier .vf) ≤ μ)
    (exchange : ∀ (B : Set K) (a c : K), a ∈ Substructure.closure L (insert c B) →
      a ∉ Substructure.closure L B → c ∈ Substructure.closure L (insert a B))
    (elementary : ∀ k (p : fieldAssignment k Z),
      let B := (N).termGenerated (namedFieldAssignment S p)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize N (fun s i => (v s i).val))
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (old : Fin n → K) (t : Fin n → RV0 O) (hr : ∀ i, unsignedValue O (t i) ≠ 0)
    (hrep : representsDiscTuple O closed D old t)
    {A B : Set K} {f g : K → K}
    (a : GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} A)
    (forward : definableWithDiscParameters (L := L) O hO power S.carrier closed D
      {w : fieldAssignment 2 Z | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1})
    (bij : BijOn f A B) (inv : InvOn g f A B) :
    DiscToDiscOn O A B f g ∧ (StrictMonoOn f A ∨ StrictAntiOn f A) := by
  exact unary_comparison_over_disc_codes_of_terms S chart minusOne calculus closed D
    (fun _ _ => field_term_on_atom_over_disc_codes S hμ hK hL hS exchange elementary closed D old t hr hrep)
    a forward bij inv

end GeneralizedEuler.Section5
