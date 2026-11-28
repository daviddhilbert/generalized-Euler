module

public import Section5.NamedRVDiscClasses
public import Section5.NestedGeneratedBases
import all Section2.RecoveredValuedField
import all Section3.DiscParameters
import all Section2.SortedFormulaSubstitution
import all Section2.GeneratedSubstructure

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u v
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "M" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

variable (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

include hF in
/-- Existential quantification over equivalent representatives makes a
test invariant under the selection of disc centers and radius tags. -/
theorem named_disc_test_of_ex_representatives
    {n : ℕ} (closed : Fin n → Bool) (C : Fin n → DiscCode O)
    {V : TCsort → Type v}
    (φ : SortedFormula L E (fun s => (S.carrier s : Type u) ⊕ (Fin n ⊕ V s))) :
    definableWithDiscParameters (L := L) O hO power S.carrier closed C
      {w : ∀ s, V s → Z s | ∃ c t, representsDiscTuple O closed C c t ∧
        φ.realize M (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s)))} := by
  classical
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ V s)
  let I := Fin n ⊕ (Fin n ⊕ Fin n)
  let k := Fintype.card I
  let e := Fintype.equivFin I
  let X := AddSortedBlock W .vf k
  let a (i : I) : SortedTerm L E X .vf := .var (.inr ⟨e i,⟨rfl⟩⟩)
  let oldCenter (i : Fin n) : SortedTerm L E X .vf := .var (.inl (.inr (.inl i)))
  let oldTag (i : Fin n) : SortedTerm L E X .rv := .var (.inl (.inr (.inl i)))
  let r (i : Fin n) := a (.inl i)
  let d (i : Fin n) := a (.inr (.inl i))
  let q (i : Fin n) := a (.inr (.inr i))
  let eqTag (i : Fin n) : SortedFormula L E X := .equal (rvOfVF (r i)) (oldTag i)
  let eqDisc (i : Fin n) : SortedFormula L E X :=
    let θ := discEqualFormula F.valued.toFieldTerms (closed i) (closed i)
      (.var (0 : Fin 4)) (.var 1) (.var 2) (.var 3)
    liftValuedFormula F.minusOne θ (Sum.elim ![oldCenter i,r i,d i,q i] Fin.elim0)
  let checks : SortedFormula L E X := SortedFormula.allOf (List.ofFn (fun i => (eqTag i).conjunction (eqDisc i)))
  let replace (s : TCsort) : W s → SortedTerm L E X s
    | .inl b => .var (.inl (.inl b))
    | .inr (.inl i) => match s with
      | .vf => d i
      | .rv => rvOfVF (q i)
    | .inr (.inr j) => .var (.inl (.inr (.inr j)))
  let θ := substituteSortedTerms replace φ
  refine ⟨(checks.conjunction θ).exBlock .vf k,fun c t rep w => ?_⟩
  let v (s : TCsort) : W s → Z s :=
    Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s))
  letI := convexStructure O L
  let cs (p : Fin k → K) (i : Fin n) := p (e (.inr (.inl i)))
  let ts (p : Fin k → K) (i : Fin n) := rv O (p (e (.inr (.inr i))))
  let rs (p : Fin k → K) (i : Fin n) := p (e (.inl i))
  have tagCheck (p : Fin k → K) (i : Fin n) : (eqTag i).realize M (appendSortedBlock v p) ↔
      rv O (rs p i) = t i := by
    change (M).rvMap (rs p i) = t i ↔ _
    rw [canonicalStructure_rvMap]
  have discCheck (p : Fin k → K) (i : Fin n) : (eqDisc i).realize M (appendSortedBlock v p) ↔
      (if closed i then closedDisc else openDisc) O (c i) (O.valuation (rs p i)) =
        (if closed i then closedDisc else openDisc) O (cs p i) (unsignedValue O (ts p i)) := by
    dsimp only [eqDisc]
    rw [realize_liftValuedFormula,recoveredValuedStructure_canonical_eq O hO power F.minusOne
      hF.realize_minusOne,Formula.boundedFormula_realize_eq_realize]
    have values : (fun j : Fin 4 =>
        (Sum.elim ![oldCenter i,r i,d i,q i] Fin.elim0 (.inl j)).realize M (appendSortedBlock v p)) =
        ![c i,rs p i,cs p i,p (e (.inr (.inr i)))] := by
      funext j
      fin_cases j <;> rfl
    rw [values,unsignedValue_rv]
    exact realize_discEqualFormula O (hF.valued O).toInterpretsFieldTerms _ _ _ _ _ _ _
  have checked (p : Fin k → K) : checks.realize M (appendSortedBlock v p) ↔
      (∀ i, rv O (rs p i) = t i) ∧ representsDiscTuple O closed C (cs p) (ts p) := by
    simp only [checks,SortedFormula.realize_allOf,List.mem_ofFn,forall_exists_index,
      forall_apply_eq_imp_iff,SortedFormula.realize_conjunction,tagCheck,discCheck]
    constructor
    · intro ok
      refine ⟨fun i => (ok i).1,fun i => ?_⟩
      have eq := congrArg (unsignedValue O) (ok i).1
      rw [unsignedValue_rv] at eq
      exact (rep i).trans (eq ▸ (ok i).2)
    · rintro ⟨ok,rep'⟩ i
      have eq := congrArg (unsignedValue O) (ok i)
      rw [unsignedValue_rv] at eq
      refine ⟨ok i,?_⟩
      rw [eq,← rep i]
      exact rep' i
  have eval (p : Fin k → K) : θ.realize M (appendSortedBlock v p) ↔
      φ.realize M (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O (cs p) (ts p) s) (w s))) := by
    change (substituteSortedTerms replace φ).realize M _ ↔ _
    rw [realize_substituteSortedTerms]
    apply Iff.of_eq
    congr 1
    funext s j
    rcases j with b | (i | j)
    · rfl
    · cases s
      · rfl
      · change (M).rvMap (p (e (.inr (.inr i)))) = _
        exact canonicalStructure_rvMap O hO power _
    · rfl
  change _ ↔ ((checks.conjunction θ).exBlock .vf k).realize M v
  rw [SortedFormula.realize_exBlock]
  simp only [SortedFormula.realize_conjunction,checked,eval,mem_ofPred_eq]
  constructor
  · rintro ⟨c',t',rep',truth⟩
    choose R hR using fun i => rv_surjective O (t i)
    choose Q hQ using fun i => rv_surjective O (t' i)
    let p := Sum.elim R (Sum.elim c' Q) ∘ e.symm
    have hc : cs p = c' := funext (fun i => by simp [cs,p])
    have ht : ts p = t' := funext (fun i => by simp [ts,p,hQ])
    refine ⟨p,⟨fun i => ?_,?_⟩,?_⟩
    · simpa [rs,p] using hR i
    · rwa [hc,ht]
    · rwa [hc,ht]
  · rintro ⟨p,⟨_,rep'⟩,truth⟩
    exact ⟨cs p,ts p,rep',truth⟩

include hF in
/-- A slice of an atom is an atom over the original names, the same
disc codes, and the other coordinates. -/
theorem coordinate_atom_over_disc_codes
    {m n : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode O)
    (codesRepresented : ∃ c t, representsDiscTuple O closed C c t)
    (D : Fin (n+1) → Set K) (a : Fin (n+1) → K) (ha : ∀ j, a j ∈ D j) (i : Fin (n+1))
    (atom : GeneratesType {U : Set (Fin (n+1) → K) |
        definableWithDiscParameters (L := L) O hO power S.carrier closed C
          {w : fieldAssignment (n+1) Z | w .vf ∈ U}} {x | ∀ j, x j ∈ D j}) :
    let p := fieldTupleAssignment (X := Z) (a ∘ i.succAbove)
    let B := (M).termGenerated (namedFieldAssignment S p)
    GeneratesType {U : Set K | definableWithDiscParameters (L := L) O hO power B.carrier closed C
      {w : fieldAssignment 1 Z | w .vf 0 ∈ U}} (D i) := by
  classical
  let p := fieldTupleAssignment (X := Z) (a ∘ i.succAbove)
  let names := namedFieldAssignment S p
  let B := (M).termGenerated names
  refine ⟨⟨a i,ha i⟩,?_⟩
  intro U hU x hx y hy
  obtain ⟨φ,hφ⟩ := hU
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin m ⊕ MixedVariables (n+1) Empty s)
  let z (s : TCsort) : WithBase S.carrier (MixedVariables n Empty) s → SortedTerm L E W s
    | .inl b => .var (.inl b)
    | .inr j => match s with
      | .vf => .var (.inr (.inr (i.succAbove j)))
      | .rv => j.elim
  let sub (s : TCsort) : (B.carrier s : Type u) ⊕ (Fin m ⊕ MixedVariables 1 Empty s) →
      SortedTerm L E W s
    | .inl b => b.property.choose.subst z
    | .inr (.inl j) => .var (.inr (.inl j))
    | .inr (.inr j) => match s with
      | .vf => .var (.inr (.inr i))
      | .rv => j.elim
  let T := {v : Fin (n+1) → K | ∃ c t, representsDiscTuple O closed C c t ∧
    (substituteSortedTerms sub φ).realize M
      (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s)
        (fieldTupleAssignment (X := Z) v s)))}
  have dT : definableWithDiscParameters (L := L) O hO power S.carrier closed C
      {w : fieldAssignment (n+1) Z | w .vf ∈ T} := by
    convert named_disc_test_of_ex_representatives S F hF closed C (substituteSortedTerms sub φ) using 1
    ext w
    have eq : fieldTupleAssignment (X := Z) (w .vf) = w := fieldAssignment_ext (fun _ => rfl)
    simp only [T,mem_ofPred_eq,eq]
  have tests (w : Fin (n+1) → K) (fixed : ∀ j, w (i.succAbove j) = a (i.succAbove j))
      (c : Fin m → K) (t : Fin m → RV0 O) (rep : representsDiscTuple O closed C c t) :
      (substituteSortedTerms sub φ).realize M
        (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s)
          (fieldTupleAssignment (X := Z) w s))) ↔ w i ∈ U := by
    rw [realize_substituteSortedTerms]
    refine Iff.trans ?_ (hφ c t rep (fieldTupleAssignment (X := Z) (fun _ : Fin 1 => w i))).symm
    apply Iff.of_eq
    congr 1
    funext s j
    rcases j with b | (j | j)
    · change (b.property.choose.subst z).realize M _ = b.val
      rw [SortedTerm.realize_subst]
      refine Eq.trans ?_ b.property.choose_spec
      congr 1
      funext s j
      rcases j with b' | j
      · rfl
      · cases s with
        | vf => exact fixed j
        | rv => exact j.elim
    · rfl
    · cases s
      · rfl
      · exact j.elim
  let u (z : K) := Function.update a i z
  have inD (z : K) (hz : z ∈ D i) : u z ∈ {w | ∀ j, w j ∈ D j} := by
    intro j
    by_cases h : j = i
    · subst j
      simpa [u] using hz
    · simpa [u,Function.update_of_ne h] using ha j
  have eval (z : K) : u z ∈ T ↔ z ∈ U := by
    have fixed j : u z (i.succAbove j) = a (i.succAbove j) := Function.update_of_ne (Fin.succAbove_ne _ _) _ _
    constructor
    · rintro ⟨c,t,rep,h⟩
      simpa [u] using (tests (u z) fixed c t rep).mp h
    · intro h
      have exist : ∃ c t, representsDiscTuple O closed C c t := by
        exact codesRepresented
      obtain ⟨c,t,rep⟩ := exist
      exact ⟨c,t,rep,(tests (u z) fixed c t rep).mpr (by simpa [u] using h)⟩
  exact (eval x).symm.trans ((atom.uniform T dT (u x) (inD x hx) (u y) (inD y hy)).trans (eval y))

/-- The coordinate graph has the same domain restriction and uses
only the other coordinates as additional field names. -/
theorem coordinate_graph_over_disc_codes
    {m n : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode O)
    (D : Fin (n+1) → Set K) (a : Fin (n+1) → K) (ha : ∀ j, a j ∈ D j) (i : Fin (n+1))
    (f : (Fin (n+1) → K) → K)
    (graph : definableWithDiscParameters (L := L) O hO power S.carrier closed C
      {w : fieldAssignment (n+2) Z | let x := w .vf ∘ Fin.castSucc
        (∀ j, x j ∈ D j) ∧ f x = w .vf (Fin.last (n+1))}) :
    let p := fieldTupleAssignment (X := Z) (a ∘ i.succAbove)
    let B := (M).termGenerated (namedFieldAssignment S p)
    definableWithDiscParameters (L := L) O hO power B.carrier closed C
      {w : fieldAssignment 2 Z | w .vf 0 ∈ D i ∧ f (Function.update a i (w .vf 0)) = w .vf 1} := by
  classical
  let p := fieldTupleAssignment (X := Z) (a ∘ i.succAbove)
  let names := namedFieldAssignment S p
  let B := (M).termGenerated names
  obtain ⟨φ,hφ⟩ := graph
  let old (s : TCsort) (b : S.carrier s) := (M).termGeneratedAssignment names s (.inl b)
  let fixed (j : Fin n) := (M).termGeneratedAssignment names .vf (.inr j)
  let V (s : TCsort) := (B.carrier s : Type u) ⊕ (Fin m ⊕ MixedVariables 2 Empty s)
  let input : Fin (n+1) → V .vf :=
    i.insertNth (.inr (.inr 0)) (fun j => .inl (fixed j))
  let rename : ∀ s, (S.carrier s : Type u) ⊕ (Fin m ⊕ MixedVariables (n+2) Empty s) → V s
    | .vf => Sum.elim (fun b => .inl (old .vf b))
      (Sum.elim (fun j => .inr (.inl j)) (Fin.lastCases (.inr (.inr 1)) input))
    | .rv => Sum.elim (fun b => .inl (old .rv b)) (Sum.elim (fun j => .inr (.inl j)) Empty.elim)
  refine ⟨φ.relabel rename,fun c t rep v => ?_⟩
  rw [SortedFormula.realize_relabel]
  let x := Function.update a i (v .vf 0)
  let w := fieldTupleAssignment (X := Z) (Fin.snoc x (v .vf 1))
  let vals (s : TCsort) : V s → Z s := Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (v s))
  have hInput (j : Fin (n+1)) : vals .vf (input j) = x j := by
    refine i.succAboveCases ?_ (fun j => ?_) j
    · simp [input,vals,x]
    · have he := Fin.succAbove_ne i j
      simp only [input,Fin.insertNth_apply_succAbove,x,Function.update_of_ne he]
      rfl
  have ev : (fun s => vals s ∘ rename s) =
      fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s)) := by
    funext s j
    rcases j with b | (j | j)
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s with
      | vf =>
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Function.comp_apply,rename,Sum.elim_inr,Fin.lastCases_last,
            w,fieldTupleAssignment,Fin.snoc_last]
          rfl
        · simp only [Function.comp_apply,rename,Sum.elim_inr,Fin.lastCases_castSucc,
            w,fieldTupleAssignment,Fin.snoc_castSucc]
          exact hInput j
      | rv => exact j.elim
  rw [ev, ← hφ c t rep w]
  have same : w .vf ∘ Fin.castSucc = x := by
    funext j
    simp only [Function.comp_apply,w,fieldTupleAssignment,Fin.snoc_castSucc]
  have last : w .vf (Fin.last (n+1)) = v .vf 1 := by simp only [w,fieldTupleAssignment,Fin.snoc_last]
  change (v .vf 0 ∈ D i ∧ f x = v .vf 1) ↔ ((∀ j, (w .vf ∘ Fin.castSucc) j ∈ D j) ∧
    f (w .vf ∘ Fin.castSucc) = w .vf (Fin.last (n+1)))
  rw [same,last]
  apply and_congr_left
  intro _
  refine ⟨fun mem j => ?_,fun h => by simpa [x] using h i⟩
  by_cases h : j = i
  · subst j; simpa [x] using mem
  · simpa [x,Function.update_of_ne h] using ha j

end GeneralizedEuler.Section5
