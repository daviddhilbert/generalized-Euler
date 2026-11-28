module

public import Section2.RVAgreement
public import Section2.ResidueClassification
public import Section2.FieldDefinableClosure
public import Section2.ValuedFieldFormulas
public import Section2.RVMonomials
import all Section2.SortedStructure
import all Section2.ConvexLanguage
import all Section2.ResidueClassification

/-! Interpret ordinary residue-field formulas in RV using the same
parameter names. All ordinary quantifiers can first be eliminated in T. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) {E : Type*} (power : E → RV0 O → RV0 O)
  {F : OrderedFieldTerms L}

local notation "N" => canonicalStructure (L := L) O hO power

set_option linter.style.haveILetI false in
/-- A quantifier-free ordinary residue formula has the same truth value
on embedded residues in the two-sorted language. -/
theorem exists_lifted_residue_qf {I : Type*} {n : ℕ} (φ : L.BoundedFormula I n) (qf : φ.IsQF)
    (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le) :
    letI := residueLinearOrder O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    ∃ ψ : SortedFormula L E (RVVariables (I ⊕ Fin n)), ∀ a b,
      ψ.realize N (rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ Sum.elim a b)) ↔ φ.Realize a b := by
  letI := residueLinearOrder O hO
  letI := rvLinearOrder O hO
  intro terms
  induction qf with
  | falsum => exact ⟨.falsum, fun _ _ => Iff.rfl⟩
  | of_isAtomic atom =>
    cases atom with
    | equal t u =>
      refine ⟨.equal (liftResidueTerm t) (liftResidueTerm u),fun a b => ?_⟩
      rw [SortedFormula.realize, realize_liftResidueTerm, realize_liftResidueTerm]
      exact (residueRV_injective O).eq_iff
    | rel r ts =>
      obtain ⟨rfl,rfl⟩ := only r
      let t : SortedArgs (SortedTerm L E (RVVariables (_ ⊕ Fin n))) [.rv,.rv] :=
        Fin.cases (liftResidueTerm (ts 0)) (Fin.cases (liftResidueTerm (ts 1)) (fun i => i.elim0))
      refine ⟨.rel .rvLE t, fun a b => ?_⟩
      let xs := Sum.elim a b
      let v := rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ xs)
      change (liftResidueTerm (ts 0)).realize N v ≤ (liftResidueTerm (ts 1)).realize N v ↔
        Structure.RelMap F.le (fun i => (ts i).realize xs)
      rw [realize_liftResidueTerm,realize_liftResidueTerm,terms.le]
      exact (residueRV_strictMono O hO).le_iff_le
  | imp left right ih₁ ih₂ =>
    obtain ⟨p,hp⟩ := ih₁
    obtain ⟨q,hq⟩ := ih₂
    exact ⟨.imp p q,fun a b => (hp a b).imp (hq a b)⟩

set_option linter.style.haveILetI false in
/-- The image of an ordinary residue-definable set is definable over
the leading terms of its original parameters. -/
theorem fixedBase_embedded_residue_definable {I : Type} [Finite I] {T : L.Theory} [Residue O ⊨ T]
    (qe : EliminatesQuantifiers T) (S : SortedSubstructure N)
    (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)
    (B : Set (Residue O)) (old : ∀ r ∈ B, residueRV O r ∈ S.carrier .rv)
    (D : Set (I → Residue O)) (d : B.Definable L D) :
    letI := residueLinearOrder O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    SortedDefinableOver N S.carrier {a : ∀ s, RVVariables I s → CanonicalSort O s |
      a .rv ∈ embeddedResidueSet O D} := by
  classical
  letI := residueLinearOrder O hO
  intro terms
  obtain ⟨φ,hφ⟩ := Set.definable_iff_exists_formula_sum.mp d
  let e := Fintype.equivFin (↥φ.freeVarFinset)
  let θ : L.Formula (Fin (Fintype.card (↥φ.freeVarFinset))) := φ.restrictFreeVar e
  obtain ⟨η,hη,entails⟩ := qe _ θ
  obtain ⟨ψ,hψ⟩ := exists_lifted_residue_qf O hO power η hη only terms
  let free : Fin (Fintype.card (↥φ.freeVarFinset)) → B ⊕ I := fun p => (e.symm p).val
  let ρ : ∀ s, RVVariables (Fin (Fintype.card (↥φ.freeVarFinset)) ⊕ Fin 0) s →
      ((S.carrier s) ⊕ (RVVariables I s))
    | .vf => PEmpty.elim
    | .rv => Sum.elim (fun p => (free p).elim (fun r => .inl ⟨residueRV O r.val,old r.val r.property⟩) Sum.inr) Fin.elim0
  let test := ψ.relabel ρ
  have onResidues (a : I → Residue O) :
      test.realize N (fun s => Sum.elim Subtype.val (rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ a) s)) ↔ a ∈ D := by
    let w := Sum.elim Subtype.val a ∘ free
    have eqNames : (fun s => Sum.elim Subtype.val (rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ a) s) ∘ ρ s) =
        rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ Sum.elim w (Fin.elim0 : Fin 0 → Residue O)) := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv => cases i with
        | inl p =>
          change Sum.elim Subtype.val (residueRV O ∘ a) ((free p).elim _ Sum.inr) = residueRV O (w p)
          rcases h : free p with b|b <;> simp [w,h]
        | inr p => exact p.elim0
    dsimp only [test]
    rw [SortedFormula.realize_relabel,eqNames,hψ]
    change η.Realize w ↔ a ∈ D
    have restricted : θ.Realize w ↔ φ.Realize (Sum.elim Subtype.val a) := by
      apply BoundedFormula.realize_restrictFreeVar
      intro x
      simp [w,free]
    have defn : a ∈ D ↔ φ.Realize (Sum.elim Subtype.val a) := by
      rw [hφ]
      rfl
    exact (realizes_iff_of_entails entails w).symm.trans (restricted.trans defn.symm)
  have guard (i : I) : SortedDefinableOver N S.carrier
      {a : ∀ s, RVVariables I s → CanonicalSort O s | a .rv i ∈ Set.range (residueRV O)} := by
    let x : SortedTerm L E (fun s => (S.carrier s) ⊕ (RVVariables I s)) .rv := .var (.inr i)
    let q : SortedFormula L E (fun s => (S.carrier s) ⊕ (RVVariables I s)) :=
      (SortedFormula.equal x rvZeroTerm).disjunction (.rel .residueNonzero (Fin.cases x (fun j => j.elim0)))
    refine ⟨q,fun a => ?_⟩
    dsimp only [q]
    rw [SortedFormula.realize_disjunction, range_residueRV]
    simp only [Set.mem_ofPred_eq, SortedFormula.realize, realize_rvZeroTerm, x, SortedTerm.realize]
    rfl
  have defGuard := SortedDefinableOver.iInter guard
  have defTest : SortedDefinableOver N S.carrier {a | test.realize N (fun s => Sum.elim Subtype.val (a s))} :=
    ⟨test,fun _ => Iff.rfl⟩
  convert defGuard.inter defTest using 1
  ext a
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨x,hx,eq⟩
    have assign : a = rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ x) := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv => exact (congrFun eq i).symm
    rw [assign]
    exact ⟨Set.mem_iInter.mpr (fun i => ⟨x i,rfl⟩), (onResidues x).mpr hx⟩
  · rintro ⟨hguard,htest⟩
    choose r hr using Set.mem_iInter.mp hguard
    have eq : residueRV O ∘ r = a .rv := funext hr
    have assign : a = rvTermAssignment (Z := CanonicalSort O) (residueRV O ∘ r) := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv => exact (hr i).symm
    exact ⟨r,(onResidues r).mp (assign ▸ htest),eq⟩

set_option linter.style.haveILetI false in
/-- An ordinary definable residue bijection induces an RV bijection
with precisely the same parameters. -/
theorem fixedBase_embedded_residue_iso {I H : Type} [Finite I] [Finite H] {T : L.Theory} [Residue O ⊨ T]
    (qe : EliminatesQuantifiers T) (S : SortedSubstructure N)
    (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)
    (B : Set (Residue O)) (old : ∀ r ∈ B, residueRV O r ∈ S.carrier .rv)
    {D : Set (I → Residue O)} {C : Set (H → Residue O)} (e : D ≃ C)
    (de : B.Definable L (residueGraph O (fun x => (e x).val))) :
    letI := residueLinearOrder O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    RVDefinablyEquivalent N S.carrier (embeddedResidueSet O D) (embeddedResidueSet O C) := by
  letI := residueLinearOrder O hO
  intro terms
  let f := (equivEmbeddedResidueSet O D).symm.trans (e.trans (equivEmbeddedResidueSet O C))
  have h (x : D) : f (equivEmbeddedResidueSet O D x) = equivEmbeddedResidueSet O C (e x) := by
    simp [f]
  exact ⟨f, (embedded_residueGraph O e f h).symm ▸
    fixedBase_embedded_residue_definable O hO power qe S only B old _ de terms⟩

end GeneralizedEuler.Section2
