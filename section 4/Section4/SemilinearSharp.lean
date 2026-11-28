module

public import Section4.FixedBaseValueSection
public import Section4.SemilinearBoxDecomposition
public import Section4.SignedValueReflection
public import Section2.PositiveRVMonomials
import all Section4.SemilinearBoxDecomposition
import all Section4.SpecializedConePartitions
import all Section4.LinearSignTransfer
import all Section4.SignedRectangleFactors
import all Section4.SignedValueGeneration
import all Section4.ValuePullback
import all Section2.RVMonomials
import all Section2.PositiveRVMonomials

/-! Lift unsigned affine inequalities and their signed strata to the
canonical RV sort, over the original base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder Set Polyhedral ValueObject RVValueSection

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F]
  (O : ValuationSubring K) (hO : IsOrderConvex O) {L : Language} [L.Structure K]
  [L.Structure (Residue O)] {P : F → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO P))

local notation "N" => canonicalStructure (L := L) O hO P
local notation "V" => Additive O.ValueGroupˣ
local notation "lab" => signedLabel O hO

set_option linter.unusedSectionVars false in
theorem exists_old_signed_unit (neg : rv O (-1) ∈ S.carrier .rv) (b : SignTypeˣ) :
    ∃ u : S.carrier .rv, u.val ≠ 0 ∧ lab u.val = (b, 1) := by
  have oneMem : (1 : RV0 O) ∈ S.carrier .rv := S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
  have cancel (c : SignTypeˣ) : c = 1 ∨ c = -1 := by
    have nz := Units.ne_zero c
    cases h : c.val <;> first | exact (nz h).elim | exact Or.inl (Units.ext h) | exact Or.inr (Units.ext h)
  rcases cancel b with h | h
  · refine ⟨⟨1, oneMem⟩, (isPositiveRV_one O).ne_zero O, ?_⟩
    change lab 1 = (b, 1)
    rw [h, ← map_one (rv O), signedLabel, signedValue_rv_of_ne_zero O hO one_ne_zero]
    simp
  · have nz : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    refine ⟨⟨rv O (-1), neg⟩, (rv_eq_zero_iff O).not.mpr nz, ?_⟩
    change lab (rv O (-1)) = (b, 1)
    rw [h, signedLabel, signedValue_rv_of_ne_zero O hO nz]
    simp
    exact Units.ext rfl

private theorem positive_orient {r t : RV0 O} {b : SignTypeˣ}
    (hr : r ≠ 0) (hrb : lab r = (b⁻¹, 1)) :
    IsPositiveRV O (r * t) ↔ t ≠ 0 ∧ (lab t).1 = b := by
  by_cases ht : t = 0
  · subst t
    exact ⟨fun h => (h.ne_zero O (mul_zero r)).elim, fun h => (h.1 rfl).elim⟩
  rw [and_iff_right ht, ← signedLabel_pos O hO (mul_ne_zero hr ht),
    signedLabel_mul O hO hr ht, hrb]
  change b⁻¹ * (lab t).1 = 1 ↔ (lab t).1 = b
  exact inv_mul_eq_one.trans eq_comm

private theorem positive_orient_value {r t : RV0 O} {b : SignTypeˣ}
    (hr : r ≠ 0) (hrb : lab r = (b⁻¹, 1)) (ht : t ≠ 0) :
    valueCoordinate (r * t) = (lab t).2 := by
  have labels (z : RV0 O) (nz : z ≠ 0) : valueCoordinate z = (lab z).2 := by
    apply Units.ext
    exact (coe_valueCoordinate nz).trans (unsignedValue_of_signedLabel O hO z nz)
  rw [labels _ (mul_ne_zero hr ht), signedLabel_mul O hO hr ht, hrb]
  exact one_mul _

set_option linter.style.haveILetI false in
private theorem one_le_value_of_positive {r : RV0 O} (pos : IsPositiveRV O r) :
    letI := rvLinearOrder O hO
    (1 ≤ r ∨ unsignedValue O 1 = unsignedValue O r) ↔ 0 ≤ Additive.ofMul (valueCoordinate r) := by
  letI := rvLinearOrder O hO
  change (1 ≤ r ∨ unsignedValue O 1 = unsignedValue O r) ↔ (1 : O.ValueGroup) ≤ (valueCoordinate r : O.ValueGroup)
  rw [coe_valueCoordinate (pos.ne_zero O), map_one (unsignedValue O)]
  constructor
  · rintro (hle | hval)
    · obtain ⟨c, rfl⟩ := rv_surjective O r
      rw [← (rv O).map_one, rv_le_rv_iff O hO] at hle
      rw [unsignedValue_rv]
      exact hle.elim (fun h => by simpa using valuation_le_of_nonneg_le O hO (zero_le_one : (0 : K) ≤ 1) h)
        (fun h => by simpa using (congrArg (unsignedValue O) h).le)
    · exact hval.le
  · intro h
    rcases h.eq_or_lt with h | h
    · exact Or.inr h
    · exact Or.inl (rv_lt_of_value_lt_positive O hO ((isPositiveRV_iff_pos O hO).mp pos)
        (by simpa using h)).le

/-- The sharp of a sign stratum whose unsigned coordinates are
semilinear has a fixed-base RV definition. -/
theorem isRVSet_sharp_semilinear_stratum [LinearOrder F] [IsStrictOrderedRing F]
    [Module F V] [IsStrictOrderedModule F V] (neg : rv O (-1) ∈ S.carrier .rv)
    (powerPos : ∀ e t, IsPositiveRV O t → IsPositiveRV O (P e t))
    (powerValue : ∀ e t, IsPositiveRV O t →
      Additive.ofMul (valueCoordinate (P e t)) = e • Additive.ofMul (valueCoordinate t))
    (G : Submodule F V)
    (representatives : ∀ a : G, ∃ t : S.carrier .rv, IsPositiveRV O t.val ∧ Additive.ofMul (valueCoordinate t.val) = a.val)
    {k} (b : Fin k → SignTypeˣ) (D : Set (Fin k → V)) (hD : SemilinearOver G D) :
    isRVSet N S (sharp N lab (signInsert b '' D)) := by
  classical
  obtain ⟨m, p, n, a, accept, law⟩ := hD
  choose parameter parameterPos parameterValue using fun j => representatives (p j)
  choose orient orientNZ orientLabel using fun i => exists_old_signed_unit O hO S neg (b i)⁻¹
  let Variables := fun s => (S.carrier s : Type _) ⊕ RVVariables (Fin k) s
  let x (i : Fin k) : SortedTerm L F Variables .rv := .var (.inr i)
  let valueTerm (j : Fin k ⊕ Fin m) : SortedTerm L F Variables .rv :=
    Sum.elim (fun i => rvMulTerm (.var (.inl (orient i))) (x i)) (fun i => .var (.inl (parameter i))) j
  let positive (t : SortedTerm L F Variables .rv) := (rvLessEqualFormula t rvZeroTerm).neg
  let oriented (i : Fin k) := positive (valueTerm (.inl i))
  let coefficient (j : Fin n) (i : Fin k ⊕ Fin m) :=
    (a j).comp packLinear.symm.toLinearMap (@Pi.single _ (fun _ => F) _ (Classical.decEq _) i 1)
  let trace (j : Fin n) := rvMonomialTerm rvOneTerm (coefficient j) valueTerm
    ((Finset.univ : Finset (Fin k ⊕ Fin m)).toList)
  let test (j : Fin n) := (rvLessEqualFormula rvOneTerm (trace j)).disjunction
    (rvSameUnsignedValueFormula rvOneTerm (trace j))
  let cell (q : Fin n → Bool) : Set (Fin k → RV0 O) :=
    {t | (∀ i, t i ≠ 0 ∧ (lab (t i)).1 = b i) ∧
      signs a ((fun i => Additive.ofMul (lab (t i)).2), fun j => (p j).val) = q}
  have cellDef (q : Fin n → Bool) : isRVSet N S (cell q) := by
    let checks (j : Fin n) := if q j then test j else (test j).neg
    refine ⟨(SortedFormula.allOf (List.ofFn oriented)).conjunction
      (SortedFormula.allOf (List.ofFn checks)), fun w => ?_⟩
    let t := w .rv
    let v : ∀ s, Variables s → CanonicalSort O s := fun s => Sum.elim Subtype.val (w s)
    let z (j : Fin k ⊕ Fin m) := (valueTerm j).realize N v
    have zLeft (i : Fin k) : z (.inl i) = (orient i).val * t i := by
      change (rvMulTerm (.var (.inl (orient i))) (x i)).realize N v = _
      rw [realize_rvMulTerm O hO P]
      rfl
    have zRight (i : Fin m) : z (.inr i) = (parameter i).val := rfl
    let := rvLinearOrder O hO
    have realizeLE (s r : SortedTerm L F Variables .rv) :
        (rvLessEqualFormula s r).realize N v ↔ s.realize N v ≤ r.realize N v := Iff.rfl
    have realizePos (i : Fin k) : (oriented i).realize N v ↔ t i ≠ 0 ∧ (lab (t i)).1 = b i := by
      rw [← positive_orient O hO (orientNZ i) (orientLabel i), ← zLeft i]
      rw [show oriented i = (rvLessEqualFormula (valueTerm (.inl i)) rvZeroTerm).neg from rfl,
        SortedFormula.realize_neg, realizeLE]
      change (¬ z (.inl i) ≤ 0) ↔ IsPositiveRV O (z (.inl i))
      rw [not_le, isPositiveRV_iff_pos O hO]
    have realizeChecks {m} (ψ : Fin m → SortedFormula L F Variables) :
        (SortedFormula.allOf (List.ofFn ψ)).realize N v ↔ ∀ i, (ψ i).realize N v := by
      rw [SortedFormula.realize_allOf]
      exact ⟨fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩), fun h _ hmem => by
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
        exact h i⟩
    change t ∈ cell q ↔ _
    change _ ↔ ((SortedFormula.allOf (List.ofFn oriented)).conjunction
      (SortedFormula.allOf (List.ofFn checks))).realize N v
    rw [SortedFormula.realize_conjunction, realizeChecks, realizeChecks]
    simp only [realizePos]
    change ((∀ i, t i ≠ 0 ∧ (lab (t i)).1 = b i) ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro signsOk
    have pos (j : Fin k ⊕ Fin m) : IsPositiveRV O (z j) := by
      cases j with
      | inl j => exact (zLeft j).symm ▸ (positive_orient O hO (orientNZ j) (orientLabel j)).mpr (signsOk j)
      | inr j => exact (zRight j).symm ▸ parameterPos j
    have val (j : Fin k ⊕ Fin m) : Additive.ofMul (valueCoordinate (z j)) =
        pack (fun i => Additive.ofMul (lab (t i)).2) (fun l => (p l).val) j := by
      cases j with
      | inl j => rw [zLeft, positive_orient_value O hO (orientNZ j) (orientLabel j) (signsOk j).1]; rfl
      | inr j => exact (zRight j).symm ▸ parameterValue j
    have tracePos (j : Fin n) : IsPositiveRV O ((trace j).realize N v) := by
      rw [realize_rvMonomialTerm O hO P]
      exact IsPositiveRV.mul O (isPositiveRV_one O) (positiveValue_list_prod O _
        (fun l => powerPos _ _ (pos l)) _).1
    have traceValue (j : Fin n) : Additive.ofMul (valueCoordinate ((trace j).realize N v)) =
        evalRow ((a j).comp packLinear.symm.toLinearMap)
          (pack (fun i => Additive.ofMul (lab (t i)).2) (fun l => (p l).val)) := by
      let product := ((Finset.univ : Finset (Fin k ⊕ Fin m)).toList.map
        (fun l => P (coefficient j l) (z l))).prod
      have compute : (trace j).realize N v = product := by
        rw [realize_rvMonomialTerm O hO P]
        exact one_mul product
      have pr := positiveValue_list_prod O (fun l => P (coefficient j l) (z l))
        (fun l => powerPos _ _ (pos l)) (Finset.univ : Finset (Fin k ⊕ Fin m)).toList
      have hp : valueCoordinate product = _ := pr.2
      rw [compute, hp, Finset.prod_map_toList]
      change Additive.ofMul (∏ l, valueCoordinate (P (coefficient j l) (z l))) = _
      rw [evalRow, linearTest]
      apply Additive.toMul.injective
      rw [toMul_sum]
      change (∏ l, valueCoordinate (P (coefficient j l) (z l))) = _
      apply Finset.prod_congr rfl
      intro l _
      exact congrArg Additive.toMul ((powerValue (coefficient j l) (z l) (pos l)).trans
        (congrArg (fun t : V => coefficient j l • t) (val l)))
    have testLaw (j : Fin n) : (test j).realize N v ↔ 0 ≤
        evalRow ((a j).comp packLinear.symm.toLinearMap)
          (pack (fun i => Additive.ofMul (lab (t i)).2) (fun l => (p l).val)) := by
      rw [← traceValue]
      have same : (rvSameUnsignedValueFormula rvOneTerm (trace j)).realize N v ↔
          unsignedValue O 1 = unsignedValue O ((trace j).realize N v) :=
        realize_rvSameUnsignedValueFormula O hO P rvOneTerm (trace j) v
      rw [show test j = _ from rfl, SortedFormula.realize_disjunction, realizeLE, same]
      exact one_le_value_of_positive O hO (tracePos j)
    rw [funext_iff]
    apply forall_congr'
    intro j
    cases hq : q j <;> simp [checks, hq, signs, testLaw, SortedFormula.realize_neg]
  have whole : sharp N lab (signInsert b '' D) = ⋃ q : {q // accept q}, cell q.val := by
    ext t
    change ((∀ i, t i ≠ 0) ∧ lab ∘ t ∈ signInsert b '' D) ↔ _
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨nt, y, hy, eq⟩
      have values : (fun i => Additive.ofMul (lab (t i)).2) = y :=
        funext fun i => (congrArg Prod.snd (congrFun eq i)).symm
      refine ⟨⟨_, (law y).mp hy⟩, fun i => ⟨nt i, (congrArg Prod.fst (congrFun eq i)).symm⟩, ?_⟩
      rw [values]
    · rintro ⟨q, nt, eq⟩
      refine ⟨fun i => (nt i).1, _, (law _).mpr (eq.symm ▸ q.property), funext fun i => ?_⟩
      exact Prod.ext (nt i).2.symm rfl
  rw [whole]
  exact isRVSet_iUnion (fun q => cellDef q.val)

/-- For any signed set, the definable pullbacks of its unsigned sections
combine to a pullback of the entire set. -/
theorem isRVSet_sharp_of_semilinear_sections [LinearOrder F] [IsStrictOrderedRing F]
    [Module F V] [IsStrictOrderedModule F V] (neg : rv O (-1) ∈ S.carrier .rv)
    (powerPos : ∀ e t, IsPositiveRV O t → IsPositiveRV O (P e t))
    (powerValue : ∀ e t, IsPositiveRV O t →
      Additive.ofMul (valueCoordinate (P e t)) = e • Additive.ofMul (valueCoordinate t))
    (G : Submodule F V)
    (representatives : ∀ a : G, ∃ t : S.carrier .rv, IsPositiveRV O t.val ∧ Additive.ofMul (valueCoordinate t.val) = a.val)
    {k} (D : Set (Fin k → SignedValueGroup O))
    (semilinear : ∀ b : Fin k → SignTypeˣ, SemilinearOver G (signInsert b ⁻¹' D)) :
    isRVSet N S (sharp N lab D) := by
  let strata (b : Fin k → SignTypeˣ) := signInsert b '' (signInsert b ⁻¹' D)
  have all : sharp N lab D = ⋃ b, sharp N lab (strata b) := by
    ext t
    simp only [sharp, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨nt, ht⟩
      exact ⟨Prod.fst ∘ lab ∘ t, nt, Prod.snd ∘ lab ∘ t, ht, funext fun _ => rfl⟩
    · rintro ⟨b, nt, y, hy, eq⟩
      exact ⟨nt, eq ▸ hy⟩
  rw [all]
  exact isRVSet_iUnion (fun b => isRVSet_sharp_semilinear_stratum O hO S neg powerPos powerValue
    G representatives b _ (semilinear b))

end GeneralizedEuler.Section4
