module

public import Section5.CanonicalVFRank
public import Section5.FixedBaseRVFiberDimension
import all Section5.FixedBaseRVFiberDimension

/-! The RV projection-dimension laws of Lemma 4.2 from the dimension
theory of Macpherson, Marker and Steinhorn, applied to the RV sort with
its induced structure, as in Remark 2.27.

The induced structure names every RV set definable with parameters.
Its unary definable sets are finite unions of convex sets because the
leading-term map is an order-preserving surjection and the valued field
is weakly o-minimal. An alternation of an RV fiber lifts to an
alternation of a valued-field fiber, so the uniform alternation bounds
of the saturated valued field give weak o-minimality of the theory of
the RV sort. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language Set Cardinal

universe z

section Induced

variable {L : Language} {E : Type*} {X : TCsort → Type z} (M : SortedStructure L E X)

/-- The language of the RV sort with its full induced structure: one
relation symbol for each RV set definable with parameters. -/
@[expose] def rvInducedLanguage : Language.{z, z} where
  Functions _ := PEmpty
  Relations n := {D : Set (Fin n → X .rv) //
    SortedDefinableOver M (fun _ => Set.univ) {a : ∀ s, RVVariables (Fin n) s → X s | a .rv ∈ D}}

/-- The RV sort with its full induced structure. -/
@[expose, instance_reducible] def rvInducedStructure : (rvInducedLanguage M).Structure (X .rv) where
  funMap := fun f => PEmpty.elim f
  RelMap := fun R x => x ∈ R.val

variable {M}

private theorem term_eq_var {β : Type*} (t : (rvInducedLanguage M).Term β) :
    ∃ v, t = var v := by
  cases t with
  | var v => exact ⟨v, rfl⟩
  | func f _ => exact PEmpty.elim f

private theorem realize_term_var {β : Type*} (w : β → X .rv) (v : β) :
    letI := rvInducedStructure M
    (var v : (rvInducedLanguage M).Term β).realize w = w v := rfl

/-- Every formula of the induced language defines an RV set definable
with parameters in the sorted structure. -/
theorem sortedDefinable_of_rvInducedFormula {β : Type*} :
    ∀ {n : ℕ} (φ : (rvInducedLanguage M).BoundedFormula β n),
      letI := rvInducedStructure M
      SortedDefinableOver M (fun _ => Set.univ)
        {a : ∀ s, RVVariables (β ⊕ Fin n) s → X s | φ.Realize (a .rv ∘ Sum.inl) (a .rv ∘ Sum.inr)} := by
  letI := rvInducedStructure M
  intro n φ
  have elimEq (a : ∀ s, RVVariables (β ⊕ Fin n) s → X s) :
      Sum.elim (a .rv ∘ Sum.inl) (a .rv ∘ Sum.inr) = a .rv := Sum.elim_comp_inl_inr _
  induction φ with
  | falsum => exact ⟨.falsum, fun _ => Iff.rfl⟩
  | @equal n t₁ t₂ =>
    obtain ⟨v₁, rfl⟩ := term_eq_var t₁
    obtain ⟨v₂, rfl⟩ := term_eq_var t₂
    convert SortedDefinableOver.coordinate_eq (M := M) (A := fun _ => Set.univ)
      (Var := RVVariables (β ⊕ Fin n)) .rv v₁ v₂ using 1
    ext a
    simp only [mem_ofPred_eq, BoundedFormula.Realize, realize_term_var]
    rw [Sum.elim_comp_inl_inr]
  | @rel n l R ts =>
    choose g hg using fun i => term_eq_var (ts i)
    let f (s : TCsort) : RVVariables (Fin l) s → RVVariables (β ⊕ Fin n) s :=
      match s with
      | .vf => PEmpty.elim
      | .rv => g
    convert R.property.pullback_relabel f using 1
    ext a
    simp only [mem_ofPred_eq, BoundedFormula.Realize]
    change (fun i => (ts i).realize (Sum.elim (a .rv ∘ Sum.inl) (a .rv ∘ Sum.inr))) ∈ R.val ↔ _
    rw [Sum.elim_comp_inl_inr]
    have e : (fun i => (ts i).realize (a .rv)) = a .rv ∘ g := by
      funext i
      rw [hg i]
      rfl
    rw [e]
  | imp φ ψ ihφ ihψ =>
    convert (ihφ elimEq).compl.union (ihψ elimEq) using 1
    ext a
    simp only [mem_ofPred_eq, BoundedFormula.realize_imp, mem_union, mem_compl_iff]
    tauto
  | @all n φ ih =>
    have h := ih (fun a => Sum.elim_comp_inl_inr _)
    let f (s : TCsort) : RVVariables (β ⊕ Fin (n + 1)) s →
        AddSortedVar (RVVariables (β ⊕ Fin n)) .rv s :=
      match s with
      | .vf => PEmpty.elim
      | .rv => Sum.elim (fun b => .inl (.inl b))
          (Fin.lastCases (.inr ⟨rfl⟩) (fun j => .inl (.inr j)))
    have hQ := (h.compl.pullback_relabel f).project_one .rv
    convert hQ.compl using 1
    ext a
    simp only [mem_ofPred_eq, BoundedFormula.realize_all, mem_compl_iff, not_exists, not_not]
    refine forall_congr' fun y => ?_
    apply Eq.to_iff
    congr 1
    · funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        show a .rv (Sum.inr j) = extendSortedAssignment a y .rv (f .rv (Sum.inr j.castSucc))
        simp only [f, Sum.elim_inr, Fin.lastCases_castSucc]
        rfl
      · simp only [Function.comp_apply, Fin.snoc_last]
        show y = extendSortedAssignment a y .rv (f .rv (Sum.inr (Fin.last n)))
        simp only [f, Sum.elim_inr, Fin.lastCases_last]
        rfl

/-- Fixing some RV coordinates of a set definable with parameters gives
a set definable with parameters. -/
theorem sortedDefinable_fix_rv {γ δ : Type*} {S : Set (∀ s, RVVariables (γ ⊕ δ) s → X s)}
    (hS : SortedDefinableOver M (fun _ => Set.univ) S) (c : γ → X .rv) :
    SortedDefinableOver M (fun _ => Set.univ)
      {a : ∀ s, RVVariables δ s → X s |
        (fun s => match s with | .vf => PEmpty.elim | .rv => Sum.elim c (a .rv)) ∈ S} := by
  obtain ⟨ψ, hψ⟩ := hS
  let g (s : TCsort) : ((Set.univ : Set (X s)) : Type z) ⊕ RVVariables (γ ⊕ δ) s →
      ((Set.univ : Set (X s)) : Type z) ⊕ RVVariables δ s :=
    match s with
    | .vf => Sum.elim Sum.inl PEmpty.elim
    | .rv => Sum.elim Sum.inl (Sum.elim (fun x => .inl ⟨c x, mem_univ _⟩) Sum.inr)
  refine ⟨ψ.relabel g, fun a => (hψ _).trans ?_⟩
  rw [SortedFormula.realize_relabel]
  apply Eq.to_iff
  congr 1
  funext s w
  cases s with
  | vf => rcases w with p | e
          · rfl
          · exact e.elim
  | rv => rcases w with p | (x | d)
          · rfl
          · rfl
          · rfl

end Induced

section Canonical

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{z,z}} [L.Structure K] {E : Type z} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "N" => canonicalStructure (L := L) O hO power

private def rvPair {Y : TCsort → Type*} (x y : Y .rv) : SortedArgs Y [.rv, .rv] :=
  Fin.cases x (Fin.cases y (fun i => i.elim0))

/-- The order of the RV sort as a relation symbol of the induced language. -/
def rvOrderRelation : (rvInducedLanguage N).Relations 2 :=
  ⟨{w | (rvLinearOrder O hO).le (w 0) (w 1)},
    ⟨.rel .rvLE (rvPair (.var (.inr 0)) (.var (.inr 1))), fun a => by
      change (rvLinearOrder O hO).le (a .rv 0) (a .rv 1) ↔ (rvLinearOrder O hO).le _ _
      rfl⟩⟩

/-- The order formula of the RV sort. -/
def rvOrderFormula : (rvInducedLanguage N).Formula (Fin 2) :=
  Relations.formula (L := rvInducedLanguage N) (rvOrderRelation (L := L) (hO := hO) (power := power))
    ![var 0, var 1]

set_option linter.style.haveILetI false in
theorem rv_order_formula :
    letI := rvInducedStructure N
    letI := rvLinearOrder O hO
    ∀ x y : RV0 O, x ≤ y ↔ (rvOrderFormula (L := L) (hO := hO) (power := power)).Realize ![x, y] := by
  letI := rvInducedStructure N
  letI := rvLinearOrder O hO
  intro x y
  rfl

set_option linter.style.haveILetI false in
/-- Every set of RV tuples definable with parameters in the sorted
structure is a relation of the induced structure. -/
theorem rvInduced_definable_of_sorted {m : ℕ} (D : Set (Fin m → RV0 O))
    (hD : SortedDefinableOver N (fun _ => Set.univ) {a : ∀ s, RVVariables (Fin m) s → CanonicalSort O s |
      a .rv ∈ D}) :
    letI := rvInducedStructure N
    ∀ P : Set (RV0 O), P.Definable (rvInducedLanguage N) D := by
  letI := rvInducedStructure N
  intro P
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨Relations.formula (L := rvInducedLanguage N) (⟨D, hD⟩ : (rvInducedLanguage N).Relations m)
      (fun i => var (Sum.inr i)), ?_⟩
  ext x
  rfl

set_option linter.style.haveILetI false in
/-- Exchange holds trivially for the induced structure, in which every
point is named. -/
theorem rvInduced_exchange :
    letI := rvInducedStructure N
    HasDefinableClosureExchange (rvInducedLanguage N) (RV0 O) := by
  letI := rvInducedStructure N
  intro A r q hq _
  exfalso
  apply hq
  have hD : SortedDefinableOver N (fun _ => Set.univ)
      {a : ∀ s, RVVariables (Fin 1) s → CanonicalSort O s | a .rv ∈ {w : Fin 1 → RV0 O | w 0 ∈ ({q} : Set (RV0 O))}} :=
    SortedDefinableOver.coordinate_eq_parameter (M := N) (A := fun _ => Set.univ)
      (Var := RVVariables (Fin 1)) .rv 0 ⟨q, mem_univ _⟩
  exact rvInduced_definable_of_sorted _ hD A

variable {I : QuotientInterpretation (convexLanguage L) L E}
  (R : letI := convexStructure O L
    RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
  (repRV : letI := convexStructure O L; ∀ x, R.rep .rv x = rv O x)
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
  {κ : Cardinal.{z}} (sat : letI := convexStructure O L; SaturatedExtension.IsSat (L := convexLanguage L) K κ)
  (hκ : 0 < κ)
  (weak : letI := convexStructure O L
    ∀ U : Set K, (univ : Set K).Definable₁ (convexLanguage L) U → FiniteConvexUnion U)

set_option linter.style.haveILetI false in
include R repRV F hF sat hκ weak in
/-- Each formula of the induced RV structure has a uniform alternation
bound: an alternation of an RV fiber lifts along the leading-term map
to an alternation of a valued-field fiber. -/
theorem rvInduced_alternation_bound {m : ℕ} (φ : (rvInducedLanguage N).Formula (Fin 1 ⊕ Fin m)) :
    letI := rvInducedStructure N
    letI := rvLinearOrder O hO
    ∃ K₀, ∀ b : Fin m → RV0 O, ¬ HasAlternation (formulaFiber φ b) K₀ := by
  letI := rvInducedStructure N
  letI := rvLinearOrder O hO
  letI := convexStructure O L
  classical
  have hS := sortedDefinable_of_rvInducedFormula (M := N) φ
  have hQ := R.definable_preimage_with_all_parameters hS
  let g : TaggedVar (RVVariables ((Fin 1 ⊕ Fin m) ⊕ Fin 0)) → Fin 1 ⊕ Fin m := fun
    | ⟨.rv, .inl w⟩ => w
    | ⟨.rv, .inr i⟩ => i.elim0
    | ⟨.vf, e⟩ => e.elim
  let Q : Set (Fin 1 ⊕ Fin m → K) := {c | φ.Realize (rv O ∘ c)}
  have hQdef : (univ : Set K).Definable (convexLanguage L) Q := by
    convert hQ.preimage_comp g using 1
    ext c
    simp only [Q, mem_preimage, mem_ofPred_eq, Formula.Realize]
    apply Eq.to_iff
    congr 1
    · funext w
      simp only [Function.comp_apply, RealizesQuotientInterpretation.assignment_apply, repRV]
      rfl
    · funext i
      exact i.elim0
  obtain ⟨A0, -, hA0⟩ := Set.definable_iff_finitely_definable.mp hQdef
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA0
  let p := Fintype.card (A0 : Set K)
  let eA := Fintype.equivFin (A0 : Set K)
  let φ' : (convexLanguage L).Formula (Fin 1 ⊕ Fin (m + p)) :=
    ψ.relabel (Sum.elim (fun a => Sum.inr (Fin.natAdd m (eA a)))
      (Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd p j))))
  obtain ⟨K₀, hK₀⟩ := exists_alternation_bound_of_isSat weak (convex_order_formula (O := O) F hF)
    sat hκ φ'
  refine ⟨K₀, fun t ⟨s, mono, par⟩ => ?_⟩
  choose a ha using fun i => rv_surjective O (s i)
  choose c hc using fun j => rv_surjective O (t j)
  apply hK₀ (Fin.append c (Subtype.val ∘ eA.symm))
  refine ⟨a, fun i i' hii' => ?_, fun i => ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    have h1 := (rv_le_rv_iff O hO).mpr (Or.inl hle)
    rw [ha, ha] at h1
    exact (not_le.mpr (mono hii')) h1
  · rw [← par i]
    have eval : (Sum.elim (fun _ : Fin 1 => a i) (Fin.append c (Subtype.val ∘ eA.symm)) ∘
        (Sum.elim (fun a => Sum.inr (Fin.natAdd m (eA a)))
          (Sum.elim Sum.inl (fun j => Sum.inr (Fin.castAdd p j))))) =
        Sum.elim Subtype.val (Sum.elim (fun _ : Fin 1 => a i) c) := by
      funext q
      rcases q with q | (q | q)
      · simp
      · rfl
      · show Fin.append c (Subtype.val ∘ eA.symm) (Fin.castAdd p q) = c q
        exact Fin.append_left _ _ _
    change (ψ.relabel _).Realize _ ↔ _
    rw [Formula.realize_relabel, eval]
    have h : (Sum.elim (fun _ => a i) c) ∈ Q ↔
        ψ.Realize (Sum.elim Subtype.val (Sum.elim (fun _ => a i) c)) :=
      Set.ext_iff.mp hψ (Sum.elim (fun _ => a i) c)
    rw [← h]
    change φ.Realize (rv O ∘ Sum.elim (fun _ => a i) c) ↔ φ.Realize (Sum.elim (fun _ => s i) t)
    apply Eq.to_iff
    congr 1
    funext q
    rcases q with q | q
    · exact ha i
    · exact hc q

set_option linter.style.haveILetI false in
include R repRV F hF sat hκ weak in
/-- The RV sort with its induced structure has a weakly o-minimal theory. -/
theorem rvInduced_hasWeaklyOMinimalTheory :
    letI := rvInducedStructure N
    letI := rvLinearOrder O hO
    HasWeaklyOMinimalTheory (rvInducedLanguage N) (M := RV0 O) (rvOrderFormula (L := L) (hO := hO) (power := power)) := by
  letI := rvInducedStructure N
  letI := rvLinearOrder O hO
  exact ⟨rv_order_formula, fun _ _ _ hN equiv => isWeaklyOMinimalStructure_of_alternation_bounds
    rv_order_formula hN (fun φ => rvInduced_alternation_bound R repRV F hF sat hκ weak φ) equiv⟩

set_option linter.style.haveILetI false in
include R repRV F hF sat hκ weak in
/-- The ordinary RV projection-dimension laws used for Lemma 4.2, from
Macpherson–Marker–Steinhorn, Corollary 4.4 and Theorem 4.7 applied to
the RV sort with its induced structure. -/
theorem ordinaryRVProjectionLaws_of_mms (mms44 : MMSFiniteUnionDimension.{z})
    (mms47 : MMSBijectionDimension.{z}) :
    letI := rvOrderTopology O hO
    OrdinaryRVProjectionLaws (canonicalStructure (L := L) O hO power) := by
  letI := rvInducedStructure N
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  haveI : OrderTopology (RV0 O) := ⟨rfl⟩
  haveI : DenselyOrdered (RV0 O) := rv_denselyOrdered (O := O) hO
  haveI : NoMinOrder (RV0 O) := (rv_noEndpoints (O := O) hO).1
  haveI : NoMaxOrder (RV0 O) := (rv_noEndpoints (O := O) hO).2
  classical
  have hW := rvInduced_hasWeaklyOMinimalTheory R repRV F hF sat hκ weak
  have hX := rvInduced_exchange (L := L) (hO := hO) (power := power)
  refine ⟨?_, ?_⟩
  · intro m J Fs A k hA hk
    have defA (i : J) (hi : i ∈ Fs) : (univ : Set (RV0 O)).Definable (rvInducedLanguage N) (A i) :=
      rvInduced_definable_of_sorted (A i) (hA i hi) univ
    induction Fs using Finset.induction_on with
    | empty => simp
    | insert a Fs ha ih =>
      rw [Finset.set_biUnion_insert]
      have biUnionDef : ∀ G : Finset J, (∀ i ∈ G, (univ : Set (RV0 O)).Definable
          (rvInducedLanguage N) (A i)) → (univ : Set (RV0 O)).Definable (rvInducedLanguage N)
            (⋃ i ∈ G, A i) := by
        intro G
        induction G using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
          exact Set.definable_empty
        | insert b G _ ihG =>
          intro h
          rw [Finset.set_biUnion_insert]
          exact (h b (Finset.mem_insert_self _ _)).union
            (ihG fun i hi => h i (Finset.mem_insert_of_mem hi))
      have dRest := biUnionDef Fs (fun i hi => defA i (Finset.mem_insert_of_mem hi))
      rw [mms44 (rvInducedLanguage N) (RV0 O) _ hW hX _ _
        (defA a (Finset.mem_insert_self _ _)) dRest]
      exact max_le (hk a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
          (fun i hi => hk i (Finset.mem_insert_of_mem hi))
          (fun i hi => defA i (Finset.mem_insert_of_mem hi)))
  · rintro m n A B ⟨e, he⟩
    let G : Set (Fin m ⊕ Fin n → RV0 O) :=
      {v | ∃ x : A, x.val = v ∘ Sum.inl ∧ (e x).val = v ∘ Sum.inr}
    let G' : Set (Fin (m + n) → RV0 O) := (fun w => w ∘ finSumFinEquiv) ⁻¹' G
    have hG' : SortedDefinableOver N (fun _ => Set.univ)
        {a : ∀ s, RVVariables (Fin (m + n)) s → CanonicalSort O s | a .rv ∈ G'} := by
      have h := he.pullback_relabel (W := RVVariables (Fin (m + n))) (fun s => match s with
        | .vf => PEmpty.elim
        | .rv => finSumFinEquiv)
      convert h using 1
      ext a
      exact Iff.rfl
    have hG : (univ : Set (RV0 O)).Definable (rvInducedLanguage N) G := by
      convert (rvInduced_definable_of_sorted G' hG' univ).preimage_comp finSumFinEquiv.symm using 1
      ext v
      have e : (v ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv = v := by
        funext q
        simp
      show v ∈ G ↔ (v ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∈ G
      rw [e]
    have hAdef : (univ : Set (RV0 O)).Definable (rvInducedLanguage N) A := by
      convert hG.image_comp Sum.inl using 1
      ext x
      constructor
      · intro hx
        exact ⟨Sum.elim x (e ⟨x, hx⟩).val, ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨y, hy1, -⟩, rfl⟩
        show v ∘ Sum.inl ∈ A
        rw [← hy1]
        exact y.property
    have hBdef : (univ : Set (RV0 O)).Definable (rvInducedLanguage N) B := by
      convert hG.image_comp Sum.inr using 1
      ext x
      constructor
      · intro hx
        refine ⟨Sum.elim (e.symm ⟨x, hx⟩).val x, ⟨e.symm ⟨x, hx⟩, rfl, ?_⟩, rfl⟩
        rw [Equiv.apply_symm_apply]
        rfl
      · rintro ⟨v, ⟨y, -, hy2⟩, rfl⟩
        show v ∘ Sum.inr ∈ B
        rw [← hy2]
        exact (e y).property
    exact mms47 (rvInducedLanguage N) (RV0 O) _ hW hX A B e hAdef hBdef hG

end Canonical

end GeneralizedEuler.Section5
