module

public import Section5.PositioningLeafLabelFunctions
public import Section5.LocalPositioningLeafSchemes
public import Section5.UnaryDiscPartitionBridge
public import Section5.UnaryTagReindexing
public import Section5.NestedGeneratedBases
public import Section2.FieldReduct
public import Section2.CanonicalRecovery
public import Section3.DerivativeFormula
public import Section3.PiecewiseFunctions
public import Section3.FixedHolly
public import Section3.Atomicity
import all Section2.RecoveredValuedField
import all Section3.AtomicIntervals
public import Section3.CriticalFamilies
public import Section3.PiecewiseOrderCalculus

/-! Separate the unary chart inputs from the first-order
construction of leaf labels. The inputs are applied over the
original base with the RV tuple named. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

theorem vf_carrier_named_rv {I : Type} (p : SortedAssignment Z (RVVariables I)) :
    ((𝓜).termGenerated (namedTuple S p)).carrier .vf = S.carrier .vf := by
  rw [vf_carrier_termGenerated_eq O hO power]
  have ran : Set.range (namedTuple S p .vf) = S.carrier .vf := by
    ext x
    exact ⟨fun ⟨i, he⟩ => match i with
      | .inl a => he ▸ a.property
      | .inr j => j.elim,
      fun hx => ⟨.inl ⟨x,hx⟩,rfl⟩⟩
  rw [ran]
  exact congrArg SetLike.coe (Substructure.closure_eq (vfReductOfSortedSubstructure O hO power S))

abbrev PositioningBranchData (A : Set K) (f : K → K) : Prop :=
  ∃ (d : K → K) (code : K → RV0 O),
    SortedDefinableOver 𝓜 S.carrier
      {w : SortedAssignment Z (MixedVariables 1 (Empty ⊕ Bool)) |
        w .vf 0 ∈ A ∧ w .rv ∘ Sum.inr = affineData O code d (w .vf 0)} ∧
    (∀ a ∈ A, ∀ b ∈ A, code a = code b → a ≠ b →
      ∃ c ∈ Set.uIcc a b, f a - f b = d c * (a - b)) ∧
    ∀ t, let B := {x ∈ A | code x = t}
      (∀ x ∈ B, ∀ y ∈ B, f x = f y) ∨ (Set.InjOn f B ∧
        ∀ x ∈ B, ∀ y ∈ B, ∀ w ∈ Set.uIcc (f x) (f y), ∃ z ∈ Set.uIcc x y, f z = w)

abbrev PureSmoothPartition (g : K → K) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Set K) (d : Fin m → K → K),
    (∀ x, ∃! j, x ∈ C j) ∧ ∀ j,
    (S.carrier .vf).Definable₁ L (C j) ∧ MonotonePiece g (C j) ∧
    ((∀ x ∈ C j, HasOrderDerivativeAt g x (d j x)) ∨ (∀ x ∈ C j, d j x = 0)) ∧
    (∀ a ∈ C j, ∀ b ∈ C j, a ≠ b → ∃ c ∈ Set.uIcc a b, g a - g b = d j c * (a - b)) ∧
    (∀ a ∈ C j, ∀ b ∈ C j, ∀ w ∈ Set.uIcc (g a) (g b), ∃ c ∈ Set.uIcc a b, g c = w)

private theorem fixed_base_sorted_holly_components
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {A : Set K} (defA : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ A})
    {cells : Finset (Set K)} (hnf : IsHollyDecomposition O A cells) :
    ∀ C ∈ cells, SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ C} := by
  let U := MixedVariables 1 Empty
  let D (C : Set K) := SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ C}
  apply holly_components_of_first_component O D _ (fun hu hv => hu.inter hv.compl) defA hnf
  intro C defC
  let W := SumVariables U (SumVariables U U)
  have lift (ren : ∀ s, U s → W s) := defC.pullback_relabel ren
  let left : ∀ s, U s → W s := fun _ => Sum.inr ∘ Sum.inl
  let mid : ∀ s, U s → W s := fun _ => Sum.inr ∘ Sum.inr
  have le (x y : W .vf) : SortedDefinableOver 𝓜 S.carrier
      {w : SortedAssignment Z W | w .vf x ≤ w .vf y} := by
    let φ : L.Formula (Fin 2) := F.le.formula (fun i => .var i)
    let names : Fin 2 → SortedTerm L E (WithBase S.carrier W) .vf := ![.var (.inr x), .var (.inr y)]
    let incl : L →ᴸ convexLanguage L := LHom.sumInl
    let := valuedStructureOfSorted 𝓜 (recoveredRing 𝓜 F.minusOne)
    let : incl.IsExpansionOn K := valuedStructureOfSorted_expansion O hO power _
    refine ⟨liftValuedFormula F.minusOne (incl.onFormula φ) (Sum.elim names Fin.elim0), fun w => ?_⟩
    rw [realize_liftValuedFormula, Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
    unfold φ
    rw [Formula.realize_rel, hF.le]
    rfl
  have test := ((lift left).inter ((le (.inr (.inl 0)) (.inr (.inr 0))).inter
    (le (.inr (.inr 0)) (.inl 0)))).compl.union (lift mid)
  have raw := defC.inter (definable_forall_assignments test)
  unfold D
  convert raw using 1
  ext v
  change (v .vf 0 ∈ C ∧ ∀ a ∈ C, ∀ z, a ≤ z → z ≤ v .vf 0 → z ∈ C) ↔
    v .vf 0 ∈ C ∧ ∀ w : SortedAssignment Z (SumVariables U U),
      ¬ (w .vf (.inl 0) ∈ C ∧ w .vf (.inl 0) ≤ w .vf (.inr 0) ∧ w .vf (.inr 0) ≤ v .vf 0) ∨
      w .vf (.inr 0) ∈ C
  apply and_congr_right
  intro _
  constructor
  · intro yes w
    exact imp_iff_not_or.mp (fun h => yes _ h.1 _ h.2.1 h.2.2)
  · intro yes a ha z az zx
    exact imp_iff_not_or.mpr (yes (appendAssignments (fieldTupleAssignment (fun _ => a))
      (fieldTupleAssignment (fun _ => z)))) ⟨ha,az,zx⟩

/-- Section 3.3 with fixed parameters. Only the field parameters enter
the pure branches. The fixed RV names occur in the selecting formulas. -/
theorem fixed_base_pure_unary_branches [TopologicalSpace K] [OrderTopology K]
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (qe : ∀ {W : TCsort → Type z} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, ψ.realize 𝓜 v ↔ φ.realize 𝓜 v)
    {eps : K} (he : 0 < eps) (small : O.valuation eps < 1)
    (critical : let I := (S.carrier .vf : Type z) ⊕ Unit
      ∀ T : Finset (L.Term (Option I)), ∃ (N : ℕ) (C : (I → K) → Finset K),
        (∅ : Set K).Definable L {v : Option I → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ N) ∧
        ∀ a (j : T), criticalSet (fun y => j.val.realize (fun i => i.elim y a)) ⊆ C a)
    (A : Set K) (f : K → K)
    (graph : DefinableRelation 𝓜 S.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0)) :
    ∃ (n : ℕ) (g : Fin n → K → K),
      (∀ i, (S.carrier .vf).DefinableFun L (fun x : Unit → K => g i (x ()))) ∧
      ∀ x ∈ A, ∃ i, g i x = f x := by
  let I := (S.carrier .vf : Type z) ⊕ Unit
  let J := (S.carrier .rv : Type z)
  let U := MixedVariables 1 Empty
  let W := SumVariables U U
  let ren : ∀ s, WithBase S.carrier W s → FunctionGraphVars I J s
    | .vf => Sum.elim (fun b => some (.inl b)) (Sum.elim (fun _ => some (.inr ())) (fun _ => none))
    | .rv => Sum.elim id (Sum.elim Empty.elim Empty.elim)
  obtain ⟨φ, hφ⟩ := graph
  obtain ⟨n, g, defg, selects⟩ := pure_field_candidates_of_qe O hO power F hF only (φ.relabel ren)
    (qe (φ.relabel ren)) he small critical
  let args (x : K) : I → K := Sum.elim Subtype.val (fun _ => x)
  refine ⟨n, fun i x => g i (args x), ?_, ?_⟩
  · intro i
    obtain ⟨ψ, eval⟩ := empty_definable_iff.mp (defg i)
    apply definable_iff_exists_formula_sum.mpr
    let rename : Option I → (S.carrier .vf : Type z) ⊕ Option Unit
      | none => .inr none
      | some (.inl c) => .inl c
      | some (.inr u) => .inr (some u)
    refine ⟨ψ.relabel rename, Set.ext fun v => ?_⟩
    rw [Set.mem_ofPred_eq, Formula.realize_relabel]
    have e : Sum.elim Subtype.val v ∘ rename = (fun j => j.elim (v none) (args (v (some ())))) := by
      funext j
      rcases j with _ | (c | ⟨⟩) <;> rfl
    rw [e]
    exact Set.ext_iff.mp eval (fun j : Option I => j.elim (v none) (args (v (some ()))))
  · intro x hx
    apply selects (args x) Subtype.val (f x)
    intro y
    let v : SortedAssignment Z W := appendAssignments (fieldTupleAssignment (fun _ => x))
      (fieldTupleAssignment (fun _ => y))
    have asn : (fun s => (graphAssignment O (args x) Subtype.val y) s ∘ ren s) =
        (fun s => Sum.elim Subtype.val (v s)) := by
      funext s j
      rcases j with c | (i | i)
      · cases s <;> rfl
      · cases s
        · rfl
        · exact i.elim
      · cases s
        · rfl
        · exact i.elim
    rw [SortedFormula.realize_relabel, asn, ← hφ v]
    exact ⟨fun h => h.2.symm, fun h => ⟨hx,h.symm⟩⟩

private theorem pure_field_relation_definable (F : OrderedFieldTerms L) (R : K → K → Prop)
    (d : (S.carrier .vf).Definable L {v : Fin 2 → K | R (v 0) (v 1)}) :
    DefinableRelation 𝓜 S.carrier (fun a b : fieldAssignment 1 Z => R (a .vf 0) (b .vf 0)) := by
  let U := MixedVariables 1 Empty
  let W := SumVariables U U
  obtain ⟨φ, eval⟩ := definable_iff_exists_formula_sum.mp d
  let names : S.carrier .vf ⊕ Fin 2 → SortedTerm L E (WithBase S.carrier W) .vf
    | .inl c => .var (.inl c)
    | .inr j => Fin.cases (.var (.inr (.inl 0))) (fun _ => .var (.inr (.inr 0))) j
  let incl : L →ᴸ convexLanguage L := LHom.sumInl
  let := valuedStructureOfSorted 𝓜 (recoveredRing 𝓜 F.minusOne)
  let : incl.IsExpansionOn K := valuedStructureOfSorted_expansion O hO power _
  refine ⟨liftValuedFormula F.minusOne (incl.onFormula φ) (Sum.elim names Fin.elim0), fun w => ?_⟩
  rw [realize_liftValuedFormula, Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
  let x : Fin 2 → K := ![w .vf (.inl 0), w .vf (.inr 0)]
  have eq : (fun j => (names j).realize 𝓜 (fun s => Sum.elim Subtype.val (w s))) =
      Sum.elim Subtype.val x := by
    funext j
    rcases j with c | i
    · rfl
    · fin_cases i <;> rfl
  change R (x 0) (x 1) ↔
    φ.Realize (fun j => (names j).realize 𝓜 (fun s => Sum.elim Subtype.val (w s)))
  rw [eq]
  exact Set.ext_iff.mp eval x

private theorem pure_derivative_definable
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) (g : K → K)
    (defg : (S.carrier .vf).DefinableFun L (fun x : Unit → K => g (x ()))) :
    DefinableRelation 𝓜 S.carrier (fun a b : fieldAssignment 1 Z =>
      HasOrderDerivativeAt g (a .vf 0) (b .vf 0)) := by
  have derivative := definable_order_derivative_family F hF (I := Empty) (fun _ x => g x)
    (defg.comp (g := fun v : Empty ⊕ Unit → K => v ∘ Sum.inr) (fun _ => DefinableFun.proj L))
  let ren : Empty ⊕ Fin 2 → Fin 2 := Sum.elim Empty.elim id
  exact pure_field_relation_definable S F _ (derivative.preimage_comp ren)

/-- Tag a finite partition into smooth monotone field branches using
numerals already in the parameter base. Only the leading term of the
derivative is kept in the RV-valued graph. -/
theorem positioning_data_of_monotone_partition
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : Set K) (f : K → K) {n : ℕ} (C : Fin n → Set K) (g derivative : Fin n → K → K)
    (numerals : ∀ j : ℕ, (j : K) ∈ S.carrier .vf)
    (sub : ∀ i, C i ⊆ A) (cover : ∀ x ∈ A, ∃! i, x ∈ C i) (conv : ∀ i, (C i).OrdConnected)
    (monotone : ∀ i, MonotonePiece f (C i))
    (defC : ∀ i, SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ C i})
    (defG : ∀ i, (S.carrier .vf).DefinableFun L (fun x : Unit → K => g i (x ())))
    (derives : ∀ i, (∀ x ∈ C i, HasOrderDerivativeAt (g i) x (derivative i x)) ∨
      (∀ x ∈ C i, derivative i x = 0))
    (mean : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, a ≠ b →
      ∃ c ∈ Set.uIcc a b, f a - f b = derivative i c * (a - b))
    (ivt : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, ∀ w ∈ Set.uIcc (f a) (f b), ∃ c ∈ Set.uIcc a b, f c = w) :
    PositioningBranchData S A f := by
  classical
  let index (x : K) (hx : x ∈ A) := (cover x hx).exists.choose
  let tag (i : Fin n) : RV0 O := natRVEmbedding O hO i.val
  have distinct : Function.Injective tag := fun _ _ eq => Fin.ext ((natRVEmbedding O hO).injective eq)
  let d (x : K) := if hx : x ∈ A then derivative (index x hx) x else 0
  let code (x : K) := if hx : x ∈ A then tag (index x hx) else 0
  have data (i : Fin n) (x : K) (hx : x ∈ C i) : code x = tag i ∧ d x = derivative i x := by
    have ha := sub i hx
    have eq : index x ha = i := (cover x ha).unique ((cover x ha).exists.choose_spec) hx
    simp [code, d, ha, eq]
  have atIndex (x : K) (hx : x ∈ A) : x ∈ C (index x hx) := (cover x hx).exists.choose_spec
  let W := MixedVariables 1 (Empty ⊕ Bool)
  let U := MixedVariables 1 Empty
  let V := SumVariables W U
  have defD (i : Fin n) : DefinableRelation 𝓜 S.carrier
      (fun a b : fieldAssignment 1 Z => a .vf 0 ∈ C i ∧ derivative i (a .vf 0) = b .vf 0) := by
    unfold DefinableRelation
    rcases derives i with hd | hz
    · have raw := ((defC i).pullback_relabel (fun _ => Sum.inl)).inter
        (pure_derivative_definable S F hF (g i) (defG i))
      convert raw using 1
      ext v
      change (_ ∧ derivative i (v .vf (.inl 0)) = v .vf (.inr 0)) ↔
        (_ ∧ HasOrderDerivativeAt (g i) (v .vf (.inl 0)) (v .vf (.inr 0)))
      exact and_congr_right (fun hx => ⟨fun he => he ▸ hd _ hx, fun he => (hd _ hx).unique he⟩)
    · have raw := ((defC i).pullback_relabel (fun _ => Sum.inl)).inter
        (field_eq_zero_definable O hO power S (V := SumVariables U U) (.inr 0))
      convert raw using 1
      ext v
      change (_ ∧ derivative i (v .vf (.inl 0)) = v .vf (.inr 0)) ↔ (_ ∧ v .vf (.inr 0) = 0)
      apply and_congr_right
      intro hx
      change v .vf (.inl 0) ∈ C i at hx
      rw [hz _ hx, eq_comm]
  let inp : ∀ s, SumVariables U U s → V s
    | .vf => Sum.elim (fun _ => Sum.inl 0) (fun _ => Sum.inr 0)
    | .rv => Sum.elim Empty.elim Empty.elim
  have definablePiece (i : Fin n) : SortedDefinableOver 𝓜 S.carrier
      {w : SortedAssignment Z W | w .vf 0 ∈ C i ∧ w .rv (.inr false) = tag i ∧
        w .rv (.inr true) = rv O (derivative i (w .vf 0))} := by
    let b : S.carrier .rv := ⟨tag i, natRVEmbedding_mem_base O hO power S numerals i.val⟩
    let tagPos : WithBase S.carrier V .rv := .inr (.inl (.inr false))
    have first : SortedDefinableOver 𝓜 S.carrier
        {w : SortedAssignment Z V | w .rv (.inl (.inr false)) = tag i} :=
      ⟨.equal (.var tagPos) (.var (.inl b)), fun _ => Iff.rfl⟩
    have second : SortedDefinableOver 𝓜 S.carrier
        {w : SortedAssignment Z V | w .rv (.inl (.inr true)) = rv O (w .vf (.inr 0))} := by
      let pos : WithBase S.carrier V .rv := .inr (.inl (.inr true))
      let value : WithBase S.carrier V .vf := .inr (.inr 0)
      refine ⟨.equal (.var pos) (rvOfVF (.var value)), fun w => ?_⟩
      rw [SortedFormula.realize, eval_rvOfVF O hO power]
      rfl
    have raw := definable_project_mixed (((defD i).pullback_relabel inp).inter (first.inter second))
    convert raw using 1
    ext w
    change (_ ∧ _ ∧ _) ↔ ∃ z : fieldAssignment 1 Z, (_ ∧ derivative i (w .vf 0) = z .vf 0) ∧
      w .rv (.inr false) = tag i ∧ w .rv (.inr true) = rv O (z .vf 0)
    exact ⟨fun ⟨hx, htag, he⟩ => ⟨fieldTupleAssignment (fun _ => derivative i (w .vf 0)),
      ⟨hx, rfl⟩, htag, he⟩, fun ⟨_, ⟨hx, hz⟩, htag, he⟩ => ⟨hx, htag, hz.symm ▸ he⟩⟩
  refine ⟨d, code, ?_, ?_, ?_⟩
  · convert SortedDefinableOver.iUnion definablePiece using 1
    ext w
    constructor
    · rintro ⟨ha, eq⟩
      let i := index (w .vf 0) ha
      obtain ⟨hc, hd⟩ := data i (w .vf 0) (atIndex _ ha)
      exact Set.mem_iUnion.mpr ⟨i, atIndex _ ha, (congrFun eq false).trans hc,
        (congrFun eq true).trans (congrArg (rv O) hd)⟩
    · intro hw
      obtain ⟨i, hx, ht, hd⟩ := Set.mem_iUnion.mp hw
      obtain ⟨hc, hd'⟩ := data i _ hx
      refine ⟨sub i hx, funext fun b => ?_⟩
      cases b
      · exact ht.trans hc.symm
      · exact hd.trans (congrArg (rv O) hd').symm
  · intro a ha b hb eq ne
    let i := index a ha
    have same := distinct ((data i a (atIndex a ha)).1.symm.trans (eq.trans (data _ b (atIndex b hb)).1))
    have bin : b ∈ C i := same.symm ▸ atIndex b hb
    obtain ⟨c, hc, he⟩ := mean i a (atIndex a ha) b bin ne
    exact ⟨c, hc, ((data i c ((conv i).uIcc_subset (atIndex a ha) bin hc)).2).symm ▸ he⟩
  · intro t B
    by_cases ht : ∃ i, tag i = t
    · obtain ⟨i, hi⟩ := ht
      have eq : B = C i := by
        ext x
        constructor
        · rintro ⟨hx, hcode⟩
          have test := (data _ x (atIndex x hx)).1.symm.trans (hcode.trans hi.symm)
          exact distinct test ▸ atIndex x hx
        · exact fun hx => ⟨sub i hx, (data i x hx).1.trans hi⟩
      rw [eq]
      cases monotone i with
      | const h => exact Or.inl h
      | increasing h => exact Or.inr ⟨h.injOn, ivt i⟩
      | decreasing h => exact Or.inr ⟨h.injOn, ivt i⟩
    · exact Or.inl (fun x hx => (ht ⟨index x hx.1, (data _ x (atIndex x hx.1)).1.symm.trans hx.2⟩).elim)

/-- Refine the pure branches from Section 3 by their smooth monotone
intervals and the intrinsic Holly components. The pieces and the branch
functions retain the original parameters. -/
theorem fixed_base_pure_unary_partition
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : Set K) (f : K → K)
    (graph : DefinableRelation 𝓜 S.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0))
    (normal : ∀ U : Set K, (SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ U}) →
      UnaryValuativeSet O U)
    {n : ℕ} (g : Fin n → K → K)
    (pure : ∀ i, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g i (v ())))
    (cover : ∀ x ∈ A, ∃ i, g i x = f x)
    (calculus : ∀ i, PureSmoothPartition S (g i)) :
    ∃ (m : ℕ) (D : Fin m → Set K) (branch slope : Fin m → K → K),
      (∀ x ∈ A, ∃! i, x ∈ D i) ∧ ∀ i,
        D i ⊆ A ∧ IsValuativeInterval O (D i) ∧ MonotonePiece f (D i) ∧
        SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ D i} ∧
        (S.carrier .vf).DefinableFun L (fun v : Unit → K => branch i (v ())) ∧
        EqOn (branch i) f (D i) ∧
        ((∀ x ∈ D i, HasOrderDerivativeAt (branch i) x (slope i x)) ∨ (∀ x ∈ D i, slope i x = 0)) ∧
        (∀ a ∈ D i, ∀ b ∈ D i, a ≠ b →
          ∃ c ∈ uIcc a b, f a - f b = slope i c * (a - b)) ∧
        (∀ a ∈ D i, ∀ b ∈ D i, ∀ w ∈ uIcc (f a) (f b), ∃ c ∈ uIcc a b, f c = w) := by
  classical
  let unary (x : K) : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => x)
  let total : Set (fieldAssignment 1 Z) := Set.univ
  have defTotal : SortedDefinableOver 𝓜 S.carrier total :=
    ⟨.imp .falsum .falsum, fun _ => ⟨fun _ h => h, fun _ => Set.mem_univ _⟩⟩
  let Agree (i : Fin n) := {x : fieldAssignment 1 Z | x .vf 0 ∈ A ∧ g i (x .vf 0) = f (x .vf 0)}
  have defAgree (i : Fin n) : SortedDefinableOver 𝓜 S.carrier (Agree i) := by
    let r : Option Unit → Fin 2 := fun v => v.elim 1 (fun _ => 0)
    have df : (S.carrier .vf).Definable L {v : Fin 2 → K | g i (v 0) = v 1} := (pure i).preimage_comp r
    have pureGraph := pure_field_relation_definable S F (fun x y => g i x = y) df
    have rel : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
        (x .vf 0 ∈ A ∧ f (x .vf 0) = y .vf 0) ∧ g i (x .vf 0) = y .vf 0) := graph.inter pureGraph
    convert rel.preimage defTotal using 1
    ext v
    change (_ ∧ _) ↔ ∃ y : fieldAssignment 1 Z, y ∈ total ∧ (_ ∧ f (v .vf 0) = y .vf 0) ∧ g i (v .vf 0) = y .vf 0
    exact ⟨fun ⟨hx,he⟩ => ⟨unary (f (v .vf 0)),Set.mem_univ _,⟨hx,rfl⟩,he⟩,
      fun ⟨y,_,⟨hx,hf⟩,hg⟩ => ⟨hx,hg.trans hf.symm⟩⟩
  obtain ⟨P, defP, refines, disjoint, unionP⟩ := disjoint_definable_subcover Agree defAgree
  let B (i : Fin n) := {x : K | unary x ∈ P i}
  have defB (i) : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ B i} := by
    convert defP i using 1
    ext v
    change unary (v .vf 0) ∈ P i ↔ v ∈ P i
    rw [show unary (v .vf 0) = v from fieldAssignment_ext (fun j => by rw [Subsingleton.elim j (0 : Fin 1)]; rfl)]
  have agree (i) {x} (hx : x ∈ B i) : x ∈ A ∧ g i x = f x := refines i hx
  have oneB (x : K) (hx : x ∈ A) : ∃! i, x ∈ B i := by
    obtain ⟨i,hi⟩ := cover x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (unionP.symm ▸ mem_iUnion.mpr ⟨i,show unary x ∈ Agree i from ⟨hx,hi⟩⟩)
    refine ⟨j,hj,fun l hl => ?_⟩
    by_contra ne
    exact Set.disjoint_left.mp (disjoint ne) hl hj
  choose m C d unique data using calculus
  let restricted (i : Fin n) (j : Fin (m i)) := B i ∩ C i j
  have defR (i j) : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ restricted i j} := by
    have dC : (S.carrier .vf).Definable L {v : Fin 2 → K | v 0 ∈ C i j} :=
      (show (S.carrier .vf).Definable L {v : Fin 1 → K | v 0 ∈ C i j} from (data i j).1).preimage_comp (fun _ => 0)
    have raw := (pure_field_relation_definable S F (fun x _ => x ∈ C i j) dC).preimage defTotal
    have dC' : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ C i j} := by
      convert raw using 1
      ext v
      exact ⟨fun hx => ⟨unary 0,Set.mem_univ _,hx⟩,fun ⟨_,_,hx⟩ => hx⟩
    exact (defB i).inter dC'
  choose cells decomp using fun i j => (existsUnique_hollyDecomposition O hO (normal _ (defR i j))).exists
  let Index := (i : Fin n) × (j : Fin (m i)) × (cells i j)
  let idx := Fintype.equivFin Index
  let leaf (z : Index) : Set K := z.2.2.val
  have refineLeaf (z : Index) : leaf z ⊆ restricted z.1 z.2.1 := fun x hx =>
    (decomp z.1 z.2.1).2.1.symm ▸ mem_iUnion₂.mpr ⟨_,z.2.2.property,hx⟩
  have convex (z : Index) : (leaf z).OrdConnected := by
    obtain ⟨lo,hi,_,_,e⟩ := ((decomp z.1 z.2.1).1 _ z.2.2.property).2
    change z.2.2.val.OrdConnected
    rw [e]
    exact valuativeInterval_ordConnected lo hi
  refine ⟨_,fun i => leaf (idx.symm i),fun i => g (idx.symm i).1,
    fun i => d (idx.symm i).1 (idx.symm i).2.1,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,ui⟩ := oneB x hx
    obtain ⟨j,hj,uj⟩ := unique i x
    obtain ⟨C0,hC,hxC⟩ := mem_iUnion₂.mp ((decomp i j).2.1 ▸ show x ∈ restricted i j from ⟨hi,hj⟩)
    let z : Index := ⟨i,j,⟨C0,hC⟩⟩
    refine ⟨idx z,by simpa [leaf,z] using hxC,?_⟩
    intro k hk
    obtain ⟨⟨i',j',C'⟩,rfl⟩ := idx.surjective k
    simp only [Equiv.symm_apply_apply] at hk
    have contained := refineLeaf ⟨i',j',C'⟩ hk
    have ei := ui i' contained.1
    subst i'
    have ej := uj j' contained.2
    subst j'
    have same := ((decomp i j).piece_eq_component O C'.property hk).trans
      ((decomp i j).piece_eq_component O hC hxC).symm
    change idx ⟨i,j,C'⟩ = idx ⟨i,j,⟨C0,hC⟩⟩
    rw [show C' = ⟨C0,hC⟩ from Subtype.ext same]
  · intro i
    let z := idx.symm i
    have iEq : EqOn (g z.1) f (leaf z) := fun _ hx => (agree _ (refineLeaf z hx).1).2
    refine ⟨fun _ hx => (agree _ (refineLeaf z hx).1).1,(decomp z.1 z.2.1).1 _ z.2.2.property,?_,
      fixed_base_sorted_holly_components S F hF (defR z.1 z.2.1) (decomp z.1 z.2.1) _ z.2.2.property,
      pure z.1,iEq,?_,?_,?_⟩
    · cases ((data z.1 z.2.1).2.1.restrict (fun _ hx => (refineLeaf z hx).2)) with
      | const h => exact .const (fun x hx y hy => (iEq hx).symm.trans ((h x hx y hy).trans (iEq hy)))
      | increasing h => exact .increasing (fun x hx y hy hxy => iEq hx ▸ iEq hy ▸ h hx hy hxy)
      | decreasing h => exact .decreasing (fun x hx y hy hxy => iEq hx ▸ iEq hy ▸ h hx hy hxy)
    · rcases (data z.1 z.2.1).2.2.1 with hd | hz
      · exact Or.inl (fun x hx => hd x (refineLeaf z hx).2)
      · exact Or.inr (fun x hx => hz x (refineLeaf z hx).2)
    · intro x hx y hy ne
      have xR := refineLeaf z hx
      have yR := refineLeaf z hy
      rw [← (agree _ xR.1).2, ← (agree _ yR.1).2]
      exact (data z.1 z.2.1).2.2.2.1 x xR.2 y yR.2 ne
    · intro x hx y hy w hw
      have xR := refineLeaf z hx
      have yR := refineLeaf z hy
      rw [← (agree _ xR.1).2, ← (agree _ yR.1).2] at hw
      obtain ⟨u,hu,e⟩ := (data z.1 z.2.1).2.2.2.2 x xR.2 y yR.2 w hw
      exact ⟨u,hu, (agree _ (refineLeaf z ((convex z).uIcc_subset hx hy hu)).1).2.symm.trans e⟩

theorem positioning_data_of_pure_branches
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : Set K) (f : K → K)
    (graph : DefinableRelation 𝓜 S.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0))
    (numerals : ∀ j : ℕ, (j : K) ∈ S.carrier .vf)
    (normal : ∀ U : Set K, (SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ U}) →
      UnaryValuativeSet O U)
    {n : ℕ} (g : Fin n → K → K)
    (pure : ∀ i, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g i (v ())))
    (cover : ∀ x ∈ A, ∃ i, g i x = f x)
    (calculus : ∀ i, PureSmoothPartition S (g i)) :
    PositioningBranchData S A f := by
  obtain ⟨_,D,g',d',one,pieces⟩ := fixed_base_pure_unary_partition S F hF A f graph normal g pure cover calculus
  have convex (i) : (D i).OrdConnected := by
    obtain ⟨lo,hi,_,_,he⟩ := (pieces i).2.1.2
    exact he ▸ valuativeInterval_ordConnected lo hi
  exact positioning_data_of_monotone_partition S F hF A f D g' d' numerals
    (fun i => (pieces i).1) one convex (fun i => (pieces i).2.2.1)
    (fun i => (pieces i).2.2.2.1) (fun i => (pieces i).2.2.2.2.1)
    (fun i => (pieces i).2.2.2.2.2.2.1) (fun i => (pieces i).2.2.2.2.2.2.2.1)
    (fun i => (pieces i).2.2.2.2.2.2.2.2)

/-- A common fixed-base field partition for the function and derivative
of Remark 3.30. The same proof applies to any pair of unary graphs.
Only singleton pieces are removed from the common Holly refinement. -/
theorem fixed_base_common_holly_partition_of_qe [TopologicalSpace K] [OrderTopology K]
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (qe : ∀ {W : TCsort → Type z} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, ψ.realize 𝓜 v ↔ φ.realize 𝓜 v)
    {eps : K} (he : 0 < eps) (small : O.valuation eps < 1)
    (critical : let I := (S.carrier .vf : Type z) ⊕ Unit
      ∀ T : Finset (L.Term (Option I)), ∃ (N : ℕ) (C : (I → K) → Finset K),
        (∅ : Set K).Definable L {v : Option I → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ N) ∧
        ∀ a (j : T), criticalSet (fun y => j.val.realize (fun i => i.elim y a)) ⊆ C a)
    (normal : ∀ U : Set K, (SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ U}) →
      UnaryValuativeSet O U)
    (calculus : ∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition S g)
    (A : Set K) (f : Bool → K → K)
    (graphs : ∀ b, DefinableRelation 𝓜 S.carrier (fun a c : fieldAssignment 1 Z =>
      a .vf 0 ∈ A ∧ f b (a .vf 0) = c .vf 0)) :
    ∃ (B : Set K) (m : ℕ) (D : Fin m → Set K),
      B ⊆ A ∧ B.Finite ∧ SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ B} ∧
      (∀ x ∈ A \ B, ∃! i, x ∈ D i) ∧ ∀ i,
        D i ⊆ A \ B ∧ (D i).Infinite ∧ IsValuativeInterval O (D i) ∧
        SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ D i} ∧
        ∀ b, ContinuousOn (f b) (D i) ∧ MonotonePiece (f b) (D i) ∧
          ∃ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) ∧ EqOn g (f b) (D i) := by
  classical
  choose k cand defCand covers using fun b : Bool =>
    fixed_base_pure_unary_branches S F hF only qe he small critical A (f b) (graphs b)
  have part (b : Bool) := fixed_base_pure_unary_partition S F hF A (f b) (graphs b)
    normal (cand b) (defCand b) (covers b) (fun i => calculus _ (defCand b i))
  obtain ⟨m,C,g,c,one,data⟩ := part false
  obtain ⟨k,E,h,d,one',data'⟩ := part true
  let X (i : Fin m × Fin k) := C i.1 ∩ E i.2
  have sub (i) : X i ⊆ A := inter_subset_left.trans (data i.1).1
  have defX (i) : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ X i} :=
    (data i.1).2.2.2.1.inter (data' i.2).2.2.2.1
  have unique (x) (hx : x ∈ A) : ∃! i, x ∈ X i := by
    obtain ⟨i,hi,ui⟩ := one x hx
    obtain ⟨j,hj,uj⟩ := one' x hx
    exact ⟨(i,j),⟨hi,hj⟩,fun y hy => Prod.ext (ui y.1 hy.1) (uj y.2 hy.2)⟩
  let Bad := {i : Fin m × Fin k // (X i).Finite}
  let Good := {i : Fin m × Fin k // (X i).Infinite}
  let B := ⋃ i : Bad, X i.val
  have dB : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ B} := by
    convert SortedDefinableOver.iUnion (fun i : Bad => defX i.val) using 1
    ext v
    simp [B]
  let e := Fintype.equivFin Good
  have good (i : Good) : X i.val ⊆ A \ B := by
    intro x hx
    have ha := sub i.val hx
    refine ⟨ha,fun hb => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    obtain ⟨a,_,un⟩ := unique x ha
    exact i.property ((un i.val hx).trans (un j.val hj).symm ▸ j.property)
  have continuous_branch {D : Set K} {g' f' c' : K → K} (iv : IsValuativeInterval O D)
      (eq : EqOn g' f' D)
      (diff : (∀ x ∈ D, HasOrderDerivativeAt g' x (c' x)) ∨ ∀ x ∈ D, c' x = 0)
      (mean : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∃ c ∈ uIcc a b, f' a - f' b = c' c * (a-b)) :
      ContinuousOn f' D := by
    rcases diff with der | zero
    · exact ContinuousOn.congr (fun x hx => (continuousAt_of_hasOrderDerivativeAt (der x hx)).continuousWithinAt) eq.symm
    · obtain ⟨x,hx⟩ := iv.1
      obtain ⟨l,u,_,_,he⟩ := iv.2
      have cv : D.OrdConnected := he ▸ valuativeInterval_ordConnected l u
      apply (continuousOn_const : ContinuousOn (fun _ : K => f' x) D).congr
      intro y hy
      by_cases hxy : y = x
      · exact congrArg f' hxy
      · obtain ⟨t,ht,h⟩ := mean y hy x hx hxy
        rw [zero t (cv.uIcc_subset hy hx ht),zero_mul] at h
        exact sub_eq_zero.mp h
  refine ⟨B,_,fun i => X (e.symm i).val,iUnion_subset (fun i => sub i.val),
    finite_iUnion (fun i : Bad => i.property),dB,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,un⟩ := unique x hx.1
    have inf : (X i).Infinite := fun h => hx.2 (mem_iUnion_of_mem (⟨i,h⟩ : Bad) hi)
    let j : Good := ⟨i,inf⟩
    refine ⟨e j,by simpa only [Equiv.symm_apply_apply] using hi,fun a ha => ?_⟩
    rw [←e.apply_symm_apply a]
    exact congrArg e (Subtype.ext (un (e.symm a).val ha))
  · intro q
    let i := e.symm q
    obtain ⟨_,a,ma,_,dg,eg,sg,mg,_⟩ := data i.val.1
    obtain ⟨_,b,mb,_,dh,eh,sh,mh,_⟩ := data' i.val.2
    refine ⟨good i,i.property,a.inter O b i.property.nonempty,defX i.val,fun j => ?_⟩
    cases j
    · exact ⟨(continuous_branch a eg sg mg).mono inter_subset_left,ma.restrict inter_subset_left,
        _,dg,eg.mono inter_subset_left⟩
    · exact ⟨(continuous_branch b eh sh mh).mono inter_subset_right,mb.restrict inter_subset_right,
        _,dh,eh.mono inter_subset_right⟩

/-- The positioning and chart input over any fixed base follows from
sorted QE, the unary normal form, and the pure ordered-field results. -/
theorem positioning_branch_data_of_qe [TopologicalSpace K] [OrderTopology K]
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (qe : ∀ {W : TCsort → Type z} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, ψ.realize 𝓜 v ↔ φ.realize 𝓜 v)
    {eps : K} (he : 0 < eps) (small : O.valuation eps < 1)
    (critical : let I := (S.carrier .vf : Type z) ⊕ Unit
      ∀ T : Finset (L.Term (Option I)), ∃ (N : ℕ) (C : (I → K) → Finset K),
        (∅ : Set K).Definable L {v : Option I → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ N) ∧
        ∀ a (j : T), criticalSet (fun y => j.val.realize (fun i => i.elim y a)) ⊆ C a)
    (normal : ∀ U : Set K, (SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ U}) →
      UnaryValuativeSet O U)
    (calculus : ∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition S g)
    (A : Set K) (f : K → K)
    (graph : DefinableRelation 𝓜 S.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0)) : PositioningBranchData S A f := by
  obtain ⟨_, g, pure, cover⟩ := fixed_base_pure_unary_branches S F hF only qe he small critical A f graph
  have numerals (j : ℕ) : (j : K) ∈ S.carrier .vf := by
    let B := vfReductOfSortedSubstructure O hO power S
    exact (mem_subfieldOfFieldSubstructure F hF B _).mp (natCast_mem (subfieldOfFieldSubstructure F hF B) j)
  exact positioning_data_of_pure_branches S F hF A f graph numerals normal g pure cover
    (fun i => calculus (g i) (pure i))

/-- The branchwise mean and intermediate value properties are applied
over the base with the RV parameters named. -/
structure PositioningChartHypotheses where
  saturatedRV : ∀ I : Type, Finite I → RealizesFinitelySatisfiableTypes 𝓜
    (WithBase S.carrier (RVVariables I)) (BaseAssignments S.carrier (RVVariables I))
  saturatedCenters : ∀ I : Type, Finite I → RealizesFinitelySatisfiableTypes 𝓜
    (CenterTestVariables S.carrier I) (CenterTestAssignments S.carrier I)
  saturatedLocalCenters : ∀ I : Type, Finite I → ∀ p : SortedAssignment Z (RVVariables I),
    let T := (𝓜).termGenerated (namedTuple S p)
    RealizesFinitelySatisfiableTypes 𝓜 (CenterTestVariables T.carrier (Empty ⊕ Bool))
      (CenterTestAssignments T.carrier (Empty ⊕ Bool))
  immediate : ∀ x y : K, (∀ c : S.carrier .vf, rv O (x-c.val) = rv O (y-c.val)) →
    SameUnaryType 𝓜 (S.carrier .vf) x y
  localImmediate : ∀ I : Type, Finite I → ∀ p : SortedAssignment Z (RVVariables I),
    let T := (𝓜).termGenerated (namedTuple S p)
    ∀ x y : K, (∀ c : T.carrier .vf, rv O (x-c.val) = rv O (y-c.val)) →
      SameUnaryType 𝓜 (T.carrier .vf) x y
  branches : ∀ (I : Type), Finite I → ∀ p : SortedAssignment Z (RVVariables I),
    let T := (𝓜).termGenerated (namedTuple S p)
    ∀ (D : Set K) (f : K → K),
      DefinableRelation 𝓜 T.carrier (fun a b : fieldAssignment 1 Z =>
        a .vf 0 ∈ D ∧ f (a .vf 0) = b .vf 0) →
      PositioningBranchData T D f

private theorem generated_base_emptyRV (p : SortedAssignment Z (RVVariables Empty)) :
    (𝓜).termGenerated (namedTuple S p) = S := by
  apply sortedSubstructure_eq_of_carriers
  intro s
  apply Set.Subset.antisymm
  · apply termGenerated_carrier_subset_of_generators _ _ _ s
    intro t i
    rcases i with c | i
    · exact c.property
    · cases t <;> exact i.elim
  · intro x hx
    exact ((𝓜).termGeneratedAssignment (namedTuple S p) s (.inl ⟨x,hx⟩)).property

private theorem PositioningChartHypotheses.fixed_branches
    (chart : PositioningChartHypotheses S) (D : Set K) (f : K → K)
    (graph : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ D ∧ f (x .vf 0) = y .vf 0)) : PositioningBranchData S D f := by
  let p : SortedAssignment Z (RVVariables Empty) := fun s => match s with
    | .vf => PEmpty.elim
    | .rv => Empty.elim
  have H := chart.branches Empty inferInstance p D f
  rw [generated_base_emptyRV S p] at H
  exact H graph

/-- Unary field tests with parameters from either sort of the fixed base. -/
@[expose] def fixedBaseUnaryTests : Set (Set K) :=
  {D | SortedDefinableOver 𝓜 S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ D}}

private theorem disjoint_base_of_disc_in_atom [DenselyOrdered O.ValueGroup]
    {A : Set K} (atom : GeneratesType (fixedBaseUnaryTests S) A)
    {c : K} {r : O.ValueGroup} (hr : r ≠ 0) (disc : openDisc O c r ⊆ A) :
    Disjoint (S.carrier .vf) (openDisc O c r) := by
  apply Set.disjoint_left.mpr
  intro x old hx
  have defPoint : ({x} : Set K) ∈ fixedBaseUnaryTests S :=
    ⟨.equal (.var (.inr 0)) (.var (.inl ⟨x,old⟩)), fun _ => Iff.rfl⟩
  obtain ⟨y,hy,z,hz,ne⟩ := openDisc_nontrivial O c hr
  have eq (a : K) (ha : a ∈ openDisc O c r) : a = x :=
    (atom.uniform {x} defPoint x (disc hx) a (disc ha)).mp rfl
  exact ne ((eq y hy).trans (eq z hz).symm)

/-- Unary bijections between atoms over the fixed two-sorted base
preserve discs in both directions. The branch construction uses
the same parameters as the atoms. -/
theorem PositioningChartHypotheses.discToDiscOn_atoms [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S) {A B : Set K} {f g : K → K}
    (a : GeneratesType (fixedBaseUnaryTests S) A)
    (bij : BijOn f A B) (inv : InvOn g f A B)
    (forward : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ A ∧ f (x .vf 0) = y .vf 0)) : DiscToDiscOn O A B f g := by
  have back : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ B ∧ g (x .vf 0) = y .vf 0) := by
    apply forward.transpose.congr
    intro x y
    constructor
    · rintro ⟨hy, he⟩
      exact ⟨he ▸ bij.mapsTo hy, he ▸ inv.1 hy⟩
    · rintro ⟨hx, he⟩
      obtain ⟨t,ht,h⟩ := bij.surjOn hx
      have e : y .vf 0 = t := he.symm.trans (h ▸ inv.1 ht)
      exact ⟨e ▸ ht, e ▸ h⟩
  have b : GeneratesType (fixedBaseUnaryTests S) B := by
    rw [← bij.image_eq]
    refine ⟨a.nonempty.image f,?_⟩
    rintro D (d : SortedDefinableOver 𝓜 S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ D})
      _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have pull : A ∩ f ⁻¹' D ∈ fixedBaseUnaryTests S := by
      obtain ⟨φ,hφ⟩ := forward.preimage d
      refine ⟨φ,fun w => ?_⟩
      apply Iff.trans _ (hφ w)
      change w .vf 0 ∈ A ∩ f ⁻¹' D ↔
        ∃ v : fieldAssignment 1 Z, v .vf 0 ∈ D ∧ w .vf 0 ∈ A ∧ f (w .vf 0) = v .vf 0
      exact ⟨fun ⟨ha,hd⟩ => ⟨fieldTupleAssignment (fun _ => f (w .vf 0)),hd,ha,rfl⟩,
        fun ⟨v,hd,ha,he⟩ => ⟨ha,show f (w .vf 0) ∈ D from he.symm ▸ hd⟩⟩
    have same := a.uniform _ pull x hx y hy
    exact ⟨fun h => (same.mp ⟨hx,h⟩).2,fun h => (same.mpr ⟨hy,h⟩).2⟩
  obtain ⟨d,t,defG,mvt,ivt⟩ := PositioningChartHypotheses.fixed_branches S chart A f forward
  obtain ⟨d',t',defG',mvt',ivt'⟩ := PositioningChartHypotheses.fixed_branches S chart B g back
  have H := discToDisc_refine O bij inv (S := Set.univ) (T := Set.univ)
    (fun _ _ hr sub => unary_image_of_branch_data_on_disjoint_disc O hO power S
      chart.immediate A f d t defG mvt ivt hr (fun x hx => (sub hx).1)
      (disjoint_base_of_disc_in_atom S a hr (fun x hx => (sub hx).1)))
    (fun _ _ hr sub => unary_image_of_branch_data_on_disjoint_disc O hO power S
      chart.immediate B g d' t' defG' mvt' ivt' hr (fun x hx => (sub hx).1)
      (disjoint_base_of_disc_in_atom S b hr (fun x hx => (sub hx).1)))
  simpa [bij.image_eq] using H

/-- Lemma 3.36 for an atomic open disc over the fixed two-sorted base.
Its slope comes from the same definable branch data used for the
unary comparison. -/
theorem PositioningChartHypotheses.atom_openDisc_affine [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S) {a b : K} {r s : O.ValueGroup} (hr : r ≠ 0)
    {f : K → K} (atom : GeneratesType (fixedBaseUnaryTests S) (openDisc O a r))
    (bij : BijOn f (openDisc O a r) (openDisc O b s))
    (graph : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ openDisc O a r ∧ f (x .vf 0) = y .vf 0)) :
    ∃ u : RV O, RVAffineOn O (openDisc O a r) f u ∧
      ValAffineOn O (openDisc O a r) f (unsignedValueUnit O u) ∧
      s = (unsignedValueUnit O u : O.ValueGroup) * r := by
  let D := openDisc O a r
  obtain ⟨d,t,defG,mvt,_⟩ := PositioningChartHypotheses.fixed_branches S chart D f graph
  have tags := affineData_eq_on_disjoint_disc O hO power S chart.immediate D d t defG hr Subset.rfl
    (disjoint_base_of_disc_in_atom S atom hr Subset.rfl)
  have conv := valuativeDisc_ordConnected O hO a (Set.Iio r) (fun _ _ hab hb => hab.trans_lt hb)
  obtain ⟨u,_,aff⟩ := unary_affine_of_constant_data O D D f d t Subset.rfl conv
    (openDisc_nontrivial O a hr) bij.injOn a tags mvt
  exact ⟨u,aff,aff.toValAffine O,radius_eq_shift_mul O hr
    ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero bij.image_eq (aff.toValAffine O)⟩

/-- The branch data that prepare positioning maps also supply the
chart partitions for mixed unary bijections. Fixing the RV labels
keeps the original VF sort, so the immediate movers apply on every
disc avoiding that field base. -/
private theorem PositioningChartHypotheses.unary_chart_partition_fin [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {m n : ℕ} {A : Set (K × (Fin m → RV0 O))} {B : Set (K × (Fin n → RV0 O))} (e : A ≃ B)
    (sat : RealizesFinitelySatisfiableTypes 𝓜
      (WithBase S.carrier (SumVariables (RVVariables (Fin m ⊕ Fin n)) (MixedVariables 2 Empty)))
      (BaseAssignments S.carrier (SumVariables (RVVariables (Fin m ⊕ Fin n)) (MixedVariables 2 Empty))))
    (graph : UnaryMixedGraphDefinable O hO power S e) :
    ∃ (I : Type) (_ : Finite I), Nonempty (UnaryChartPartition O hO power S e I) := by
  classical
  let P := RVVariables (Fin m ⊕ Fin n)
  let U := MixedVariables 1 Empty
  let f (a : K × (Fin m → RV0 O)) : K × (Fin n → RV0 O) :=
    if h : a ∈ A then (e ⟨a,h⟩).val else (0,fun _ => 0)
  let g (b : K × (Fin n → RV0 O)) : K × (Fin m → RV0 O) :=
    if h : b ∈ B then (e.symm ⟨b,h⟩).val else (0,fun _ => 0)
  apply unary_chart_partition_of_disjoint_base O hO power S e F minusOne hm hF sat
    f g (fun x => by simp [f,x.property]) (fun y => by simp [g,y.property]) graph
  intro _ D h raw p c r hr sub disj
  let T := (𝓜).termGenerated (namedTuple S p)
  let swap : ∀ s, SumVariables (SumVariables P U) U s → SumVariables P (SumVariables U U) s :=
    fun _ => Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  have defG : DefinableRelation 𝓜 T.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ D p ∧ h p (a .vf 0) = b .vf 0) := by
    exact definable_scheme_at_fiber p _ (raw.pullback_relabel swap)
  have vf := vf_carrier_named_rv S p
  obtain ⟨d, code, data, mvt, branches⟩ := chart.branches (Fin m ⊕ Fin n) inferInstance p (D p) (h p) defG
  exact unary_image_of_branch_data_on_disjoint_disc O hO power T
    (chart.localImmediate (Fin m ⊕ Fin n) inferInstance p) (D p) (h p) d code data mvt branches hr sub
    (vf.symm ▸ disj)

theorem PositioningChartHypotheses.unary_chart_partition [DenselyOrdered O.ValueGroup]
    (chart : PositioningChartHypotheses S)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {I J : Type} [Finite I] [Finite J] {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} (e : A ≃ B)
    (sat : ∀ m n : ℕ, let W := SumVariables (RVVariables (Fin m ⊕ Fin n)) (MixedVariables 2 Empty)
      RealizesFinitelySatisfiableTypes 𝓜 (WithBase S.carrier W) (BaseAssignments S.carrier W))
    (graph : UnaryMixedGraphDefinable O hO power S e) :
    ∃ (H : Type) (_ : Finite H), Nonempty (UnaryChartPartition O hO power S e H) := by
  obtain ⟨m, ⟨i⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨n, ⟨j⟩⟩ := Finite.exists_equiv_fin J
  let p := i.arrowCongr (Equiv.refl (RV0 O))
  let q := j.arrowCongr (Equiv.refl (RV0 O))
  let a := reindexUnaryImage p A
  let b := reindexUnaryImage q B
  let f := reindexUnaryEquiv p q e
  have defF : UnaryMixedGraphDefinable O hO power S f := by
    let α : ∀ s, MixedVariables 1 I s → MixedVariables 1 (Fin m) s
      | .vf => id
      | .rv => i
    let β : ∀ s, MixedVariables 1 J s → MixedVariables 1 (Fin n) s
      | .vf => id
      | .rv => j
    have raw := graph.pullback_relabel (fun s => Sum.map (α s) (β s))
    unfold UnaryMixedGraphDefinable DefinableRelation
    convert raw using 1
    ext w
    let x := unaryPair O (fun s => w s ∘ Sum.inl)
    let y := unaryPair O (fun s => w s ∘ Sum.inr)
    change (∃ hx : x ∈ reindexUnaryPoint p '' A, (f ⟨x,hx⟩).val = y) ↔
      ∃ hx : (reindexUnaryPoint p).symm x ∈ A, (e ⟨(reindexUnaryPoint p).symm x,hx⟩).val =
        (reindexUnaryPoint q).symm y
    constructor
    · rintro ⟨hx, he⟩
      obtain ⟨z, hz⟩ := a.surjective ⟨x,hx⟩
      rw [← hz, reindexUnaryEquiv_apply] at he
      have hx' : reindexUnaryPoint p z.val = x := congrArg Subtype.val hz
      have back : (reindexUnaryPoint p).symm x = z.val := by rw [← hx', Equiv.symm_apply_apply]
      refine ⟨back.symm ▸ z.property, ?_⟩
      rw [show (⟨_, back.symm ▸ z.property⟩ : A) = z from Subtype.ext back]
      apply (reindexUnaryPoint q).injective
      rw [Equiv.apply_symm_apply]
      exact he
    · rintro ⟨hx, he⟩
      let z : A := ⟨(reindexUnaryPoint p).symm x,hx⟩
      have hax : (a z).val = x := Equiv.apply_symm_apply (reindexUnaryPoint p) x
      refine ⟨hax ▸ (a z).property, ?_⟩
      have same : (⟨x,hax ▸ (a z).property⟩ : _) = a z := Subtype.ext hax.symm
      rw [same, reindexUnaryEquiv_apply]
      exact (congrArg (reindexUnaryPoint q) he).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨H, hH, ⟨C⟩⟩ := PositioningChartHypotheses.unary_chart_partition_fin S chart F minusOne hm hF
    f (sat m n) defF
  refine ⟨H, hH, ⟨fun h => reindexUnaryPoint p ⁻¹' C.piece h, fun x => C.partition (a x), ?_, ?_⟩⟩
  · intro h
    let ren : ∀ s, MixedVariables 1 (Fin m) s → MixedVariables 1 I s
      | .vf => id
      | .rv => i.symm
    exact (C.definable h).pullback_relabel ren
  · intro h t u
    obtain ⟨F,G,disc,use⟩ := C.exactCharts h (p t) (q u)
    have eq : unaryChartSourceFiber O e (reindexUnaryPoint p ⁻¹' C.piece h) t u =
        unaryChartSourceFiber O f (C.piece h) (p t) (q u) := by
      ext x
      constructor
      · rintro ⟨z,ez,hz,he⟩
        refine ⟨a z,?_,hz,?_⟩
        · change reindexUnaryPoint p z.val = (x,p t)
          rw [ez]
          rfl
        · rw [reindexUnaryEquiv_apply]
          exact congrArg q he
      · rintro ⟨z,ez,hz,he⟩
        obtain ⟨w,rfl⟩ := a.surjective z
        refine ⟨w,?_,hz,?_⟩
        · apply (reindexUnaryPoint p).injective
          exact ez
        · apply q.injective
          rw [reindexUnaryEquiv_apply] at he
          exact he
    refine ⟨F,G,eq.symm ▸ disc,?_⟩
    intro z hz htz huz
    have v := use (a z) hz (congrArg p htz) (by rw [reindexUnaryEquiv_apply]; exact congrArg q huz)
    rw [reindexUnaryEquiv_apply] at v
    exact v

theorem TaggedPositioningData.leaf_scheme_exists
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    {A : RetainedFieldFamily 𝓜 S 2 k} (C : TaggedPositioningData A)
    (p : SortedAssignment Z (RVVariables A.tags)) :
    ∃ W : PositioningLeafScheme 𝓜 S (RVVariables A.tags),
      W.valid O hO power S A.positioningDomainScheme C.graphScheme p := by
  let T := (𝓜).termGenerated (namedTuple S p)
  let D := A.firstDomain (p .rv)
  let f (x : K) := C.position x (p .rv)
  let U := MixedVariables 1 Empty
  let R := RVVariables A.tags
  let W := SumVariables (SumVariables R U) U
  let V := SumVariables R (SumVariables U U)
  let ren : (s : TCsort) → W s → V s :=
    fun _ => Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  let dom : (s : TCsort) → SumVariables R U s → V s := fun _ => Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have raw := (C.graphScheme_definable.pullback_relabel ren).inter (A.positioningDomainScheme_definable.pullback_relabel dom)
  have graph : DefinableRelation 𝓜 T.carrier (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ D ∧ f (a .vf 0) = b .vf 0) := by
    unfold DefinableRelation
    convert definable_scheme_at_fiber p _ raw using 1
    ext a
    change (_ ∧ _) ↔ C.position (a .vf (.inl 0)) (p .rv) = a .vf (.inr 0) ∧ a .vf (.inl 0) ∈ D
    exact and_comm
  obtain ⟨d,code,data,mvt,branches⟩ := chart.branches A.tags A.finiteTags p D f graph
  obtain ⟨cs,defP,leaves⟩ :=
    positioning_leaves_from_branch_data O hO power T head.minusOne head.minusOne_realizes head.fieldTerms
      head.fieldTerms_realize (chart.saturatedLocalCenters A.tags A.finiteTags p)
      (chart.localImmediate A.tags A.finiteTags p) D f d code data mvt branches he small
  refine positioning_leaf_scheme_of_prepared_charts O hO power S p A.positioningDomainScheme_definable D f
    (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl) _ defP ?_
  intro x hx
  obtain ⟨sub,_,leaf⟩ := leaves x hx
  exact ⟨sub,leaf⟩

end GeneralizedEuler.Section5
