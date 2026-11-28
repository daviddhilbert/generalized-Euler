module

public import Section2.RVMonomials
public import Section2.NativeCoordinateGraphs
public import Section2.PositiveRVMonomials
public import Section2.DefinableAffinePartitions

/-! The converse transfer used in Lemma 2.29: a set of unsigned values
definable in the ordered value module over a set of base values pulls
back to an RV set definable over the base. A value variable is
translated by the square of an RV variable, so the translation applies
to nonzero leading terms of either sign. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language RVValueSection

universe u v w z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language.{u, v}}
  [L.Structure K] {E : Type w} [Field E] (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (P : E → RV0 O → RV0 O) [Module E (Additive O.ValueGroupˣ)]

local notation "𝓜" => canonicalStructure (L := L) O hO P
local notation "V" => Additive O.ValueGroupˣ
local notation "J" => orderedValueLanguage E

/-- The unsigned value of a leading term, in additive notation. -/
abbrev rvValue (t : RV0 O) : V := Additive.ofMul (valueCoordinate t)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem exists_nonzero_rvValue (γ : V) : ∃ t : RV0 O, t ≠ 0 ∧ rvValue O t = γ := by
  obtain ⟨x, hx⟩ := O.valuation_surjective (γ.toMul : O.ValueGroup)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact (Units.ne_zero γ.toMul) hx.symm
  have ht : rv O x ≠ 0 := (rv_eq_zero_iff O).not.mpr hx0
  refine ⟨rv O x, ht, ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change (valueCoordinate (rv O x) : O.ValueGroup) = (γ.toMul : O.ValueGroup)
  rw [coe_valueCoordinate ht, unsignedValue_rv, hx]

theorem valueCoordinate_one_eq : valueCoordinate (1 : RV0 O) = 1 :=
  Units.ext (by rw [coe_valueCoordinate ((isPositiveRV_one O).ne_zero O), map_one, Units.val_one])

theorem isPositiveRV_mul_self {t : RV0 O} (ht : t ≠ 0) : IsPositiveRV O (t * t) := by
  obtain ⟨x, rfl⟩ := rv_surjective O t
  have hx : x ≠ 0 := (rv_eq_zero_iff O).not.mp ht
  exact ⟨⟨x * x, mul_self_pos.mpr hx⟩, map_mul (rv O) x x⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem add_self_lt_add_self_iff {a b : V} : a + a < b + b ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    rw [not_lt] at hn
    exact absurd h (not_lt.mpr (add_le_add hn hn))
  · intro h
    exact add_lt_add h h

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem add_self_inj {a b : V} : a + a = b + b ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h ((add_self_lt_add_self_iff O).mpr hab).ne
    · exact hab
    · exact absurd h ((add_self_lt_add_self_iff O).mpr hab).ne'
  · rintro rfl
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rvValue_eq_iff {s t : RV0 O} (hs : s ≠ 0) (ht : t ≠ 0) :
    rvValue O s = rvValue O t ↔ unsignedValue O s = unsignedValue O t := by
  rw [← coe_valueCoordinate hs, ← coe_valueCoordinate ht, Units.val_inj]
  exact Additive.ofMul.injective.eq_iff

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rvValue_lt_iff {s t : RV0 O} (hs : s ≠ 0) (ht : t ≠ 0) :
    rvValue O s < rvValue O t ↔ unsignedValue O s < unsignedValue O t := by
  rw [← coe_valueCoordinate hs, ← coe_valueCoordinate ht, Units.val_lt_val]
  rfl

set_option linter.style.haveILetI false in
private theorem unsignedValue_lt_iff_of_positive {s t : RV0 O} (hs : IsPositiveRV O s)
    (ht : IsPositiveRV O t) :
    letI := rvLinearOrder O hO
    unsignedValue O s < unsignedValue O t ↔ s ≤ t ∧ unsignedValue O s ≠ unsignedValue O t := by
  letI := rvLinearOrder O hO
  constructor
  · intro h
    exact ⟨(rv_lt_of_value_lt_positive O hO ((isPositiveRV_iff_pos O hO).mp ht) h).le, h.ne⟩
  · rintro ⟨hle, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd hle (not_le.mpr (rv_lt_of_value_lt_positive O hO ((isPositiveRV_iff_pos O hO).mp hs) h))

variable (C : SortedSubstructure (canonicalStructure (L := L) O hO P)) {A : Set (Additive O.ValueGroupˣ)}

/-- The RV variables of the free coordinates and the bound coordinates. -/
abbrev BoundRVVariables (I : Type) (n : ℕ) := RVVariables (I ⊕ Fin n)

/-- The translation of a value term. The output has twice the value of
the term, so the variables are read as squares of nonzero leading terms
and the parameters as squares of positive representatives. -/
def valueTermTranslation (rep : A → C.carrier .rv) {I : Type} {n : ℕ} :
    (orderedValueLanguage E).Term ((A ⊕ I) ⊕ Fin n) →
      SortedTerm L E (fun s => (C.carrier s : Type z) ⊕ BoundRVVariables I n s) .rv
  | .var (.inl (.inl a)) => rvMulTerm (.var (.inl (rep a))) (.var (.inl (rep a)))
  | .var (.inl (.inr i)) => rvMulTerm (.var (.inr (.inl i))) (.var (.inr (.inl i)))
  | .var (.inr j) => rvMulTerm (.var (.inr (.inr j))) (.var (.inr (.inr j)))
  | .func ValueFunction.zero _ => rvOneTerm
  | .func ValueFunction.add ts => rvMulTerm (valueTermTranslation rep (ts 0))
      (valueTermTranslation rep (ts 1))
  | .func ValueFunction.neg ts => rvDivTerm rvOneTerm (valueTermTranslation rep (ts 0))
  | .func (ValueFunction.smul e) ts => rvPowerTerm e (valueTermTranslation rep (ts 0))

variable {O hO P C}

/-- The values read off a nonzero RV assignment. -/
abbrev boundValues {I : Type} {n : ℕ} (x : ∀ s, BoundRVVariables I n s → CanonicalSort O s) :
    (A ⊕ I) ⊕ Fin n → V :=
  Sum.elim (Sum.elim Subtype.val (fun i => rvValue O (x .rv (.inl i))))
    (fun j => rvValue O (x .rv (.inr j)))

variable (powerPos : ∀ e t, IsPositiveRV O t → IsPositiveRV O (P e t))
  (powerValue : ∀ e t, IsPositiveRV O t → rvValue O (P e t) = e • rvValue O t)
  (rep : A → C.carrier .rv) (hrep : ∀ a, IsPositiveRV O (rep a).val ∧ rvValue O (rep a).val = a.val)

include powerPos powerValue hrep in
theorem realize_valueTermTranslation {I : Type} {n : ℕ} (t : (orderedValueLanguage E).Term ((A ⊕ I) ⊕ Fin n))
    (x : ∀ s, BoundRVVariables I n s → CanonicalSort O s) (hx : ∀ i, x .rv i ≠ 0) :
    IsPositiveRV O ((valueTermTranslation O hO P C rep t).realize 𝓜 (fun s => Sum.elim Subtype.val (x s))) ∧
      rvValue O ((valueTermTranslation O hO P C rep t).realize 𝓜 (fun s => Sum.elim Subtype.val (x s))) =
        t.realize (boundValues x) + t.realize (boundValues x) := by
  induction t with
  | var a =>
    rcases a with (a | i) | j
    · simp only [valueTermTranslation, realize_rvMulTerm]
      change IsPositiveRV O ((rep a).val * (rep a).val) ∧
        rvValue O ((rep a).val * (rep a).val) = a.val + a.val
      have hp := (hrep a).1
      refine ⟨hp.mul O hp, ?_⟩
      rw [rvValue, valueCoordinate_mul (hp.ne_zero O) (hp.ne_zero O), ofMul_mul, ← rvValue, (hrep a).2]
    · simp only [valueTermTranslation, realize_rvMulTerm]
      change IsPositiveRV O (x .rv (.inl i) * x .rv (.inl i)) ∧
        rvValue O (x .rv (.inl i) * x .rv (.inl i)) =
          rvValue O (x .rv (.inl i)) + rvValue O (x .rv (.inl i))
      refine ⟨isPositiveRV_mul_self O (hx _), ?_⟩
      rw [rvValue, valueCoordinate_mul (hx _) (hx _), ofMul_mul]
    · simp only [valueTermTranslation, realize_rvMulTerm]
      change IsPositiveRV O (x .rv (.inr j) * x .rv (.inr j)) ∧
        rvValue O (x .rv (.inr j) * x .rv (.inr j)) =
          rvValue O (x .rv (.inr j)) + rvValue O (x .rv (.inr j))
      refine ⟨isPositiveRV_mul_self O (hx _), ?_⟩
      rw [rvValue, valueCoordinate_mul (hx _) (hx _), ofMul_mul]
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [valueTermTranslation]
      change IsPositiveRV O 1 ∧ rvValue O 1 = (0 : Additive O.ValueGroupˣ) + 0
      refine ⟨isPositiveRV_one O, ?_⟩
      rw [add_zero]
      change Additive.ofMul (valueCoordinate (1 : RV0 O)) = 0
      rw [valueCoordinate_one_eq, ofMul_one]
    | add =>
      obtain ⟨p0, v0⟩ := ih 0
      obtain ⟨p1, v1⟩ := ih 1
      simp only [valueTermTranslation, realize_rvMulTerm]
      refine ⟨p0.mul O p1, ?_⟩
      change rvValue O (_ * _) = (ts 0).realize _ + (ts 1).realize _ + ((ts 0).realize _ + (ts 1).realize _)
      rw [rvValue, valueCoordinate_mul (p0.ne_zero O) (p1.ne_zero O), ofMul_mul, ← rvValue, ← rvValue,
        v0, v1]
      abel
    | neg =>
      obtain ⟨p0, v0⟩ := ih 0
      simp only [valueTermTranslation, realize_rvDivTerm]
      refine ⟨(isPositiveRV_one O).div O p0, ?_⟩
      change rvValue O (1 / _) = -(ts 0).realize _ + -(ts 0).realize _
      rw [rvValue, valueCoordinate_div O ((isPositiveRV_one O).ne_zero O) (p0.ne_zero O),
        valueCoordinate_one_eq, one_div, ofMul_inv, ← rvValue, v0, neg_add]
    | smul e =>
      obtain ⟨p0, v0⟩ := ih 0
      simp only [valueTermTranslation, realize_rvPowerTerm]
      refine ⟨powerPos e _ p0, ?_⟩
      change rvValue O (P e _) = e • (ts 0).realize _ + e • (ts 0).realize _
      rw [powerValue e _ p0, v0, smul_add]

omit [Field E] [Module E (Additive O.ValueGroupˣ)] in
variable (O hO P C) in
/-- Nonzero coordinates form a set definable without parameters. -/
theorem definable_nonzero_coordinates {Q : Type} [Finite Q] :
    SortedDefinableOver 𝓜 C.carrier {x : ∀ s, RVVariables Q s → CanonicalSort O s | ∀ i, x .rv i ≠ 0} := by
  have h := SortedDefinableOver.iInter (fun i : Q =>
    (SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := C.carrier) (Var := RVVariables Q) .rv i
      rvZeroTerm).compl)
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, realize_rvZeroTerm]

set_option linter.style.haveILetI false in
omit [Field E] [Module E (Additive O.ValueGroupˣ)] in
variable (O hO P C) in
/-- Positive coordinates form a set definable without parameters. -/
theorem definable_positive_coordinates {Q : Type} [Finite Q] :
    SortedDefinableOver 𝓜 C.carrier {x : ∀ s, RVVariables Q s → CanonicalSort O s |
      ∀ i, IsPositiveRV O (x .rv i)} := by
  letI := rvLinearOrder O hO
  let Var := RVVariables Q
  let guard (i : Q) : SortedFormula L E (fun s => (C.carrier s : Type z) ⊕ Var s) :=
    (.rel .rvLE (Fin.cases (.var (.inr i)) (Fin.cases rvZeroTerm (fun j => j.elim0))) :
      SortedFormula L E _).neg
  have h := SortedDefinableOver.iInter (fun i : Q =>
    (⟨guard i, fun _ => Iff.rfl⟩ : SortedDefinableOver 𝓜 C.carrier
      {x : ∀ s, Var s → CanonicalSort O s | (guard i).realize 𝓜 (fun s => Sum.elim Subtype.val (x s))}))
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  refine forall_congr' fun i => ?_
  change IsPositiveRV O (x .rv i) ↔ (guard i).realize 𝓜 (fun s => Sum.elim Subtype.val (x s))
  rw [SortedFormula.realize_neg]
  change IsPositiveRV O (x .rv i) ↔
    ¬ x .rv i ≤ (rvZeroTerm : SortedTerm L E (fun s => (C.carrier s : Type z) ⊕ Var s) .rv).realize 𝓜
      (fun s => Sum.elim Subtype.val (x s))
  rw [realize_rvZeroTerm, not_le]
  exact isPositiveRV_iff_pos O hO

/-- The RV pullback of the set defined by a bounded value formula. -/
def valueFormulaPullback {I : Type} {n : ℕ} (ψ : (orderedValueLanguage E).BoundedFormula (A ⊕ I) n) :
    Set (∀ s, BoundRVVariables I n s → CanonicalSort O s) :=
  {x | (∀ i, x .rv i ≠ 0) ∧
    ψ.Realize (Sum.elim Subtype.val (fun i => rvValue O (x .rv (.inl i))))
      (fun j => rvValue O (x .rv (.inr j)))}

set_option linter.style.haveILetI false in
include powerPos powerValue hrep in
/-- Every bounded value formula with parameters in `A` pulls back to a set
definable over the base, by induction on the formula. -/
theorem definable_valueFormulaPullback {I : Type} [Finite I] {n : ℕ}
    (ψ : (orderedValueLanguage E).BoundedFormula (A ⊕ I) n) :
    SortedDefinableOver 𝓜 C.carrier (valueFormulaPullback (O := O) ψ) := by
  letI := rvLinearOrder O hO
  induction ψ with
  | @falsum m =>
    have h := (definable_nonzero_coordinates O hO P C (Q := I ⊕ Fin m)).inter
      (definable_nonzero_coordinates O hO P C (Q := I ⊕ Fin m)).compl
    convert h using 1
    ext x
    simp only [valueFormulaPullback, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨_, h⟩
      exact h.elim
    · rintro ⟨h₁, h₂⟩
      exact absurd h₁ h₂
  | equal t₁ t₂ =>
    let T₁ := valueTermTranslation O hO P C rep t₁
    let T₂ := valueTermTranslation O hO P C rep t₂
    have h := (definable_nonzero_coordinates O hO P C).inter
      (⟨rvSameUnsignedValueFormula T₁ T₂, fun _ => Iff.rfl⟩ : SortedDefinableOver 𝓜 C.carrier
        {x : ∀ s, BoundRVVariables I _ s → CanonicalSort O s |
          (rvSameUnsignedValueFormula T₁ T₂).realize 𝓜 (fun s => Sum.elim Subtype.val (x s))})
    convert h using 1
    ext x
    simp only [valueFormulaPullback, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun hx => ?_
    obtain ⟨p₁, v₁⟩ := realize_valueTermTranslation powerPos powerValue rep hrep t₁ x hx
    obtain ⟨p₂, v₂⟩ := realize_valueTermTranslation powerPos powerValue rep hrep t₂ x hx
    refine Iff.trans ?_ (realize_rvSameUnsignedValueFormula O hO P T₁ T₂ _).symm
    rw [← rvValue_eq_iff O (p₁.ne_zero O) (p₂.ne_zero O), v₁, v₂, add_self_inj]
    exact Iff.rfl
  | rel R ts =>
    cases R with
    | lt =>
      let T₀ := valueTermTranslation O hO P C rep (ts 0)
      let T₁ := valueTermTranslation O hO P C rep (ts 1)
      let φ : SortedFormula L E (fun s => (C.carrier s : Type z) ⊕ BoundRVVariables I _ s) :=
        (SortedFormula.rel .rvLE (Fin.cases T₀ (Fin.cases T₁ (fun j => j.elim0)))).conjunction
          (rvSameUnsignedValueFormula T₀ T₁).neg
      have h := (definable_nonzero_coordinates O hO P C).inter
        (⟨φ, fun _ => Iff.rfl⟩ : SortedDefinableOver 𝓜 C.carrier
          {x : ∀ s, BoundRVVariables I _ s → CanonicalSort O s |
            φ.realize 𝓜 (fun s => Sum.elim Subtype.val (x s))})
      convert h using 1
      ext x
      simp only [valueFormulaPullback, Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine and_congr_right fun hx => ?_
      obtain ⟨p₀, v₀⟩ := realize_valueTermTranslation powerPos powerValue rep hrep (ts 0) x hx
      obtain ⟨p₁, v₁⟩ := realize_valueTermTranslation powerPos powerValue rep hrep (ts 1) x hx
      have e₁ : φ.realize 𝓜 (fun s => Sum.elim Subtype.val (x s)) ↔
          T₀.realize 𝓜 (fun s => Sum.elim Subtype.val (x s)) ≤
            T₁.realize 𝓜 (fun s => Sum.elim Subtype.val (x s)) ∧
          unsignedValue O (T₀.realize 𝓜 (fun s => Sum.elim Subtype.val (x s))) ≠
            unsignedValue O (T₁.realize 𝓜 (fun s => Sum.elim Subtype.val (x s))) := by
        rw [SortedFormula.realize_conjunction, SortedFormula.realize_neg]
        exact Iff.and Iff.rfl (not_congr (realize_rvSameUnsignedValueFormula O hO P T₀ T₁ _))
      refine Iff.trans ?_ e₁.symm
      change (ts 0).realize (boundValues x) < (ts 1).realize (boundValues x) ↔ _
      rw [← add_self_lt_add_self_iff O, ← v₀, ← v₁, rvValue_lt_iff O (p₀.ne_zero O) (p₁.ne_zero O),
        unsignedValue_lt_iff_of_positive O hO p₀ p₁]
  | imp f₁ f₂ ih₁ ih₂ =>
    have h := (definable_nonzero_coordinates O hO P C).inter (ih₁.compl.union ih₂)
    convert h using 1
    ext x
    simp only [valueFormulaPullback, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
      Set.mem_compl_iff, BoundedFormula.realize_imp, not_and]
    constructor
    · rintro ⟨hx, himp⟩
      refine ⟨hx, ?_⟩
      by_cases h₁ : f₁.Realize (Sum.elim Subtype.val (fun i => rvValue O (x .rv (.inl i))))
          (fun j => rvValue O (x .rv (.inr j)))
      · exact Or.inr ⟨hx, himp h₁⟩
      · exact Or.inl fun _ => h₁
    · rintro ⟨hx, h | h⟩
      · exact ⟨hx, fun h₁ => absurd h₁ (h hx)⟩
      · exact ⟨hx, fun _ => h.2⟩
  | @all m f ih =>
    let g : ∀ s, BoundRVVariables I (m + 1) s → AddSortedVar (BoundRVVariables I m) .rv s
      | .vf => PEmpty.elim
      | .rv => Sum.elim (fun i => .inl (.inl i))
          (Fin.lastCases (motive := fun _ => AddSortedVar (BoundRVVariables I m) .rv .rv)
            (.inr ⟨rfl⟩) (fun j => .inl (.inr j)))
    have hQ := ((definable_nonzero_coordinates O hO P C).inter ih.compl).pullback_relabel g
    have h := (definable_nonzero_coordinates O hO P C).inter (SortedDefinableOver.project_one .rv hQ).compl
    convert h using 1
    ext x
    have hz (y : RV0 O) (j : Fin (m + 1)) :
        extendSortedAssignment x y .rv (g .rv (.inr j)) =
          Fin.snoc (α := fun _ => RV0 O) (fun j => x .rv (.inr j)) y j := by
      induction j using Fin.lastCases with
      | last => simp only [g, Sum.elim_inr, Fin.lastCases_last, Fin.snoc_last]; rfl
      | cast j => simp only [g, Sum.elim_inr, Fin.lastCases_castSucc, Fin.snoc_castSucc]; rfl
    have hvals (y : RV0 O) :
        (fun j => rvValue O (extendSortedAssignment x y .rv (g .rv (.inr j)))) =
          Fin.snoc (α := fun _ => Additive O.ValueGroupˣ) (fun j => rvValue O (x .rv (.inr j)))
            (rvValue O y) := by
      funext j
      rw [hz]
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]
      | cast j => simp only [Fin.snoc_castSucc]
    simp only [valueFormulaPullback, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      BoundedFormula.realize_all]
    refine and_congr_right fun hx => ?_
    have hnz (y : RV0 O) (hy : y ≠ 0) :
        ∀ i, (fun s => extendSortedAssignment x y s ∘ g s) .rv i ≠ 0 := by
      intro i
      rcases i with i | j
      · exact hx (.inl i)
      · change extendSortedAssignment x y .rv (g .rv (.inr j)) ≠ 0
        rw [hz]
        induction j using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hy
        | cast j => rw [Fin.snoc_castSucc]; exact hx (.inr j)
    constructor
    · rintro hall ⟨y, hy⟩
      obtain ⟨hnz', hnot⟩ := hy
      apply hnot
      refine ⟨hnz', ?_⟩
      change f.Realize (Sum.elim Subtype.val (fun i => rvValue O (x .rv (.inl i))))
        (fun j => rvValue O (extendSortedAssignment x y .rv (g .rv (.inr j))))
      rw [hvals]
      exact hall _
    · intro hno γ
      obtain ⟨y, hy, rfl⟩ := exists_nonzero_rvValue O γ
      by_contra hf
      apply hno
      refine ⟨y, hnz y hy, ?_⟩
      rintro ⟨_, h⟩
      change f.Realize (Sum.elim Subtype.val (fun i => rvValue O (x .rv (.inl i))))
        (fun j => rvValue O (extendSortedAssignment x y .rv (g .rv (.inr j)))) at h
      rw [hvals] at h
      exact hf h

omit rep hrep in
include powerPos powerValue in
/-- The converse transfer: a set of unsigned values definable in the
ordered value module over parameters `A`, each with a positive
representative in the base, pulls back to a set of nonzero leading terms
definable over the base. -/
theorem definable_nonzero_value_pullback {I : Type} [Finite I]
    (reps : ∀ a ∈ A, ∃ t ∈ C.carrier .rv, IsPositiveRV O t ∧ rvValue O t = a)
    (Y : Set (I → Additive O.ValueGroupˣ)) (hY : A.Definable (orderedValueLanguage E) Y) :
    SortedDefinableOver 𝓜 C.carrier {x : ∀ s, RVVariables I s → CanonicalSort O s |
      (∀ i, x .rv i ≠ 0) ∧ (fun i => rvValue O (x .rv i)) ∈ Y} := by
  choose r hr hpos hval using reps
  let rep (a : A) : C.carrier .rv := ⟨r a.val a.property, hr a.val a.property⟩
  have hrep (a : A) : IsPositiveRV O (rep a).val ∧ rvValue O (rep a).val = a.val :=
    ⟨hpos a.val a.property, hval a.val a.property⟩
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hY
  have h := definable_valueFormulaPullback powerPos powerValue rep hrep (I := I) (n := 0) φ
  let g : ∀ s, BoundRVVariables I 0 s → RVVariables I s
    | .vf => PEmpty.elim
    | .rv => Sum.elim id Fin.elim0
  convert h.pullback_relabel g using 1
  ext x
  simp only [valueFormulaPullback, Set.mem_ofPred_eq]
  rw [Formula.Realize]
  constructor
  · rintro ⟨hx, hφ⟩
    refine ⟨fun i => ?_, ?_⟩
    · rcases i with i | j
      · exact hx i
      · exact j.elim0
    · exact (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _)).mp hφ
  · rintro ⟨hx, hφ⟩
    exact ⟨fun i => hx (.inl i), (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _)).mp hφ⟩

omit rep hrep in
include powerPos powerValue in
/-- The positive pullback of a value set definable over `A`. -/
theorem definable_positiveValuePullback_of_value_definable {I : Type} [Finite I]
    (reps : ∀ a ∈ A, ∃ t ∈ C.carrier .rv, IsPositiveRV O t ∧ rvValue O t = a)
    (Y : Set (I → Additive O.ValueGroupˣ)) (hY : A.Definable (orderedValueLanguage E) Y) :
    SortedDefinableOver 𝓜 C.carrier {x : ∀ s, RVVariables I s → CanonicalSort O s |
      x .rv ∈ positiveValuePullback O Y} := by
  have h := (definable_positive_coordinates O hO P C (Q := I)).inter
    (definable_nonzero_value_pullback powerPos powerValue reps Y hY)
  convert h using 1
  ext x
  simp only [positiveValuePullback, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨hp, fun i => (hp i).ne_zero O, hv⟩
  · rintro ⟨hp, _, hv⟩
    exact ⟨hp, hv⟩

end GeneralizedEuler.Section2
