module

public import Section2.HahnExample
public import Section2.CanonicalRecovery
import all Section2.HahnExample

/-! Example 2.10 on the actual Hahn pair. The field carries the lexicographic
order and its order topology, the residue field carries the structure
transported from `ℝ` along the constant coefficient, and the power symbols
are the rational powers. The literature inputs are stated in the general
form in which van den Dries–Lewenberg and Denef–van den Dries /
van den Dries–Macintyre–Marker prove them. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language HahnSeries

universe u v c

section Residue

private theorem mpr_quotient_apply {R S : Type*} [CommRing R] [CommRing S] {I J : Ideal R}
    (h : I = J) (p : (R ⧸ J ≃+* S) = (R ⧸ I ≃+* S)) (e : R ⧸ I ≃+* S) (x : R) :
    (p.mpr e) (Ideal.Quotient.mk J x) = e (Ideal.Quotient.mk I x) := by
  subst h
  rfl

/-- The residue isomorphism of Example 2.10 is the constant coefficient. -/
theorem hahnResidueEquiv_residue (x : realRationalHahnRing) :
    hahnResidueEquiv (IsLocalRing.residue realRationalHahnRing x) = x.val.coeff 0 := by
  unfold hahnResidueEquiv
  exact (mpr_quotient_apply hahnConstantCoefficient_ker _ _ x).trans rfl

set_option linter.style.haveILetI false in
private theorem hahn_lt_of_coeff_zero_lt {x y : RealRationalHahn} (hx : x ∈ realRationalHahnRing)
    (hy : y ∈ realRationalHahnRing) (h : x.coeff 0 < y.coeff 0) :
    letI := hahnLinearOrder
    x < y := by
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  have hd : y - x ∈ realRationalHahnRing := sub_mem hy hx
  have hc : (y - x).coeff 0 = y.coeff 0 - x.coeff 0 := HahnSeries.coeff_sub
  have hpos : 0 < (y - x).coeff 0 := by rw [hc]; exact sub_pos.mpr h
  have hne : y - x ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.coeff_zero] at hpos
    exact lt_irrefl _ hpos
  have hge := (mem_realRationalHahnRing_iff _).mp hd
  have htop : (y - x).orderTop = 0 := by
    apply le_antisymm _ hge
    by_contra hlt
    rw [not_le] at hlt
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt] at hpos
    exact lt_irrefl _ hpos
  have hord : (y - x).order = 0 := by
    have he := (HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop
    exact WithTop.coe_eq_coe.mp he
  have hlead : 0 < (y - x).leadingCoeff := by
    rw [HahnSeries.leadingCoeff_eq, hord]
    exact hpos
  have : (0 : RealRationalHahn) < y - x := by
    change 0 < toLex (y - x)
    apply HahnSeries.leadingCoeff_pos_iff.mp
    exact hlead
  exact sub_pos.mp this

set_option linter.style.haveILetI false in
/-- The residue isomorphism is an isomorphism of ordered fields for the
residue order induced by the lexicographic order of the Hahn field. -/
theorem hahnResidueEquiv_le_iff (r s : Residue realRationalHahnRing) :
    letI := hahnLinearOrder
    letI := hahnIsStrictOrderedRing
    letI := residueLinearOrder realRationalHahnRing hahnRing_isOrderConvex
    hahnResidueEquiv r ≤ hahnResidueEquiv s ↔ r ≤ s := by
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  letI := residueLinearOrder realRationalHahnRing hahnRing_isOrderConvex
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective s
  rw [hahnResidueEquiv_residue, hahnResidueEquiv_residue,
    residue_le_residue_iff realRationalHahnRing hahnRing_isOrderConvex]
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (hahn_lt_of_coeff_zero_lt x.property y.property h).le
    · right
      apply hahnResidueEquiv.injective
      rw [hahnResidueEquiv_residue, hahnResidueEquiv_residue, h]
  · rintro (h | h)
    · by_contra hn
      rw [not_le] at hn
      exact absurd h (not_le.mpr (hahn_lt_of_coeff_zero_lt y.property x.property hn))
    · have := congrArg hahnResidueEquiv h
      rw [hahnResidueEquiv_residue, hahnResidueEquiv_residue] at this
      exact this.le

variable (L : Language.{u, v}) [L.Structure ℝ]

/-- The residue structure of Example 2.10: the structure of `ℝ`
transported along the residue isomorphism. -/
@[expose, instance_reducible]
def hahnResidueStructure : L.Structure (Residue realRationalHahnRing) :=
  hahnResidueEquiv.toEquiv.symm.inducedStructure

/-- With the transported structure, the residue isomorphism is an
isomorphism of `L`-structures. -/
@[expose] def hahnResidueLEquiv :
    @Language.Equiv L (Residue realRationalHahnRing) ℝ (hahnResidueStructure L) _ :=
  letI := hahnResidueStructure L
  (hahnResidueEquiv.toEquiv.symm.inducedStructureEquiv (L := L)).symm

theorem hahnResidueLEquiv_apply (r : Residue realRationalHahnRing) :
    (letI := hahnResidueStructure L; hahnResidueLEquiv L r) = hahnResidueEquiv r := rfl

end Residue

section RationalPowers

variable {L : Language.{u, v}} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [L.Structure K] {graph : ℚ → L.Formula (Fin 2)}

/-- With exponents in `ℚ`, the scalar laws force the named powers to be
the rational powers: the `e`-th power of `x` is the positive root of
`x ^ e.num` of order `e.den`. -/
theorem NamedFieldPowers.pow_den_eq_zpow_num (g : NamedFieldPowers K graph) (e : ℚ)
    (x : PositiveField K) : ((g.pow e x : PositiveField K) : K) ^ e.den = (x : K) ^ e.num := by
  have hnat (y : PositiveField K) (n : ℕ) : g.pow (n : ℚ) y = y ^ n := by
    induction n with
    | zero => rw [Nat.cast_zero, g.zero, pow_zero]
    | succ n ih => rw [Nat.cast_succ, g.add, ih, g.one, pow_succ]
  have hint (n : ℤ) : g.pow (n : ℚ) x = x ^ n := by
    cases n with
    | ofNat n => rw [Int.ofNat_eq_natCast, Int.cast_natCast, hnat, zpow_natCast]
    | negSucc n =>
      have h := g.add (Int.negSucc n : ℚ) ((n + 1 : ℕ) : ℚ) x
      rw [Int.cast_negSucc, neg_add_cancel, g.zero, hnat] at h
      rw [Int.cast_negSucc, zpow_negSucc]
      exact eq_inv_of_mul_eq_one_left h.symm
  have key : g.pow e x ^ e.den = x ^ e.num := by
    rw [← hnat, ← g.mul, Rat.den_mul_eq_num, hint]
  have hk := congrArg (fun y : PositiveField K => (y : K)) key
  simpa only [Positive.val_pow, Positive.coe_zpow] using hk

end RationalPowers

section Literature

variable {L : Language.{u, v}}

/-- van den Dries–Lewenberg (1995), §2: in a model of an o-minimal
theory `T` expanding an ordered field, the convex hull of an elementary
substructure is a `T`-convex subring (order topology). -/
@[expose] def ConvexHullOfElementarySubstructureIsTConvex (T : L.Theory) (F : OrderedFieldTerms L) :
    Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (M : Type) [L.Structure M], InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
    ∀ (j : M ↪ₑ[L] K) (O : ValuationSubring K), (∀ x, x ∈ O ↔ ∃ a b : M, j a ≤ x ∧ x ≤ j b) →
      letI := Preorder.topology K
      IsTConvex L O

/-- van den Dries–Lewenberg (1995), Theorem 2.12 and Remark 2.16: any two
maximal substructures contained in a `T`-convex ring are isomorphic by the
map that preserves residues. Equivalently, the `T`-model expansion of the
residue field induced by a maximal section does not depend on the section. -/
@[expose] def MaximalResidueSectionsAgree (T : L.Theory) (F : OrderedFieldTerms L) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K), InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
    (letI := Preorder.topology K; IsTConvex L O) →
    ∀ D D' : L.Substructure K, Maximal (fun C : L.Substructure K => (C : Set K) ⊆ O) D →
      Maximal (fun C : L.Substructure K => (C : Set K) ⊆ O) D' →
      ∃ φ : D ≃[L] D', ∀ (x : D) (hx : (x : K) ∈ O) (hy : ((φ x : D') : K) ∈ O),
        IsLocalRing.residue O ⟨φ x, hy⟩ = IsLocalRing.residue O ⟨x, hx⟩

/-- van den Dries–Lewenberg (1995), Proposition 2.20, the source of
Ax. 8 in Example 2.10: when the residue field carries the `T`-model
structure for which a maximal section is an embedding, every continuous
`∅`-definable function induces on the residue field the function defined by
the same formula. Order topologies are used on the field and residue field. -/
@[expose] def ResidueSectionMatching (T : L.Theory) (F : OrderedFieldTerms L) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) [L.Structure (Residue O)], InterpretsOrderedFieldTerms (A := K) F →
    K ⊨ T → ∀ hO : (letI := Preorder.topology K; IsTConvex L O),
    ∀ s : LanguageResidueSection O L,
      Maximal (fun C : L.Substructure K => (C : Set K) ⊆ O) s.lift.toHom.range →
      letI := Preorder.topology K
      letI := residueLinearOrder O hO.isOrderConvex
      letI := Preorder.topology (Residue O)
      MatchesContinuousFunctions L O

variable [L.Structure ℝ] [L.Structure RealRationalHahn]

set_option linter.style.haveILetI false in
/-- The natural interpretation of the restricted analytic language on the
Hahn field: it extends `ℝ` elementarily through the constant series
(Denef–van den Dries; van den Dries–Macintyre–Marker, Corollary 2.11), and
it interprets the ordered-field symbols as the Hahn field operations and
the lexicographic order. -/
structure HahnAnalyticInterpretation (F : OrderedFieldTerms L) where
  elementary : ℝ ↪ₑ[L] RealRationalHahn
  constants : ∀ r, elementary r = HahnSeries.single 0 r
  orderedTerms : letI := hahnLinearOrder; InterpretsOrderedFieldTerms (A := RealRationalHahn) F

end Literature

section HahnPair

variable {L : Language.{u, v}} [L.Structure ℝ] [L.Structure RealRationalHahn] {F : OrderedFieldTerms L}

theorem HahnAnalyticInterpretation.models (I : HahnAnalyticInterpretation F) :
    RealRationalHahn ⊨ L.completeTheory ℝ := by
  constructor
  intro φ hφ
  exact (I.elementary.map_sentence φ).mp hφ

theorem single_zero_mem_hahnRing (a : ℝ) : HahnSeries.single (0 : ℚ) a ∈ realRationalHahnRing := by
  rw [mem_realRationalHahnRing_iff]
  exact HahnSeries.orderTop_single_le (a := (0 : ℚ))

set_option linter.style.haveILetI false in
theorem hahn_single_zero_le_iff (a b : ℝ) :
    letI := hahnLinearOrder
    HahnSeries.single (0 : ℚ) a ≤ HahnSeries.single 0 b ↔ a ≤ b := by
  letI := hahnLinearOrder
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    have := hahn_lt_of_coeff_zero_lt (single_zero_mem_hahnRing b) (single_zero_mem_hahnRing a)
      (by simpa only [HahnSeries.coeff_single_same] using hn)
    exact absurd h (not_le.mpr this)
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (hahn_lt_of_coeff_zero_lt (single_zero_mem_hahnRing a) (single_zero_mem_hahnRing b)
        (by simpa only [HahnSeries.coeff_single_same] using h)).le
    · exact le_rfl

set_option linter.style.haveILetI false in
/-- The order symbol of `ℝ` is its order, read off through the constant
series. -/
theorem HahnAnalyticInterpretation.real_le (I : HahnAnalyticInterpretation F) (x : Fin 2 → ℝ) :
    Structure.RelMap F.le x ↔ x 0 ≤ x 1 := by
  letI := hahnLinearOrder
  rw [← I.elementary.map_rel, I.orderedTerms.le]
  simp only [Function.comp_apply, I.constants]
  exact hahn_single_zero_le_iff _ _

/-- The constant series, as the image of the elementary embedding. -/
@[expose] def HahnAnalyticInterpretation.constantSubstructure (I : HahnAnalyticInterpretation F) :
    L.Substructure RealRationalHahn :=
  I.elementary.toEmbedding.toHom.range

theorem HahnAnalyticInterpretation.mem_constantSubstructure_iff (I : HahnAnalyticInterpretation F)
    (x : RealRationalHahn) :
    x ∈ I.constantSubstructure ↔ ∃ a : ℝ, HahnSeries.single 0 a = x := by
  unfold HahnAnalyticInterpretation.constantSubstructure
  rw [Hom.mem_range]
  change (∃ a, I.elementary a = x) ↔ _
  simp only [I.constants]

set_option linter.style.haveILetI false in
/-- The constant series form a maximal substructure inside the valuation
ring: a substructure is closed under subtraction and inversion, so it meets
the maximal ideal only in zero. -/
theorem HahnAnalyticInterpretation.constant_maximal (I : HahnAnalyticInterpretation F) :
    Maximal (fun C : L.Substructure RealRationalHahn => (C : Set RealRationalHahn) ⊆ realRationalHahnRing)
      I.constantSubstructure := by
  letI := hahnLinearOrder
  refine ⟨?_, fun D hD hle => ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := (I.mem_constantSubstructure_iff x).mp hx
    exact single_zero_mem_hahnRing a
  · intro x hx
    let c := HahnSeries.single (0 : ℚ) (x.coeff 0)
    have hc0 : c ∈ I.constantSubstructure := (I.mem_constantSubstructure_iff c).mpr ⟨_, rfl⟩
    have hc : c ∈ D := hle hc0
    by_contra hxc
    have hne : x - c ≠ 0 := by
      intro h
      apply hxc
      rw [sub_eq_zero.mp h]
      exact hc0
    have hsub : x - c ∈ D := by
      have h := Term.realize_mem (S := D) F.sub ![x, c]
        (fun i => by fin_cases i <;> assumption)
      rwa [I.orderedTerms.sub] at h
    have hinv : (x - c)⁻¹ ∈ D := by
      have h := Term.realize_mem (S := D) F.inv ![x - c]
        (fun i => by fin_cases i; exact hsub)
      rwa [I.orderedTerms.inv] at h
    have hd : x - c ∈ realRationalHahnRing := hD hsub
    have hcoeff : (x - c).coeff 0 = 0 := by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]
    have hmax : (⟨x - c, hd⟩ : realRationalHahnRing) ∈ IsLocalRing.maximalIdeal _ := by
      rw [← hahnConstantCoefficient_ker, RingHom.mem_ker]
      exact hcoeff
    have hunit : IsUnit (⟨x - c, hd⟩ : realRationalHahnRing) :=
      IsUnit.of_mul_eq_one (b := ⟨(x - c)⁻¹, hD hinv⟩) (Subtype.ext (mul_inv_cancel₀ hne))
    exact (IsLocalRing.mem_maximalIdeal _).mp hmax hunit

set_option linter.style.haveILetI false in
/-- The section of the residue field by constant series. -/
@[expose] def HahnAnalyticInterpretation.constantSection (I : HahnAnalyticInterpretation F) :
    letI := hahnResidueStructure L
    LanguageResidueSection realRationalHahnRing L := by
  letI := hahnResidueStructure L
  exact
  { lift := I.elementary.toEmbedding.comp (hahnResidueLEquiv L).toEmbedding
    integral := fun r => by
      change I.elementary (hahnResidueEquiv r) ∈ _
      rw [I.constants]
      exact single_zero_mem_hahnRing _
    reduce := fun r => by
      apply hahnResidueEquiv.injective
      rw [hahnResidueEquiv_residue]
      change (I.elementary (hahnResidueEquiv r)).coeff 0 = _
      rw [I.constants, HahnSeries.coeff_single_same] }

set_option linter.style.haveILetI false in
theorem HahnAnalyticInterpretation.constantSection_range (I : HahnAnalyticInterpretation F) :
    letI := hahnResidueStructure L
    I.constantSection.lift.toHom.range = I.constantSubstructure := by
  letI := hahnResidueStructure L
  ext y
  rw [Hom.mem_range, I.mem_constantSubstructure_iff]
  change (∃ r, I.elementary (hahnResidueEquiv r) = y) ↔ _
  simp only [I.constants]
  constructor
  · rintro ⟨r, h⟩
    exact ⟨_, h⟩
  · rintro ⟨a, h⟩
    exact ⟨hahnResidueEquiv.symm a, by rw [RingEquiv.apply_symm_apply]; exact h⟩

set_option linter.style.haveILetI false in
/-- Every maximal substructure inside the Hahn valuation ring is the image
of a residue section for the transported residue structure. -/
theorem HahnAnalyticInterpretation.residueSections (I : HahnAnalyticInterpretation F)
    (agree : MaximalResidueSectionsAgree (L.completeTheory ℝ) F)
    (hT : letI := hahnLinearOrder; letI := hahnIsStrictOrderedRing
      letI := Preorder.topology RealRationalHahn; IsTConvex L realRationalHahnRing) :
    letI := hahnResidueStructure L
    HasResidueSections (L := L) realRationalHahnRing := by
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  letI := hahnResidueStructure L
  refine ⟨⟨I.constantSubstructure, I.constant_maximal.prop⟩, fun D hD => ?_⟩
  obtain ⟨φ, hφ⟩ := agree RealRationalHahn realRationalHahnRing I.orderedTerms I.models hT
    I.constantSubstructure D I.constant_maximal hD
  let toConst : Residue realRationalHahnRing ↪[L] I.constantSubstructure :=
    (I.elementary.toEmbedding.equivRange).toEmbedding.comp (hahnResidueLEquiv L).toEmbedding
  have toConst_val (r : Residue realRationalHahnRing) :
      ((toConst r : I.constantSubstructure) : RealRationalHahn) = HahnSeries.single 0 (hahnResidueEquiv r) := by
    change I.elementary (hahnResidueEquiv r) = _
    rw [I.constants]
  let lift : Residue realRationalHahnRing ↪[L] RealRationalHahn :=
    D.subtype.comp (φ.toEmbedding.comp toConst)
  have lift_mem (r : Residue realRationalHahnRing) : lift r ∈ D := (φ (toConst r)).property
  refine ⟨⟨lift, fun r => hD.prop (lift_mem r), fun r => ?_⟩, ?_⟩
  · have hc : ((toConst r : I.constantSubstructure) : RealRationalHahn) ∈ realRationalHahnRing :=
      I.constant_maximal.prop (toConst r).property
    have h := hφ (toConst r) hc (hD.prop (lift_mem r))
    change IsLocalRing.residue _ ⟨((φ (toConst r) : D) : RealRationalHahn), _⟩ = r
    rw [h]
    apply hahnResidueEquiv.injective
    rw [hahnResidueEquiv_residue]
    change ((toConst r : I.constantSubstructure) : RealRationalHahn).coeff 0 = _
    rw [toConst_val, HahnSeries.coeff_single_same]
  · ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact lift_mem r
    · intro hy
      obtain ⟨z, hz⟩ := φ.toEquiv.surjective ⟨y, hy⟩
      obtain ⟨a, ha⟩ := (I.elementary.toEmbedding.equivRange).toEquiv.surjective z
      refine ⟨(hahnResidueLEquiv L).symm a, ?_⟩
      change ((φ (I.elementary.toEmbedding.equivRange
        (hahnResidueLEquiv L ((hahnResidueLEquiv L).symm a))) : D) : RealRationalHahn) = y
      rw [Language.Equiv.apply_symm_apply]
      have ha' : I.elementary.toEmbedding.equivRange a = z := ha
      have hz' : φ z = ⟨y, hy⟩ := hz
      rw [ha', hz']

set_option linter.style.haveILetI false in
/-- The Hahn valuation ring is `T`-convex for the order topology, as the
convex hull of the constant series (van den Dries–Lewenberg). -/
theorem HahnAnalyticInterpretation.tConvex (I : HahnAnalyticInterpretation F)
    (hull : ConvexHullOfElementarySubstructureIsTConvex (L.completeTheory ℝ) F) :
    letI := hahnLinearOrder
    letI := hahnIsStrictOrderedRing
    letI := Preorder.topology RealRationalHahn
    IsTConvex L realRationalHahnRing := by
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  apply hull RealRationalHahn ℝ I.orderedTerms I.models I.elementary realRationalHahnRing
  intro x
  rw [hahnRing_iff_between_real_constants]
  simp only [I.constants]

set_option linter.style.haveILetI false in
/-- The proper `T`-convex pair of Example 2.10, with the lexicographic order. -/
@[expose] def HahnAnalyticInterpretation.properPair (I : HahnAnalyticInterpretation F)
    (hull : ConvexHullOfElementarySubstructureIsTConvex (L.completeTheory ℝ) F) :
    ProperTConvexPair (L.completeTheory ℝ) F RealRationalHahn (convexStructure realRationalHahnRing L) where
  field := inferInstance
  order := hahnLinearOrder
  orderedRing := hahnIsStrictOrderedRing
  languageStructure := inferInstance
  models := I.models
  orderedTerms := I.orderedTerms
  ring := realRationalHahnRing
  proper := hahnRing_nontrivially_valued
  tConvex := I.tConvex hull
  structure_eq := rfl

set_option linter.style.haveILetI false in
/-- The residue model of Example 2.10: `ℝ` transported along the constant
coefficient, with the matching of van den Dries–Lewenberg. -/
@[expose] def HahnAnalyticInterpretation.residueModel (I : HahnAnalyticInterpretation F)
    (hull : ConvexHullOfElementarySubstructureIsTConvex (L.completeTheory ℝ) F)
    (agree : MaximalResidueSectionsAgree (L.completeTheory ℝ) F)
    (matching : ResidueSectionMatching (L.completeTheory ℝ) F) :
    letI := hahnLinearOrder
    letI := hahnIsStrictOrderedRing
    TConvexResidueModel (L.completeTheory ℝ) F realRationalHahnRing hahnRing_isOrderConvex := by
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  letI := hahnResidueStructure L
  exact
  { structureOn := hahnResidueStructure L
    models := StrongHomClass.theory_model (hahnResidueLEquiv L).symm
    order := fun x => by
      change Structure.RelMap F.le (hahnResidueEquiv ∘ x) ↔ _
      rw [I.real_le]
      exact hahnResidueEquiv_le_iff _ _
    matching := by
      have hmax := I.constant_maximal
      rw [← I.constantSection_range] at hmax
      exact matching RealRationalHahn realRationalHahnRing I.orderedTerms I.models (I.tConvex hull)
        I.constantSection hmax
    sections := I.residueSections agree (I.tConvex hull) }

set_option linter.style.haveILetI false in
/-- The canonical presentation of Example 2.10. Every component is the
actual one: the Hahn field, its lexicographic order, the Hahn valuation
ring, the residue structure transported from `ℝ`, and the given powers. -/
@[expose, reducible] def hahnCanonicalQEModel {Tconvex : (convexLanguage L).Theory} {graph : ℚ → L.Formula (Fin 2)}
    (I : HahnAnalyticInterpretation F)
    (hTv : letI := convexStructure realRationalHahnRing L; RealRationalHahn ⊨ Tconvex)
    (powers : letI := hahnLinearOrder; letI := hahnIsStrictOrderedRing
      NamedFieldPowers RealRationalHahn graph)
    (P : letI := hahnLinearOrder; letI := hahnIsStrictOrderedRing
      NamedRVPowers realRationalHahnRing powers.pow) :
    CanonicalQEModel (L.completeTheory ℝ) Tconvex F graph RealRationalHahn :=
  ⟨inferInstance, hahnLinearOrder, hahnIsStrictOrderedRing, inferInstance, I.models, I.orderedTerms,
    realRationalHahnRing, hahnRing_isOrderConvex, hTv, hahnResidueStructure L, powers, P⟩

set_option linter.style.haveILetI false in
/-- The residue field of Example 2.10 is `ℝ` as an ordered `L`-structure:
the residue isomorphism (the constant coefficient) preserves the order of
the residue field and all the symbols of `L`. -/
@[expose] def HahnResidueIsTransported (L : Language.{u, v}) [L.Structure ℝ] : Prop :=
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  letI := hahnResidueStructure L
  letI := residueLinearOrder realRationalHahnRing hahnRing_isOrderConvex
  (∀ r s : Residue realRationalHahnRing, hahnResidueEquiv r ≤ hahnResidueEquiv s ↔ r ≤ s) ∧
    (∀ {n} (f : L.Functions n) (x : Fin n → Residue realRationalHahnRing),
      hahnResidueEquiv (Structure.funMap f x) = Structure.funMap f (hahnResidueEquiv ∘ x)) ∧
    (∀ {n} (r : L.Relations n) (x : Fin n → Residue realRationalHahnRing),
      Structure.RelMap r x ↔ Structure.RelMap r (hahnResidueEquiv ∘ x))

set_option linter.style.haveILetI false in
theorem hahnResidue_isTransported (L : Language.{u, v}) [L.Structure ℝ] : HahnResidueIsTransported L := by
  letI := hahnLinearOrder
  letI := hahnIsStrictOrderedRing
  letI := hahnResidueStructure L
  refine ⟨hahnResidueEquiv_le_iff, fun f x => ?_, fun r x => ?_⟩
  · exact (hahnResidueLEquiv L).map_fun f x
  · exact ((hahnResidueLEquiv L).map_rel r x).symm

set_option linter.style.haveILetI false in
/-- Example 2.10. The Hahn field `ℝ((t^ℚ))`, with its natural restricted
analytic structure, lexicographic order and order topology, the residue
field carrying the structure of `ℝ` transported along the constant
coefficient, and the rational powers, is a canonical model of `TCVF`:
it satisfies the model conditions of Proposition 2.13 (Ax. 1–10 in the
canonical presentation) and the interpreted two-sorted theory. The named
field powers are the rational powers, `P_λ(q, c) = (λq, c^λ)` on the
positive branch and `P_λ = 0` elsewhere, and the order on `RV` compares
exponents in reverse order on the positive branch, in the usual order on
the negative branch, and then the coefficients. -/
theorem restrictedAnalyticHahn_canonicalModel {G : ℕ → Type c} {Tconvex : (convexLanguage L).Theory}
    {graph : ℚ → L.Formula (Fin 2)} (I : HahnAnalyticInterpretation F)
    (presentation : ContinuousFieldPresentation.{u,v,c,0} (L.completeTheory ℝ) F G)
    (pairModels : ∀ (A : Type) (V : (convexLanguage L).Structure A),
      ProperTConvexPair (L.completeTheory ℝ) F A V → letI := V; A ⊨ Tconvex)
    (hull : ConvexHullOfElementarySubstructureIsTConvex (L.completeTheory ℝ) F)
    (agree : MaximalResidueSectionsAgree (L.completeTheory ℝ) F)
    (matching : ResidueSectionMatching (L.completeTheory ℝ) F)
    (hPowers : ∀ (A : Type) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ L.completeTheory ℝ →
        ∃ powers : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (powers.pow e x : A))) :
    letI := hahnLinearOrder
    letI := hahnIsStrictOrderedRing
    ∃ (hTv : letI := convexStructure realRationalHahnRing L; RealRationalHahn ⊨ Tconvex)
      (powers : NamedFieldPowers RealRationalHahn graph)
      (P : NamedRVPowers realRationalHahnRing powers.pow),
      (hahnCanonicalQEModel I hTv powers P).satisfiesTCVF ∧
      (∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex,
        φ.realize (hahnCanonicalQEModel I hTv powers P).structureOn) ∧
      (∀ (e : ℚ) (x : PositiveField RealRationalHahn),
        ((powers.pow e x : PositiveField RealRationalHahn) : RealRationalHahn) ^ e.den =
          (x : RealRationalHahn) ^ e.num) ∧
      (∀ (e q : ℚ) {c : ℝ} (hc : 0 < c),
        hahnRVEquiv (P.pow e (rv realRationalHahnRing (HahnSeries.single q c))) =
          ((Multiplicative.ofAdd (e * q), Units.mk0 (c ^ (e : ℝ)) (Real.rpow_pos_of_pos hc _).ne') :
            Multiplicative ℚ × ℝˣ)) ∧
      (∀ (e : ℚ) (t : RV0 realRationalHahnRing), ¬IsPositiveRV realRationalHahnRing t → P.pow e t = 0) ∧
      (letI := rvLinearOrder realRationalHahnRing hahnRing_isOrderConvex
        ∀ {q r : ℚ} {c d : ℝ}, c ≠ 0 → d ≠ 0 →
          (rv realRationalHahnRing (HahnSeries.single q c) < rv realRationalHahnRing (HahnSeries.single r d) ↔
            (q < r ∧ c < 0) ∨ (r < q ∧ 0 < d) ∨ (q = r ∧ c < d))) ∧
      HahnResidueIsTransported L := by
  letI := hahnLinearOrder
  letI ordered : IsStrictOrderedRing RealRationalHahn := hahnIsStrictOrderedRing
  letI := Preorder.topology RealRationalHahn
  letI : OrderTopology RealRationalHahn := ⟨rfl⟩
  let pair := I.properPair hull
  have hTv : letI := convexStructure realRationalHahnRing L; RealRationalHahn ⊨ Tconvex :=
    pairModels _ _ pair
  let residue := I.residueModel hull agree matching
  letI := hahnResidueStructure L
  letI := residueLinearOrder realRationalHahnRing hahnRing_isOrderConvex
  letI := Preorder.topology (Residue realRationalHahnRing)
  obtain ⟨powers, hcont⟩ := hPowers RealRationalHahn I.orderedTerms I.models
  obtain ⟨P⟩ := exists_namedRVPowers_of_matching realRationalHahnRing hahnRing_isOrderConvex F
    I.orderedTerms powers hcont residue.matching
  let d := hahnCanonicalQEModel I hTv powers P
  have hd : d.satisfiesTCVF := ⟨⟨I.models, residue.models, hahnRing_nontrivially_valued,
    I.tConvex hull, residue.matching, fun e => ⟨P.agrees e, P.offPositive e⟩⟩, residue.order,
    residue.sections⟩
  obtain ⟨_, _, _, hM⟩ := d.realizes_interpretedTheory hd presentation
  refine ⟨hTv, powers, P, hd, hM, powers.pow_den_eq_zpow_num, ?_, P.offPositive, ?_, ?_⟩
  · intro e q c hc
    exact hahn_rv_rationalPower_on_positive_monomial e q hc (powers.pow e) (P.pow e) (P.agrees e)
      (powers.pow_den_eq_zpow_num e)
  · intro q r c d hc hd
    exact hahn_rv_single_lt_iff hc hd
  · exact hahnResidue_isTransported L

end HahnPair

end GeneralizedEuler.Section2
