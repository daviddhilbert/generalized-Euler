module

public import Section5.CanonicalTensorPresentation

/-! The unsigned value group as an ordered vector space over the exponent
field (§2.2, the paragraph after Definition 2.7).

The exponent action on `Γ = Additive O.ValueGroupˣ` is the descent of the
named power operators along the unsigned value map
(`unsignedValueModule`), so that `λ • abvrv(t) = abvrv(P_λ(t))`. If the
power functions with positive exponent are strictly increasing (van den
Dries, for models of a power-bounded o-minimal theory), then this action
makes `Γ` a strictly ordered `E`-vector space
(`unsignedValueModule_isStrictOrderedModule`). For a canonical model this
is `CanonicalQEModel.unsignedValueModule_isStrictOrderedModule`.

Consequently the first conjunct of `CanonicalEulerGeometry` is not a
literature input. `CanonicalEulerGeometryLiterature` collects the other
conjuncts (semilinearity, closed-interval Euler data, the ordinary residue
Euler classification), and `CanonicalEulerGeometryLiterature.canonicalEulerGeometry`
recovers `CanonicalEulerGeometry` from them. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

section ValueOrder

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)

/-- An increasing field power that preserves valuation units sends
positive integral elements to integral elements. Below `1` this is
monotonicity and convexity; an integral element above `1` is a valuation
unit, since its inverse lies in `(0, 1)`. -/
theorem valuation_power_le_one (hO : IsOrderConvex O) (g : PositiveField K →* PositiveField K)
    (hg : StrictMono g)
    (hunit : ∀ x : PositiveField K, O.valuation (x : K) = 1 → O.valuation (g x : K) = 1)
    {x : PositiveField K} (hx : O.valuation (x : K) ≤ 1) : O.valuation (g x : K) ≤ 1 := by
  rcases le_or_gt (x : K) 1 with h | h
  · have hle : g x ≤ g 1 := hg.monotone (Subtype.coe_le_coe.mp h)
    rw [map_one] at hle
    have hv := valuation_le_of_nonneg_le O hO (g x).property.le (Subtype.coe_le_coe.mpr hle)
    rwa [Positive.val_one, map_one] at hv
  · have hinv := valuation_le_of_nonneg_le O hO (inv_nonneg.mpr x.property.le)
      (inv_le_one_of_one_le₀ h.le)
    rw [map_one, map_inv₀] at hinv
    have hne : O.valuation (x : K) ≠ 0 := (map_ne_zero O.valuation).mpr x.property.ne'
    have hx1 : O.valuation (x : K) = 1 :=
      le_antisymm hx ((inv_le_one₀ (pos_iff_ne_zero.mpr hne)).mp hinv)
    exact (hunit x hx1).le

/-- A power with positive exponent sends positive elements of value
greater than `1` to elements of value greater than `1`: otherwise the power
with the reciprocal exponent would bring the result back into the ring. -/
theorem one_lt_valuation_power {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (hO : IsOrderConvex O) (g : E → PositiveField K →* PositiveField K)
    (hone : ∀ x, g 1 x = x) (hmul : ∀ e d x, g (e * d) x = g e (g d x))
    (hunit : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (hmono : ∀ e > 0, StrictMono (g e)) {e : E} (he : 0 < e) {x : PositiveField K}
    (hx : 1 < O.valuation (x : K)) : 1 < O.valuation (g e x : K) := by
  by_contra h
  have back := valuation_power_le_one O hO (g e⁻¹) (hmono _ (inv_pos.mpr he)) (hunit _)
    (not_lt.mp h)
  rw [← hmul, inv_mul_cancel₀ he.ne', hone] at back
  exact (not_lt.mpr back) hx

set_option linter.style.haveILetI false in
/-- §2.2: if the power functions with positive exponent are strictly
increasing, the descended exponent action makes the unsigned value group
`Additive O.ValueGroupˣ` a strictly ordered `E`-vector space. Since
`λ • abvrv(x) = abvrv(x^λ)` for positive `x`, a positive scalar sends a
positive value to a positive value (`one_lt_valuation_power`); both strict
monotonicity laws follow by subtraction. -/
theorem unsignedValueModule_isStrictOrderedModule {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] (hO : IsOrderConvex O)
    (g : E → PositiveField K →* PositiveField K) (P : E → RV0 O → RV0 O)
    (hP : ∀ e, AgreesWithFieldPower O (g e) (P e))
    (hzero : ∀ x, g 0 x = 1) (hone : ∀ x, g 1 x = x)
    (hadd : ∀ e d x, g (e + d) x = g e x * g d x)
    (hmul : ∀ e d x, g (e * d) x = g e (g d x))
    (hunit : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (hmono : ∀ e > 0, StrictMono (g e)) :
    letI := unsignedValueModule O g P hP hzero hone hadd hmul hunit
    IsStrictOrderedModule E (Additive O.ValueGroupˣ) := by
  letI := unsignedValueModule O g P hP hzero hone hadd hmul hunit
  -- every unsigned value is the value of a positive field element
  have value (γ : Additive O.ValueGroupˣ) :
      ∃ x : PositiveField K, positiveFieldValue O x = γ := by
    obtain ⟨x, hx⟩ := O.valuation_surjective (γ.toMul : O.ValueGroup)
    have hx0 : x ≠ 0 := (map_ne_zero O.valuation).mp (hx.trans_ne γ.toMul.ne_zero)
    refine ⟨⟨|x|, abs_pos.mpr hx0⟩, Additive.toMul.injective (Units.ext ?_)⟩
    rw [positiveFieldValue_coe]
    change O.valuation |x| = _
    rw [valuation_abs, hx]
  have pos_iff (γ : Additive O.ValueGroupˣ) : 0 < γ ↔ 1 < (γ.toMul : O.ValueGroup) := by
    rw [← Additive.toMul_lt, toMul_zero, ← Units.val_lt_val, Units.val_one]
  -- a positive scalar preserves positivity
  have key {e : E} (he : 0 < e) {γ : Additive O.ValueGroupˣ} (hγ : 0 < γ) : 0 < e • γ := by
    obtain ⟨x, rfl⟩ := value γ
    rw [← positiveFieldValue_power O g P hP hzero hone hadd hmul hunit, pos_iff,
      positiveFieldValue_coe]
    rw [pos_iff, positiveFieldValue_coe] at hγ
    exact one_lt_valuation_power O hO g hone hmul hunit hmono he hγ
  refine { smul_lt_smul_of_pos_left := ?_, smul_lt_smul_of_pos_right := ?_ }
  · intro e he γ δ h
    have pos := key he (sub_pos.mpr h)
    rw [smul_sub] at pos
    exact sub_pos.mp pos
  · intro γ hγ e₁ e₂ h
    have pos := key (sub_pos.mpr h) hγ
    rw [sub_smul] at pos
    exact sub_pos.mp pos

end ValueOrder

section Canonical

variable {L : Language.{z,z}} {E : Type z} [Field E] [LinearOrder E] {T : L.Theory}
  {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)}
  {K : Type z}

set_option linter.style.haveILetI false in
/-- §2.2, the paragraph after Definition 2.7, for a canonical model: the
unsigned value group `Γ` of `d`, with the exponent action induced by the
named powers (`abvrv(P_λ(t)) = λ • abvrv(t)`), is a strictly ordered
`E`-vector space. The input `hmono` is the fact that power functions with
positive exponent are strictly increasing in models of `T` (van den Dries),
as in `CanonicalQEModel.tcvfAxioms_of_satisfiesTCVF`. -/
theorem CanonicalQEModel.unsignedValueModule_isStrictOrderedModule [IsStrictOrderedRing E]
    (hmono : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
      ∀ (g : NamedFieldPowers A graph) (e : E), 0 < e → StrictMono (g.pow e))
    (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := unsignedValueModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    IsStrictOrderedModule E (Additive d.ring.ValueGroupˣ) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  exact GeneralizedEuler.Section5.unsignedValueModule_isStrictOrderedModule d.ring d.convex
    d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero d.powers.one d.powers.add
    d.powers.mul d.rvPowers.units (hmono K d.orderedTerms d.models d.powers)

set_option linter.style.haveILetI false in
/-- The literature conjuncts of `CanonicalEulerGeometry`, without the
ordered-module conjunct (which is derived, see
`CanonicalEulerGeometryLiterature.canonicalEulerGeometry`):

* every set definable over the fixed-base value submodule in the ordered
  value language is semilinear over it (van den Dries, Theorem B);
* closed-interval Euler data on the value group with weight `-1` on the
  positive ray;
* an ordinary residue Euler characteristic on the fixed-base residue
  parameters, with weight `-1` on the positive residue ray, and its
  classification. -/
@[expose] def CanonicalEulerGeometryLiterature (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    SortedSubstructure d.structureOn → Prop := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let J := orderedValueLanguage E
  let values := fixedBaseValueSubmodule O base v powers
  let residue := fixedBaseResidueParameters O base
  exact (∀ {n} (D : Set (Fin n → Additive O.ValueGroupˣ)),
      (values : Set _).Definable J D → Polyhedral.SemilinearOver values D) ∧
    (∃ e : Polyhedral.ClosedIntervalEulerData J,
      ∀ w : (Set.univ : Set (Additive O.ValueGroupˣ)).Definable J (upperRay 0),
        e.measure.weight _ w = -1) ∧
    (∃ chi : OrdinaryResidueEuler.{z} L residue,
      (∀ w : residue.Definable L (residuePositiveRay O d.convex), chi.weight _ w = -1) ∧
      Nonempty (OrdinaryResidueClassification L residue chi))

set_option linter.style.haveILetI false in
/-- The literature conjuncts give `CanonicalEulerGeometry`: its first
conjunct, that the unsigned value group is a strictly ordered vector space
over the exponent field, is
`CanonicalQEModel.unsignedValueModule_isStrictOrderedModule`. -/
theorem CanonicalEulerGeometryLiterature.canonicalEulerGeometry [IsStrictOrderedRing E]
    (hmono : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
      ∀ (g : NamedFieldPowers A graph) (e : E), 0 < e → StrictMono (g.pow e))
    {d : CanonicalQEModel T Tv F graph K}
    {base : letI := d.field; SortedSubstructure d.structureOn}
    (h : CanonicalEulerGeometryLiterature d base) : CanonicalEulerGeometry d base := by
  have ordered := CanonicalQEModel.unsignedValueModule_isStrictOrderedModule hmono d
  exact And.intro ordered h

end Canonical

end GeneralizedEuler.Section5
