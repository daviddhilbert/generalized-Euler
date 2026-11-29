module

public import Section3.DefinableCutPoints
public import Section2.CanonicalImmediateExtension
import all Section2.DiscCodes

/-! Corollary 3.21 over the fixed two-sorted base, for discs of every
kind, closed discs included. If a disc misses the field part of the
base, all of its points have the same translated leading terms about
the base field elements. The immediate automorphisms of Section 2 then
move any point of the disc to any other while fixing the base, so a
definable set meets the disc either fully or not at all. The
automorphisms come from the canonical saturated elementary extension. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

section Translates

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- All points of a closed disc realize the same translated leading term
about each point outside the disc. -/
theorem rv_translate_constant_off_closedDisc {a x y c : K} {r : O.ValueGroup}
    (hx : x ∈ closedDisc O a r) (hy : y ∈ closedDisc O a r) (hc : c ∉ closedDisc O a r) :
    rv O (x - c) = rv O (y - c) := by
  rw [← closedDisc_change_center O hy] at hx hc
  have hne : y - c ≠ 0 := sub_ne_zero.mpr (fun h => hc (h ▸ mem_closedDisc_center O r y))
  apply (rv_eq_rv_iff_valuation O hne).mpr
  rw [sub_sub_sub_cancel_right]
  have hfar : r < O.valuation (c - y) := lt_of_not_ge hc
  rw [← neg_sub, O.valuation.map_neg] at hfar
  exact lt_of_le_of_lt (show O.valuation (x - y) ≤ r from hx) hfar

/-- The same for a disc of either kind given by its code. -/
theorem rv_translate_constant_off_discCode (D : DiscCode O) {x y c : K}
    (hx : x ∈ D.points O) (hy : y ∈ D.points O) (hc : c ∉ D.points O) :
    rv O (x - c) = rv O (y - c) := by
  induction D using Quotient.inductionOn with
  | h desc =>
    cases desc with
    | openDisc a r hr => exact rv_translate_constant_off_disc O hx hy hc
    | closedDisc a r => exact rv_translate_constant_off_closedDisc O hx hy hc

end Translates

section Cut

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language} [L.Structure K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)

/-- The fixed-base cut-point argument for a disc of either kind. If the
disc misses the base field, the immediate mover preserves each unary
predicate over the base, so the predicate cannot cut the disc. -/
theorem discCode_meets_base_of_sorted_cut {E : Type*} [L.Structure (Residue O)]
    (power : E → RV0 O → RV0 O)
    (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
    (move : ∀ a b : K, (∀ c : S.carrier .vf, rv O (a - c.val) = rv O (b - c.val)) →
      ∃ e : SortedIsomorphism (canonicalStructure (L := L) O hO power)
          (canonicalStructure O hO power),
        e.toEmbedding .vf a = b ∧ (∀ x ∈ S.carrier .vf, e.toEmbedding .vf x = x) ∧
        ∀ u : RV0 O, e.toEmbedding .rv u = u)
    {A : Set K} (hA : SortedDefinableOver (canonicalStructure (L := L) O hO power) S.carrier
      {v : ∀ s, UnaryVFVariables s → CanonicalSort O s | v .vf 0 ∈ A})
    (D : DiscCode O) {a b : K} (ha : a ∈ D.points O) (hb : b ∈ D.points O)
    (hin : a ∈ A) (hout : b ∉ A) :
    (S.carrier .vf ∩ D.points O).Nonempty := by
  by_contra hmiss
  have hmove := move a b (fun x =>
    rv_translate_constant_off_discCode O D ha hb (fun hx => hmiss ⟨x.val, x.property, hx⟩))
  exact hout ((unary_mem_iff_of_immediate_move hA hmove).mp hin)

end Cut

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Corollary 3.21 over every small two-sorted base of a canonical model:
if a set `A ⊆ VF` definable over the base `S` cuts a disc `D` (open or
closed, given by its code), then `D` contains a point of `VF(S)`, which
is a definable point. -/
@[expose] def CanonicalDiscCutPoints (d : CanonicalQEModel T Tv terms graph K)
    (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
  ∀ (D : DiscCode d.ring) (A : Set K),
    SortedDefinableOver d.structureOn S.carrier
      {v : ∀ s, UnaryVFVariables s → CanonicalSort d.ring s | v .vf 0 ∈ A} →
    (D.points d.ring ∩ A).Nonempty → (D.points d.ring \ A).Nonempty →
    (S.carrier .vf ∩ D.points d.ring).Nonempty

set_option linter.style.haveILetI false in
/-- Corollary 3.21, closed discs included, in a canonical model with the
small immediate automorphisms of Section 2. The translate detection
input is the one used for Lemma 3.20. -/
theorem canonical_disc_cut_points_of_homogeneity
    (d : CanonicalQEModel T Tv terms graph K) (inputs : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ)
    (homogeneous : HasSmallImmediateAutomorphisms d.structureOn κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    CanonicalDiscCutPoints d μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro detect S small D A hA meets misses
  obtain ⟨a, ha, hin⟩ := meets
  obtain ⟨b, hb, hout⟩ := misses
  exact discCode_meets_base_of_sorted_cut d.ring d.convex d.rvPowers.pow S
    (immediate_automorphism_of_matching_translates_of_homogeneity d inputs hOM hQE hμ hκ
      homogeneous hL detect S small) hA D ha hb hin hout

set_option linter.style.haveILetI false in
/-- Corollary 3.21 over the fixed two-sorted base, for every disc
(open or closed): in the canonical saturated elementary extension of
Section 2, if a set `A ⊆ VF` definable over a small two-sorted base `S`
meets a disc `D` in a nonempty proper subset of `D`, then `D` contains a
point of `VF(S)`, hence a definable point. The inputs are those of the
headline theorem. -/
theorem canonical_elementary_extension_disc_cut_points {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      CanonicalDiscCutPoints c μ ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N, c, e, hc, moves, _, elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  have adjunction : c.hasAdjunctionInputs c :=
    c.adjunctionInputs_of_residue_sections c hQE hc hc pullback wilkie exchange
  have detect := detects_new_RV_of_tyne terms c.orderedTerms c.ring (tyne c hc)
  exact ⟨N, c, e, hc, canonical_disc_cut_points_of_homogeneity c adjunction hOM hQE hμ
    (Order.lt_succ μ) hL moves detect, elem⟩

end GeneralizedEuler.Section5
