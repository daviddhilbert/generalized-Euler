module

public import Section2.CanonicalRecovery
public import Section2.ImmediateTranslateLift
import all Section2.GeneratedRVAdjunction

/-! Proposition 2.21 (the valuation property), including a trivially
valued base. Over a nontrivially valued base this is Tyne's Valuation
Property (Theorem 12.10). Over a trivially valued base we argue by
contraposition with the one-generator Wilkie inequality: if every
translate of the generator has old value, every translate is a unit,
so the generator has a new residue; that residue uses the one available
rank, and the value group does not grow. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z

variable {L : Language.{u, v}} {E : Type w} [Field E]

section Generic

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  {T : L.Theory} [T.IsUniversal] [K ⊨ T]
  (terms : OrderedFieldTerms L) (hK : InterpretsOrderedFieldTerms (A := K) terms)
  (O : ValuationSubring K) {graph : E → L.Formula (Fin 2)}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [T.IsUniversal] [K ⊨ T] in
private theorem adjoinFieldRepresentative_le_of_mem (D : L.Substructure K) (x : K)
    (hx : x ∈ D) : adjoinFieldRepresentative D x ≤ D := by
  apply Substructure.closure_le.mpr
  rintro _ ⟨i, rfl⟩
  cases i with
  | inl d => exact d.property
  | inr => exact hx

include hK

set_option linter.style.haveILetI false in
/-- The contrapositive core of Proposition 2.21 over a trivially valued
base. If a positive generator outside the base has a fresh leading term
of old value, the one-generator Wilkie inequality leaves every value of
the generated field old. -/
private theorem old_values_of_fresh_unit_generator
    (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE terms graph)
    (exchange : ∀ (J : Type z) [L.Structure J] [J ⊨ T], HasDefinableClosureExchange L J)
    (convex : letI := Preorder.topology K; IsTConvex L O)
    (powers : NamedFieldPowers K graph) (rvPowers : NamedRVPowers O powers.pow)
    (D : L.Substructure K) (a : PositiveField K)
    (hunit : O.valuation a.val = 1) (hfresh : rv O a.val ∉ rv O '' (D : Set K)) :
    ∀ y ∈ adjoinFieldRepresentative D a.val, O.valuation y ∈ O.valuation '' (D : Set K) := by
  letI := Preorder.topology K
  let B := adjoinFieldRepresentative D a.val
  letI := fieldOnFieldSubstructure terms hK B
  letI := strictOrderedRingOnFieldSubstructure terms hK B
  let p := ringInclusionOfFieldSubstructure terms hK B
  let ord := interpretsOrderedFieldTerms_fieldSubstructure terms hK B
  let D₀ := D.comap B.subtype.toHom
  let Dsub := subfieldOfFieldSubstructure terms ord D₀
  let I := O.comap p
  let lp : B ↪ₑ[L] K := elementaryEmbeddingOfQE hQE B.subtype
  have hp (z : B) : lp z = p z := (ringInclusionOfFieldSubstructure_apply terms hK B z).symm
  have pm : StrictMono p := fun _ _ h => by
    rwa [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply]
  letI := (lp.theory_model_iff T).2 (inferInstance : K ⊨ T)
  obtain ⟨R⟩ := pullback B K (inferInstance : K ⊨ T) terms hK lp p hp pm O convex
  let gen : B := ⟨a.val, mem_adjoinFieldRepresentative D a.val⟩
  have hgen : p 0 < p gen := by
    rw [map_zero, ringInclusionOfFieldSubstructure_apply]
    exact a.property
  let aB : PositiveField B := ⟨gen, pm.lt_iff_lt.mp hgen⟩
  have hDsub (z : B) : z ∈ Dsub ↔ z.val ∈ D := by
    rw [mem_subfieldOfFieldSubstructure]
    exact Iff.rfl
  let rep (z : D) : B := ⟨z.val, le_adjoinFieldRepresentative D a.val z.property⟩
  have span : Substructure.closure L (insert aB.val (D₀ : Set B)) = ⊤ := by
    apply Substructure.map_injective_of_injective (f := B.subtype.toHom) B.subtype.injective
    rw [Substructure.map_closure, Set.image_insert_eq, ← Hom.range_eq_map]
    have image : B.subtype.toHom '' (D₀ : Set B) = (D : Set K) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨rep ⟨z, hz⟩, hz, rfl⟩
    rw [image, show B.subtype.toHom aB.val = a.val from rfl]
    have hB : Substructure.closure L (insert a.val (D : Set K)) = B := by
      unfold B adjoinFieldRepresentative
      congr 1
      ext z
      constructor
      · rintro (rfl | hz)
        · exact ⟨.inr (), rfl⟩
        · exact ⟨.inl ⟨z, hz⟩, rfl⟩
      · rintro ⟨z | _, rfl⟩
        · exact Set.mem_insert_of_mem _ z.property
        · exact Set.mem_insert _ _
    rw [hB]
    ext z
    exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨w, h⟩ => h ▸ w.property⟩
  obtain ⟨g⟩ := exists_namedFieldPowers_of_elementary lp p hp pm powers
  have hpVal : RespectsValuationRing I O p := fun _ => Iff.rfl
  obtain ⟨pow⟩ := exists_namedRVPowers_of_valued_embedding lp p hp pm g powers I O hpVal rvPowers
  have stable (e : E) (z : PositiveField B) (hz : (z : B) ∈ Dsub) : (g.pow e z : B) ∈ Dsub :=
    (mem_subfieldOfFieldSubstructure terms ord D₀ _).mpr
      (namedFieldPowers_mem_substructure terms ord hQE g D₀ e z
        ((mem_subfieldOfFieldSubstructure terms ord D₀ _).mp hz))
  have fresh : rv I aB.val ∉ rv I '' (Dsub : Set B) := by
    rintro ⟨w, hw, he⟩
    have h := (rv_map_eq_iff I O hpVal w aB.val).mpr he
    rw [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply] at h
    exact hfresh ⟨w.val, (hDsub w).mp hw, h⟩
  letI := R.structureOn
  obtain ⟨rank⟩ := rankData_of_sectioned_adjoining_field terms O hQE pullback wilkie exchange
    ord hK lp p hp pm convex R D₀ aB span g pow Dsub rfl stable fresh
  have hold : I.valuation aB.val ∈ I.valuation '' (Dsub : Set B) := by
    refine ⟨1, Dsub.one_mem, (valuation_eq_map_iff I O p hpVal 1 aB.val).mp ?_⟩
    rw [map_one, map_one, ringInclusionOfFieldSubstructure_apply]
    exact hunit.symm
  intro y hy
  obtain ⟨w, hw, he⟩ := rank.oldValues hold ⟨y, hy⟩
  have h := (valuation_eq_map_iff I O p hpVal w ⟨y, hy⟩).mpr he
  rw [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply] at h
  exact ⟨w.val, (hDsub w).mp hw, h⟩

set_option linter.style.haveILetI false in
/-- Proposition 2.21 over a trivially valued field substructure. If the
field generated by the base and `x` has an element of new value, then
some translate of `x` by an old element has new value. The proof uses
only the residue-section theorem, ordinary exchange, and the
one-generator Wilkie inequality; it uses no leading-term monomial
formula. -/
theorem valuationProperty_of_trivially_valued_substructure
    (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE terms graph)
    (exchange : ∀ (J : Type z) [L.Structure J] [J ⊨ T], HasDefinableClosureExchange L J)
    (convex : letI := Preorder.topology K; IsTConvex L O)
    (powers : NamedFieldPowers K graph) (rvPowers : NamedRVPowers O powers.pow)
    (D : L.Substructure K) (x : K) (htriv : ∀ y ∈ D, y ≠ 0 → O.valuation y = 1)
    (hgrow : ∃ y ∈ adjoinFieldRepresentative D x, O.valuation y ∉ O.valuation '' (D : Set K)) :
    ∃ c ∈ D, O.valuation (x - c) ∉ O.valuation '' (D : Set K) := by
  by_contra hno
  push Not at hno
  obtain ⟨y, hy, hynew⟩ := hgrow
  let V := subfieldOfFieldSubstructure terms hK D
  have memV (z : K) : z ∈ V ↔ z ∈ D := mem_subfieldOfFieldSubstructure terms hK D z
  have hxD : x ∉ D := fun hx =>
    hynew ⟨y, adjoinFieldRepresentative_le_of_mem D x hx hy, rfl⟩
  have hzero : (0 : K) ∈ D := (memV 0).mp V.zero_mem
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ hzero)
  -- Every translate by an old element is a unit.
  have hunit (c : K) (hc : c ∈ D) : O.valuation (x - c) = 1 := by
    obtain ⟨e, he, hev⟩ := hno c hc
    have hxc : x - c ≠ 0 := fun h => hxD (sub_eq_zero.mp h ▸ hc)
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at hev
      exact (map_ne_zero O.valuation).mpr hxc hev.symm
    rw [← hev, htriv e he he0]
  -- Pass to the positive generator `|x|`, which generates the same field.
  let a : PositiveField K := ⟨|x|, abs_pos.mpr hx0⟩
  have hgenEq : adjoinFieldRepresentative D a.val = adjoinFieldRepresentative D x := by
    change adjoinFieldRepresentative D |x| = _
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, adjoinFieldRepresentative_neg_eq terms hK D x]
  have hunitA (c : K) (hc : c ∈ D) : O.valuation (a.val - c) = 1 := by
    change O.valuation (|x| - c) = 1
    rcases abs_choice x with h | h
    · rw [h]
      exact hunit c hc
    · have hc' : -c ∈ D := (memV _).mp (V.neg_mem ((memV c).mpr hc))
      rw [h, show -x - c = -(x - -c) by ring, Valuation.map_neg]
      exact hunit (-c) hc'
  have hfresh : rv O a.val ∉ rv O '' (D : Set K) := by
    rintro ⟨c, hc, he⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at he
      exact a.property.ne' ((rv_eq_zero_iff O).mp he.symm)
    have hv := (rv_eq_rv_iff_valuation O hc0).mp he.symm
    rw [htriv c hc hc0, hunitA c hc] at hv
    exact lt_irrefl _ hv
  have hold := old_values_of_fresh_unit_generator terms hK O hQE pullback wilkie exchange convex
    powers rvPowers D a (by simpa only [sub_zero] using hunitA 0 hzero) hfresh
  exact hynew (hold y (hgenEq ▸ hy))

end Generic

variable {T : L.Theory} {Tconvex : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- Proposition 2.21 for a trivially valued old field in a canonical
model of the theory of Proposition 2.13. -/
theorem CanonicalQEModel.valuationProperty_of_trivial_base {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF)
    [T.IsUniversal] (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE F graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A) :
    letI := d.field
    letI := d.languageStructure
    ∀ (D : L.Substructure K) (x : K), (∀ y ∈ D, y ≠ 0 → d.ring.valuation y = 1) →
      (∃ y ∈ adjoinFieldRepresentative D x,
        d.ring.valuation y ∉ d.ring.valuation '' (D : Set K)) →
      ∃ c ∈ D, d.ring.valuation (x - c) ∉ d.ring.valuation '' (D : Set K) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology K
  letI := Preorder.topology (Residue d.ring)
  intro D x htriv hgrow
  exact valuationProperty_of_trivially_valued_substructure F d.orderedTerms d.ring hQE pullback
    wilkie exchange hd.1.tConvex d.powers d.rvPowers D x htriv hgrow

set_option linter.style.haveILetI false in
/-- Proposition 2.21 on field substructures of a canonical model, for
both trivially and nontrivially valued bases. The nontrivially valued
case is Tyne's Valuation Property (Theorem 12.10). -/
theorem CanonicalQEModel.valuationProperty_of_fieldSubstructure {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF)
    [T.IsUniversal] (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE F graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A) :
    letI := d.field
    letI := d.order
    letI := d.languageStructure
    HasTyneAdjunctionProperties F d.orderedTerms d.ring →
    ∀ (D : L.Substructure K) (x : K),
      (∃ y ∈ adjoinFieldRepresentative D x,
        d.ring.valuation y ∉ d.ring.valuation '' (D : Set K)) →
      ∃ c ∈ D, d.ring.valuation (x - c) ∉ d.ring.valuation '' (D : Set K) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  intro tyne D x hgrow
  let V := subfieldOfFieldSubstructure F d.orderedTerms D
  let B := subfieldOfFieldSubstructure F d.orderedTerms (adjoinFieldRepresentative D x)
  have hV : (V : Set K) = D := Set.ext (mem_subfieldOfFieldSubstructure F d.orderedTerms D)
  by_cases htriv : ∀ y ∈ D, y ≠ 0 → d.ring.valuation y = 1
  · exact d.valuationProperty_of_trivial_base hd hQE pullback wilkie exchange D x htriv hgrow
  have hxD : x ∉ D := fun hx => by
    obtain ⟨y, hy, hn⟩ := hgrow
    exact hn ⟨y, adjoinFieldRepresentative_le_of_mem D x hx hy, rfl⟩
  have htriv' : ¬ ∀ y ∈ V, y ≠ 0 → d.ring.valuation y = 1 := fun h =>
    htriv fun y hy => h y ((mem_subfieldOfFieldSubstructure F d.orderedTerms D y).mpr hy)
  obtain ⟨value, _⟩ := tyne D x hxD htriv'
  obtain ⟨y, hy, hn⟩ := hgrow
  have hyB : y ∈ B := (mem_subfieldOfFieldSubstructure F d.orderedTerms _ y).mpr hy
  obtain ⟨c, hc, hcv⟩ := value ⟨y, hyB, hV ▸ hn⟩
  exact ⟨c, (mem_subfieldOfFieldSubstructure F d.orderedTerms D c).mp hc, hV ▸ hcv⟩

set_option linter.style.haveILetI false in
/-- Proposition 2.21 (valuation property) in the form of the manuscript.
Let `S` be a VF-generated substructure of a canonical model and `a` a
field element. If the value set `Γ(⟨S, a⟩)` of the substructure generated
by `S` and `a` differs from `Γ(S)`, some translate `a - c` with
`c ∈ VF(S)` has value outside `Γ(S)`. Values are unsigned, in mathlib's
multiplicative convention; since `VF(S)` is a field the signed version
is equivalent. The nontrivially valued case is Tyne's Valuation Property
(Theorem 12.10); the trivially valued case is
`valuationProperty_of_trivially_valued_substructure`. -/
theorem CanonicalQEModel.valuationProperty {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF)
    [T.IsUniversal] (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE F graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A) :
    letI := d.field
    letI := d.order
    letI := d.languageStructure
    HasTyneAdjunctionProperties F d.orderedTerms d.ring →
    ∀ (S : SortedSubstructure d.structureOn), S.structureOn.IsVFGenerated → ∀ a : K,
      let Var : TCsort → Type z
        | .vf => S.carrier .vf ⊕ Unit
        | .rv => S.carrier .rv
      let x : ∀ s, Var s → CanonicalSort d.ring s
        | .vf => Sum.elim Subtype.val (fun _ => a)
        | .rv => Subtype.val
      unsignedValue d.ring '' (d.structureOn.termGenerated x).carrier .rv ≠
          unsignedValue d.ring '' S.carrier .rv →
        ∃ c ∈ S.carrier .vf, d.ring.valuation (a - c) ∉ unsignedValue d.ring '' S.carrier .rv := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  intro tyne S hS a Var x hne
  let M := d.structureOn
  have hrvMap (y : K) : M.rvMap y = rv d.ring y :=
    canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow y
  let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
  let B := adjoinFieldRepresentative D a
  -- Each RV element of `S` is the leading term of an element of `VF(S)`.
  have hrep (t : RV0 d.ring) (ht : t ∈ S.carrier .rv) : ∃ c ∈ S.carrier .vf, rv d.ring c = t := by
    obtain ⟨c, hc⟩ := hS ⟨t, ht⟩
    have h := S.inclusion.map_rv c
    rw [SortedSubstructure.inclusion_apply, SortedSubstructure.inclusion_apply] at h
    exact ⟨c.val, c.property, (hrvMap c.val).symm.trans (h.symm.trans (congrArg Subtype.val hc))⟩
  have hΓS : unsignedValue d.ring '' S.carrier .rv = d.ring.valuation '' (D : Set K) := by
    ext γ
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hrep t ht
      exact ⟨c, hc, (unsignedValue_rv d.ring c).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨rv d.ring c, hrvMap c ▸ S.rvMap_mem hc, unsignedValue_rv d.ring c⟩
  -- The generated substructure lies in the VF-generated expansion of `⟨VF(S), a⟩_T`.
  obtain ⟨C, hCvf, hCrv, _⟩ := d.exists_vfGenerated_over_fieldSubstructure hQE B
    (d.residueRestrictions_of_sections hQE hd pullback B)
  let names : ∀ s, Var s → C.carrier s
    | .vf => Sum.elim
        (fun c => ⟨c.val, hCvf.symm ▸ le_adjoinFieldRepresentative D a c.property⟩)
        (fun _ => ⟨a, hCvf.symm ▸ mem_adjoinFieldRepresentative D a⟩)
    | .rv => fun t => ⟨t.val, by
        obtain ⟨c, hc, he⟩ := hrep t.val t.property
        exact hCrv.symm ▸ ⟨c, le_adjoinFieldRepresentative D a hc, he⟩⟩
  have hnames : (fun s j => (names s j).val) = x := by
    funext s j
    cases s with
    | vf => cases j <;> rfl
    | rv => rfl
  have hNC : (M.termGenerated x).carrier .rv ⊆ C.carrier .rv := by
    have h := M.termGenerated_le C names .rv
    rwa [hnames] at h
  have hSN : S.carrier .rv ⊆ (M.termGenerated x).carrier .rv := fun t ht =>
    (M.termGeneratedAssignment x .rv ⟨t, ht⟩).property
  -- A value of the generated substructure outside `Γ(S)`.
  obtain ⟨γ, hγN, hγS⟩ : ∃ γ ∈ unsignedValue d.ring '' (M.termGenerated x).carrier .rv,
      γ ∉ unsignedValue d.ring '' S.carrier .rv := by
    by_contra! h
    exact hne (Set.Subset.antisymm h (Set.image_mono hSN))
  obtain ⟨t, ht, rfl⟩ := hγN
  have htC := hNC ht
  rw [hCrv] at htC
  obtain ⟨y, hy, rfl⟩ := htC
  rw [unsignedValue_rv, hΓS] at hγS
  obtain ⟨c, hc, hcv⟩ := d.valuationProperty_of_fieldSubstructure hd hQE pullback wilkie exchange
    tyne D a ⟨y, hy, hγS⟩
  exact ⟨c, hc, hΓS ▸ hcv⟩

end GeneralizedEuler.Section2
