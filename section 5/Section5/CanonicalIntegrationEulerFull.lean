module

public import Section5.CanonicalEulerIntegration

/-! The main theorem with Theorems 5.40 and 5.41 in the form of the
manuscript. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder
open GeneralizedEuler.Section4.ValueObject

universe z

variable {K : Type z} {L : Language.{z,z}} {E : Type z} [Field E]

/-- Theorem 5.40 in every degree over a base with the integration data,
from the projection-rank input `rank` (the input of
`FixedBaseProjectionIntegration.filtered`). -/
theorem FixedBaseProjectionIntegration.hasPerDegreePositiveIntegration {F : Type z} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F] {J : Language.{z,z}} [J.Structure F]
    {E' : Type z} [Field E'] {O : ValuationSubring F} [J.Structure (Residue O)] {convex : IsOrderConvex O}
    {power : E' → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O convex power)}
    {neg : rv O (-1) ∈ S.carrier .rv} (H : FixedBaseProjectionIntegration S neg)
    (rank : HasVFProjectionRankBySingletons (L := J) (hO := convex) (power := power)) :
    HasPerDegreePositiveIntegration H.original :=
  perDegreePositiveIntegration H.original (H.dimension rank)

section SaturatedEuler

variable {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} [LinearOrder E] [IsStrictOrderedRing E]

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- Theorems 5.40 and 5.41 in the form of the manuscript, with the
hypotheses of `canonical_fixed_base_integration_and_euler`, over the
image of the original base and every field-generated base in a canonical
elementary extension. Theorem 5.41 is `HasEulerIntegration`. Theorem
5.40 in each degree, `HasPerDegreePositiveIntegration`, is stated under
the named projection-rank input `HasVFProjectionRankBySingletons` of the
extension, the input of `FixedBaseProjectionIntegration.filtered`. -/
theorem canonical_fixed_base_integration_and_euler_full {generators : ℕ → Type z}
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type z) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T)
    (presentation : ContinuousFieldPresentation.{z,z,z,z} T F generators)
    (pair : ∀ (A : Type z) (V : (convexLanguage L).Structure A),
      letI := V; A ⊨ Tv → Nonempty (ProperTConvexPair T F A V))
    (residueModel : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O ho.isOrderConvex))
    (powers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T → ∃ g : NamedFieldPowers A graph,
        ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{z,z,z} T)
    (wilkie : OneGeneratorWilkieBounds.{z,z,z,z} hQE F graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (tyne : ∀ {A : Type z} (c : CanonicalQEModel T Tv F graph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (geometry : ∀ {A : Type z} (c : CanonicalQEModel T Tv F graph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometry c)
    (euler : ∀ {A : Type z} (c : CanonicalQEModel T Tv F graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base) :
    TwoPointEulerFacts ∧
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (base : SortedSubstructure d.structureOn), base.structureOn.IsVFGenerated →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (A : Type z) (c : CanonicalQEModel T Tv F graph A), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        letI := Preorder.topology A
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {Q : TCsort → Type z} (φ : SortedFormula L E Q) (v : ∀ s, Q s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let steady := (e.comp base.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ steady.carrier .rv,
            ∃ H : FixedBaseProjectionIntegration steady neg,
              HasEulerIntegration H.original ∧
              (HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) →
                HasPerDegreePositiveIntegration H.original) ∧
              ∀ n (p : fieldAssignment n (CanonicalSort c.ring)),
                ∃ Hp : FixedBaseProjectionIntegration (relativeBase steady p) (relativeBase_neg steady neg p),
                  HasEulerIntegration Hp.original ∧
                  (HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) →
                    HasPerDegreePositiveIntegration Hp.original) := by
  refine ⟨twoPointEulerFacts,?_⟩
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base gen proper
  obtain ⟨A,c,hc,e,elem,neg,⟨original⟩,generated⟩ :=
    canonical_fixed_base_integration d hd hQE hQEv U axioms hOM presentation pair residueModel powers
      pullback wilkie exchange tyne only geometry base gen proper
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology A
  letI : OrderTopology A := ⟨rfl⟩
  have full (b : SortedSubstructure c.structureOn) (negative : rv c.ring (-1) ∈ b.carrier .rv)
      (H : FixedBaseProjectionIntegration b negative) :
      HasEulerIntegration H.original ∧
        (HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) →
          HasPerDegreePositiveIntegration H.original) := by
    obtain ⟨ordered, semi, ⟨value, valueRay⟩, chi, residueRay, ⟨classify⟩⟩ := euler c hc b
    refine ⟨hasEulerIntegration_of H.original
      (canonical_graded_euler_isomorphism c hc hQE only powers b negative H ordered @semi value valueRay chi
        residueRay classify),fun rank => perDegreePositiveIntegration H.original (H.dimension rank)⟩
  refine ⟨A,c,hc,e,elem,neg,original,(full _ neg original).1,(full _ neg original).2,?_⟩
  intro n p
  obtain ⟨H⟩ := generated n p
  exact ⟨H,(full _ _ H).1,(full _ _ H).2⟩

end SaturatedEuler

end GeneralizedEuler.Section5
