module

public import Section2.CanonicalRecovery
public import Section2.TaggedValuedHomogeneity
import all Section2.TaggedImmediateExtension
import all Section2.RecoveredValuedField
import all Section2.TransportLift

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

/-- Lemma 2.20 in a saturated canonical elementary extension. A set of field names
of size below `κ` can move by an automorphism fixing the entire RV sort. -/
theorem canonical_extension_with_valued_homogeneity [T.IsUniversal]
    {K : Type u} (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (K : Type u) (V : (convexLanguage L).Structure K),
      letI := V; K ⊨ Tv → Nonempty (ProperTConvexPair T terms K V))
    (residueModel : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O hO.isOrderConvex))
    (powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (K : Type u) [L.Structure K] [K ⊨ T], HasDefinableClosureExchange L K) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (i : SortedEmbedding d.structureOn c.structureOn),
      c.satisfiesTCVF ∧ HasSmallImmediateAutomorphisms c.structureOn κ ∧
      (letI := c.field; letI := c.languageStructure; letI := convexStructure c.ring L
       SaturatedExtension.IsSat (L := convexLanguage L) N κ ∧
       SaturatedExtension.IsSH (L := convexLanguage L) N κ) ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (i.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨_,_,_,hM⟩ := d.realizes_interpretedTheory hd presentation
  let defaultTerm : ∀ s, SortedTerm L E (fun _ => Empty) s
    | .vf => liftValuedTerm Empty.elim ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm terms.zero)
    | .rv => rvZeroTerm
  obtain ⟨Y, M, j, hj, hTc, hImmediate, A, J, P, complete, sat, sh⟩ := exists_immediate_homogeneous_sorted_extension Tc
    (fun φ => exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM
      presentation pair residueModel powers pullback wilkie exchange φ) d.structureOn hM defaultTerm κ hκ
  obtain ⟨c,hc,⟨e⟩⟩ :=
    exists_canonical_model_of_interpretedValuedTheory presentation pair residueModel powers M hTc
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := J
  have satC := (P.comapIso e.symm).saturates_recovered_valued_field terms.minusOne sat
  have eqV := recoveredValuedStructure_canonical_eq c.ring c.convex c.rvPowers.pow terms.minusOne
    c.orderedTerms.realize_minusOne
  change @SaturatedExtension.IsSat (convexLanguage L) _
    (valuedStructureOfSorted c.structureOn (recoveredRing c.structureOn terms.minusOne)) κ at satC
  rw [show c.structureOn = canonicalStructure c.ring c.convex c.rvPowers.pow from rfl,eqV] at satC
  have completeC := complete.comapIso e.symm
  have homC :
      letI := convexStructure c.ring L
      SaturatedExtension.IsSH (L := convexLanguage L) (Y .vf) κ := by
    letI := convexStructure c.ring L
    obtain ⟨R,idVF,_,_⟩ := c.realizes_interpretedTheory hc presentation
    have lifted :
        letI := valuedStructureOfSorted c.structureOn (recoveredRing c.structureOn terms.minusOne)
        ∃ R' : RealizesQuotientInterpretation I (A := Y .vf) c.structureOn,
          ∀ x, R'.rep .vf x = x := by
      rw [show c.structureOn = canonicalStructure c.ring c.convex c.rvPowers.pow from rfl,eqV]
      exact ⟨R,idVF⟩
    obtain ⟨R',idVF'⟩ := lifted
    rw [← eqV]
    exact completeC.stronglyHomogeneous_recovered_valued_field terms.minusOne sh R' idVF'
  refine ⟨_,c,e.toSortedEmbedding.comp j,hc,e.smallImmediateAutomorphisms hImmediate,⟨satC,homC⟩,?_⟩
  intro W φ v
  have eq : (e.toSortedEmbedding.comp j).mapAssignment v =
      e.toSortedEmbedding.mapAssignment (j.mapAssignment v) := by
    funext s x
    simp only [SortedEmbedding.mapAssignment_apply]
    rfl
  rw [eq]
  exact (e.realize_iff φ (j.mapAssignment v)).trans (hj φ v)

/-- The immediate automorphism and saturation conclusions used by Lemma 2.20. -/
theorem canonical_extension_with_small_immediate_automorphisms [T.IsUniversal]
    {K : Type u} (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (K : Type u) (V : (convexLanguage L).Structure K),
      letI := V; K ⊨ Tv → Nonempty (ProperTConvexPair T terms K V))
    (residueModel : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O hO.isOrderConvex))
    (powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (K : Type u) [L.Structure K] [K ⊨ T], HasDefinableClosureExchange L K) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (i : SortedEmbedding d.structureOn c.structureOn),
      c.satisfiesTCVF ∧ HasSmallImmediateAutomorphisms c.structureOn κ ∧
      (letI := c.field; letI := c.languageStructure; letI := convexStructure c.ring L
       SaturatedExtension.IsSat (L := convexLanguage L) N κ) ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (i.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N,c,i,hc,moves,⟨sat,_⟩,elem⟩ := canonical_extension_with_valued_homogeneity
    d hd κ hκ hQE hQEv hOM presentation pair residueModel powers pullback wilkie exchange
  exact ⟨N,c,i,hc,moves,sat,elem⟩

end GeneralizedEuler.Section2
