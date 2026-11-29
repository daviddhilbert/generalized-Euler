module

public import Section3.CanonicalDerivativeComparison
public import Section3.CanonicalBoundary
public import Section3.CriticalFamilies
public import Section2.ImmediateTranslateLift
import all Section2.FieldCellTransfer
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set FirstOrder FirstOrder.Language

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Corollary 3.33 for a canonical model. The exceptional set is obtained
from the definable derivative comparison, using Sections 2 and 3 for
quantifier elimination, pure unary branches, and the RV-boundary bound. -/
theorem canonical_residue_orientation [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F graph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    HasValuedUnaryConvexity L d.ring →
    HasPureUnaryCalculus (K := K) L →
    HasPeterzilStarchenkoOrientation (k := Residue d.ring) L →
    HasInducedResidueDefinability d.ring d.structureOn →
    (∀ n (B : Set (Fin n → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L B →
      interior B = ∅ → IsNowhereDense B) →
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    ∀ {P J : Type u} [Finite P] {n : ℕ},
      (∀ U : ((P ⊕ Fin n) → K) → Finset K,
        (∅ : Set K).Definable L {w : Option (P ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
        ∃ N, ∀ a, (U a).card ≤ N) →
      ∀ (names : P → K) (labels : J → RV0 d.ring)
        (φ : Fin n → SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) J))
        (f : (Fin n → K) → Fin n → K),
      (∀ j a y, (φ j).realize d.structureOn (graphAssignment d.ring (Sum.elim names a) labels y) ↔ y = f a j) →
      ∀ (U : Set (Fin n → Residue d.ring)) (g : (Fin n → Residue d.ring) → Fin n → Residue d.ring),
      (univ : Set (Residue d.ring)).Definable L U → (univ : Set (Residue d.ring)).DefinableMap L g →
      IsOpen U → DefinablyConnectedDomain L U → ContinuousOn g U → LocallyInjectiveOn g U →
      (∀ t ∈ U, ∀ j, t j ≠ 0) →
      (∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U →
        ∀ j, ∃ u : d.ring, (u : K) = f (Subtype.val ∘ a) j ∧
          IsLocalRing.residue d.ring u = g ((IsLocalRing.residue d.ring) ∘ a) j) →
      ∃ V ⊆ U, (univ : Set (Residue d.ring)).Definable L V ∧
        SortedDefinableOver d.structureOn (fun _ => univ)
          {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring V} ∧
        projectionDimensionWithBot (embeddedResidueSet d.ring V) < (n : WithBot ℕ) ∧
        (∀ (a : Fin n → d.ring), IsLocalRing.residue d.ring ∘ a ∈ U \ V → ∀ i j,
          ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j) (a i : K) d) ∧
        ((∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U \ V →
          0 < (orderJacobian f (Subtype.val ∘ a)).det) ∨
          (∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U \ V →
            (orderJacobian f (Subtype.val ∘ a)).det < 0)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  letI := convexStructure d.ring L
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  intro weak pure orientation induced tame continuity P J instP n uniform names labels φ f defφ
    U g dU dg openU connected cont inj nonzero contracts
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨R,idVF,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (ψ : SortedFormula L E W) :
      ∃ χ : SortedFormula L E W, χ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes ψ ↔ P.realizes χ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange ψ
  have forGraph (j : Fin n) :
      ∃ ψ : SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) J),
        ψ.IsQF ∧ ∀ v, ψ.realize d.structureOn v ↔ (φ j).realize d.structureOn v := by
    obtain ⟨ψ,q,eq⟩ := qe (φ j)
    refine ⟨ψ,q,fun v => ?_⟩
    exact (eq ⟨_,d.structureOn,v,(fun s => by cases s <;> exact ⟨0⟩),models⟩).symm
  have extend {Y : TCsort → Type u} (M : SortedStructure L E Y)
      (_ : ∀ s, Nonempty (Y s)) (hM : ∀ ψ ∈ Tc, ψ.realize M) :
      Nonempty (CanonicalBoundaryExtension T Tv F graph M) :=
    canonical_boundary_extension_of_interpreted_model presentation pair residueModel powers hQE pullback
      wilkie exchange (fun c hc => by
        letI := c.field
        letI := c.order
        letI := c.languageStructure
        exact detects_new_RV_of_tyne F c.orderedTerms c.ring (tyne c hc)) (fun ψ => qe ψ) M hM
  have bound (B : Set (Fin n → K)) (defB : (univ : Set K).Definable (convexLanguage L) B) :
      projectionDimensionWithBot (rvBoundary (fun a => rv d.ring ∘ a) B) < (n : WithBot ℕ) := by
    have h := canonical_rv_boundary_dimension_lt hOM hQE Tc (fun M hne hM => extend M hne hM) d
      (rv_denselyOrdered d.ring d.convex) (rv_noEndpoints d.ring d.convex).1
      (rv_noEndpoints d.ring d.convex).2 models induced tame _ n B
      (blockDefinable_vf_of_valued d.ring d.convex d.rvPowers.pow F d.orderedTerms defB)
    have eq : d.structureOn.rvMap = rv d.ring :=
      funext (canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow)
    rwa [eq] at h
  have model := hd
  unfold CanonicalQEModel.satisfiesTCVF at model
  obtain ⟨_,sectionMap,_⟩ := model.2.2.exists_section
  letI := d.models
  letI := model.1.residueModel
  let e := elementaryEmbeddingOfQE hQE sectionMap.lift
  obtain ⟨ε₀,ne,he₀⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp model.1.nontrivial
  have hε : d.ring.valuation |ε₀| < 1 := by simpa only [valuation_abs] using he₀
  have critical (terms : Finset (L.Term (Option (P ⊕ Fin n)))) :=
    critical_family_of_ominimality F d.orderedTerms terms (hOM K _ d.orderedTerms) continuity uniform
  obtain ⟨V,subV,defV,dim,derivatives,sign⟩ :=
    residue_orientation_of_definable_graphs d.ring F d.orderedTerms d.rvPowers.pow
    (d.residueOrderedTerms hd) e sectionMap.integral sectionMap.reduce weak pure induced (tame n)
    bound orientation only names labels φ forGraph (abs_pos.mpr ne) hε critical f defφ U g dU dg
    openU connected cont inj nonzero contracts R idVF
  refine ⟨V,subV,defV,(induced V).mp defV,?_,derivatives,sign⟩
  rcases V.eq_empty_or_nonempty with eq | ne
  · simpa only [eq,embeddedResidueSet_eq_image,image_empty,projectionDimensionWithBot,dimensionWithBot_empty] using dim
  · have same := embeddedResidueSet_projectionDimension d.ring d.convex V
    rw [finiteTupleProjectionDimension_fin, finiteTupleProjectionDimension_fin] at same
    have ne' : (embeddedResidueSet d.ring V).Nonempty := by
      rw [embeddedResidueSet_eq_image]
      exact ne.image _
    change dimensionWithBot V (projectionDimension V) < _ at dim
    change dimensionWithBot (embeddedResidueSet d.ring V) (projectionDimension _) < _
    rwa [dimensionWithBot_of_nonempty ne',same,← dimensionWithBot_of_nonempty ne]

end GeneralizedEuler.Section3
