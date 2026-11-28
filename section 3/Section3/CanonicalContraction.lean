module

public import Section3.CanonicalBoundary
public import Section3.DefinableContraction
import all Section3.FiberPartitions
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {V : TCsort → Type u} {n : ℕ}

/-- Lemma 3.28 for a definable scalar map. The exceptional set uses the
same field and RV names as the graph. Lemma 3.15 supplies agreement on
additional RV tests in each compactness model, and 3.26 bounds the
boundaries of the resulting finite partition. -/
theorem canonical_almost_contraction [T.IsUniversal]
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
      HasTyneAdjunctionProperties F c.orderedTerms c.ring) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    HasInducedResidueDefinability d.ring d.structureOn →
    (∀ k (R : Set (Fin k → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L R →
      interior R = ∅ → IsNowhereDense R) →
    ∀ (v : ∀ s, V s → CanonicalSort d.ring s) (f : (Fin n → K) → K)
      (G : SortedFormula L E (AddSortedBlock (AddSortedBlock V .vf n) .vf 1)),
      (∀ a (y : Fin 1 → K), G.realize d.structureOn (appendSortedBlock (appendSortedBlock v a) y) ↔ y 0 = f a) →
      ∃ U : Set (Fin n → RV0 d.ring), BlockDefinable d.structureOn v .rv U ∧
        projectionDimensionWithBot U < (n : WithBot ℕ) ∧
        Contractible (fun a : {a : Fin n → K // d.structureOn.rvMap ∘ a ∉ U} => d.structureOn.rvMap ∘ a.val)
          d.structureOn.rvMap (fun a => f a.val) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  letI : OrderTopology (RV0 d.ring) := ⟨rfl⟩
  letI := rv_denselyOrdered d.ring d.convex
  letI := (rv_noEndpoints d.ring d.convex).1
  letI := (rv_noEndpoints d.ring d.convex).2
  intro induced tame v f G defG
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange φ
  have extend {Y : TCsort → Type u} (M : SortedStructure L E Y)
      (_ : ∀ s, Nonempty (Y s)) (hM : ∀ φ ∈ Tc, φ.realize M) :
      Nonempty (CanonicalBoundaryExtension T Tv F graph M) :=
    canonical_boundary_extension_of_interpreted_model presentation pair residueModel powers hQE pullback
      wilkie exchange (fun c hc => by
        letI := c.field
        letI := c.order
        letI := c.languageStructure
        exact detects_new_RV_of_tyne F c.orderedTerms c.ring (tyne c hc)) (fun φ => qe φ) M hM
  refine definable_almost_contraction d.structureOn v f
    (fun w => realize_rvZeroTerm d.ring d.convex d.rvPowers.pow (appendSortedBlock v w))
    (dense_compl_singleton 0) ?_
    (fun B hB => canonical_rv_boundary_dimension_lt hOM hQE Tc (fun M ne hM => extend M ne hM) d
      inferInstance inferInstance inferInstance models induced tame v n B hB)
    (fun B hB => rv_nowhereDense_of_empty_interior d.ring d.convex d.rvPowers.pow induced tame B
      (hB.sortedDefinableOver_univ_rv _ _))
  obtain ⟨k,B,dB,cover,uniform⟩ := finite_fiber_test_partition Tc d.structureOn v
    (fun s => by cases s <;> exact ⟨0⟩) models
    (fun w => realize_rvZeroTerm d.ring d.convex d.rvPowers.pow w)
    (graphLeadingTermTest G) univ (by
      intro P hnz same a b ha hb
      obtain ⟨c,hc,⟨i⟩⟩ :=
        exists_canonical_model_of_interpretedValuedTheory presentation pair residueModel powers P.model P.models
      let μ := max (max ℵ₀ (#(Σ j, L.Functions j))) (#(V .vf))
      obtain ⟨N,c',e,hc',moves,_,eq⟩ := canonical_elementary_extension_polydisc_automorphisms c hc
        ((le_max_left _ _).trans (le_max_left _ _) : ℵ₀ ≤ μ)
        ((le_max_right _ _).trans (le_max_left _ _) : #(Σ j, L.Functions j) ≤ μ)
        hQE hQEv hOM presentation pair residueModel powers pullback wilkie exchange tyne
      let j := e.comp i.toSortedEmbedding
      have elem {W : TCsort → Type u} (φ : SortedFormula L E W) (w : ∀ s, W s → P.carrier s) :
          φ.realize c'.structureOn (j.mapAssignment w) ↔ φ.realize P.model w := by
        change φ.realize c'.structureOn (e.mapAssignment (i.toSortedEmbedding.mapAssignment w)) ↔ _
        exact (eq φ _).trans (i.realize_iff φ w)
      have proper : letI := c'.field; c'.ring.valuation.IsNontrivial := by
        letI := c'.field
        letI := c'.order
        letI := c'.orderedRing
        letI := c'.languageStructure
        letI := c'.residueStructure
        letI := residueLinearOrder c'.ring c'.convex
        letI := Preorder.topology N
        letI := Preorder.topology (Residue c'.ring)
        exact hc'.1.nontrivial
      exact fiber_test_uniform_of_polydisc_transitivity c' proper (le_max_right _ _ : #(V .vf) ≤ μ)
        moves j (fun φ w => elem φ w) P.point hnz (fun χ => same χ (mem_univ χ))
        (graphLeadingTermTest G) a b ha hb)
  refine ⟨k,B,dB,cover,fun j u nz full a b ha hb => ?_⟩
  let r := d.structureOn.rvMap (f a)
  let p := extendSortedAssignment (appendSortedBlock v u) r
  have comp := uniform j u nz full r a b ha hb
  change (graphLeadingTermTest G).realize d.structureOn (appendSortedBlock p a) ↔
    (graphLeadingTermTest G).realize d.structureOn (appendSortedBlock p b) at comp
  have graphEq : ∀ a (y : Fin 1 → K),
      G.realize d.structureOn (appendSortedBlock (appendSortedBlock (baseOf p) a) y) ↔ y 0 = f a := defG
  rw [graphLeadingTermTest_realize _ _ _ _ graphEq, graphLeadingTermTest_realize _ _ _ _ graphEq] at comp
  exact (comp.mp rfl).symm

end GeneralizedEuler.Section3
