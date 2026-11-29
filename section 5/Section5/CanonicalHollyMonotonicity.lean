module

public import Section5.CanonicalPreparation
public import Section5.PositioningChartHypotheses
public import Section3.HollyMonotonicity
public import Section2.CanonicalHollyNormalForm
import all Section5.CanonicalPreparation

set_option linter.style.haveILetI false

/-! Corollary 3.4 (monotonicity) over a fixed two-sorted base of a
canonical model, including the clause that the image of each piece is a
`vv`-interval. The pure branches of Lemma 3.3 and their smooth monotone
partitions are refined by the intrinsic Holly components
(`fixed_base_pure_unary_partition`). The branchwise intermediate value
property makes the image of a piece convex, and Holly normal form
(Remark 2.38) of the image, which is definable over the same base, makes
it a `vv`-interval. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3 Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E] {K : Type u}
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

/-- Corollary 3.4 over the base `S` of a canonical model, given uniform
finiteness of `∅`-definable families of finite sets in the field sort.
In a saturated canonical model uniform finiteness holds
(`canonical_holly_monotonicity`); the other inputs are those of the main
theorem. -/
theorem holly_monotonicity_of_uniform_finiteness [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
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
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    let M := d.structureOn
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    (∀ {P : Type u} (U : (P → K) → Finset K),
      (∅ : Set K).Definable L {w : Option P → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N) →
    ∀ (S : SortedSubstructure M) (A : Set K) (f : K → K),
      DefinableRelation M S.carrier (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
        a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) →
      ∃ (m : ℕ) (D : Fin m → Set K), (∀ x ∈ A, ∃! i, x ∈ D i) ∧ ∀ i,
        D i ⊆ A ∧
        SortedDefinableOver M S.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ D i} ∧
        IsValuativeInterval d.ring (D i) ∧
        (∃ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) ∧
          EqOn g f (D i)) ∧
        ContinuousOn f (D i) ∧ MonotonePiece f (D i) ∧
        IsValuativeInterval d.ring (f '' D i) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := d.models
  letI : OrderTopology K := ⟨rfl⟩
  intro M calculus uniform S A f graph
  classical
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ,q,eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ,q,fun v => (eq (⟨_,M,v,fun s => by cases s <;> exact ⟨0⟩,models⟩ : Tc.PointedModel W)).symm⟩
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  obtain ⟨ε, hε, small⟩ : ∃ x : K, 0 < x ∧ d.ring.valuation x < 1 := by
    obtain ⟨x, hx, hs⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
    exact ⟨|x|, abs_pos.mpr hx, by rwa [valuation_abs]⟩
  -- the critical families of Lemma 3.3, from o-minimality and uniform finiteness
  have critical {P : Type u} (U : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality F d.orderedTerms U (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus) (uniform (P := P))
  -- Holly normal form (Remark 2.38) over the base
  have normal (U : Set K) (hU : SortedDefinableOver M S.carrier
      {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U}) : UnaryValuativeSet d.ring U :=
    d.canonical_unaryValuativeSet hd presentation residueModel powers tyne vanDenDries S U hU
  -- Lemma 3.3 over the base, then the Holly refinement of the smooth monotone pieces
  obtain ⟨n, g, pure, cover⟩ := fixed_base_pure_unary_branches S F d.orderedTerms only qe hε small
    (fun U => critical U) A f graph
  obtain ⟨m, D, branch, slope, one, pieces⟩ := fixed_base_pure_unary_partition S F d.orderedTerms
    A f graph normal g pure cover (fun i => calculus S (g i) (pure i))
  refine ⟨m, D, one, fun i => ?_⟩
  obtain ⟨sub, val, mono, defD, defB, eqB, diff, mean, ivt⟩ := pieces i
  have conv : (D i).OrdConnected := by
    obtain ⟨lo, hi, _, _, he⟩ := val.2
    exact he ▸ valuativeInterval_ordConnected lo hi
  -- continuity: the branch is differentiable, or the slope vanishes and `f` is constant
  have cont : ContinuousOn f (D i) := by
    rcases diff with der | zero
    · exact ContinuousOn.congr (fun x hx =>
        (continuousAt_of_hasOrderDerivativeAt (der x hx)).continuousWithinAt) eqB.symm
    · obtain ⟨x, hx⟩ := val.1
      apply (continuousOn_const : ContinuousOn (fun _ : K => f x) (D i)).congr
      intro y hy
      by_cases hxy : y = x
      · exact congrArg f hxy
      · obtain ⟨t, ht, h⟩ := mean y hy x hx hxy
        rw [zero t (conv.uIcc_subset hy hx ht), zero_mul] at h
        exact sub_eq_zero.mp h
  -- the image of a piece is definable over the base and convex, hence a `vv`-interval
  have defImg : SortedDefinableOver M S.carrier
      {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ f '' D i} := by
    have h := graph.image defD
    convert h using 1
    ext v
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨fieldTupleAssignment (fun _ => x), hx, sub hx, he⟩
    · rintro ⟨x, hx, _, he⟩
      exact ⟨x .vf 0, hx, he⟩
  obtain ⟨H, hH⟩ := (existsUnique_hollyDecomposition d.ring d.convex (normal _ defImg)).exists
  have ci := image_ordConnected_of_intermediate_values conv ivt
  exact ⟨sub, defD, val, ⟨branch i, defB, eqB⟩, cont, mono,
    valuativeInterval_of_convex_hnf d.ring ci (val.1.image f) hH⟩

/-- Corollary 3.4 (monotonicity) over the fixed two-sorted base, in a
saturated canonical model. Let `S` be a small base and `f` a function on
`A ⊆ VF` whose graph is definable over `S`. Then `A` has a finite
partition into `S`-definable `vv`-intervals `D i` such that each
restriction of `f` agrees with an `ℒ_T`-definable function with
parameters in `VF(S)` (quasi-`ℒ_T`-definability), is continuous and
monotone (constant, strictly increasing or strictly decreasing), and
has a `vv`-interval as image. The inputs are those of the main theorem
`generalized_euler_main_canonical` together with the saturation of the
model in a cardinal bounding the base, as for the extension constructed
there. Saturation supplies uniform finiteness of `∅`-definable families
in the field sort. -/
theorem canonical_holly_monotonicity [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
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
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    let M := d.structureOn
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    ∀ {μ : Cardinal.{u}}, ℵ₀ ≤ μ →
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    ∀ (S : SortedSubstructure M), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    ∀ (A : Set K) (f : K → K),
      DefinableRelation M S.carrier (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
        a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) →
      ∃ (m : ℕ) (D : Fin m → Set K), (∀ x ∈ A, ∃! i, x ∈ D i) ∧ ∀ i,
        D i ⊆ A ∧
        SortedDefinableOver M S.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ D i} ∧
        IsValuativeInterval d.ring (D i) ∧
        (∃ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) ∧
          EqOn g f (D i)) ∧
        ContinuousOn f (D i) ∧ MonotonePiece f (D i) ∧
        IsValuativeInterval d.ring (f '' D i) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := convexStructure d.ring L
  intro M calculus μ hμ sat S hS A f graph
  obtain ⟨R,_,_,_⟩ := d.realizes_interpretedTheory hd presentation
  exact holly_monotonicity_of_uniform_finiteness d hd hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange tyne vanDenDries only calculus
    (fun U hU => canonical_uniform_finiteness d hμ sat R S hS U hU) S A f graph

end GeneralizedEuler.Section5
