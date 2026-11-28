module

public import Section3.CanonicalPureBranches
public import Section3.FixedBaseDerivativeFailure
public import Section3.ValueChartLocus
public import Section3.CanonicalBoundary
public import Section3.CriticalFamilies
public import Section2.ImmediateTranslateLift
import all Section2.FieldCellTransfer
import all Section2.ResidueTopology
import all Section2.RecoveredValuedField
import all Section2.SortedStructure

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set FirstOrder FirstOrder.Language

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

omit [Field E] in
private theorem ordinary_definable_of_named_residue_formula
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) (hO : IsOrderConvex O) [L.Structure (Residue O)]
    (power : E → RV0 O → RV0 O) {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort O s)
    {I : Type} [Finite I] (B : Set (I → Residue O))
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO power))
    (φ : SortedFormula L E (fun s => V s ⊕ ScalarVariables .rv I s))
    (meaning : ∀ b, φ.realize (canonicalStructure (L := L) O hO power)
      (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔ b ∈ B) :
    (univ : Set (Residue O)).Definable L B := by
  let Z := CanonicalSort O
  let M := canonicalStructure (L := L) O hO power
  let W (s : TCsort) := (univ : Set (Z s)) ⊕ RVVariables I s
  let ren (s) : V s ⊕ ScalarVariables .rv I s → W s
    | .inl p => .inl ⟨v s p,mem_univ _⟩
    | .inr ⟨i,⟨h⟩⟩ => h ▸ Sum.inr i
  let test := φ.relabel ren
  let labels (a : ∀ s, RVVariables I s → Z s) (s) : W s → Z s := Sum.elim Subtype.val (a s)
  have defTest : SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables I s → Z s | test.realize M (labels a)} := ⟨test,fun _ => Iff.rfl⟩
  have guard (i : I) : SortedDefinableOver M (fun _ => univ)
      {a : ∀ s, RVVariables I s → Z s | a .rv i ∈ range (residueRV O)} := by
    let r : SortedTerm L E W .rv := .var (.inr i)
    refine ⟨(.equal r rvZeroTerm : SortedFormula L E W).disjunction (residueUnit r),fun a => ?_⟩
    rw [SortedFormula.realize_disjunction,range_residueRV]
    dsimp only [M]
    simp only [SortedFormula.realize,realize_rvZeroTerm,residueUnit]
    rfl
  apply (induced B).mpr
  convert defTest.inter (SortedDefinableOver.iInter guard) using 1
  ext a
  rw [mem_inter_iff,mem_iInter,embeddedResidueSet_eq_image]
  have eval (b : I → Residue O) (eq : residueRV O ∘ b = a .rv) : test.realize M (labels a) ↔ b ∈ B := by
    rw [show test = _ from rfl,SortedFormula.realize_relabel]
    have ass : (fun s => labels a s ∘ ren s) =
        namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b := by
      funext s j
      rcases j with p | ⟨i,⟨rfl⟩⟩
      · rfl
      · exact (congrFun eq i).symm
    exact ass.symm ▸ meaning b
  constructor
  · rintro ⟨b,hb,eq⟩
    exact ⟨(eval b eq).mpr hb,fun i => ⟨b i,congrFun eq i⟩⟩
  · rintro ⟨h,all⟩
    choose b hb using all
    exact ⟨b,(eval b (funext hb)).mp h,funext hb⟩

/-- Corollary 3.32 from canonical quantifier elimination, the
RV-boundary theorem, and ordinary o-minimal continuity. -/
theorem canonical_residue_differential_polynomial [T.IsUniversal]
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
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasValuedUnaryConvexity L d.ring →
    HasPureUnaryCalculus (K := K) L →
    HasInducedResidueDefinability d.ring d.structureOn →
    (∀ n (B : Set (Fin n → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L B →
      interior B = ∅ → IsNowhereDense B) →
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    ∀ {n : ℕ}, HasGenericResidueContinuity (L := L) d.ring n →
      (∀ U : (((univ : Set K) ⊕ Fin n) → K) → Finset K,
        (∅ : Set K).Definable L {w : Option ((univ : Set K) ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
        ∃ N, ∀ a, (U a).card ≤ N) →
    ∀ {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort d.ring s)
      {J : Type u} [Finite J] (W : Set (Fin n → Residue d.ring)),
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring W} →
      IsNowhereDense (frontier W) →
      (∀ t ∈ W, ∀ j, t j ≠ 0) →
    ∀ (f : J → (Fin n → K) → K) (g : J → (Fin n → Residue d.ring) → Residue d.ring),
      (∀ j, ∃ G' : ScalarFunctionGraphFormula L E V .vf n,
        ∀ b : Option (Fin n) → K, G'.realize d.structureOn
          (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f j (b ∘ some)) →
      (∀ j, ∃ G' : ScalarFunctionGraphFormula L E V .rv n,
        ∀ b : Option (Fin n) → Residue d.ring, G'.realize d.structureOn
          (namedScalarAssignment v ⟨residueRV d.ring,residueRV_injective d.ring⟩ b) ↔
          b none = g j (b ∘ some)) →
      (∀ j, ReducesOn d.ring W (f j) (g j)) →
    ∀ (w : J → List (Fin n))
      (poly : (Fin n → d.ring) → MvPolynomial J d.ring)
      (coeff : (Fin n → Residue d.ring) → MvPolynomial J (Residue d.ring)),
      (∀ a, IsLocalRing.residue d.ring ∘ a ∈ W → MvPolynomial.map (IsLocalRing.residue d.ring) (poly a) =
        coeff (IsLocalRing.residue d.ring ∘ a)) →
    ∃ V ⊆ W, (univ : Set (Residue d.ring)).Definable L V ∧
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring V} ∧
      IsOpen (W \ V) ∧ projectionDimensionWithBot (embeddedResidueSet d.ring V) < (n : WithBot ℕ) ∧
      ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ W \ V →
        ∃ x : J → d.ring, (∀ j, (x j : K) = iteratedOrderPartial (f j) (w j) (Subtype.val ∘ a) ∧
          HasActualWordAt (f j) (Subtype.val ∘ a) (w j) ∧
          IsLocalRing.residue d.ring (x j) =
            iteratedOrderPartial (g j) (w j) (IsLocalRing.residue d.ring ∘ a)) ∧
          IsLocalRing.residue d.ring (MvPolynomial.eval x (poly a)) =
            MvPolynomial.eval (fun j => iteratedOrderPartial (g j) (w j) (IsLocalRing.residue d.ring ∘ a))
              (coeff (IsLocalRing.residue d.ring ∘ a)) := by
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
  letI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  intro weak pure induced tame continuity n generic uniform Vn v J finite W fixedW front nz f g source target
    red w poly coeff contract
  have dW : (univ : Set (Residue d.ring)).Definable L W :=
    (induced W).mpr (fixedW.mono (fun _ => subset_univ _))
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨rep,idVF,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have dg (j : J) : (univ : Set (Residue d.ring)).DefinableFun L (g j) := by
    obtain ⟨G,hG⟩ := target j
    exact ordinary_definable_of_named_residue_formula d.ring d.convex d.rvPowers.pow v
      (Function.tupleGraph (g j)) induced G (fun b => (hG b).trans eq_comm)
  have df (j : J) : (univ : Set K).DefinableFun (convexLanguage L) (f j) := by
    obtain ⟨G,hG⟩ := source j
    let ren : ∀ s, Vn s ⊕ ScalarVariables .vf (Option (Fin n)) s → FunctionGraphVars (Vn .vf ⊕ Fin n) (Vn .rv) s
      | .vf, .inl p => some (.inl p)
      | .vf, .inr ⟨i,_⟩ => i.map Sum.inr
      | .rv, .inl p => p
      | .rv, .inr ⟨_,⟨h⟩⟩ => by cases h
    apply field_definableFun_of_sorted_graph d.ring d.convex d.rvPowers.pow (v .vf) (v .rv) (f j)
      (G.relabel ren) _ rep idVF
    intro a y
    rw [SortedFormula.realize_relabel]
    have ass : (fun s => graphAssignment d.ring (Sum.elim (v .vf) a) (v .rv) y s ∘ ren s) =
        namedScalarAssignment v (Function.Embedding.refl K) (fun i => i.elim y a) := by
      funext s b
      rcases b with p | ⟨i,⟨rfl⟩⟩
      · cases s <;> rfl
      · cases i <;> rfl
    rw [ass]
    exact hG (fun i => i.elim y a)
  have qe {W : TCsort → Type u} (ψ : SortedFormula L E W) :
      ∃ χ : SortedFormula L E W, χ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes ψ ↔ P.realizes χ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange ψ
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
  have branches := canonical_pure_branches_of_valued_definability d hd hQE hQEv hOM presentation
    pair residueModel powers pullback wilkie exchange only continuity uniform
  let O := d.ring
  have defInt (B : Set (Fin n → Residue O)) (dB : (univ : Set (Residue O)).Definable L B) :
      (univ : Set (Residue O)).Definable L (interior B) :=
    definable_fiber_interior F (d.residueOrderedTerms hd) (fun _ y => y ∈ B) (dB.preimage_comp Sum.inr)
  have defClosure (B : Set (Fin n → Residue O)) (dB : (univ : Set (Residue O)).Definable L B) :
      (univ : Set (Residue O)).Definable L (closure B) := by
    rw [closure_eq_compl_interior_compl]
    exact (defInt Bᶜ dB.compl).compl
  let U := interior W
  have subU : U ⊆ W := interior_subset
  obtain ⟨D,subD,dD,oD,dimD,good⟩ := reduce_differential_polynomial_of_definable_graphs O F d.orderedTerms
    d.rvPowers.pow (d.residueOrderedTerms hd) e sectionMap.integral sectionMap.reduce weak pure induced
    (tame n) bound generic defClosure branches U (defInt W dW) isOpen_interior
    (fun t ht => nz t (subU ht)) f g dg (fun j => (red j).mono O subU) w poly coeff
    (fun a ha => contract a (subU ha)) df
  let V := (W \ U) ∪ D
  have eq : W \ V = U \ D := by
    ext t
    exact ⟨fun h => ⟨by by_contra no; exact h.2 (Or.inl ⟨h.1,no⟩),fun hd => h.2 (Or.inr hd)⟩,
      fun h => ⟨subU h.1,fun he => he.elim (fun h' => h'.2 h.1) h.2⟩⟩
  have dV : (univ : Set (Residue O)).Definable L V := (dW.sdiff (defInt W dW)).union dD
  have subFront : W \ U ⊆ frontier W := by
    intro t ht
    by_contra notFront
    exact ht.2 ((mem_interior_iff_notMem_frontier ht.1).mpr notFront)
  have thin : IsNowhereDense V :=
    (front.mono subFront).union
      (tame n _ dD (dimensionWithBot_lt_arity_iff.mp dimD))
  have dim : projectionDimensionWithBot V < (n : WithBot ℕ) := dimensionWithBot_lt_arity_iff.mpr
    (eq_empty_of_subset_empty ((interior_mono subset_closure).trans thin.subset))
  have ok (t) (ht : t ∈ W \ V) (a : Fin n → O) (ha : IsLocalRing.residue O ∘ a = t) (j : J) :
      HasActualWordAt (f j) (Subtype.val ∘ a) (w j) ∧
      ∃ x : O, (x : K) = iteratedOrderPartial (f j) (w j) (Subtype.val ∘ a) ∧
        IsLocalRing.residue O x = iteratedOrderPartial (g j) (w j) t := by
    obtain ⟨x,hx,_⟩ := good a (eq ▸ (ha.symm ▸ ht))
    exact ⟨(hx j).2.1,x j,(hx j).1,ha ▸ (hx j).2.2⟩
  obtain ⟨Z,zW,fixedZ,oZ,dimZ,goodZ⟩ := fixed_base_word_reduction_locus O d.convex d.rvPowers.pow v
    F d.orderedTerms only W V fixedW nz f g w source target (d.residueOrderedTerms hd) (eq ▸ oD) dim ok
  have dZ : (univ : Set (Residue O)).Definable L Z := (induced Z).mpr
    (fixedZ.mono (fun _ => subset_univ _))
  refine ⟨Z,zW,dZ,fixedZ,oZ,?_,?_⟩
  · rcases Z.eq_empty_or_nonempty with eq | ne
    · simpa only [eq,embeddedResidueSet_eq_image,image_empty,projectionDimensionWithBot,dimensionWithBot_empty] using dimZ
    have same := embeddedResidueSet_projectionDimension d.ring d.convex Z
    rw [finiteTupleProjectionDimension_fin, finiteTupleProjectionDimension_fin] at same
    have ne' : (embeddedResidueSet d.ring Z).Nonempty := by
      rw [embeddedResidueSet_eq_image]
      exact ne.image _
    change dimensionWithBot Z (projectionDimension Z) < _ at dimZ
    change dimensionWithBot (embeddedResidueSet d.ring Z) (projectionDimension _) < _
    rwa [dimensionWithBot_of_nonempty ne',same,← dimensionWithBot_of_nonempty ne]
  · intro a ha
    have h := goodZ _ ha a rfl
    choose x hx hr using fun j => (h j).2
    refine ⟨x,fun j => ⟨hx j,(h j).1,hr j⟩,?_⟩
    rw [← contract a ha.1]
    exact residue_differential_polynomial O _ _ _ hr

end GeneralizedEuler.Section3
