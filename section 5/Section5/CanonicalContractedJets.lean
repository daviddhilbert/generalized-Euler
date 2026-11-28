module

public import Section5.UnaryResidueRefinement
public import Section3.ContractedJets
public import Section3.IteratedRV
import all Section3.ContractedJets
import all Section3.DefinableJetValueCharts
import all Section3.FieldCalculusDefinability
import all Section2.RecoveredValuedField
import all Section2.Residue
import all Section2.ResidueTopology
import all Section2.SortedStructure
import all Section5.UnaryResidueRefinement
import all Section5.CanonicalTensorPresentation
import all Section2.RVCoordinatePrimitives
import all Section2.NativeCoordinateGraphs
import all Section2.ResiduePowerGraph

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

section Slice

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K)
  [convex : Fact (IsOrderConvex O)] [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "k" => Residue O
local notation "Z" => CanonicalSort O
local notation "M" => canonicalStructure (L := L) O convex.out power
local notation "p" => IsLocalRing.residue O

noncomputable local instance : LinearOrder k := residueLinearOrder O convex.out
noncomputable local instance : LinearOrder (RV0 O) := rvLinearOrder O convex.out

private theorem unary_field_slice_formula {V : TCsort → Type u}
    (l u : k) (nonzero : ∀ r ∈ Ioo l u, r ≠ 0) (lo hi : V .rv)
    (x : SortedTerm L E V .vf) :
    ∃ φ : SortedFormula L E V, ∀ a, a .rv lo = residueRV O l → a .rv hi = residueRV O u →
      (φ.realize M a ↔ x.realize M a ∈ unaryFieldSlice O (Ioo l u)) := by
  let r := rvOfVF x
  let lower : SortedTerm L E V .rv := .var lo
  let upper : SortedTerm L E V .rv := .var hi
  let φ := (residueUnit r).conjunction ((rvLE r lower).neg.conjunction (rvLE upper r).neg)
  refine ⟨φ,fun a hlo hhi => ?_⟩
  let y := x.realize M a
  have hr : r.realize M a = rv O y := by
    change (rvOfVF x).realize M a = _
    unfold rvOfVF
    rw [SortedTerm.realize,(M).funMap_rv]
    exact canonicalStructure_rvMap O convex.out power y
  have unit : (residueUnit r).realize M a ↔ O.valuation y = 1 := by
    change unsignedValue O (r.realize M a) = 1 ↔ _
    rw [hr,unsignedValue_rv]
  have lowerTest : (rvLE r lower).realize M a ↔ rv O y ≤ residueRV O l := by
    change r.realize M a ≤ a .rv lo ↔ _
    rw [hr,hlo]
  have upperTest : (rvLE upper r).realize M a ↔ residueRV O u ≤ rv O y := by
    change a .rv hi ≤ r.realize M a ↔ _
    rw [hr,hhi]
  simp only [φ,SortedFormula.realize_conjunction,SortedFormula.realize_neg,unit,lowerTest,upperTest,not_le]
  change (_ ∧ _ ∧ _) ↔ y ∈ unaryFieldSlice O _
  constructor
  · rintro ⟨val,lo',hi'⟩
    let z : O := ⟨y,(O.valuation_le_one_iff _).mp val.le⟩
    have rvz : residueRV O (p z) = rv O y := by
      rw [residueRV_residue,show O.valuation (z : K) = 1 from val,ite_eq_left rfl]
    rw [←rvz] at lo' hi'
    exact ⟨z,⟨(residueRV_strictMono O convex.out).lt_iff_lt.mp lo',
      (residueRV_strictMono O convex.out).lt_iff_lt.mp hi'⟩,rfl⟩
  · rintro ⟨z,hz,eq⟩
    have val := (residue_ne_zero_iff_value_one O z).mp (nonzero _ hz)
    have rvz := residueRV_residue_of_ne_zero O z (nonzero _ hz)
    rw [←eq,←rvz]
    exact ⟨val,residueRV_strictMono O convex.out hz.1,residueRV_strictMono O convex.out hz.2⟩

private theorem definable_unary_slice
    (B : SortedSubstructure M) (l u : k) (nz : ∀ r ∈ Ioo l u, r ≠ 0)
    (lower : residueRV O l ∈ B.carrier .rv) (upper : residueRV O u ∈ B.carrier .rv) :
    SortedDefinableOver M B.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ unaryFieldSlice O (Ioo l u)} := by
  let V := fun s => B.carrier s ⊕ MixedVariables 1 Empty s
  let x : SortedTerm L E V .vf := .var (.inr 0)
  obtain ⟨φ,test⟩ := unary_field_slice_formula O power l u nz (.inl ⟨_,lower⟩) (.inl ⟨_,upper⟩) x
  exact ⟨φ,fun a => (test (fun s => Sum.elim Subtype.val (a s)) rfl rfl).symm⟩

private theorem definable_unary_graph_on_slice
    (B : SortedSubstructure M) (all : B.carrier .vf = univ)
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (l u : k) (nz : ∀ r ∈ Ioo l u, r ≠ 0)
    (lower : residueRV O l ∈ B.carrier .rv) (upper : residueRV O u ∈ B.carrier .rv)
    (f : K → K) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) (fun x : Fin 1 → K => f (x 0)) →
    ∃ φ : ScalarFunctionGraphFormula L E (fun s => B.carrier s) .vf 1,
      ∀ a : Option (Fin 1) → K, φ.realize M
        (namedScalarAssignment (fun _ => Subtype.val) (Function.Embedding.refl K) a) ↔
        a (some 0) ∈ unaryFieldSlice O (Ioo l u) ∧ a none = f (a (some 0)) := by
  letI := convexStructure O L
  intro df
  let V := fun s => B.carrier s ⊕ ScalarVariables .vf (Option (Fin 1)) s
  let x : SortedTerm L E V .vf := .var (.inr ⟨some 0,⟨rfl⟩⟩)
  obtain ⟨domain,dom⟩ := unary_field_slice_formula O power l u nz (.inl ⟨_,lower⟩) (.inl ⟨_,upper⟩) x
  obtain ⟨θ,form⟩ := Set.definable_iff_exists_formula_sum.mp df
  let names : (univ : Set K) ⊕ Option (Fin 1) → SortedTerm L E V .vf
    | .inl t => .var (.inl ⟨t.val,all.symm ▸ t.property⟩)
    | .inr i => .var (.inr ⟨i,⟨rfl⟩⟩)
  let vals := Sum.elim names Fin.elim0
  let graph := liftValuedFormula F.minusOne θ vals
  refine ⟨domain.conjunction graph,fun a => ?_⟩
  let v : ∀ s, V s → Z s := namedScalarAssignment (s := .vf)
    (fun s (b : B.carrier s) => b.val) (Function.Embedding.refl K) a
  have dom' : domain.realize M v ↔ a (some 0) ∈ unaryFieldSlice O (Ioo l u) := dom v rfl rfl
  have dg : graph.realize M v ↔ a none = f (a (some 0)) := by
    rw [show graph = _ from rfl,realize_liftValuedFormula,
      recoveredValuedStructure_canonical_eq O convex.out power F.minusOne hF.realize_minusOne,
      Formula.boundedFormula_realize_eq_realize]
    have eval : (fun i => (vals (.inl i)).realize M v) = Sum.elim Subtype.val a := by
      funext i
      cases i <;> rfl
    rw [eval]
    exact (Set.ext_iff.mp form a).symm.trans eq_comm
  rw [SortedFormula.realize_conjunction]
  change (domain.realize M v ∧ graph.realize M v) ↔ _
  exact dom'.and dg

end Slice

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E] {K : Type u}
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

set_option maxHeartbeats 1000000 in
/-- Lemma 3.31 from the canonical unary refinement of Remark 3.30.
Fixing the other field coordinates gives an ordinary definable unary
slice. Its finite exceptional labels are filled in by continuity
on the open locus where both unsigned values are constant. -/
theorem canonical_contracted_order_jets [T.IsUniversal]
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
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    letI := residueOrderTopology d.ring d.convex
    letI := residueLinearOrder d.ring d.convex
    let M := d.structureOn
    HasInducedResidueDefinability d.ring M →
    (∀ n (A : Set (Fin n → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L A →
      interior A = ∅ → IsNowhereDense A) →
    (∀ (B : SortedSubstructure M) (U : Set K),
      SortedDefinableOver M B.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    HasPureUnaryCalculus (K := K) L →
    (∀ {I : Type u} (C : (I → K) → Finset K),
      (∅ : Set K).Definable L {v : Option I → K | v none ∈ C (v ∘ some)} →
      ∃ N, ∀ v, (C v).card ≤ N) →
    UnaryResidueMonotonicity (L := L) d.ring →
    ∀ {n : ℕ} (S : SortedSubstructure M) (p : Fin n → ℕ)
      (A : Set (Fin n → Residue d.ring))
      (f : (Fin n → ℕ) → (Fin n → K) → K)
      (R : (Fin n → ℕ) → (Fin n → Residue d.ring) → RV0 d.ring),
      (∀ a ∈ A, ∀ i, a i ≠ 0) →
      SortedDefinableOver M S.carrier {w : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
        w .rv ∈ embeddedResidueSet d.ring A} →
      (∀ D : Set (Fin n → Residue d.ring), (univ : Set (Residue d.ring)).Definable L D →
        IsNowhereDense (frontier D)) →
      (∀ q ≤ p, (univ : Set K).DefinableFun (convexLanguage L) (f q)) →
      (∀ q ≤ p, SortedDefinableOver M S.carrier
        {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → CanonicalSort d.ring s |
          ∃ a : Fin n → Residue d.ring, w .rv ∘ Sum.inl = residueRV d.ring ∘ a ∧
            w .rv (.inr ()) = R q a}) →
      (∀ q ≤ p, ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ A →
        rv d.ring (f q (Subtype.val ∘ a)) = R q (IsLocalRing.residue d.ring ∘ a)) →
      (∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ A → f 0 (Subtype.val ∘ a) ∈ d.ring) →
      (∀ q ≤ p, ∀ i, q i ≠ 0 → ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ A →
        HasOrderDerivativeAt
          (fun y => f (Function.update q i (q i-1)) (Function.update (Subtype.val ∘ a) i y)) (a i : K)
          (f q (Subtype.val ∘ a))) →
      (letI := residueLinearOrder d.ring d.convex
       ∀ q ≤ p, ∀ (a : Fin n → d.ring) i l u,
        MapsTo (Function.update (IsLocalRing.residue d.ring ∘ a) i) (Ioo l u) A →
        SmoothSliceChart d.ring d.convex (Ioo l u)
          (fun y => f q (Subtype.val ∘ Function.update a i y))
          (fun r => R q (Function.update (IsLocalRing.residue d.ring ∘ a) i r))) →
      ∃ W ⊆ A, (univ : Set (Residue d.ring)).Definable L W ∧
        SortedDefinableOver M S.carrier {w : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
          w .rv ∈ embeddedResidueSet d.ring W} ∧ IsOpen W ∧
        projectionDimensionWithBot (A \ W) < (n : WithBot ℕ) ∧
        (∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ W →
          (∀ q ≤ p, f q (Subtype.val ∘ a) ∈ d.ring) ∧
          ∀ q ≤ p, ∀ i, q i ≠ 0 →
            let j := Function.update q i (q i-1)
            let t := IsLocalRing.residue d.ring ∘ a
            AdjacentComparison d.ring d.convex (fun y => f j (Subtype.val ∘ Function.update a i y))
              (fun y => f q (Subtype.val ∘ Function.update a i y))
              (fun r => R j (Function.update t i r)) (a i)) ∧
        (∀ t ∈ W, ∀ w, wordIndex w ≤ p →
          rvResidue d.ring (R (wordIndex w) t) = iteratedOrderPartial (fun u => rvResidue d.ring (R 0 u)) w t) ∧
        ((∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ W → ∀ q ≤ p, ∀ i, q i ≠ 0 →
          ¬ (f q (Subtype.val ∘ a) = 0 ∨ d.ring.valuation (f q (Subtype.val ∘ a)) <
            d.ring.valuation (f (Function.update q i (q i-1)) (Subtype.val ∘ a)))) →
          ∀ t ∈ W, ∀ c : K, c ≠ 0 → unsignedValue d.ring (R 0 t) = d.ring.valuation c →
          ∀ w, wordIndex w ≤ p → R (wordIndex w) t = rv d.ring c * residueRV d.ring
            (iteratedOrderPartial (fun u => scaledResidue d.ring (R 0 u) c) w t)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := residueOrderTopology d.ring d.convex
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  intro M induced tame holly calculus pure uniform monotonicity n S p A f R nonzero dA front defF graphs
    contracts integral actual smooth
  classical
  let O := d.ring
  let B : SortedSubstructure M := ⟨fun _ => univ,fun _ _ _ => mem_univ _⟩
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ,q,eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ,q,fun v => (eq (⟨_,M,v,fun s => by cases s <;> exact ⟨0⟩,models⟩ : Tc.PointedModel W)).symm⟩
  have residueTerms := d.residueOrderedTerms hd
  obtain ⟨residuePowers,_⟩ := powers (Residue O) residueTerms hd.1.residueModel
  let g := d.powers
  let P := d.rvPowers
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  obtain ⟨σ,_,commutes⟩ := exists_rvValueSection_preserving_base_and_powers O g.pow P.pow
    P.agrees g.zero g.one g.add g.mul P.units (⊥ : Submodule E (Additive (PositiveRV O)))
  have dpow (e : E) (r : Fin 2 → Residue O) :
      (powerGraph e).Realize r ↔ rvResidue O (P.pow e (residueRV O (r 0))) = r 1 := by
    rw [namedRVPower_residue_eq O d.convex d.orderedTerms g P (canonical_powers_continuous d powers)
      hd.1.matching residuePowers residueTerms]
    exact residuePowers.defines e r
  let defCoords := nativeRVCoordinateDefinability O d.convex univ univ (mem_univ _) (mem_univ _) (mem_univ _)
    P.pow powerGraph residueTerms dpow
  let coords := σ.canonicalCoordinatePresentation defCoords g.pow P.agrees P.offPositive P.units commutes
  have fin (q) (hq : q ≤ p) : ((unsignedValue O ∘ R q) '' A).Finite := by
    apply (finite_jet_value_image_of_RV_graph O d.convex P.pow S coords σ (fun _ _ => rfl)
      (fun φ => qe φ) (fun _ => ⟨mem_univ _,mem_univ _⟩) (fun i => by
        change SplitDefinable (orderedValueLanguage E) L univ univ
          (splitTermGraph (fun w : SplitAssignment O.ValueGroupˣ (Residue O) (Fin n ⊕ Unit) =>
            σ.encode (σ.join (w.1 i) (w.2 i))))
        exact σ.separated_decoded_coordinate_graph defCoords i) univ (R q)
      (by
        simpa only [mem_univ,true_and,O,P,show M = d.structureOn from rfl,
          show d.structureOn = canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow from rfl]
          using graphs q hq)).subset
    exact image_mono (subset_univ _)
  have eq (q) (hq : q ≤ p) := definable_jet_value_equality O d.convex P.pow induced (R q)
    ((graphs q hq).mono (fun _ => subset_univ _))
  have ordinaryA := (induced A).mpr (dA.mono (fun _ => subset_univ _))
  obtain ⟨W,sub,defW,_,op,dim,valueLocus,values,good⟩ :=
    contracted_jets_on_open_value_locus_of_slice_comparison O d.convex F p A
      (fun q a => f q (Subtype.val ∘ a)) R ordinaryA contracts integral fin eq residueTerms front (by
        intro q hq i hi a l u
        dsimp only
        intro inside vg vd cg cd
        let t := IsLocalRing.residue O ∘ a
        let U := Ioo l u
        let j := Function.update q i (q i-1)
        let upd (y : K) := Function.update (Subtype.val ∘ a) i y
        let g (y : K) := f j (upd y)
        let der (y : K) := f q (upd y)
        have fieldUpdate (y : O) : Subtype.val ∘ Function.update a i y = upd y := by
          funext k
          by_cases e : k = i
          · subst k; simp [upd]
          · simp [upd,Function.update_of_ne e]
        have nz (r : Residue O) (hr : r ∈ U) : r ≠ 0 := by
          simpa only [Function.update_self] using nonzero _ (inside hr) i
        have units (x : K) (hx : x ∈ unaryFieldSlice O U) : O.valuation x = 1 := by
          obtain ⟨y,hy,rfl⟩ := hx
          exact (residue_ne_zero_iff_value_one O y).mp (nz _ hy)
        have dg : (univ : Set K).DefinableFun (convexLanguage L) (fun w : Fin 1 → K => g (w 0)) :=
          (defF j ((pred_le q i).trans hq)).comp (definableMap_field_update _ i)
        obtain ⟨φ,graph⟩ := definable_unary_graph_on_slice O P.pow B rfl F d.orderedTerms l u nz
          (mem_univ _) (mem_univ _) g dg
        have refined := canonical_unary_residue_refinement d hd hQE hQEv hOM presentation pair residueModel
          powers pullback wilkie exchange tyne only induced tame holly calculus pure uniform monotonicity
          B (unaryFieldSlice O U) g units
          (definable_unary_slice O P.pow B l u nz (mem_univ _) (mem_univ _)) φ graph
        have deriv (x : O) (hx : IsLocalRing.residue O x ∈ U) : HasOrderDerivativeAt g x (der x) := by
          have lab : IsLocalRing.residue O ∘ Function.update a i x ∈ A := by
            rw [residue_update]
            exact inside hx
          have h := actual q hq i hi (Function.update a i x) lab
          rw [fieldUpdate] at h
          have up (y : K) : Function.update (upd x) i y = upd y :=
            Function.update_idem _ _ _
          simpa only [up,Function.update_self] using h
        have ef : (fun y : O => f j (Subtype.val ∘ Function.update a i y)) = fun y : O => g y :=
          funext fun y => congrArg (f j) (fieldUpdate y)
        have ed : (fun y : O => f q (Subtype.val ∘ Function.update a i y)) = fun y : O => der y :=
          funext fun y => congrArg (f q) (fieldUpdate y)
        rw [ef] at vg
        rw [ed] at vd
        have cg' (x : O) (hx : IsLocalRing.residue O x ∈ U) :
            rv O (g x) = R j (Function.update t i (IsLocalRing.residue O x)) := by
          have h := cg x hx
          rw [fieldUpdate x] at h
          exact h
        have cd' (x : O) (hx : IsLocalRing.residue O x ∈ U) :
            rv O (der x) = R q (Function.update t i (IsLocalRing.residue O x)) := by
          have h := cd x hx
          rw [fieldUpdate x] at h
          exact h
        change ∀ x : O, IsLocalRing.residue O x ∈ U →
          AdjacentComparison O d.convex (fun y => f j (Subtype.val ∘ Function.update a i y))
            (fun y => f q (Subtype.val ∘ Function.update a i y)) (fun r => R j (Function.update t i r)) x
        rw [ef,ed]
        have sG := smooth j ((pred_le q i).trans hq) a i l u inside
        have sH := smooth q hq a i l u inside
        rw [ef] at sG
        rw [ed] at sH
        exact HasUnaryResidueRefinement.slice_comparison O P.pow g der _ _ refined
          isOpen_Ioo deriv cg' cd' vg vd sG sH)
  have fixed : SortedDefinableOver M S.carrier
      {w : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | w .rv ∈ embeddedResidueSet O W} := by
    rw [show W = _ from Set.ext valueLocus]
    exact fixed_base_jet_value_locus O d.convex P.pow p A R nonzero dA graphs
  refine ⟨W,sub,defW,fixed,op,dim,fun a ha => ⟨(good a ha).1,fun q hq i hi => ((good a ha).2 q hq i hi).1⟩,?_,?_⟩
  · have step (q) (hq : q ≤ p) (i) (hi : q i ≠ 0) (t) (ht : t ∈ W) :
        HasOrderDerivativeAt (fun s => rvResidue O (R (Function.update q i (q i-1)) (Function.update t i s)))
          (t i) (rvResidue O (R q t)) := by
      choose a ha using fun j => IsLocalRing.residue_surjective (t j)
      have e : IsLocalRing.residue O ∘ a = t := funext ha
      rw [←e]
      exact ((good a (e ▸ ht)).2 q hq i hi).2
    intro t ht w hw
    exact (iterated_of_adjacent op (fun q t => rvResidue O (R q t)) step w hw ht).symm
  · intro never t ht c cn hc
    exact iterated_leading_terms_of_adjacent O p sub op
      (fun q a => f q (Subtype.val ∘ a)) R contracts values
      (fun a ha q hq i hi => ((good a ha).2 q hq i hi).1) never t ht c cn hc

end Canonical

end GeneralizedEuler.Section5
