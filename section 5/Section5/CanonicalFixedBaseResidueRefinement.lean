module

public import Section5.FixedBaseUnaryResidueRefinement
import all Section5.UnaryResidueRefinement
import all Section3.DefinableBoundary
import all Section3.SliceExceptions
import all Section3.AdjacentCharts
import all Section3.NormalizedSlice
import all Section2.ResidueTopology
import all Section2.SortedStructure
import all Section2.ContinuousDefinitions
import all Section2.Residue
import all Section3.CriticalFamilies
import all Section5.CanonicalPreparation
import all Section5.CanonicalTensorPresentation
import all Section2.NativeCoordinateGraphs
import all Section2.RVCoordinatePrimitives
import all Section2.RecoveredValuedField
import all Section2.ResiduePowerGraph

/-! Remark 3.30 over the original base, in the canonical model. The
statement strengthens `HasUnaryResidueRefinement`: the finite set of
bad labels, the finite exception and every interval are definable over
the base `S`. The strengthened statement implies the old one and feeds
the slice comparison used for Lemma 3.31. -/

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K)
  [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "Z" => CanonicalSort O
local notation "k" => Residue O
local notation "p" => IsLocalRing.residue O

section ResidueOrder

variable [convexRing : Fact (IsOrderConvex O)]
local notation "convexity" => convexRing.out

noncomputable local instance canonicalFixedBaseRefinementLinearOrder1 : LinearOrder k := residueLinearOrder O convexity
local instance canonicalFixedBaseRefinementIsOrderedRing2 : IsOrderedRing k := residue_isOrderedRing O convexity
noncomputable local instance canonicalFixedBaseRefinementTopologicalSpace3 : TopologicalSpace k := residueOrderTopology O convexity
local instance canonicalFixedBaseRefinementOrderTopology4 : OrderTopology k := ⟨rfl⟩

variable [TopologicalSpace K] [OrderTopology K]

/-- Remark 3.30 on the full original domain with every residue output
definable over the original base. It differs from
`HasUnaryResidueRefinement` only in the definability clauses for the
bad labels, the finite exception and the intervals. -/
def HasFixedBaseUnaryResidueRefinement
    (S : SortedSubstructure (canonicalStructure (L := L) O convexity power))
    (A : Set K) (f : K → K) : Prop :=
  let d := fun x => orderPartial 0 (fun a : Fin 1 → K => f (a 0)) (fun _ => x)
  let M := canonicalStructure (L := L) O convexity power
  ∃ (B : Set K) (m : ℕ) (D : Fin m → Set K),
    B ⊆ A ∧ B.Finite ∧ SortedDefinableOver M S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ B} ∧
    (∀ x ∈ A \ B, ∃! i, x ∈ D i) ∧
    (∀ i, D i ⊆ A \ B ∧ (D i).Infinite ∧ IsValuativeInterval O (D i) ∧
      SortedDefinableOver M S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ D i} ∧
      (∀ x ∈ D i, HasOrderDerivativeAt f x (d x)) ∧
      ∀ h ∈ ({f,d} : Set (K → K)), ContinuousOn h (D i) ∧ MonotonePiece h (D i) ∧
        ∃ b : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => b (v ())) ∧ EqOn b h (D i)) ∧
    ∃ (bad : Set k) (R : Bool → k → RV0 O) (X : Set k) (n : ℕ) (U : Fin n → Set k),
      bad.Finite ∧
      SortedDefinableOver M S.carrier {w : ∀ s, RVVariables (Fin 1) s → Z s |
        w .rv ∈ embeddedResidueSet O {a | a 0 ∈ bad}} ∧
      (∀ b, SortedDefinableOver M S.carrier
        {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
          ∃ a : k, (a ≠ 0 ∧ a ∉ bad) ∧ w .rv (.inl 0) = residueRV O a ∧
            w .rv (.inr ()) = R b a}) ∧
      X ⊆ unaryResidueLabels O A ∧ X.Finite ∧
      SortedDefinableOver M S.carrier {w : ∀ s, RVVariables (Fin 1) s → Z s |
        w .rv ∈ embeddedResidueSet O {a | a 0 ∈ X}} ∧
      (∀ r ∈ unaryResidueLabels O A \ X, ∃! j, r ∈ U j) ∧
      ∀ j, (U j).Nonempty ∧ U j ⊆ unaryResidueLabels O A \ X ∧
        IsOpen (U j) ∧ (U j).OrdConnected ∧
        SortedDefinableOver M S.carrier {w : ∀ s, RVVariables (Fin 1) s → Z s |
          w .rv ∈ embeddedResidueSet O {a | a 0 ∈ U j}} ∧
        U j ⊆ {r | r ≠ 0 ∧ r ∉ bad} ∧
        ∃ C : UnaryResidueChart O D R (U j), UnaryResidueComparison O f d R (U j) C.value (C.scale false)

omit [OrderTopology K] in
/-- The fixed-base refinement implies the refinement with arbitrary
residue parameters, by the induced residue structure. -/
theorem HasFixedBaseUnaryResidueRefinement.toHasUnaryResidueRefinement
    {S : SortedSubstructure (canonicalStructure (L := L) O convexity power)} {A : Set K} {f : K → K}
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O convexity power))
    (h : HasFixedBaseUnaryResidueRefinement O power S A f) :
    HasUnaryResidueRefinement O power S A f := by
  obtain ⟨B,m,D,b₁,b₂,b₃,b₄,b₅,bad,R,X,n,U,fb,_,gr,xs,xf,xd,lab,parts⟩ := h
  refine ⟨B,m,D,b₁,b₂,b₃,b₄,b₅,bad,R,X,n,U,fb,gr,xs,xf,
    (induced _).mpr (xd.mono fun _ => subset_univ _),lab,fun j => ?_⟩
  obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆,q₇⟩ := parts j
  exact ⟨q₁,q₂,q₃,q₄,(induced _).mpr (q₅.mono fun _ => subset_univ _),q₆,q₇⟩

/-- The adjacent-partial test of Lemma 3.31 from the fixed-base
refinement, by the same argument as for the refinement with residue
parameters. -/
theorem HasFixedBaseUnaryResidueRefinement.slice_comparison
    {S : SortedSubstructure (canonicalStructure (L := L) O convexity power)}
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O convexity power))
    {U : Set k} (f d : K → K) (G H : k → RV0 O)
    (refined : HasFixedBaseUnaryResidueRefinement O power S (unaryFieldSlice O U)
      (extendUnaryByZero (unaryFieldSlice O U) f))
    (op : IsOpen U)
    (actual : ∀ x : O, p x ∈ U → HasOrderDerivativeAt f x (d x))
    (cg : ∀ x : O, p x ∈ U → rv O (f x) = G (p x))
    (cd : ∀ x : O, p x ∈ U → rv O (d x) = H (p x))
    (vg : SingleSliceValue O U (fun x => f x)) (vd : SingleSliceValue O U (fun x => d x))
    (smoothG : SmoothSliceChart O convexity U (fun x => f x) G)
    (smoothH : SmoothSliceChart O convexity U (fun x => d x) H) :
    ∀ x : O, p x ∈ U → AdjacentComparison O convexity (fun y => f y) (fun y => d y) G x :=
  HasUnaryResidueRefinement.slice_comparison O power f d G H (HasFixedBaseUnaryResidueRefinement.toHasUnaryResidueRefinement O power induced refined)
    op actual cg cd vg vd smoothG smoothH

end ResidueOrder

section Canonical

variable {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [Field E]

set_option maxHeartbeats 1000000 in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] in
/-- Remark 3.30 over the original base. The field partition, the
contraction graphs, the finite set of bad labels, the finite exception
and every interval of the common refinement are definable over the base
`S`. -/
theorem canonical_fixed_base_unary_residue_refinement [T.IsUniversal]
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
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    letI := residueOrderTopology d.ring d.convex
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
    ∀ (S : SortedSubstructure M) (A : Set K) (f : K → K),
      (∀ x ∈ A, d.ring.valuation x = 1) →
      SortedDefinableOver M S.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ A} →
      ∀ G : ScalarFunctionGraphFormula L E (fun s => S.carrier s) .vf 1,
        (∀ a : Option (Fin 1) → K, G.realize M
          (namedScalarAssignment (fun _ => Subtype.val) (Function.Embedding.refl K) a) ↔
          a (some 0) ∈ A ∧ a none = f (a (some 0))) →
        HasFixedBaseUnaryResidueRefinement d.ring d.rvPowers.pow S A (extendUnaryByZero A f) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := residueOrderTopology d.ring d.convex
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI : Residue d.ring ⊨ T := hd.1.residueModel
  intro M induced tame holly calculus pure uniform monotonicity S A f₀ units defA G₀ defG₀
  classical
  let O := d.ring
  let v : ∀ s, S.carrier s → CanonicalSort O s := fun _ => Subtype.val
  let f := extendUnaryByZero A f₀
  let V := fun s => S.carrier s ⊕ ScalarVariables .vf (Option (Fin 1)) s
  let renA : ∀ s, S.carrier s ⊕ MixedVariables 1 Empty s → V s
    | .vf => Sum.map id (fun i => ⟨some i,⟨rfl⟩⟩)
    | .rv => Sum.map id Empty.elim
  obtain ⟨φ,defφ⟩ := defA
  have domain (a : Option (Fin 1) → K) :
      (φ.relabel renA).realize M (namedScalarAssignment v (Function.Embedding.refl K) a) ↔
      a (some 0) ∈ A := by
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => namedScalarAssignment v (Function.Embedding.refl K) a s ∘ renA s) =
        fun s => Sum.elim Subtype.val (fieldTupleAssignment (a ∘ some) s) := by
      funext s i
      cases s <;> rcases i with b | j <;> first | rfl | exact j.elim
    rw [eq]
    exact (defφ (fieldTupleAssignment (a ∘ some))).symm
  let z : SortedTerm L E V .vf := liftValuedTerm Empty.elim F.valued.zero
  let out : SortedTerm L E V .vf := .var (.inr ⟨none,⟨rfl⟩⟩)
  let G : ScalarFunctionGraphFormula L E (fun s => S.carrier s) .vf 1 :=
    G₀.disjunction ((φ.relabel renA).neg.conjunction (.equal out z))
  have defG (a : Option (Fin 1) → K) :
      G.realize M (namedScalarAssignment v (Function.Embedding.refl K) a) ↔
        a none = f (a (some 0)) := by
    let b := namedScalarAssignment (s := .vf) v (Function.Embedding.refl K) a
    have zero : z.realize M b = 0 := by
      have h := realize_liftValuedTerm M (recoveredRing M F.minusOne)
        (Empty.elim : Empty → SortedTerm L E V .vf) F.valued.zero b
      rw [show M = canonicalStructure O d.convex d.rvPowers.pow from rfl,
        recoveredValuedStructure_canonical_eq O d.convex d.rvPowers.pow F.minusOne d.orderedTerms.realize_minusOne] at h
      change (liftValuedTerm Empty.elim F.valued.zero : SortedTerm L E V .vf).realize
        (canonicalStructure O d.convex d.rvPowers.pow) b = 0
      rw [h]
      convert (d.orderedTerms.valued O).zero using 2
    have outEq : (SortedFormula.equal out z).realize M b ↔ a none = 0 := by
      change a none = z.realize M b ↔ a none = 0
      rw [zero]
    change G.realize M b ↔ _
    simp only [G,SortedFormula.realize_disjunction,SortedFormula.realize_conjunction,
      SortedFormula.realize_neg,outEq]
    rw [defG₀ a,domain a]
    change _ ↔ a none = (if a (some 0) ∈ A then f₀ (a (some 0)) else 0)
    by_cases ha : a (some 0) ∈ A <;> simp [ha]
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ,q,eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ,q,fun v => (eq (⟨_,M,v,fun s => by cases s <;> exact ⟨0⟩,models⟩ : Tc.PointedModel W)).symm⟩
  obtain ⟨ε,ne,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp hd.1.nontrivial
  have small' : d.ring.valuation |ε| < 1 := by rwa [valuation_abs]
  have critical (terms : Finset (L.Term (Option ((S.carrier .vf : Type u) ⊕ Unit)))) :=
    critical_family_of_ominimality F d.orderedTerms terms (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus) uniform
  obtain ⟨B,m,D,bSub,bFin,bDef,cover,parts⟩ :=
    fixed_base_unary_calculus_partition S F d.orderedTerms only qe (abs_pos.mpr ne) small'
      critical (holly S) (calculus S) pure A f ⟨φ,defφ⟩ G defG
  obtain ⟨U₀,U₀def,fin,R,graphs,contracts⟩ :=
    canonical_unary_residue_contractions d hd hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange tyne induced tame v f G defG
  let bad := {r : Residue O | ∃ i, (fun _ : Fin 1 => residueRV O r) ∈ U₀ i}
  let ren : ∀ s, RVVariables (Fin 2) s → RVVariables (Fin 1 ⊕ Unit) s
    | .vf => id
    | .rv => fun i => if i = 0 then .inl 0 else .inr ()
  have graph' (b : Bool) : SortedDefinableOver M S.carrier
      {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → CanonicalSort O s |
        ∃ a : Residue O, (a ≠ 0 ∧ a ∉ bad) ∧ w .rv (.inl 0) = residueRV O a ∧
          w .rv (.inr ()) = R b a} := by
    have h := (graphs b).pullback_relabel ren
    have ranges : (fun s => range (v s)) = S.carrier := by
      funext s
      exact Subtype.range_coe
    rw [ranges] at h
    have zero : ren .rv 0 = .inl 0 := rfl
    have one : ren .rv 1 = .inr () := rfl
    convert h using 1
    ext w
    change (∃ a : Residue O, (a ≠ 0 ∧ a ∉ bad) ∧ _ ∧ _) ↔
      (∃ a : Residue O, a ≠ 0 ∧ a ∉ bad ∧
        w .rv (ren .rv 0) = residueRV O a ∧ w .rv (ren .rv 1) = R b a)
    simp only [zero,one,and_assoc]
  have branch (i : Fin m) : D i ⊆ A ∧ (D i).OrdConnected ∧
      SortedDefinableOver M S.carrier {w : fieldAssignment 1 (CanonicalSort O) | w .vf 0 ∈ D i} := by
    obtain ⟨sub,_,⟨_,lo,hi,_,_,eq⟩,defD,_,_⟩ := parts i
    exact ⟨sub.trans sdiff_subset,eq ▸ valuativeInterval_ordConnected lo hi,defD⟩
  have resTerms := d.residueOrderedTerms hd
  obtain ⟨q,_⟩ := powers (Residue O) resTerms hd.1.residueModel
  have finiteValues (i : Bool) :=
    finite_unary_contraction_values O d.orderedTerms resTerms d.powers d.rvPowers q
      (canonical_powers_continuous d powers) hd.1.matching qe S
      {r | r ≠ 0 ∧ r ∉ bad} (R i) (graph' i)
  have dbad : ResidueDefinableOver O d.convex d.rvPowers.pow S
      (fun v : Fin 1 → Residue O => v 0 ∈ bad) := by
    have each (i : Bool) := (U₀def i).sortedDefinableOver_rv M v (fun _ x => x.property)
    have un := SortedDefinableOver.iUnion each
    have g := residue_guard_definable (L := L) O d.convex d.rvPowers.pow S.carrier (I := Fin 1)
    unfold ResidueDefinableOver
    convert g.inter un using 1
    ext w
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iUnion,mem_embeddedResidueSet_iff]
    constructor
    · rintro ⟨a,⟨i,hi⟩,ha⟩
      refine ⟨fun j => ⟨a j,congrFun ha j⟩,i,?_⟩
      have eq : w .rv = fun _ => residueRV O (a 0) := by
        rw [←ha]
        funext j
        rw [Fin.eq_zero j]
        rfl
      change w .rv ∈ U₀ i
      rw [eq]
      exact hi
    · rintro ⟨hg,i,hi⟩
      change w .rv ∈ U₀ i at hi
      choose a ha using hg
      refine ⟨a,⟨i,?_⟩,funext ha⟩
      have eq : (fun _ : Fin 1 => residueRV O (a 0)) = w .rv := by
        funext j
        rw [Fin.eq_zero j]
        exact ha 0
      rw [eq]
      exact hi
  have atm : ResidueAtoms (O := O) S := residueAtoms_of_qe hQE only resTerms
  have disjointD (i j : Fin m) (ne : i ≠ j) : Disjoint (D i) (D j) :=
    Set.disjoint_left.mpr fun x hi hj => ne ((cover x ((parts i).1 hi)).unique hi hj)
  obtain ⟨X,n,U,xSub,xFin,xDef,labels,charts⟩ :=
    fixed_base_unary_residue_refinement_of_contractions O d.rvPowers.pow S F resTerms (hOM (Residue O) _ resTerms)
      monotonicity induced atm A B D bFin (fun x hx => (cover x hx).exists) disjointD
      branch ⟨φ,defφ⟩ units bad fin dbad R graph' finiteValues
  refine ⟨B,m,D,bSub,bFin,bDef,cover,parts,bad,R,X,n,U,fin,dbad,graph',xSub,xFin,xDef,labels,?_⟩
  intro j
  obtain ⟨nonempty,sub,op,cv,defU,safe,⟨C⟩⟩ := charts j
  let der : K → K := fun x => orderPartial 0 (fun a : Fin 1 → K => f (a 0)) (fun _ => x)
  obtain ⟨_,_,_,_,derivative,properties⟩ := parts C.branch
  obtain ⟨_,_,b,db,agree⟩ := properties f (Or.inl rfl)
  have defb : (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b (a 0)) :=
    (db.mono (subset_univ _)).comp (g := fun a : Fin 1 → K => fun _ : Unit => a 0)
      (fun _ => DefinableFun.proj L)
  refine ⟨nonempty,sub,op,cv,defU,safe,C,C.comparison O nonempty op cv pure f der b defb agree derivative ?_⟩
  intro x hx
  obtain ⟨h,h'⟩ := contracts x (safe hx).1 (safe hx).2
  exact ⟨h,h' _ (derivative x (C.pullback x hx))⟩

end Canonical

end GeneralizedEuler.Section5
