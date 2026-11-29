module

public import Section5.CanonicalTensorPresentation
public import Section5.CanonicalRVProjectionLaws
import all Section5.CanonicalPreparation

/-! The canonical integration theorem with the two ordinary dimension
inputs discharged. The ordered-sort projection-rank theorem and the RV
projection-dimension laws are derived in the saturated canonical model
from Corollary 4.4, Theorem 4.7 and Theorem 4.12 of Macpherson, Marker
and Steinhorn. The filtered equivalence of Theorem 5.40, the bound of
Definition 5.22, Lemma 2.26 and Lemma 4.2 then hold over the original
base and every field-generated base without further hypotheses. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
open GeneralizedEuler.Section4

universe z

section Unconditional

variable {F : Type z} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  [OrderTopology F] {J : Language.{z,z}} [J.Structure F] {E : Type z} {O : ValuationSubring F}
  [J.Structure (Residue O)] {convex : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O convex power
local notation "Z₀" => CanonicalSort O

/-- Integration over a fixed base with the dimension statements used
by Theorem 5.40, Definition 5.22, Lemma 2.26 and Lemma 4.2. -/
structure FixedBaseUnconditionalIntegration (S : SortedSubstructure M₀)
    (neg : rv O (-1) ∈ S.carrier .rv) where
  integration : FixedBaseProjectionIntegration S neg
  /-- Mixed VF-dimension invariance over the base. -/
  dimensionInvariant : MixedVFDimensionInvariant S
  /-- The filtered equivalence of Theorem 5.40 in each degree. -/
  filtered : ∀ k : ℕ, (rvDegreeAtMost S k).map
    ((gradedBlowupCongruence O convex power S neg).mk').toAddMonoidHom ≃+ vfDimensionAtMost S k
  /-- Lemma 4.2. -/
  rvFiberDimension : letI := rvOrderTopology O convex; MixedRVFiberDimensionInvariant M₀
  /-- Lemma 2.26. -/
  leastFieldArity : ∀ {n m : ℕ} {D : Set (SortedAssignment Z₀ (MixedVariables n (Fin m)))},
    SortedDefinableOver M₀ S.carrier D → D.Nonempty →
    IsLeast (definableMixedEmbeddingArities M₀ S.carrier (mixedTuple '' D)) (vfDimension (mixedTuple '' D))
  /-- The degree bound of Definition 5.22. -/
  standardHeadDegree : ∀ {n k : ℕ} {A : RetainedFieldFamily M₀ S n k} {order : Equiv.Perm (Fin n)}
    (B : StandardHeadOutput A order) (P : Finset (Fin (k + n))),
    (B.pieces P).2.carrier.Nonempty → (B.pieces P).1 ≤ vfDimension A.carrier + k

/-- Discharge the two dimension inputs of the integration package. -/
def FixedBaseProjectionIntegration.toUnconditional {S : SortedSubstructure M₀}
    {neg : rv O (-1) ∈ S.carrier .rv} (H : FixedBaseProjectionIntegration S neg)
    (rank : HasVFProjectionRankBySingletons (L := J) (hO := convex) (power := power))
    (laws : letI := rvOrderTopology O convex; OrdinaryRVProjectionLaws M₀) :
    FixedBaseUnconditionalIntegration S neg where
  integration := H
  dimensionInvariant := H.dimension rank
  filtered := H.filtered rank
  rvFiberDimension := H.rvFiberDimension laws
  leastFieldArity := H.leastFieldArity rank
  standardHeadDegree := fun B P ne => H.standardHeadDegree rank laws B P ne

end Unconditional

section Canonical

variable {L : Language.{z,z}} {E : Type z} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type z}

set_option linter.style.haveILetI false in
/-- In a canonical model, a field point uniquely definable over a finite
set of field points in the one-sorted valued field lies in the term
closure of that set. Naming the RV parameters adds no field points. -/
theorem canonical_convex_dcl_subset_closure (d : CanonicalQEModel T Tv terms graph K)
    (hInput : d.hasAdjunctionInputs d)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T) (hQE : EliminatesQuantifiers T)
    (sortedQE : letI := d.field
      letI := d.languageStructure
      letI := d.residueStructure
      ∀ {W : TCsort → Type z} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v)
    {μ : Cardinal.{z}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ)
    (residue : d.HasResidueRestrictions) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    d.ring.valuation.IsNontrivial →
    (∀ Names : Type z, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    (∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
      ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) →
    (∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D)) →
    ∀ {I : QuotientInterpretation (convexLanguage L) L E},
      RealizesQuotientInterpretation I (A := K) d.structureOn →
    ∀ (Q : Finset K) (x : K), (Q : Set K).Definable₁ (convexLanguage L) {x} →
      x ∈ Substructure.closure L (Q : Set K) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  classical
  intro nd sat detect exchange I R Q x hx
  let p : ∀ s, PEmpty.{z + 1} → CanonicalSort d.ring s := fun _ e => e.elim
  let S₀ := d.structureOn.termGenerated p
  have hW : #(TaggedVar (fun _ : TCsort => PEmpty.{z + 1})) ≤ μ := by
    haveI : IsEmpty (TaggedVar (fun _ : TCsort => PEmpty.{z + 1})) := ⟨fun v => v.2.elim⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le
  have hS₀ : #(TaggedVar (fun s => (S₀.carrier s : Type z))) ≤ μ :=
    small_sorted_base_of_field_generators d hQE residue hμ hL hW p
  have hS₀vf : #(S₀.carrier .vf : Type z) ≤ μ :=
    (Cardinal.mk_le_of_injective
      (f := fun y : S₀.carrier .vf => (⟨.vf, y⟩ : TaggedVar (fun s => (S₀.carrier s : Type z))))
      (fun _ _ h => by cases h; rfl)).trans hS₀
  have satMixed : ∀ n (I : Type), Finite I → RealizesFinitelySatisfiableTypes d.structureOn
      (WithBase S₀.carrier (MixedVariables n I)) (BaseAssignments S₀.carrier (MixedVariables n I)) := by
    intro n I hI
    haveI := hI
    exact realizes_fixed_base_types_of_field_saturation R hμ sat S₀.carrier hS₀ (MixedVariables n I)
  have recovery := canonical_unary_recovery d hInput hOM hQE sortedQE hμ hL nd sat detect exchange
    S₀ hS₀vf satMixed
  have vf0 : S₀.carrier .vf = (Substructure.closure L (∅ : Set K) : Set K) := by
    change ((canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow).termGenerated p).carrier .vf = _
    rw [vf_carrier_termGenerated_eq d.ring d.convex d.rvPowers.pow]
    congr 2
    exact Set.range_eq_empty _
  let a : Fin Q.card → K := fun i => (Q.equivFin.symm i).val
  have range_a : Set.range a = (Q : Set K) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (Q.equivFin.symm i).property
    · intro hy
      exact ⟨Q.equivFin ⟨y, hy⟩, by simp [a]⟩
  by_contra hnot
  have out : letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
      x ∉ Substructure.closure (convexLanguage L) (S₀.carrier .vf ∪ Set.range a) := by
    letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
    intro mem
    rw [← SetLike.mem_coe, valued_closure_eq_field_closure d, vf0, range_a] at mem
    apply hnot
    refine (Substructure.closure_le.mpr ?_) mem
    refine Set.union_subset ?_ Substructure.subset_closure
    exact Substructure.closure_le.mpr (fun y hy => hy.elim)
  obtain ⟨y, ne, same⟩ := recovery.move _ a x out
  let A : ∀ s, Set (CanonicalSort d.ring s) := fun s => match s with
    | .vf => (Q : Set K)
    | .rv => ∅
  apply undefinable_vf_singleton_of_sameUnaryType (A := A) ne
  · exact same.mono (by rw [range_a]; exact Set.subset_union_right)
  · exact sortedDefinable_of_convexDefinable terms.minusOne d.orderedTerms.realize_minusOne hx A
      (fun _ h => h)

variable [LinearOrder E] [IsStrictOrderedRing E] in
set_option maxHeartbeats 2000000 in
set_option linter.style.haveILetI false in
/-- The integration and Euler comparisons over the original base and
every field-generated base in a canonical elementary extension, with
the ordered-sort projection-rank theorem and the RV projection laws
derived from Macpherson–Marker–Steinhorn, Corollary 4.4, Theorem 4.7
and Theorem 4.12. -/
theorem canonical_fixed_base_integration_and_euler_unconditional {generators : ℕ → Type z}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type z) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T)
    (presentation : ContinuousFieldPresentation.{z,z,z,z} T terms generators)
    (pair : ∀ (A : Type z) (V : (convexLanguage L).Structure A),
      letI := V; A ⊨ Tv → Nonempty (ProperTConvexPair T terms A V))
    (residueModel : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T → ∃ g : NamedFieldPowers A graph,
        ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{z,z,z} T)
    (wilkie : OneGeneratorWilkieBounds.{z,z,z,z} hQE terms graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (tyne : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometry c)
    (euler : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base)
    (mms44 : MMSFiniteUnionDimension.{z}) (mms47 : MMSBijectionDimension.{z})
    (mms412 : MMSRankDimension.{z}) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (base : SortedSubstructure d.structureOn), base.structureOn.IsVFGenerated →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (A : Type z) (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        letI := Preorder.topology A
        letI : OrderTopology A := ⟨rfl⟩
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {Q : TCsort → Type z} (φ : SortedFormula L E Q) (v : ∀ s, Q s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) ∧
          (letI := rvOrderTopology c.ring c.convex; OrdinaryRVProjectionLaws c.structureOn) ∧
          let steady := (e.comp base.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ steady.carrier .rv,
            Nonempty (FixedBaseUnconditionalIntegration steady neg) ∧ HasFieldEulerComparison steady ∧
              ∀ n (p : fieldAssignment n (CanonicalSort c.ring)),
                Nonempty (FixedBaseUnconditionalIntegration (relativeBase steady p)
                  (relativeBase_neg steady neg p)) ∧
                  HasFieldEulerComparison (relativeBase steady p) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base gen nontrivial
  classical
  let μ := max (max ℵ₀ (#(Σ i, L.Functions i))) (#(TaggedVar (fun s => (base.carrier s : Type z))))
  have hμ : ℵ₀ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have hL : #(Σ i, L.Functions i) ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hS : #(TaggedVar (fun s => (base.carrier s : Type z))) ≤ μ := le_max_right _ _
  obtain ⟨A, c, e, hc, _, hSat, elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology A
  letI : OrderTopology A := ⟨rfl⟩
  letI := convexStructure c.ring L
  let B := (e.comp base.inclusion).rangeSubstructure
  have bsmall : #(TaggedVar (fun s => (B.carrier s : Type z))) ≤ μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight (fun s =>
      (Equiv.ofInjective _ ((e.comp base.inclusion).toEmbedding s).injective).symm))).le.trans hS
  have bgen := (e.comp base.inclusion).rangeSubstructure_isVFGenerated gen
  have bnontriv : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1 := by
    obtain ⟨t, ht, hval⟩ := nontrivial
    have mem : e.toEmbedding .rv t.val ∈ B.carrier .rv := by
      refine ⟨t, ?_⟩
      change e.toEmbedding .rv (base.inclusion.toEmbedding .rv t) = _
      rw [SortedSubstructure.inclusion_apply]
    refine ⟨⟨e.toEmbedding .rv t.val, mem⟩, ?_, ?_⟩
    · have zero : e.toEmbedding .rv (0 : RV0 d.ring) = 0 := e.map_fun .rvZero (fun j => j.elim0)
      exact fun eq => ht ((e.toEmbedding .rv).injective (eq.trans zero.symm))
    · let args : SortedArgs (CanonicalSort d.ring) [.rv] := Fin.cases t.val (fun k => k.elim0)
      have preserve := e.map_rel .residueNonzero args
      change (unsignedValue c.ring (e.toEmbedding .rv t.val) = 1) ↔
        (unsignedValue d.ring t.val = 1) at preserve
      exact fun h => hval (preserve.mp h)
  have sat : ∀ Names : Type z, #Names ≤ μ →
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) A Names :=
    fun Names hNames => hSat.realizesFieldTypes (hNames.trans_lt (Order.lt_succ μ))
  obtain ⟨induced, residueTame, ambientCells, holly, calculus⟩ := geometry c hc
  obtain ⟨neg, ⟨original⟩, generated⟩ := canonical_fixed_base_integration_of_saturation c hc hQE hQEv
    U axioms hOM presentation pair residueModel powers pullback wilkie exchange tyne only hμ hL sat
    induced residueTame ambientCells holly calculus B bsmall bgen bnontriv
  -- the inputs for the two dimension theorems in the canonical model
  letI := c.models
  obtain ⟨R, repVF, repRV, models⟩ := c.realizes_interpretedTheory hc presentation
  have nd : c.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder c.ring c.convex
    letI := Preorder.topology (Residue c.ring)
    exact hc.1.nontrivial
  have weak := canonical_weak_of_holly c holly
  have closureExchange := termClosure_exchange hQE terms.zero (exchange A)
  let Tc := interpretedValuedTheory (presentation.interpretation graph) terms.minusOne Tv
  have hQEs {W : TCsort → Type z} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have sortedQE {W : TCsort → Type z} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize c.structureOn v ↔ φ.realize c.structureOn v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort c.ring, c.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm
  have residue := c.residueRestrictions_of_sections hQE hc pullback
  have adjunction : c.hasAdjunctionInputs c :=
    c.adjunctionInputs_of_residue_sections c hQE hc hc pullback wilkie exchange
  have detect : ∀ (D : L.Substructure A) (a : A),
      (∃ y ∈ adjoinFieldRepresentative D a, rv c.ring y ∉ rv c.ring '' (D : Set A)) →
      ∃ b : D, rv c.ring (a - b.val) ∉ rv c.ring '' (D : Set A) :=
    detects_new_RV_of_tyne terms c.orderedTerms c.ring (tyne c hc)
  have dclSub := canonical_convex_dcl_subset_closure c adjunction hOM hQE sortedQE hμ hL residue
    nd sat detect closureExchange R
  have hκ : ℵ₀ ≤ Order.succ μ := hμ.trans (Order.le_succ μ)
  have rank : HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) :=
    hasVFProjectionRankBySingletons_of_mms mms44 mms412 R repVF repRV terms c.orderedTerms hSat hκ nd
      weak closureExchange dclSub
  have laws : letI := rvOrderTopology c.ring c.convex; OrdinaryRVProjectionLaws c.structureOn :=
    ordinaryRVProjectionLaws_of_mms R repRV terms c.orderedTerms hSat
      (lt_of_lt_of_le Cardinal.aleph0_pos hκ) weak mms44 mms47
  have comparison (b : SortedSubstructure c.structureOn) (negative : rv c.ring (-1) ∈ b.carrier .rv)
      (H : FixedBaseProjectionIntegration b negative) : HasFieldEulerComparison b := by
    obtain ⟨ordered, semi, ⟨value, valueRay⟩, chi, residueRay, ⟨classify⟩⟩ := euler c hc b
    exact canonical_euler_characters c hc hQE only powers b negative H ordered @semi value valueRay chi
      residueRay classify
  refine ⟨A, c, hc, e, (fun φ v => (elem φ v).symm), rank, laws, neg,
    ⟨original.toUnconditional rank laws⟩, comparison _ neg original, fun n p => ?_⟩
  obtain ⟨H⟩ := generated n p
  exact ⟨⟨H.toUnconditional rank laws⟩, comparison _ _ H⟩

end Canonical

end GeneralizedEuler.Section5
