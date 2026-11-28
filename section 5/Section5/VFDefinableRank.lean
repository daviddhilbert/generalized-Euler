module

public import Section2.RelativeTermMatroid
public import Section5.MixedVFRankComparison
public import Section5.SaturatedFixedBase
import all Section2.Dimension

/-! Reduce mixed VF dimension to the projection-rank theorem on the
induced ordered field sort with the particular RV fiber named. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

section Singleton

variable {L : Language} {E : Type*} {X : TCsort → Type z} {M : SortedStructure L E X}
  {A : ∀ s, Set (X s)}

theorem undefinable_vf_singleton_of_sameUnaryType {x y : X .vf}
    (ne : y ≠ x) (same : SameUnaryType M (A .vf) x y) :
    ¬ SortedDefinableOver M A {a : fieldAssignment 1 X | a .vf 0 = x} := by
  rintro ⟨φ, hφ⟩
  let names (t : X .vf) (s : TCsort) : WithBase A (MixedVariables 1 Empty) s → X s :=
    Sum.elim Subtype.val (fieldTupleAssignment (fun _ => t) s)
  have truth := same φ (names x) (names y) (fun i => by
    rcases i with c | i
    · exact Or.inr ⟨rfl,c.property⟩
    · exact Or.inl ⟨rfl,rfl⟩) (by
    funext i
    rcases i with c | i
    · rfl
    · exact i.elim)
  exact ne ((hφ (fieldTupleAssignment (fun _ => y))).mpr
    (truth.mp ((hφ (fieldTupleAssignment (fun _ => x))).mp rfl)))

set_option linter.style.haveILetI false in
private theorem definable_vf_singleton_of_mem_termClosure {x : X .vf} :
    letI := valuedStructureOfSorted M ∅
    x ∈ Substructure.closure (convexLanguage L) (A .vf) →
      SortedDefinableOver M A {a : fieldAssignment 1 X | a .vf 0 = x} := by
  letI := valuedStructureOfSorted M ∅
  intro mem
  obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp mem
  let names (a : A .vf) : SortedTerm L E (WithBase A (MixedVariables 1 Empty)) .vf :=
    .var (.inl a)
  refine ⟨.equal (.var (.inr 0)) (liftValuedTerm names t), fun a => ?_⟩
  change a .vf 0 = x ↔ a .vf 0 = (liftValuedTerm names t).realize M (fun s => Sum.elim Subtype.val (a s))
  rw [realize_liftValuedTerm M (∅ : Set (X .vf))]
  exact iff_of_eq (congrArg (a .vf 0 = ·) ht.symm)

end Singleton

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

set_option linter.style.haveILetI false in
def vfTermMatroid (recovery : UnaryRecoveryHypotheses S) : Matroid K :=
  letI := valuedStructureOfSorted N ∅
  relativeTermMatroid (convexLanguage L) (S.carrier .vf) recovery.exchange

set_option linter.style.haveILetI false in
omit [TopologicalSpace K] in
theorem vfTermMatroid_ground (recovery : UnaryRecoveryHypotheses S) : (vfTermMatroid S recovery).E = Set.univ := by
  letI := valuedStructureOfSorted N ∅
  exact relativeTermMatroid_ground (convexLanguage L) (S.carrier .vf) recovery.exchange

set_option linter.style.haveILetI false in
omit [TopologicalSpace K] in
theorem vfTermMatroid_closure (recovery : UnaryRecoveryHypotheses S) (C : Set K) :
    letI := valuedStructureOfSorted N ∅
    (vfTermMatroid S recovery).closure C = (Substructure.closure (convexLanguage L) (S.carrier .vf ∪ C) : Set K) := by
  letI := valuedStructureOfSorted N ∅
  exact relativeTermMatroid_closure (convexLanguage L) (S.carrier .vf) recovery.exchange C

/-- Independence on the ordered field sort, with selected RV data held
fixed as named parameters. In an ordered sort algebraic points can be
individually defined by their positions in a finite definable set. -/
@[expose] def vfIndependentOver (A : ∀ s, Set (Z s)) (C : Set K) : Prop :=
  ∀ x ∈ C, ¬ SortedDefinableOver N
    (fun s => match s with | .vf => A .vf ∪ (C \ {x}) | .rv => A .rv)
    {a : fieldAssignment 1 Z | a .vf 0 = x}

set_option linter.style.haveILetI false in
omit [TopologicalSpace K] in
theorem vfTermMatroid_indep_iff (recovery : UnaryRecoveryHypotheses S)
    (A : ∀ s, Set (Z s)) (field : A .vf = S.carrier .vf) {C : Set K} (finite : C.Finite) :
    (vfTermMatroid S recovery).Indep C ↔ vfIndependentOver (L := L) (hO := hO) (power := power) A C := by
  letI := valuedStructureOfSorted N ∅
  let B := vfTermMatroid S recovery
  have ground : B.E = Set.univ := relativeTermMatroid_ground _ _ _
  have sub : C ⊆ B.E := ground.symm ▸ Set.subset_univ C
  change B.Indep C ↔ _
  rw [B.indep_iff_forall_notMem_closure_sdiff sub]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  have cl : B.closure (C \ {x}) = Substructure.closure (convexLanguage L) (S.carrier .vf ∪ (C \ {x})) :=
    relativeTermMatroid_closure _ _ _ _
  rw [cl]
  change (x ∉ Substructure.closure (convexLanguage L) (S.carrier .vf ∪ (C \ {x}))) ↔ _
  let P (s : TCsort) : Set (Z s) := match s with | .vf => A .vf ∪ (C \ {x}) | .rv => A .rv
  have eq : P .vf = S.carrier .vf ∪ (C \ {x}) := congrArg (· ∪ (C \ {x})) field
  constructor
  · intro fresh
    have fin : (C \ {x}).Finite := finite.sdiff
    letI := fin.fintype
    let a : Fin (Fintype.card ↥(C \ {x})) → K := Subtype.val ∘ (Fintype.equivFin ↥(C \ {x})).symm
    have range : Set.range a = C \ {x} := by
      rw [Set.range_comp]
      simp only [Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    obtain ⟨y, ne, same⟩ := recovery.move _ a x (range.symm ▸ fresh)
    apply undefinable_vf_singleton_of_sameUnaryType ne
    exact same.mono (by
      change P .vf ⊆ _
      rw [eq, range])
  · intro independent mem
    apply independent
    exact definable_vf_singleton_of_mem_termClosure (eq ▸ mem : x ∈
      Substructure.closure (convexLanguage L) (P .vf))

/-- The ordinary ordered-sort projection-rank theorem of
Macpherson–Marker–Steinhorn, Theorem 4.12, expressed using independent
subsets and applied in a model saturated over the named parameters.
This concerns a field-only set. The reduction of a mixed set to these
sets, and the computation of the independence predicate, are below. -/
def HasVFProjectionRankBySingletons : Prop :=
  ∀ {n : ℕ} (A : ∀ s, Set (Z s)) (D : Set (Fin n → K)),
    SortedDefinableOver N A {v : fieldAssignment n Z | v .vf ∈ D} →
    RealizesFinitelySatisfiableTypes N (WithBase A (MixedVariables n Empty))
      (BaseAssignments A (MixedVariables n Empty)) →
    (∀ x ∈ D, ∀ C ⊆ Set.range x,
      vfIndependentOver (L := L) (hO := hO) (power := power) A C → C.ncard ≤ projectionDimension D) ∧
    (D.Nonempty → ∃ x ∈ D, ∃ C ⊆ Set.range x,
      vfIndependentOver (L := L) (hO := hO) (power := power) A C ∧ C.ncard = projectionDimension D)

omit [TopologicalSpace K] in
private theorem vfFiber_definable {n m : ℕ} {D : Set (SortedAssignment Z (MixedVariables n (Fin m)))}
    (d : SortedDefinableOver N S.carrier D) (y : Fin m → RV0 O) :
    SortedDefinableOver N ((N).termGenerated (namedTuple S (rvTermAssignment («Z» := Z) y))).carrier
      {v : fieldAssignment n Z | v .vf ∈ sortedFiber (mixedTuple '' D) y} := by
  -- Definability uses sorted assignments; the set of tuples below is
  -- written with its field part as a preimage.
  let V := MixedVariables n (Fin m)
  let P := RVVariables (Fin m)
  let U := MixedVariables n Empty
  let x (s : TCsort) : V s → SumVariables P U s :=
    match s with | .vf => Sum.inr | .rv => Sum.inl
  let p := rvTermAssignment («Z» := Z) y
  have df := definable_scheme_at_fiber p _ (d.pullback_relabel x)
  convert df using 1
  ext a
  let w : SortedAssignment Z V := fun s => appendAssignments p a s ∘ x s
  change (a .vf, y) ∈ mixedTuple '' D ↔ w ∈ D
  constructor
  · rintro ⟨v,hv,eq⟩
    have ew : v = w := by
      funext s i
      cases s
      · exact congrFun (congrArg Prod.fst eq) i
      · exact congrFun (congrArg Prod.snd eq) i
    exact ew ▸ hv
  · intro hw
    exact ⟨w, hw, rfl⟩

/-- Compare rank and projection dimension on one named RV fiber. -/
theorem vf_fiber_projection_rank (recovery : UnaryRecoveryHypotheses S)
    (rank : HasVFProjectionRankBySingletons (L := L) (hO := hO) (power := power))
    {n m : ℕ} {D : Set (SortedAssignment Z (MixedVariables n (Fin m)))}
    (d : SortedDefinableOver N S.carrier D) (y : Fin m → RV0 O)
    (sat : let A := ((N).termGenerated (namedTuple S (rvTermAssignment («Z» := Z) y))).carrier
      RealizesFinitelySatisfiableTypes N (WithBase A (MixedVariables n Empty))
        (BaseAssignments A (MixedVariables n Empty))) :
    let U := sortedFiber (mixedTuple '' D) y
    let B := vfTermMatroid S recovery
    (∀ x ∈ U, (B.eRk (Set.range x)).toNat ≤ projectionDimension U) ∧
    (U.Nonempty → ∃ x ∈ U, (B.eRk (Set.range x)).toNat = projectionDimension U) := by
  let U := sortedFiber (mixedTuple '' D) y
  let B := vfTermMatroid S recovery
  have fiber := rank _ U (vfFiber_definable S d y) sat
  have agreement {C : Set K} (fin : C.Finite) :=
    vfTermMatroid_indep_iff S recovery _ (vf_carrier_named_rv S (rvTermAssignment («Z» := Z) y)) fin
  have bound (x : Fin n → K) (hx : x ∈ U) :
      (B.eRk (Set.range x)).toNat ≤ projectionDimension U := by
    obtain ⟨C,basis⟩ := B.exists_isBasis' (Set.range x)
    have finite := (Set.finite_range x).subset basis.subset
    rw [← basis.encard_eq_eRk]
    exact fiber.1 x hx C basis.subset ((agreement finite).mp basis.indep)
  refine ⟨bound, ?_⟩
  intro ne
  obtain ⟨x, hx, C, sub, indep, card⟩ := fiber.2 ne
  have ind := (agreement ((Set.finite_range x).subset sub)).mpr indep
  have lower : C.encard ≤ B.eRk (Set.range x) := by
    rw [← ind.eRk_eq_encard]
    exact B.eRk_mono sub
  have finite : B.eRk (Set.range x) ≠ ⊤ :=
    ((B.eRk_le_encard _).trans_lt (Set.finite_range _).encard_lt_top).ne
  exact ⟨x, hx, le_antisymm (bound x hx) (card.symm.le.trans (ENat.toNat_le_toNat lower finite))⟩

set_option linter.style.haveILetI false in
/-- Evaluate mixed VF dimension using ordinary field projection rank on
each named fiber. The rank is computed over the original VF parameters. -/
theorem mixedVFDimensionInvariant_of_vfProjectionRank (recovery : UnaryRecoveryHypotheses S)
    (rank : HasVFProjectionRankBySingletons (L := L) (hO := hO) (power := power))
    (sat : ∀ n m (y : Fin m → RV0 O),
      let A := ((N).termGenerated (namedTuple S (rvTermAssignment («Z» := Z) y))).carrier
      RealizesFinitelySatisfiableTypes N (WithBase A (MixedVariables n Empty))
        (BaseAssignments A (MixedVariables n Empty))) :
    MixedVFDimensionInvariant S := by
  letI := valuedStructureOfSorted N ∅
  let B := vfTermMatroid S recovery
  apply mixedVFDimensionInvariant_of_rank S recovery (fun C => (B.eRk C).toNat)
  · intro C D eq
    exact congrArg ENat.toNat (relativeTermMatroid_eRk_eq _ _ _ eq)
  · intro n m D d
    have rankAt (y : Fin m → RV0 O) := vf_fiber_projection_rank S recovery rank d y (sat n m y)
    refine ⟨fun a ha => ((rankAt (a .rv)).1 _ ⟨a,ha,rfl⟩).trans
      (projectionDimension_fiber_le_vfDimension _ _), ?_⟩
    intro ne
    obtain ⟨y, hy, dim⟩ := exists_nonempty_fiber_projectionDimension_eq_vfDimension (ne.image mixedTuple)
    obtain ⟨x, hx, eq⟩ := (rankAt y).2 hy
    obtain ⟨a, ha, aeq⟩ := hx
    have hv : a .vf = x := congrArg Prod.fst aeq
    exact ⟨a, ha, hv.symm ▸ eq.trans dim⟩

end GeneralizedEuler.Section5
