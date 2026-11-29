module

public import Section5.TaggedContractionComparison
public import Section5.PositiveLiftKernel
public import Section5.FieldClassPartitions
public import Section5.PaddedFieldLift
import all Section5.StandardHeadDegree
import all Section5.TaggedStandardHeadDegree
import all Section5.MixedFiniteFamilies

set_option linter.style.haveILetI false

/-! **Lemma 5.34 for sets with any numbers of field coordinates.**

The lift of a standard contraction recovers the original set: if `U` is a
standard contraction with head start zero of a VF object `A`, with foci that
may depend on the RV tags and in any order, then `[A]` is the sum of the
lifts of the graded pieces of `U`
(`TaggedStandardHeadOutput.fieldClass_eq_sum_lifts`). The tagged lift of the
run identifies `A` with the full lift of the terminal family, which is the
disjoint union over the supports of the padded lifts of the pieces.

With the kernel criterion of Proposition 5.39
(`common_blowup_of_equal_lift_sums`) this gives Lemma 5.34 in the
manuscript's form: if `[A] = [B]` in `K₊VF`, then any two standard
contractions of `A` and `B` have common blowups
(`tagged_standard_contractions_commonBlowup_of_fieldClass`). The two sets
may have different numbers of field coordinates. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (neg : rv O (-1) ∈ S.carrier .rv)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

theorem VFObject.finite_mixed_fibers (A : VFObject 𝓜 S) : HasFiniteFieldFibers A.2.carrier := by
  intro x
  apply Set.Finite.of_finite_image (f := fun a : A.2.carrier => a.val .rv)
  · apply (A.2.finiteFibers x).subset
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a.val,a.property,Prod.ext ha rfl⟩
  · intro a ha b hb e
    apply Subtype.ext
    funext s i
    cases s
    · exact congrFun ((show a.val .vf = x from ha).trans (show b.val .vf = x from hb).symm) i
    · exact congrFun e i

/-- A VF object as a family with head start zero. -/
@[expose] def VFObject.family (A : VFObject 𝓜 S) : RetainedFieldFamily 𝓜 S A.2.vfArity 0 :=
  RetainedFieldFamily.ofFiniteMixedCarrier A.2.carrier A.2.definable (VFObject.finite_mixed_fibers S A)

/-- **The lift of a standard contraction recovers the set.** For a standard
contraction with head start zero of a VF object, with foci that may depend on
the RV tags and in any order, the class of the object is the sum of the lifts
of the graded pieces of the contraction. -/
theorem TaggedStandardHeadOutput.fieldClass_eq_sum_lifts (A : VFObject 𝓜 S)
    {p : Equiv.Perm (Fin A.2.vfArity)} (U : TaggedStandardHeadOutput (VFObject.family S A) p) :
    fieldClass 𝓜 S A = ∑ P : Finset (Fin (0 + A.2.vfArity)), liftObjectClass (U.pieces P) := by
  classical
  let n := A.2.vfArity
  let F := VFObject.family S A
  let T := U.terminal
  letI := F.finiteTags
  letI := (F.permuteVF p).finiteTags
  letI := T.finiteTags
  have rv_eq : (𝓜).rvMap = rv O := funext (canonicalStructure_rvMap O hO power)
  obtain ⟨f,-⟩ := taggedRunLiftIso U.run rv_eq
  let FL := fullLift T U.run.selected_count.symm
  have dFL : SortedDefinableOver 𝓜 S.carrier FL := f.target_definable (F.permuteVF p).definable
  have setEq : familyAssignments F = A.2.carrier :=
    RetainedFieldFamily.ofFiniteMixedCarrier_as_set A.2.carrier A.2.definable (VFObject.finite_mixed_fibers S A)
  have e₁ : MixedDefinablyEquivalent 𝓜 S A.2.carrier (familyAssignments (F.permuteVF p)) := by
    have h := permuted_family_equivalence F p
    rw [setEq] at h
    exact h
  obtain ⟨g,hg⟩ := e₁.trans f.equivalent
  -- the field coordinate of the `j`th contracted leading term
  let sel (j : Fin n) : Fin (0 + n) := ⟨0 + j.val,by omega⟩
  have sel_surj (i : Fin (0 + n)) : sel ⟨i.val,by omega⟩ = i := Fin.ext (Nat.zero_add _)
  let Lp (P : Finset (Fin (0 + n))) : Set (SortedAssignment Z (MixedVariables n T.tags)) :=
    {x | x ∈ FL ∧ ∀ j, x .vf j ≠ 0 ↔ sel j ∈ P}
  have subLp (P : Finset (Fin (0 + n))) : Lp P ⊆ FL := fun _ h => h.1
  have dLp (P : Finset (Fin (0 + n))) : SortedDefinableOver 𝓜 S.carrier (Lp P) := by
    have z (j : Fin n) : SortedDefinableOver 𝓜 S.carrier
        {x : SortedAssignment Z (MixedVariables n T.tags) | x .vf j ≠ 0 ↔ sel j ∈ P} := by
      by_cases h : sel j ∈ P
      · convert (field_eq_zero_definable O hO power S (V := MixedVariables n T.tags) j).compl using 1
        ext x
        simp only [h,iff_true]
        try rfl
      · convert field_eq_zero_definable O hO power S (V := MixedVariables n T.tags) j using 1
        ext x
        simp only [h,iff_false,not_not]
        try rfl
    convert dFL.inter (SortedDefinableOver.iInter z) using 1
    ext x
    rw [Set.mem_inter_iff,Set.mem_iInter]
    rfl
  let D (P : Finset (Fin (0 + n))) : Set (SortedAssignment Z (VFVars 𝓜 S A)) :=
    {a | ∃ h : a ∈ A.2.carrier, (g ⟨a,h⟩).val ∈ Lp P}
  have restricted (P : Finset (Fin (0 + n))) :=
    MixedDefinablyEquivalent.restrict_target g hg (Lp P) (subLp P) (dLp P)
  have subD (P : Finset (Fin (0 + n))) : D P ⊆ A.2.carrier := fun _ h => h.1
  have support_eq {P Q : Finset (Fin (0 + n))} {x : SortedAssignment Z (MixedVariables n T.tags)}
      (hP : x ∈ Lp P) (hQ : x ∈ Lp Q) : P = Q := by
    ext i
    rw [← sel_surj i]
    exact (hP.2 _).symm.trans (hQ.2 _)
  have disj : Pairwise (fun P Q => Disjoint (D P) (D Q)) := by
    intro P Q ne
    refine Set.disjoint_left.2 ?_
    rintro a ⟨h,hP⟩ ⟨h',hQ⟩
    exact ne (support_eq hP hQ)
  have cover : ⋃ P, D P = A.2.carrier := by
    apply Set.Subset.antisymm (Set.iUnion_subset subD)
    intro a ha
    let x := (g ⟨a,ha⟩).val
    let P : Finset (Fin (0 + n)) := Finset.univ.filter (fun i => x .vf ⟨i.val,by omega⟩ ≠ 0)
    refine Set.mem_iUnion.2 ⟨P,ha,(g ⟨a,ha⟩).property,fun j => ?_⟩
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
    refine (congrArg (fun y : Fin n => x .vf y ≠ 0) ?_).symm.to_iff
    exact Fin.ext (Nat.zero_add _)
  rw [fieldClass_partition A D (fun P => (restricted P).1) subD disj cover]
  refine Finset.sum_congr rfl fun P _ => ?_
  -- the support `P` of the terminal family against its padded lift
  let piece := U.pieces P
  let keep : Fin (Fintype.card {i // i ∈ P}) → Fin (0 + n) :=
    Subtype.val ∘ (Fintype.equivFin {i // i ∈ P}).symm
  have keep_inj : Function.Injective keep := fun a b h =>
    (Fintype.equivFin {i // i ∈ P}).symm.injective (Subtype.ext h)
  have keep_range (i : Fin (0 + n)) : i ∈ Set.range keep ↔ i ∈ P := by
    constructor
    · rintro ⟨j,rfl⟩
      exact ((Fintype.equivFin {i // i ∈ P}).symm j).property
    · intro hi
      refine ⟨Fintype.equivFin {i // i ∈ P} ⟨i,hi⟩,?_⟩
      change ((Fintype.equivFin {i // i ∈ P}).symm (Fintype.equivFin {i // i ∈ P} ⟨i,hi⟩)).val = i
      rw [Equiv.symm_apply_apply]
  let pP : Fin (Fintype.card {i // i ∈ P}) ↪ Fin n :=
    ⟨fun i => ⟨(keep i).val,by omega⟩,fun a b h => keep_inj (Fin.ext (by
      have := congrArg Fin.val h
      exact this))⟩
  have sel_pP (i : Fin (Fintype.card {i // i ∈ P})) : sel (pP i) = keep i := Fin.ext (Nat.zero_add _)
  let q : ∀ s, MixedVariables n (Fin U.arity) s ≃ MixedVariables n T.tags s
    | .vf => Equiv.refl _
    | .rv => U.tags
  have reindex := mixed_reindex_equivalent q (Lp P) (dLp P)
  have padded : {b : SortedAssignment Z (MixedVariables n (Fin U.arity)) |
      (fun s => b s ∘ (q s).symm) ∈ Lp P} =
      paddedLiftCarrier O hO power S piece.2 pP (Equiv.refl _) := by
    ext b
    let t := b .rv ∘ U.tags.symm
    change (((Fin.elim0,t) ∈ T.carrier ∧ ∀ j : Fin n, (𝓜).rvMap (b .vf j) = t (T.select (sel j))) ∧
        ∀ j, b .vf j ≠ 0 ↔ sel j ∈ P) ↔
      ((∃ u : piece.2.carrier, u.val = b .rv ∧ piece.2.label u = (𝓜).rvMap ∘ b .vf ∘ pP) ∧
        ∀ i ∉ Set.range pP, b .vf i = 0)
    have mem (r : Fin U.arity → RV0 O) : r ∈ piece.2.carrier ↔
        (Fin.elim0,r ∘ U.tags.symm) ∈ T.carrier ∧
          ∀ i, r (U.tags.symm (T.select i)) ≠ 0 ↔ i ∈ P :=
      T.terminalGradedPiece_mem U.tags P _ rfl r
    have label (u : piece.2.carrier) (i : Fin (Fintype.card {i // i ∈ P})) :
        piece.2.label u i = u.val (U.tags.symm (T.select (keep i))) := rfl
    have range_pP (j : Fin n) : j ∈ Set.range pP ↔ sel j ∈ P := by
      rw [← keep_range]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,(sel_pP i).symm⟩
      · rintro ⟨i,hi⟩
        exact ⟨i,Fin.ext (by
          have := congrArg Fin.val hi
          change (keep i).val = j.val
          change (keep i).val = 0 + j.val at this
          omega)⟩
    rw [rv_eq]
    constructor
    · rintro ⟨⟨hT,hl⟩,hs⟩
      have sup (i : Fin (0 + n)) : b .rv (U.tags.symm (T.select i)) ≠ 0 ↔ i ∈ P := by
        obtain ⟨j,rfl⟩ : ∃ j, sel j = i := ⟨_,sel_surj i⟩
        have e : b .rv (U.tags.symm (T.select (sel j))) = rv O (b .vf j) := (hl j).symm
        rw [e,← hs j]
        exact (rv_eq_zero_iff O).not
      refine ⟨⟨⟨b .rv,(mem _).2 ⟨hT,sup⟩⟩,rfl,?_⟩,fun j hj => ?_⟩
      · funext i
        change b .rv (U.tags.symm (T.select (keep i))) = rv O (b .vf (pP i))
        rw [hl (pP i)]
        exact congrArg (fun y => b .rv (U.tags.symm (T.select y))) (sel_pP i).symm
      · by_contra hne
        exact hj ((range_pP j).2 ((hs j).1 hne))
    · rintro ⟨⟨u,hu,hl⟩,hz⟩
      have hu' := (mem _).1 (hu ▸ u.property)
      have lead (j : Fin n) : rv O (b .vf j) = t (T.select (sel j)) := by
        by_cases hj : sel j ∈ P
        · obtain ⟨i,rfl⟩ := (range_pP j).2 hj
          have e := congrFun hl i
          change u.val (U.tags.symm (T.select (keep i))) = rv O (b .vf (pP i)) at e
          rw [hu] at e
          rw [sel_pP]
          exact e.symm
        · rw [hz j (fun h => hj ((range_pP j).1 h)),(rv_eq_zero_iff O).2 rfl]
          by_contra hne
          exact hj ((hu'.2 (sel j)).1 (Ne.symm hne))
      refine ⟨⟨hu'.1,lead⟩,fun j => ?_⟩
      constructor
      · intro hne
        by_contra hj
        exact hne (hz j (fun h => hj ((range_pP j).1 h)))
      · intro hj
        have nz : rv O (b .vf j) ≠ 0 := by
          rw [lead j]
          exact (hu'.2 (sel j)).2 hj
        exact fun z => nz ((rv_eq_zero_iff O).2 z)
  have toPadded := reindex
  rw [padded] at toPadded
  exact fieldClass_of_iso 𝓜 S ((((restricted P).2).trans toPadded).trans
    (paddedLift_iso O hO power S piece.2 pP (Equiv.refl _)))

/-- **Lemma 5.34.** If `[A] = [B]` in `K₊VF`, then any two standard
contractions of `A` and `B` with head start zero, with foci that may depend
on the RV tags and in any orders, have common blowups of their terminal
classes. The objects may have different numbers of field coordinates; for
objects of `VF[1]` the terminal classes lie in `RV[≤1]`. -/
theorem tagged_standard_contractions_commonBlowup_of_fieldClass
    (hyp : FieldwiseContractionHypotheses S) (head : HeadPreparationHypotheses O hO power S)
    (pair : TwoCoordinateComparisonAtFieldBases S neg) (recovery : UnaryRecoveryHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (zero : S.carrier .vf) (hz : zero.val = 0)
    (A B : VFObject 𝓜 S) (eq : fieldClass 𝓜 S A = fieldClass 𝓜 S B)
    {p : Equiv.Perm (Fin A.2.vfArity)} {q : Equiv.Perm (Fin B.2.vfArity)}
    (U : TaggedStandardHeadOutput (VFObject.family S A) p)
    (V : TaggedStandardHeadOutput (VFObject.family S B) q) :
    CommonBlowup (ElementaryClassStep O hO power S neg)
      (U.terminal.terminalGradedClass U.tags (baseRVZero S) rfl)
      (V.terminal.terminalGradedClass V.tags (baseRVZero S) rfl) := by
  classical
  let eU := (Fintype.equivFin (Finset (Fin (0 + A.2.vfArity)))).symm
  let eV := (Fintype.equivFin (Finset (Fin (0 + B.2.vfArity)))).symm
  have sums : ∑ i, liftObjectClass (U.pieces (eU i)) = ∑ j, liftObjectClass (V.pieces (eV j)) := by
    rw [Equiv.sum_comp eU (fun P => liftObjectClass (U.pieces P)),
      Equiv.sum_comp eV (fun P => liftObjectClass (V.pieces P)),
      ← U.fieldClass_eq_sum_lifts S A,← V.fieldClass_eq_sum_lifts S B,eq]
  have c := common_blowup_of_equal_lift_sums S neg hyp head pair recovery he small zero hz
    (fun i => U.pieces (eU i)) (fun j => V.pieces (eV j)) sums
  rw [Equiv.sum_comp eU (fun P => objectClass 𝓜 S (U.pieces P)),
    Equiv.sum_comp eV (fun P => objectClass 𝓜 S (V.pieces P))] at c
  exact c

end GeneralizedEuler.Section5
