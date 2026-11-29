module

public import Section5.TaggedHeadContractionLift
public import Section5.StandardHeadDegree
import all Section5.StandardHeadDegree
import all Section5.MixedGraphIsomorphisms
import all Section5.MixedFiniteFamilies
import all Section5.HeadContractionFamilies

set_option linter.style.haveILetI false

/-! **The degree bound of Definition 5.22 for standard contractions whose
foci depend on the RV tags.**

`TaggedStandardHeadOutput A order` is a standard contraction of `A` in the
given order in the sense of Definition 5.22: a `TaggedHeadContractionRun`
of the permuted family, whose preparations may depend on the remaining field
tuple and on the retained RV tags, together with an enumeration of its
terminal tags. Every ordinary output (`StandardHeadOutput`) is one
(`TaggedStandardHeadOutput.ofStandard`).

The lift of a tagged run is a fixed-base definable bijection from the
original family onto the full lift of the terminal family that keeps the
old head start (`taggedRunLiftIso`). With invariance of VF-dimension this
gives the degree bound of Definition 5.22: every nonempty piece of the
terminal family has degree at most `dim_VF(A) + k`
(`TaggedStandardHeadOutput.piece_degree_le`), so the terminal class lies in
`RV[≤ dim_VF(A) + k]` (`TaggedStandardHeadOutput.class_mem_degree_filtration`). -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}

local notation "Z" => CanonicalSort O

private theorem taggedHeadStepIso {n k : ℕ} {A : RetainedFieldFamily M S (n+1) k}
    (H : TaggedHeadContractionData A) (rv_eq : M.rvMap = rv O) :
    ∃ f : MixedGraphIso M S (familyAssignments A)
        (prependLeadingTerm (M := M) (familyAssignments H.target) (H.target.select (Fin.last k))),
      ∀ a : familyAssignments A, ∀ i : Fin k,
        (f.equiv a).val .rv (H.target.select i.castSucc) = a.val .rv (A.select i) := by
  obtain ⟨f,hf⟩ := H.exists_liftIso
  have same : {b : SortedAssignment Z (MixedVariables (n+1) H.lifted.tags) | mixedTuple b ∈ H.lifted.carrier} =
      prependLeadingTerm (M := M) (familyAssignments H.target) (H.target.select (Fin.last k)) := by
    ext a
    change mixedTuple a ∈ H.liftedCarrier ↔ ((a .vf ∘ Fin.succ,a .rv) ∈ H.target.carrier ∧
      M.rvMap (a .vf 0) = a .rv (H.target.select (Fin.last k)))
    rw [rv_eq,H.target_select_last]
    rfl
  let C (T : Set (SortedAssignment Z (MixedVariables (n+1) H.target.tags))) :=
    ∃ f : MixedGraphIso M S (familyAssignments A) T, ∀ a : familyAssignments A, ∀ i : Fin k,
      (f.equiv a).val .rv (H.target.select i.castSucc) = a.val .rv (A.select i)
  have hC : C {b : SortedAssignment Z (MixedVariables (n+1) H.lifted.tags) | mixedTuple b ∈ H.lifted.carrier} := by
    refine ⟨f,fun a i => ?_⟩
    have tags := congrArg Prod.snd (hf a)
    change (f.equiv a).val .rv = (H.liftPoint (mixedTuple a.val)).2 at tags
    exact (congrFun tags (H.target.select i.castSucc)).trans
      (congrFun (H.liftPoint_preserves_selected (mixedTuple a.val)) i)
  exact (show C _ from same ▸ hC)

private theorem taggedRunLiftIso {n k l : ℕ} {A : RetainedFieldFamily M S n k}
    {B : RetainedFieldFamily M S 0 l} (run : TaggedHeadContractionRun A B) (rv_eq : M.rvMap = rv O) :
    ∃ f : MixedGraphIso M S (familyAssignments A) (fullLift B run.selected_count.symm),
      ∀ a : familyAssignments A, ∀ i : Fin k,
        (f.equiv a).val .rv (B.select ⟨i.val,by have := run.selected_count; omega⟩) = a.val .rv (A.select i) := by
  induction run with
  | done A =>
    have eq : fullLift A (n := 0) (k := _) (Nat.add_zero _) = familyAssignments A := by
      ext a
      change ((Fin.elim0,a .rv) ∈ A.carrier ∧ (∀ i : Fin 0, _)) ↔ (a .vf,a .rv) ∈ A.carrier
      rw [show a .vf = Fin.elim0 from funext fun i => i.elim0]
      exact and_iff_left (fun i => i.elim0)
    rw [eq]
    letI := A.finiteTags
    refine ⟨⟨Equiv.refl _,?_⟩,fun _ _ => rfl⟩
    exact ((DefinableRelation.diagonal (M := M) (A := S.carrier)).inter_left A.definable).congr
      (fun _ _ => ⟨fun ⟨e,h⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨e,h⟩⟩)
  | @next n k l A B H tail ih =>
    obtain ⟨f,hf⟩ := taggedHeadStepIso H rv_eq
    obtain ⟨g,hg⟩ := ih
    have middle : ∀ a : familyAssignments H.target,
        (g.equiv a).val .rv (B.select ⟨k,by have := tail.selected_count; omega⟩) =
          a.val .rv (H.target.select (Fin.last k)) :=
      fun a => hg a (Fin.last k)
    obtain ⟨extended,he⟩ := prependLeadingTerm_iso g middle
    letI := H.target.finiteTags
    have out := fullLift_succ B (n := n) (k := k) (by have := tail.selected_count; omega)
    have keep (a : familyAssignments A) (i : Fin k) :
        ((f.trans extended).equiv a).val .rv
          (B.select ⟨i.val,by have := tail.selected_count; omega⟩) = a.val .rv (A.select i) := by
      rw [MixedGraphIso.trans_apply,he]
      exact (hg _ i.castSucc).trans (hf a i)
    rw [←out]
    exact ⟨f.trans extended,keep⟩

section Degree

variable [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {S₀ : SortedSubstructure (canonicalStructure (L := L) O hO power)}

local notation "C" => canonicalStructure (L := L) O hO power

/-- A standard contraction of `A` in the order `order`, in the sense of
Definition 5.22: a run of tagged head contractions, whose foci may depend on
the retained RV tags, together with an enumeration of the terminal tags. -/
structure TaggedStandardHeadOutput {n k : ℕ} (A : RetainedFieldFamily C S₀ n k)
    (order : Equiv.Perm (Fin n)) where
  terminal : RetainedFieldFamily C S₀ 0 (k+n)
  run : TaggedHeadContractionRun (A.permuteVF order) terminal
  arity : ℕ
  tags : Fin arity ≃ terminal.tags

/-- The graded pieces of the terminal family, one for each support of the
selected coordinates. -/
@[expose] def TaggedStandardHeadOutput.pieces {n k : ℕ} {A : RetainedFieldFamily C S₀ n k}
    {order : Equiv.Perm (Fin n)} (B : TaggedStandardHeadOutput A order) (support : Finset (Fin (k+n))) :
    GradedObject C S₀ :=
  B.terminal.terminalGradedPiece B.tags support
    ⟨(C).funMap .rvZero (fun i => i.elim0),S₀.closed .rvZero _ (fun i => i.elim0)⟩ rfl

/-- Every ordinary standard output is a tagged one, with the same terminal
family and enumeration. -/
@[expose] def TaggedStandardHeadOutput.ofStandard {n k : ℕ} {A : RetainedFieldFamily C S₀ n k}
    {order : Equiv.Perm (Fin n)} (B : StandardHeadOutput A order) : TaggedStandardHeadOutput A order :=
  ⟨B.terminal,B.run.toTagged,B.arity,B.tags⟩

theorem TaggedStandardHeadOutput.ofStandard_pieces {n k : ℕ} {A : RetainedFieldFamily C S₀ n k}
    {order : Equiv.Perm (Fin n)} (B : StandardHeadOutput A order) (support : Finset (Fin (k+n))) :
    (TaggedStandardHeadOutput.ofStandard B).pieces support = B.pieces support := rfl

theorem tagged_standard_head_output_exists
    (hyp : HeadPreparationHypotheses (L := L) O hO power S₀) {n k : ℕ}
    (A : RetainedFieldFamily C S₀ n k) (order : Equiv.Perm (Fin n)) :
    Nonempty (TaggedStandardHeadOutput A order) := by
  obtain ⟨B⟩ := standard_head_output_exists hyp A order
  exact ⟨TaggedStandardHeadOutput.ofStandard B⟩

variable [TopologicalSpace K] [OrderTopology K]

/-- **The degree bound of Definition 5.22**, for standard contractions whose
foci may depend on the RV tags. Every nonempty piece of the terminal family
has degree at most `dim_VF(A) + k`, where `k` is the head start. -/
theorem TaggedStandardHeadOutput.piece_degree_le {n k : ℕ} {A : RetainedFieldFamily C S₀ n k}
    {order : Equiv.Perm (Fin n)} (B : TaggedStandardHeadOutput A order)
    (dim : MixedVFDimensionInvariant S₀)
    (rvDim : letI := rvOrderTopology O hO; MixedRVFiberDimensionInvariant C)
    (tame : letI := rvLinearOrder O hO; UnaryRVWeakOMinimal C)
    {ep : K} (ep_pos : 0 < ep) (small : O.valuation ep < 1)
    (P : Finset (Fin (k+n))) (nonempty : (B.pieces P).2.carrier.Nonempty) :
    (B.pieces P).1 ≤ vfDimension A.carrier + k := by
  classical
  have rv_eq : (C).rvMap = rv O := funext (canonicalStructure_rvMap O hO power)
  obtain ⟨f,keep⟩ := taggedRunLiftIso B.run rv_eq
  letI := A.finiteTags
  letI := (A.permuteVF order).finiteTags
  letI := B.terminal.finiteTags
  have dF := f.target_definable (A.permuteVF order).definable
  let lifted : RetainedFieldFamily C S₀ n k :=
    { tags := B.terminal.tags
      finiteTags := B.terminal.finiteTags
      select := fun i => B.terminal.select ⟨i.val,by omega⟩
      carrier := {p | mixedAssignment p.1 p.2 ∈ fullLift B.terminal B.run.selected_count.symm}
      definable := by
        convert dF using 1
        ext x
        change (mixedAssignment (x .vf) (x .rv) ∈ fullLift B.terminal B.run.selected_count.symm) ↔
          x ∈ fullLift B.terminal B.run.selected_count.symm
        rw [show mixedAssignment (x .vf) (x .rv) = x from by
          funext s j; cases s <;> rfl]
      finiteFibers := finite_head_fibers_of_iso (A.permuteVF order)
        (fun i => B.terminal.select ⟨i.val,by omega⟩) f keep rvDim tame }
  have liftedEq : familyAssignments lifted = fullLift B.terminal B.run.selected_count.symm := by
    ext x
    change (mixedAssignment (x .vf) (x .rv) ∈ fullLift B.terminal B.run.selected_count.symm) ↔
          x ∈ fullLift B.terminal B.run.selected_count.symm
    rw [show mixedAssignment (x .vf) (x .rv) = x from by
      funext s j; cases s <;> rfl]
  have liftedDef : SortedDefinableOver C S₀.carrier (familyAssignments lifted) := lifted.definable
  obtain ⟨a,idxA,D,⟨rA⟩,dD,_,dimA⟩ := reindexing_tag_iso (S₀ := S₀) (D := familyAssignments A) A.definable
  obtain ⟨b,idxB,F,⟨rB⟩,dB,_,dimB⟩ := reindexing_tag_iso (S₀ := S₀) liftedDef
  have rB' : MixedGraphIso C S₀ (fullLift B.terminal B.run.selected_count.symm) F :=
    liftedEq ▸ rB
  have eqv := (rA.symm.equivalent.trans (permuted_family_equivalence A order)).trans
    (f.equivalent.trans rB'.equivalent)
  have eqDim := dimA.trans ((dim dD dB eqv).trans dimB.symm)
  have eqCarrier : mixedTuple '' familyAssignments A = A.carrier := by
    ext p
    exact ⟨by rintro ⟨q,hq,rfl⟩; exact hq,fun hp => ⟨mixedAssignment p.1 p.2,hp,rfl⟩⟩
  obtain ⟨t,ht⟩ := nonempty
  let zero : S₀.carrier .rv :=
    ⟨(C).funMap .rvZero (fun i => i.elim0),S₀.closed .rvZero _ (fun i => i.elim0)⟩
  have ht' := (B.terminal.terminalGradedPiece_mem B.tags P zero rfl t).mp ht
  let tag := t ∘ B.tags.symm
  have active (i : Fin (k+n)) : tag (B.terminal.select i) ≠ 0 ↔ i ∈ P := ht'.2 i
  have dnew := support_dimension_of_fullLift B.terminal (B.run.selected_count.symm) tag
    (D := familyAssignments lifted)
    (fun x hx => by
      rw [liftedEq]
      exact ⟨ht'.1,fun j => congrFun rv_eq (x j) |>.trans (hx j)⟩) ep_pos small
  have hcount := selected_support_card (tag ∘ B.terminal.select) P active
  change Fintype.card {i // i ∈ P} ≤ _
  rw [Fintype.card_coe]
  rw [eqCarrier] at eqDim
  exact hcount.trans (by
    rw [Nat.add_comm]
    simpa only [Function.comp_apply] using Nat.add_le_add_right (dnew.trans_eq eqDim.symm) k)

/-- The terminal class of a standard contraction with tag-dependent foci
lies in the degree filtration `RV[≤ dim_VF(A) + k]`, with empty supports
contributing zero. -/
theorem TaggedStandardHeadOutput.class_mem_degree_filtration {n k : ℕ}
    {A : RetainedFieldFamily C S₀ n k} {order : Equiv.Perm (Fin n)}
    (B : TaggedStandardHeadOutput A order)
    (dim : MixedVFDimensionInvariant S₀)
    (rvDim : letI := rvOrderTopology O hO; MixedRVFiberDimensionInvariant C)
    (tame : letI := rvLinearOrder O hO; UnaryRVWeakOMinimal C)
    {ep : K} (ep_pos : 0 < ep) (small : O.valuation ep < 1) :
    (∑ P : Finset (Fin (k+n)), objectClass C S₀ (B.pieces P)) ∈
      rvDegreeAtMost S₀ (vfDimension A.carrier + k) := by
  classical
  apply AddSubmonoid.sum_mem
  intro P _
  by_cases ne : (B.pieces P).2.carrier.Nonempty
  · unfold rvDegreeAtMost
    exact AddSubmonoid.subset_closure
      ⟨B.pieces P,B.piece_degree_le dim rvDim tame ep_pos small P ne,rfl⟩
  · have zero : objectClass C S₀ (B.pieces P) = 0 :=
      scissors_sound C S₀ (.zero (B.pieces P).2 (Set.not_nonempty_iff_eq_empty.mp ne))
    rw [zero]
    exact AddSubmonoid.zero_mem _

end Degree

end GeneralizedEuler.Section5
