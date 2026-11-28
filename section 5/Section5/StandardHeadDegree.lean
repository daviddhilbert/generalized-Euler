module

public import Section5.StandardHeadContractions
public import Section5.HeadContractionLift
public import Section5.MixedGraphIsomorphisms
public import Section5.MixedRelabeling
public import Section5.FixedBaseRVFiberDimension
public import Section5.FilteredPositiveIntegration
public import Section5.ZeroDimensionalLabels
public import Mathlib.Order.Interval.Set.Infinite
public import Section5.NestedGeneratedBases
import all Section5.MixedGraphIsomorphisms
import all Section5.FilteredPositiveIntegration
import all Section5.HeadContractionEndpoints
import all Section5.RetainedFamilyIsoTransport
import all Section2.RecoveredValuedField
import all Section2.DefinableCharts
import all Section2.Dimension
import all Section5.MixedFiniteFamilies
import all Section5.HeadContractionFamilies
import all Section5.HeadContractionLift

set_option linter.style.haveILetI false

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}

local notation "Z" => CanonicalSort O

@[expose] def familyAssignments {n k : ℕ} (A : RetainedFieldFamily M S n k) :
    Set (SortedAssignment Z (MixedVariables n A.tags)) :=
  {a | mixedTuple a ∈ A.carrier}

private def fieldTail {n : ℕ} {I : Type} (x : SortedAssignment Z (MixedVariables (n+1) I)) :
    SortedAssignment Z (MixedVariables n I) :=
  mixedAssignment (x .vf ∘ Fin.succ) (x .rv)

private def prependField {n : ℕ} {I : Type}
    (x : K) (a : SortedAssignment Z (MixedVariables n I)) :
    SortedAssignment Z (MixedVariables (n+1) I) :=
  mixedAssignment (Fin.cons x (a .vf)) (a .rv)

private theorem fieldTail_prepend {n : ℕ} {I : Type}
    (x : K) (a : SortedAssignment Z (MixedVariables n I)) :
    fieldTail (prependField x a) = a := by
  funext s j
  cases s
  · change (@Fin.cons n (fun _ => K) x (a .vf) (Fin.succ j)) = a .vf j
    exact @Fin.cons_succ n (fun _ => K) x (a .vf) j
  · rfl

private theorem prependField_tail {n : ℕ} {I : Type}
    (a : SortedAssignment Z (MixedVariables (n+1) I)) :
    prependField (a .vf 0) (fieldTail a) = a := by
  funext s j
  cases s
  · change (@Fin.cons n (fun _ => K) (a .vf 0) (a .vf ∘ Fin.succ) j) = a .vf j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  · rfl

private def prependLeadingTerm {n : ℕ} {I : Type}
    (A : Set (SortedAssignment Z (MixedVariables n I))) (i : I) :
    Set (SortedAssignment Z (MixedVariables (n+1) I)) :=
  {a | fieldTail a ∈ A ∧ M.rvMap (a .vf 0) = a .rv i}

private theorem prependLeadingTerm_iso {n : ℕ} {I J : Type} {i : I} {j : J}
    {D : Set (SortedAssignment Z (MixedVariables n I))}
    {F : Set (SortedAssignment Z (MixedVariables n J))}
    (f : MixedGraphIso M S D F)
    (keep : ∀ a : D, (f.equiv a).val .rv j = a.val .rv i) :
    ∃ g : MixedGraphIso M S (prependLeadingTerm (M := M) D i) (prependLeadingTerm (M := M) F j),
      ∀ a : prependLeadingTerm (M := M) D i,
        (g.equiv a).val = prependField (a.val .vf 0) (f.equiv ⟨fieldTail a.val,a.property.1⟩).val := by
  let G := prependLeadingTerm (M := M) D i
  let H := prependLeadingTerm (M := M) F j
  let fwd (a : G) : H :=
    ⟨prependField (a.val .vf 0) (f.equiv ⟨fieldTail a.val,a.property.1⟩).val,by
      refine ⟨?_,?_⟩
      · rw [fieldTail_prepend]
        exact (f.equiv ⟨fieldTail a.val,a.property.1⟩).property
      · change M.rvMap (a.val .vf 0) = (f.equiv ⟨fieldTail a.val,a.property.1⟩).val .rv j
        rw [keep]
        exact a.property.2⟩
  let bwd (a : H) : G :=
    ⟨prependField (a.val .vf 0) (f.equiv.symm ⟨fieldTail a.val,a.property.1⟩).val,by
      refine ⟨?_,?_⟩
      · rw [fieldTail_prepend]
        exact (f.equiv.symm ⟨fieldTail a.val,a.property.1⟩).property
      · have eq := keep (f.equiv.symm ⟨fieldTail a.val,a.property.1⟩)
        rw [Equiv.apply_symm_apply] at eq
        exact a.property.2.trans eq⟩
  let e : G ≃ H :=
    ⟨fwd,bwd,(fun a => Subtype.ext (by
      change prependField (a.val .vf 0) (f.equiv.symm ⟨fieldTail (fwd a).val,(fwd a).property.1⟩).val = a.val
      have eq : (⟨fieldTail (fwd a).val,(fwd a).property.1⟩ : F) =
        f.equiv ⟨fieldTail a.val,a.property.1⟩ := Subtype.ext (fieldTail_prepend _ _)
      rw [eq,Equiv.symm_apply_apply]
      exact prependField_tail a.val)),
    (fun a => Subtype.ext (by
      change prependField (a.val .vf 0) (f.equiv ⟨fieldTail (bwd a).val,(bwd a).property.1⟩).val = a.val
      have eq : (⟨fieldTail (bwd a).val,(bwd a).property.1⟩ : D) =
        f.equiv.symm ⟨fieldTail a.val,a.property.1⟩ := Subtype.ext (fieldTail_prepend _ _)
      rw [eq,Equiv.apply_symm_apply]
      exact prependField_tail a.val))⟩
  let U := MixedVariables (n+1) I
  let W := MixedVariables (n+1) J
  let ren : ∀ s, SumVariables (MixedVariables n I) (MixedVariables n J) s → SumVariables U W s
    | .vf => Sum.map Fin.succ Fin.succ
    | .rv => id
  let root : (fun s => S.carrier s ⊕ SumVariables U W s) .vf →
      SortedTerm L E (fun s => S.carrier s ⊕ SumVariables U W s) .vf := fun x => .var x
  let r₀ := rvOfVF (root (.inr (.inl 0)))
  let r₁ : SortedTerm L E (fun s => S.carrier s ⊕ SumVariables U W s) .rv := .var (.inr (.inl i))
  have constraint : SortedDefinableOver M S.carrier {v : SortedAssignment Z (SumVariables U W) |
      M.rvMap (v .vf (.inl 0)) = v .rv (.inl i)} := by
    refine ⟨.equal r₀ r₁,fun v => ?_⟩
    change _ ↔ r₀.realize M _ = r₁.realize M _
    change _ ↔ (rvOfVF (root (.inr (.inl 0)))).realize M _ = _
    simp only [rvOfVF,SortedTerm.realize,SortedStructure.funMap_rv,Fin.cases_zero]
    rfl
  refine ⟨⟨e,?_⟩,fun _ => rfl⟩
  unfold DefinableRelation
  convert (((f.definable.pullback_relabel ren).inter constraint).inter
    (SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) .vf (.inr 0) (.inl 0))) using 1
  ext v
  symm
  let a : SortedAssignment Z U := fun s => v s ∘ Sum.inl
  let b : SortedAssignment Z W := fun s => v s ∘ Sum.inr
  have left : (fun s => (v s ∘ ren s) ∘ Sum.inl) = fieldTail a := by
    funext s j
    cases s <;> rfl
  have right : (fun s => (v s ∘ ren s) ∘ Sum.inr) = fieldTail b := by
    funext s j
    cases s <;> rfl
  simp only [mem_inter_iff,mem_ofPred_eq]
  change ((∃ h : (fun s => (v s ∘ ren s) ∘ Sum.inl) ∈ D,
      (f.equiv ⟨_,h⟩).val = (fun s => (v s ∘ ren s) ∘ Sum.inr)) ∧
      M.rvMap (a .vf 0) = a .rv i) ∧ b .vf 0 = a .vf 0 ↔ _
  simp only [left,right]
  change ((∃ h : fieldTail a ∈ D, (f.equiv ⟨fieldTail a,h⟩).val = fieldTail b) ∧
      M.rvMap (a .vf 0) = a .rv i) ∧ b .vf 0 = a .vf 0 ↔
    ∃ h : a ∈ G, (e ⟨a,h⟩).val = b
  constructor
  · rintro ⟨⟨⟨h,eq⟩,hr⟩,head⟩
    refine ⟨⟨h,hr⟩,?_⟩
    change prependField (a .vf 0) (f.equiv ⟨fieldTail a,h⟩).val = b
    rw [←head,eq,prependField_tail]
  · rintro ⟨h,eq⟩
    change prependField (a .vf 0) (f.equiv ⟨fieldTail a,h.1⟩).val = b at eq
    rw [←eq]
    exact ⟨⟨⟨h.1,(fieldTail_prepend _ _).symm⟩,h.2⟩,by simp [prependField,mixedAssignment]⟩

private theorem headStepIso {n k : ℕ} {A : RetainedFieldFamily M S (n+1) k}
    (H : HeadContractionData A) (rv_eq : M.rvMap = rv O) :
    ∃ f : MixedGraphIso M S (familyAssignments A)
        (prependLeadingTerm (M := M) (familyAssignments H.target) (H.target.select (Fin.last k))),
      ∀ a : familyAssignments A, ∀ i : Fin k,
        (f.equiv a).val .rv (H.target.select i.castSucc) = a.val .rv (A.select i) := by
  let D := familyAssignments A
  let target := prependLeadingTerm (M := M) (familyAssignments H.target) (H.target.select (Fin.last k))
  let take (a : D) := mixedAssignment (H.liftPoint (mixedTuple a.val)).1 (H.liftPoint (mixedTuple a.val)).2
  have fact (a : D) : mixedTuple (take a) = H.liftPoint (mixedTuple a.val) := by
    apply Prod.ext <;> rfl
  have inj : Function.Injective take := by
    intro a b eq
    apply Subtype.ext
    apply mixedTuple_injective
    apply H.liftPoint_injective
    rw [←fact,←fact,eq]
  have defG : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ D, take ⟨a,h⟩ = b) :=
    (H.liftPoint_definable.inter_left A.definable).congr (fun a b => by
      constructor
      · rintro ⟨eq,ha⟩
        exact ⟨ha,mixedTuple_injective ((fact ⟨a,ha⟩).trans eq)⟩
      · rintro ⟨ha,rfl⟩
        exact ⟨(fact ⟨a,ha⟩).symm,ha⟩)
  have isTarget (a : SortedAssignment Z (MixedVariables (n+1) H.target.tags)) :
      a ∈ target ↔ mixedTuple a ∈ H.liftedCarrier := by
    change ((a .vf ∘ Fin.succ,a .rv) ∈ H.target.carrier ∧
      M.rvMap (a .vf 0) = a .rv (H.target.select (Fin.last k))) ↔ _
    rw [rv_eq]
    have select_eq : H.target.select (Fin.last k) = Sum.inl (lastIndex H.length) := by
      simp [HeadContractionData.target]
    rw [select_eq]
    rfl
  have range : Set.range take = target := by
    ext b
    rw [isTarget b,←H.liftPoint_image]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨mixedTuple a.val,a.property,(fact a).symm⟩
    · rintro ⟨p,hp,eq⟩
      let a : D := ⟨mixedAssignment p.1 p.2,hp⟩
      exact ⟨a,mixedTuple_injective ((fact a).trans eq)⟩
  have keep (a : D) (i : Fin k) :
      ((MixedGraphIso.toRange take inj defG).equiv a).val .rv (H.target.select i.castSucc) =
      a.val .rv (A.select i) :=
    congrFun (H.liftPoint_preserves_selected (mixedTuple a.val)) i
  let C (T : Set (SortedAssignment Z (MixedVariables (n+1) H.target.tags))) :=
    ∃ f : MixedGraphIso M S D T, ∀ a : D, ∀ i : Fin k,
      (f.equiv a).val .rv (H.target.select i.castSucc) = a.val .rv (A.select i)
  have hC : C (Set.range take) := ⟨MixedGraphIso.toRange take inj defG,keep⟩
  exact (show C target from range ▸ hC)

private def fullLift {n k l : ℕ} (B : RetainedFieldFamily M S 0 l) (count : k+n = l) :
    Set (SortedAssignment Z (MixedVariables n B.tags)) :=
  {a | (Fin.elim0,a .rv) ∈ B.carrier ∧ ∀ j : Fin n,
    M.rvMap (a .vf j) = a .rv (B.select ⟨k+j.val,by omega⟩)}

private theorem fullLift_succ {n k l : ℕ} (B : RetainedFieldFamily M S 0 l) (count : k+(n+1) = l) :
    prependLeadingTerm (M := M) (fullLift B (n := n) (k := k+1) (by omega))
      (B.select ⟨k,by omega⟩) = fullLift B count := by
  ext a
  change ((_ ∧ ∀ i : Fin n, M.rvMap (a .vf i.succ) =
        a .rv (B.select ⟨k+1+i.val,by omega⟩)) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨ht,tail⟩,head⟩
    refine ⟨ht,?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.val_zero,Nat.add_zero] using head
    · have eq : (⟨k+1+i.val,by omega⟩ : Fin l) = ⟨k+i.succ.val,by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      exact (tail i).trans (congrArg (a .rv ∘ B.select) eq)
  · rintro ⟨ht,h⟩
    refine ⟨⟨ht,fun i => ?_⟩,by simpa only [Fin.val_zero,Nat.add_zero] using h 0⟩
    have eq : (⟨k+i.succ.val,by omega⟩ : Fin l) = ⟨k+1+i.val,by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    exact (h i.succ).trans (congrArg (a .rv ∘ B.select) eq)

private theorem runLiftIso {n k l : ℕ} {A : RetainedFieldFamily M S n k}
    {B : RetainedFieldFamily M S 0 l} (run : HeadContractionRun A B) (rv_eq : M.rvMap = rv O) :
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
    obtain ⟨f,hf⟩ := headStepIso H rv_eq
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

variable [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
  [L.Structure K] [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {S₀ : SortedSubstructure (canonicalStructure (L := L) O hO power)}

local notation "C" => canonicalStructure (L := L) O hO power

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
private theorem reindex_tag_dimension {n m : ℕ} {I : Type} (idx : Fin m ≃ I)
    (D : Set (SortedAssignment Z (MixedVariables n I))) :
    vfDimension (mixedTuple '' {b : SortedAssignment Z (MixedVariables n (Fin m)) |
      mixedAssignment (b .vf) (b .rv ∘ idx.symm) ∈ D}) = vfDimension (mixedTuple '' D) := by
  classical
  let F := {b : SortedAssignment Z (MixedVariables n (Fin m)) |
    mixedAssignment (b .vf) (b .rv ∘ idx.symm) ∈ D}
  have fibers (u : Fin m → RV0 O) :
      sortedFiber (mixedTuple '' F) u = sortedFiber (mixedTuple '' D) (u ∘ idx.symm) := by
    ext x
    constructor
    · rintro ⟨b,hb,eq⟩
      have hv := congrArg Prod.fst eq
      have hr := congrArg Prod.snd eq
      exact ⟨mixedAssignment (b .vf) (b .rv ∘ idx.symm),hb,Prod.ext hv (congrArg (· ∘ idx.symm) hr)⟩
    · rintro ⟨a,ha,eq⟩
      have hv : a .vf = x := congrArg Prod.fst eq
      have hr : a .rv = u ∘ idx.symm := congrArg Prod.snd eq
      refine ⟨mixedAssignment x u,?_,rfl⟩
      change mixedAssignment x (u ∘ idx.symm) ∈ D
      rw [←hv,←hr]
      convert ha using 1
      funext s j
      cases s <;> rfl
  have tests (j : ℕ) :
      (∃ u, HasInteriorProjection (k := j) (sortedFiber (mixedTuple '' F) u)) ↔
      (∃ u, HasInteriorProjection (k := j) (sortedFiber (mixedTuple '' D) u)) := by
    simp only [fibers]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨u ∘ idx.symm,hu⟩
    · rintro ⟨u,hu⟩
      have eq : (u ∘ idx) ∘ idx.symm = u := funext fun i => congrArg u (idx.apply_symm_apply i)
      exact ⟨u ∘ idx,eq.symm ▸ hu⟩
  change vfDimension (mixedTuple '' F) = _
  unfold vfDimension
  congr 1
  exact Finset.filter_congr (fun j _ => tests j)

private theorem reindexing_tag_iso {n : ℕ} {I : Type} [Finite I]
    {D : Set (SortedAssignment Z (MixedVariables n I))}
    (dD : SortedDefinableOver C S₀.carrier D) :
    ∃ (m : ℕ) (idx : Fin m ≃ I)
      (F : Set (SortedAssignment Z (MixedVariables n (Fin m)))),
      Nonempty (MixedGraphIso C S₀ D F) ∧
      SortedDefinableOver C S₀.carrier F ∧
      (∀ b, b ∈ F ↔ mixedAssignment (b .vf) (b .rv ∘ idx.symm) ∈ D) ∧
      vfDimension (mixedTuple '' D) = vfDimension (mixedTuple '' F) := by
  letI := Fintype.ofFinite I
  let idx := (Fintype.equivFin I).symm
  let π : ∀ s, MixedVariables n (Fin (Fintype.card I)) s ≃ MixedVariables n I s
    | .vf => Equiv.refl _
    | .rv => idx
  let F := {b : SortedAssignment Z (MixedVariables n (Fin (Fintype.card I))) |
    (fun s => b s ∘ (π s).symm) ∈ D}
  obtain ⟨e,h⟩ := mixed_reindex_equivalent π D dD
  let f : MixedGraphIso C S₀ D F := ⟨e,h⟩
  have unpack (x : SortedAssignment Z (MixedVariables n (Fin (Fintype.card I)))) :
      (fun s => x s ∘ (π s).symm) = mixedAssignment (x .vf) (x .rv ∘ idx.symm) := by
    funext s i
    cases s <;> rfl
  have eq : F = {x | mixedAssignment (x .vf) (x .rv ∘ idx.symm) ∈ D} := by
    ext x
    change ((fun s => x s ∘ (π s).symm) ∈ D) ↔ _
    rw [unpack]
    rfl
  exact ⟨_,idx,F,⟨f⟩,f.target_definable dD,fun x => by rw [eq]; rfl,(reindex_tag_dimension idx D).symm.trans (by rw [eq])⟩

open scoped Classical in
private theorem support_dimension_of_fullLift {n k l : ℕ} (B : RetainedFieldFamily C S₀ 0 l)
    (count : k+n = l) {D : Set (SortedAssignment Z (MixedVariables n B.tags))}
    (tag : B.tags → RV0 O)
    (all : ∀ x : Fin n → K, (∀ j : Fin n, rv O (x j) = tag (B.select ⟨k+j.val,by omega⟩)) →
      mixedAssignment x tag ∈ D)
    {ep : K} (ep_pos : 0 < ep) (small : O.valuation ep < 1) :
    (Finset.univ.filter fun j : Fin n => tag (B.select ⟨k+j.val,by omega⟩) ≠ 0).card ≤
      vfDimension (mixedTuple '' D) := by
  classical
  let v (j : Fin n) := tag (B.select ⟨k+j.val,by omega⟩)
  let J := (Finset.univ : Finset (Fin n)).filter fun j => v j ≠ 0
  let idx : Fin J.card ≃ J := (finCongr (by simp)).trans (Fintype.equivFin J).symm
  let p : Fin J.card ↪ Fin n := idx.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let A (i : Fin J.card) : Set K := {x | rv O x = v (p i)}
  have nz (i : Fin J.card) : v (p i) ≠ 0 := (Finset.mem_filter.mp (idx i).property).2
  have op (i : Fin J.card) : IsOpen (A i) := by
    apply isOpen_iff_mem_nhds.2
    intro x hx
    have hx' : rv O x = v (p i) := hx
    have hx0 : x ≠ 0 := fun z => nz i (by simpa [z] using hx'.symm)
    exact (eventually_rv_eq O hO ep_pos small hx0).mono fun y hy => hy.trans hx'
  choose y hy using fun i => rv_surjective O (v (p i))
  choose z hz using fun j => rv_surjective O (v j)
  let box := Set.pi Set.univ A
  have sub : box ⊆ coordinateProjection p '' sortedFiber (mixedTuple '' D) tag := by
    intro b hb
    let x (j : Fin n) := if hm : j ∈ J then b (idx.symm ⟨j,hm⟩) else z j
    have hx (j : Fin n) : rv O (x j) = v j := by
      by_cases hm : j ∈ J
      · have h := hb (idx.symm ⟨j,hm⟩) (mem_univ _)
        change rv O (b (idx.symm ⟨j,hm⟩)) = v (p (idx.symm ⟨j,hm⟩)) at h
        have eq : p (idx.symm ⟨j,hm⟩) = j := congrArg Subtype.val (idx.apply_symm_apply _)
        simpa only [x,dite_eq_left hm,eq] using h
      · simpa only [x,dite_eq_right hm] using hz j
    refine ⟨x,⟨mixedAssignment x tag,all x hx,rfl⟩,?_⟩
    funext i
    change x (p i) = b i
    change (if hm : p i ∈ J then b (idx.symm ⟨p i,hm⟩) else z (p i)) = b i
    have hp : p i ∈ J := (idx i).property
    rw [dite_eq_left hp]
    exact congrArg b (idx.symm_apply_apply i)
  have hbox : IsOpen box := isOpen_set_pi Set.finite_univ fun i _ => op i
  have hy' : y ∈ box := fun i _ => hy i
  have inside := interior_mono sub ((hbox.interior_eq.symm ▸ hy') : y ∈ interior box)
  exact (le_projectionDimension ⟨p,y,inside⟩).trans (projectionDimension_fiber_le_vfDimension _ _)

private theorem finite_RV_tuple_dimension_le_zero {Y : Type*}
    [LinearOrder Y] [DenselyOrdered Y] [Nontrivial Y] [TopologicalSpace Y] [OrderTopology Y]
    {m : ℕ} {A : Set (Fin m → Y)} (finite : A.Finite) :
    projectionDimensionWithBot A ≤ 0 := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  rw [projectionDimensionWithBot,dimensionWithBot_of_nonempty h]
  apply WithBot.coe_le_coe.mpr
  apply projectionDimension_le_iff.mpr
  intro d p positive contra
  let i : Fin d.val := ⟨0,positive⟩
  let V := interior (coordinateProjection p '' A)
  have finiteV : V.Finite := (finite.image _).subset interior_subset
  have isOpenImage := isOpenMap_eval (X := fun _ : Fin d.val => Y) i V isOpen_interior
  obtain ⟨a,b,ab,sub⟩ := isOpenImage.exists_Ioo_subset (contra.image _)
  exact (Ioo_infinite ab) ((finiteV.image (Function.eval i)).subset sub)

/-- Invariance of actual RV-fiber dimension, including for definable
sets with ambient parameters. -/
@[expose] def MixedRVFiberDimensionInvariant
    (M : SortedStructure L E (CanonicalSort O)) [TopologicalSpace (RV0 O)] : Prop :=
  ∀ {n m d r : ℕ} {D : Set (SortedAssignment Z (MixedVariables n (Fin m)))}
    {G : Set (SortedAssignment Z (MixedVariables d (Fin r)))}
    {B : SortedSubstructure M},
    MixedGraphIso M B D G → mixedRVFiberDimension (mixedTuple '' D) = mixedRVFiberDimension (mixedTuple '' G)

/-- Unary weak o-minimality in RV, with ambient parameters. -/
@[expose] def UnaryRVWeakOMinimal (M : SortedStructure L E (CanonicalSort O))
    [LinearOrder (RV0 O)] : Prop :=
  ∀ U : Set (RV0 O),
    SortedDefinableOver M (fun _ => univ) {b : labelAssignment 1 Z | b .rv 0 ∈ U} →
    FiniteConvexUnion U

/-- Apply Lemma 4.2 after fixing the old selected labels, as allowed by
Convention 2.1. The finite RV fibers on the source give dimension zero
on the target, where the weakly o-minimal unary theorem gives finiteness. -/
private theorem finite_head_fibers_of_iso {n k : ℕ} {I : Type} [Finite I]
    (A : RetainedFieldFamily C S₀ n k) (pick : Fin k → I)
    {F : Set (SortedAssignment Z (MixedVariables n I))}
    (f : MixedGraphIso C S₀ (familyAssignments A) F)
    (keep : ∀ a : familyAssignments A, ∀ j, (f.equiv a).val .rv (pick j) = a.val .rv (A.select j))
    (rvDim : letI := rvOrderTopology O hO; MixedRVFiberDimensionInvariant C)
    (tame : letI := rvLinearOrder O hO; UnaryRVWeakOMinimal C)
    (b : Fin n → K) (v : Fin k → RV0 O) :
    {r : I → RV0 O | mixedAssignment b r ∈ F ∧ r ∘ pick = v}.Finite := by
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  letI : OrderTopology (RV0 O) := ⟨rfl⟩
  letI := rv_denselyOrdered O hO
  letI := (rv_noEndpoints O hO).1
  letI := (rv_noEndpoints O hO).2
  letI := A.finiteTags
  let Top : SortedSubstructure C := ⟨fun _ => univ,fun _ _ _ => mem_univ _⟩
  let D : Set (SortedAssignment Z (MixedVariables n A.tags)) :=
    {a | a ∈ familyAssignments A ∧ a .rv ∘ A.select = v}
  have defD : SortedDefinableOver C Top.carrier D := by
    have base := A.definable.mono (fun _ => subset_univ _)
    have eqs := SortedDefinableOver.iInter (fun i : Fin k =>
      SortedDefinableOver.coordinate_eq_parameter (M := C) (A := Top.carrier)
        (Var := MixedVariables n A.tags) .rv (A.select i) ⟨v i,mem_univ _⟩)
    convert base.inter eqs using 1
    ext z
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact and_congr_right fun _ => ⟨fun e i => congrFun e i,fun e => funext e⟩
  let G : Set (SortedAssignment Z (MixedVariables n I)) := {g | g ∈ F ∧ g .rv ∘ pick = v}
  let fn : MixedGraphIso C Top (familyAssignments A) F :=
    ⟨f.equiv,f.definable.mono (fun _ => subset_univ _)⟩
  have sub : D ⊆ familyAssignments A := fun _ ha => ha.1
  have range : fn.rangeOver sub = G := by
    ext t
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(f.equiv ⟨a.val,a.property.1⟩).property,
        funext fun j => (keep ⟨a.val,a.property.1⟩ j).trans (congrFun a.property.2 j)⟩
    · rintro ⟨ht,hv⟩
      let a := f.equiv.symm ⟨t,ht⟩
      have eq : f.equiv a = ⟨t,ht⟩ := f.equiv.apply_symm_apply _
      have keep' (j : Fin k) : t .rv (pick j) = a.val .rv (A.select j) := by
        rw [←keep a j,eq]
      refine ⟨⟨a.val,a.property,funext fun j => (keep' j).symm.trans (congrFun hv j)⟩,?_⟩
      exact congrArg Subtype.val eq
  let g : MixedGraphIso C Top D G := range ▸ fn.restrict sub defD
  have defG := g.target_definable defD
  obtain ⟨a,idx,D',⟨reD⟩,defD',memD',_⟩ := reindexing_tag_iso (S₀ := Top) defD
  obtain ⟨e,idy,G',⟨reG⟩,defG',memG',_⟩ := reindexing_tag_iso (S₀ := Top) defG
  have dimEq := rvDim (reD.symm.trans (g.trans reG))
  have finiteLeft (x : Fin n → K) : {t | (x,t) ∈ mixedTuple '' D'}.Finite := by
    apply ((A.finiteFibers x v).preimage
      (f := fun (z : Fin a → RV0 O) => z ∘ idx.symm) (fun t _ r _ eq => by
        funext i
        simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun eq (idx i))).subset
    rintro t ⟨z,hz,eq⟩
    have hv : z .vf = x := congrArg Prod.fst eq
    have hr : z .rv = t := congrArg Prod.snd eq
    have hh := (memD' z).mp hz
    rw [hv,hr] at hh
    exact hh
  have dimLeft : mixedRVFiberDimension (mixedTuple '' D') ≤ 0 := by
    apply (isLUB_rvFiberDimension _).2
    rintro _ ⟨x,rfl⟩
    exact finite_RV_tuple_dimension_le_zero (finiteLeft x)
  let T := {t | (b,t) ∈ mixedTuple '' G'}
  have dimT : projectionDimensionWithBot T ≤ 0 :=
    ((isLUB_rvFiberDimension (mixedTuple '' G')).1 (mem_range_self b)).trans (dimEq ▸ dimLeft)
  have isT := fixed_field_RV_fiber_definable G' defG' b
  let U : Set (labelAssignment e Z) := {w | w .rv ∈ T}
  have finiteU := finite_of_labelProjectionDimension_le_zero (S := Top)
    tame (A := U) isT (show labelProjectionDimension U ≤ 0 from dimT)
  have finiteT : T.Finite := by
    apply (finiteU.image (fun (w : labelAssignment e Z) => w .rv)).subset
    exact fun t ht => ⟨rvTupleAssignment t,ht,rfl⟩
  apply (finiteT.image (fun t => t ∘ idy.symm)).subset
  rintro r ⟨hr,hv⟩
  have eq : (r ∘ idy) ∘ idy.symm = r := funext fun i => congrArg r (idy.apply_symm_apply i)
  refine ⟨r ∘ idy,?_,eq⟩
  refine ⟨mixedAssignment b (r ∘ idy),(memG' _).2 ?_,rfl⟩
  change mixedAssignment b ((r ∘ idy) ∘ idy.symm) ∈ G
  rw [eq]
  exact ⟨hr,hv⟩

omit [TopologicalSpace K] [OrderTopology K] in
private theorem permuted_family_equivalence {n k : ℕ} (A : RetainedFieldFamily C S₀ n k)
    (order : Equiv.Perm (Fin n)) :
    MixedDefinablyEquivalent C S₀ (familyAssignments A) (familyAssignments (A.permuteVF order)) := by
  letI := A.finiteTags
  let p : ∀ s, MixedVariables n A.tags s ≃ MixedVariables n A.tags s
    | .vf => order
    | .rv => Equiv.refl _
  exact mixed_reindex_equivalent p (familyAssignments A) A.definable

open scoped Classical in
private theorem selected_support_card {R : Type*} [Zero R] {n k : ℕ}
    (t : Fin (k+n) → R) (P : Finset (Fin (k+n))) (supp : ∀ i, t i ≠ 0 ↔ i ∈ P) :
    P.card ≤ k + (Finset.univ.filter fun j : Fin n => t ⟨k+j.val,by omega⟩ ≠ 0).card := by
  classical
  let J := Finset.univ.filter fun j : Fin n => t ⟨k+j.val,by omega⟩ ≠ 0
  let f (x : P) : Fin k ⊕ J :=
    if h : x.val.val < k then .inl ⟨x.val.val,h⟩
    else
      let j : Fin n := ⟨x.val.val-k,by have := x.val.isLt; omega⟩
      have eq : (⟨k+j.val,by omega⟩ : Fin (k+n)) = x.val := Fin.ext (by
        change k+(x.val.val-k) = x.val.val
        omega)
      .inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hz =>
        (supp x.val).mpr x.property (by exact eq ▸ hz)⟩⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply Fin.ext
    by_cases ha : a.val.val < k <;> by_cases hb : b.val.val < k <;> simp [f,ha,hb] at eq
    · exact eq
    · omega
  change P.card ≤ k + J.card
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- The degree bound in Definition 5.22 for every support of a standard
head contraction. The lifted run keeps the full leading-term fibers. -/
theorem StandardHeadOutput.piece_degree_le {n k : ℕ} {A : RetainedFieldFamily C S₀ n k}
    {order : Equiv.Perm (Fin n)} (B : StandardHeadOutput A order)
    (dim : MixedVFDimensionInvariant S₀)
    (rvDim : letI := rvOrderTopology O hO; MixedRVFiberDimensionInvariant C)
    (tame : letI := rvLinearOrder O hO; UnaryRVWeakOMinimal C)
    {ep : K} (ep_pos : 0 < ep) (small : O.valuation ep < 1)
    (P : Finset (Fin (k+n))) (nonempty : (B.pieces P).2.carrier.Nonempty) :
    (B.pieces P).1 ≤ vfDimension A.carrier + k := by
  classical
  have rv_eq : (C).rvMap = rv O := funext (canonicalStructure_rvMap O hO power)
  obtain ⟨f,keep⟩ := runLiftIso B.run rv_eq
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

/-- The terminal class of Definition 5.22 lies in the corresponding
degree filtration, with empty supports contributing zero. -/
theorem StandardHeadOutput.class_mem_degree_filtration {n k : ℕ}
    {A : RetainedFieldFamily C S₀ n k} {order : Equiv.Perm (Fin n)}
    (B : StandardHeadOutput A order)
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
