module

public import Section5.TaggedStandardContractions
public import Section5.HeadContractionLift
public import Section5.MixedGraphIsomorphisms
public import Section5.MixedFiniteFamilies
import all Section5.MixedFiniteFamilies

/-! Lifting a tagged head contraction (Definition 5.22 with foci depending
on the RV tags) reinstates the full leading-term fiber in its field
coordinate. The other field coordinates and the old RV tags are carried
through by a fixed-base definable bijection.

This is the tagged form of `HeadContractionLift`. The map
`TaggedHeadContractionData.liftPoint` replaces the head coordinate `x` by the
regularized coordinate of the tag-dependent preparation and records the
history of leading terms. It is relatively unary in the head coordinate and
fixes the old RV tags. Its image is `liftedCarrier`: the target family with
the head coordinate ranging over the full fiber of the last leading term.
`lifted` is this image as a family with the original head start. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder

universe z

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}
  {n k : ℕ} {A : RetainedFieldFamily M S (n+1) k}

omit [Field K] in
private theorem splitTaggedField (p : Fin (n+1) → K) : Fin.cons (p 0) (p ∘ Fin.succ) = p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

namespace TaggedHeadContractionData

variable (H : TaggedHeadContractionData A)

/-- The target family with the head coordinate ranging over the full fiber
of the last leading term. -/
@[expose] def liftedCarrier : Set (PreparationPoint O (Fin (n+1)) H.target.tags) :=
  {q | (q.1 ∘ Fin.succ,q.2) ∈ H.target.carrier ∧ rv O (q.1 0) = q.2 (.inl (lastIndex H.length))}

/-- Replace the head coordinate by its regularized coordinate and record
the history of leading terms. The preparation depends on the remaining
field tuple and on the old RV tags. -/
@[expose] def liftPoint (p : PreparationPoint O (Fin (n+1)) A.tags) :
    PreparationPoint O (Fin (n+1)) H.target.tags :=
  let T := H.preparation (p.1 ∘ Fin.succ) p.2
  let x := p.1 0
  (Fin.cons (T.map x).1 (p.1 ∘ Fin.succ),Sum.elim (encodeHistory O H.length (T.label x)) p.2)

theorem liftPoint_image : H.liftPoint '' A.carrier = H.liftedCarrier := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    let b := p.1 ∘ Fin.succ
    let T := H.preparation b p.2
    let x := p.1 0
    have lead := H.finalLead b p.2 (encodeHistory O H.length (T.label x))
    rw [decode_encode_history] at lead
    refine ⟨⟨x,?_,(decode_encode_history O H.length (T.label x)).symm⟩,?_⟩
    · change (Fin.cons x b,p.2) ∈ A.carrier
      rw [splitTaggedField]
      exact hp
    · change rv O (T.map x).1 = encodeHistory O H.length (T.label x) (lastIndex H.length)
      rw [← lead]
      exact T.leading x
  · rintro ⟨⟨x,hx,hlabel⟩,hlead⟩
    let b := q.1 ∘ Fin.succ
    let t := q.2 ∘ Sum.inr
    let T := H.preparation b t
    change T.label x = decodeHistory O H.length (q.2 ∘ Sum.inl) at hlabel
    let y := q.1 0 + T.offset (T.label x)
    have diff : y - T.offset (T.label x) = q.1 0 := add_sub_cancel_right _ _
    have lead : T.lead (T.label x) = q.2 (.inl (lastIndex H.length)) := by
      rw [hlabel]
      exact H.finalLead b t (q.2 ∘ Sum.inl)
    have same : T.label y = T.label x := T.constant_label (by rw [diff,hlead,lead])
    have hy : (Fin.cons y b,t) ∈ A.carrier := (H.constant b t y x same).2 hx
    refine ⟨(Fin.cons y b,t),hy,Prod.ext ?_ ?_⟩
    · change Fin.cons (y - T.offset (T.label y)) b = q.1
      rw [same,diff,splitTaggedField]
    · change Sum.elim (encodeHistory O H.length (T.label y)) t = q.2
      rw [same,hlabel,encode_decode_history]
      funext i
      cases i <;> rfl

theorem liftPoint_injective : Function.Injective H.liftPoint := by
  intro p q e
  let b := p.1 ∘ Fin.succ
  let b' := q.1 ∘ Fin.succ
  have sameTail : b = b' := funext (fun i => congrFun (congrArg Prod.fst e) i.succ)
  have sameTags : p.2 = q.2 := funext (fun i => congrFun (congrArg Prod.snd e) (.inr i))
  have sameHead : (H.preparation b p.2).map (p.1 0) = (H.preparation b p.2).map (q.1 0) := by
    have hv := congrFun (congrArg Prod.fst e) 0
    have hrv := congrArg (fun u => decodeHistory O H.length (u ∘ Sum.inl)) (congrArg Prod.snd e)
    change decodeHistory O H.length (encodeHistory O H.length ((H.preparation b p.2).label (p.1 0))) =
      decodeHistory O H.length (encodeHistory O H.length ((H.preparation b' q.2).label (q.1 0))) at hrv
    rw [decode_encode_history,decode_encode_history,← sameTail,← sameTags] at hrv
    refine Prod.ext ?_ hrv
    change ((H.preparation b p.2).map (p.1 0)).1 = ((H.preparation b' q.2).map (q.1 0)).1 at hv
    rwa [← sameTail,← sameTags] at hv
  have x := (H.preparation b p.2).map_injective sameHead
  exact Prod.ext (by rw [← splitTaggedField p.1,← splitTaggedField q.1]; exact congrArg₂ Fin.cons x sameTail)
    sameTags

theorem liftPoint_tail (p : PreparationPoint O (Fin (n+1)) A.tags) :
    (H.liftPoint p).1 ∘ Fin.succ = p.1 ∘ Fin.succ := rfl

theorem liftPoint_tags (p : PreparationPoint O (Fin (n+1)) A.tags) :
    (H.liftPoint p).2 ∘ Sum.inr = p.2 := rfl

theorem liftPoint_preserves_selected (p : PreparationPoint O (Fin (n+1)) A.tags) :
    (H.liftPoint p).2 ∘ H.target.select ∘ Fin.castSucc = p.2 ∘ A.select := by
  funext i
  simp only [Function.comp_apply,target,Fin.lastCases_castSucc,liftPoint,Sum.elim_inr]

theorem liftPoint_definable :
    DefinableRelation M S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) A.tags))
        (b : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) H.target.tags)) =>
        H.liftPoint (mixedTuple a) = mixedTuple b) := by
  let U := MixedVariables (n+1) A.tags
  let V := MixedVariables (n+1) H.target.tags
  let W := SumVariables U V
  let take : (s : TCsort) → TaggedHistoryGraphVariables n H.length A.tags s → W s
    | .vf => Sum.elim (fun j => if j = 0 then .inl 0 else .inr 0) (Sum.inl ∘ Fin.succ)
    | .rv => Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl
  have tail := SortedDefinableOver.iInter (fun i : Fin n =>
    SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) (Var := W) .vf (.inl i.succ) (.inr i.succ))
  let := A.finiteTags
  have tags := SortedDefinableOver.iInter (fun i : A.tags =>
    SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) (Var := W) .rv (.inl i) (.inr (.inr i)))
  unfold DefinableRelation
  convert (H.mapGraph.pullback_relabel take).inter (tail.inter tags) using 1
  ext w
  let p : PreparationPoint O (Fin (n+1)) A.tags := (w .vf ∘ Sum.inl,w .rv ∘ Sum.inl)
  let q : PreparationPoint O (Fin (n+1)) H.target.tags := (w .vf ∘ Sum.inr,w .rv ∘ Sum.inr)
  let T := H.preparation (p.1 ∘ Fin.succ) p.2
  simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  change H.liftPoint p = q ↔ T.map (p.1 0) = (q.1 0,decodeHistory O H.length (q.2 ∘ Sum.inl)) ∧
    (∀ i : Fin n, p.1 i.succ = q.1 i.succ) ∧ (∀ i : A.tags, p.2 i = q.2 (.inr i))
  constructor
  · intro eq
    rw [← eq]
    constructor
    · exact Prod.ext rfl (decode_encode_history O H.length (T.label (p.1 0))).symm
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨hh,ht,hr⟩
    have lead : encodeHistory O H.length (T.label (p.1 0)) = q.2 ∘ Sum.inl := by
      rw [show T.label (p.1 0) = decodeHistory O H.length (q.2 ∘ Sum.inl) from congrArg Prod.snd hh,
        encode_decode_history]
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ht j) i
      exact congrArg Prod.fst hh
    · funext i
      rcases i with j | j
      · exact congrFun lead j
      · exact hr j

theorem liftedCarrier_definable :
    SortedDefinableOver M S.carrier
      {b : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) H.target.tags) |
        mixedTuple b ∈ H.liftedCarrier} := by
  let := A.finiteTags
  have defImage := H.liftPoint_definable.image A.definable
  convert defImage using 1
  ext y
  change mixedTuple y ∈ H.liftedCarrier ↔ ∃ x : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) A.tags),
    mixedTuple x ∈ A.carrier ∧ H.liftPoint (mixedTuple x) = mixedTuple y
  rw [← H.liftPoint_image]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨x,rfl⟩ := mixedTuple_surjective p
    exact ⟨x,hp,he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨mixedTuple x,hx,he⟩

/-- The lifted family with the original head start: the old selected tags
keep their positions among the tags of the target. -/
@[expose] def lifted : RetainedFieldFamily M S (n+1) k where
  tags := H.target.tags
  finiteTags := H.target.finiteTags
  select := Sum.inr ∘ A.select
  carrier := H.liftedCarrier
  definable := H.liftedCarrier_definable
  finiteFibers b v := by
    apply (H.target.finiteFibers (b ∘ Fin.succ) (Fin.lastCases (rv O (b 0)) v)).subset
    rintro q ⟨⟨hq,hl⟩,hv⟩
    refine ⟨hq,?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply,H.target_select_last,Fin.lastCases_last]
      exact hl.symm
    · simp only [Function.comp_apply,H.target_select_castSucc,Fin.lastCases_castSucc]
      exact congrFun hv j

theorem lifted_verticalCarrier (x : K) (b : Fin n → K) (t : H.target.tags → RV0 O) :
    (x,b,t) ∈ H.lifted.verticalCarrier ↔ (b,t) ∈ H.target.carrier ∧ rv O x = t (.inl (lastIndex H.length)) :=
  Iff.rfl

/-- The lift as a fixed-base definable bijection onto the lifted family.
It fixes the remaining field coordinates and the old RV tags. -/
theorem exists_liftIso :
    ∃ f : MixedGraphIso M S
        {a : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) A.tags) | mixedTuple a ∈ A.carrier}
        {b : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) H.lifted.tags) |
          mixedTuple b ∈ H.lifted.carrier},
      ∀ a, mixedTuple (f.equiv a).val = H.liftPoint (mixedTuple a.val) := by
  let D := {a : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) A.tags) | mixedTuple a ∈ A.carrier}
  let take (a : D) := mixedAssignment (H.liftPoint (mixedTuple a.val)).1 (H.liftPoint (mixedTuple a.val)).2
  have fact (a : D) : mixedTuple (take a) = H.liftPoint (mixedTuple a.val) := by
    apply Prod.ext <;> rfl
  have inj : Function.Injective take := by
    intro a b eq
    apply Subtype.ext
    apply mixedTuple_injective
    apply H.liftPoint_injective
    rw [← fact,← fact,eq]
  have defG : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ D, take ⟨a,h⟩ = b) :=
    (H.liftPoint_definable.inter_left A.definable).congr (fun a b => by
      constructor
      · rintro ⟨eq,ha⟩
        exact ⟨ha,mixedTuple_injective ((fact ⟨a,ha⟩).trans eq)⟩
      · rintro ⟨ha,rfl⟩
        exact ⟨(fact ⟨a,ha⟩).symm,ha⟩)
  have range : Set.range take =
      {b : SortedAssignment (CanonicalSort O) (MixedVariables (n+1) H.lifted.tags) |
        mixedTuple b ∈ H.lifted.carrier} := by
    ext b
    change b ∈ Set.range take ↔ mixedTuple b ∈ H.liftedCarrier
    rw [← H.liftPoint_image]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨mixedTuple a.val,a.property,(fact a).symm⟩
    · rintro ⟨p,hp,eq⟩
      let a : D := ⟨mixedAssignment p.1 p.2,hp⟩
      exact ⟨a,mixedTuple_injective ((fact a).trans eq)⟩
  let C (T : Set (SortedAssignment (CanonicalSort O) (MixedVariables (n+1) H.lifted.tags))) :=
    ∃ f : MixedGraphIso M S D T, ∀ a, mixedTuple (f.equiv a).val = H.liftPoint (mixedTuple a.val)
  have hC : C (Set.range take) := ⟨MixedGraphIso.toRange take inj defG,fact⟩
  exact (show C _ from range ▸ hC)

end TaggedHeadContractionData

end GeneralizedEuler.Section5
