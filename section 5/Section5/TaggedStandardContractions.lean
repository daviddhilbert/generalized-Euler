module

public import Section5.TagRestrictedContractions
public import Section5.TranslationHeadContractions

/-! Definition 5.22 with tag-dependent foci.

In the manuscript a standard contraction is built from bijections `T_i`
that are relatively special in one field coordinate: on every fiber
`A_y ⊆ VF × RV^m` over the other field coordinates, `T_i` is a special
bijection. The foci of the centripetal transformations of a special
bijection are definable functions of all the RV coordinates of the fiber,
so they may depend on the retained RV tags.

`TaggedHeadContractionData` formalizes one such step. Its unary preparation
of the head coordinate may depend on the remaining field tuple and on the
retained RV tags, with the graph of the prepared map definable over the
fixed base `S`. The labels retain the whole history, the fiber condition is
constant on label fibers, and for each remaining field tuple only finitely
many offsets occur over all tag values. `TaggedHeadContractionRun` iterates
such steps. This is Definition 5.22 of the manuscript.

The earlier notion `HeadContractionData` is the special case of a
preparation that does not depend on the tags. `HeadContractionData.toTagged`
and `HeadContractionRun.toTagged` embed it, with the same target families,
so the terminal graded class of an ordinary run is the terminal graded class
of the corresponding tagged run. Restrictions to definable sets of retained
tags commute with tagged runs, so the class sum over a tag partition of
`TerminalTagPartitions` applies to their terminal families. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

section Sets

variable {K : Type z} [Field K] (O : ValuationSubring K) {n ℓ : ℕ} {I : Type}

local notation "Hist" => HistoryIndex ℓ
local notation "Prep" => UnaryPreparation O (PreparationLabels O (RV0 O) ℓ)
local notation "Domain" => Set (K × ((Fin n → K) × (I → RV0 O)))
local notation "Y" => CanonicalSort O

/-- Contract the first field coordinate by a preparation that depends on
the remaining field tuple and the retained RV tags. All old tags remain. -/
@[expose] def taggedContractedSet (P : (Fin n → K) → (I → RV0 O) → Prep) (A : Domain) :
    Set (PreparationPoint O (Fin n) (Hist ⊕ I)) :=
  {v | ∃ x, (x,v.1,v.2 ∘ Sum.inr) ∈ A ∧
    (P v.1 (v.2 ∘ Sum.inr)).label x = decodeHistory O ℓ (v.2 ∘ Sum.inl)}

/-- The old and new head coordinates, the remaining field tuple, the full
history and the retained RV tags. -/
abbrev TaggedHistoryGraphVariables (d ℓ : ℕ) (I : Type) : TCsort → Type
  | .vf => Fin 2 ⊕ Fin d
  | .rv => HistoryIndex ℓ ⊕ I

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}

/-- The label graph of a tag-dependent preparation is definable when its
prepared map is. -/
theorem tagged_history_graph_definable
    (P : (Fin n → K) → (I → RV0 O) → Prep)
    (defP : SortedDefinableOver M S.carrier {v : SortedAssignment Y (TaggedHistoryGraphVariables n ℓ I) |
      (P (v .vf ∘ Sum.inr) (v .rv ∘ Sum.inr)).map (v .vf (.inl 0)) =
        (v .vf (.inl 1),decodeHistory O ℓ (v .rv ∘ Sum.inl))}) :
    DefinableRelation M S.carrier (fun (a : SortedAssignment Y (VerticalVariables n I))
      (h : SortedAssignment Y (RVVariables Hist)) =>
        (P (a .vf ∘ Sum.inr) (a .rv)).label (a .vf (.inl ())) = decodeHistory O ℓ (h .rv)) := by
  let U := VerticalVariables n I
  let V := RVVariables Hist
  let W := SumVariables U V
  let T := SumVariables W (MixedVariables 1 Empty)
  let r : (s : TCsort) → TaggedHistoryGraphVariables n ℓ I s → T s
    | .vf => Sum.elim (fun j => if j = 0 then .inl (.inl (.inl ())) else .inr 0)
        (Sum.inl ∘ Sum.inl ∘ Sum.inr)
    | .rv => Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl)
  unfold DefinableRelation
  convert definable_project_mixed (defP.pullback_relabel r) using 1
  ext w
  let Q := P (w .vf ∘ Sum.inl ∘ Sum.inr) (w .rv ∘ Sum.inl)
  let x := w .vf (.inl (.inl ()))
  let h := decodeHistory O ℓ (w .rv ∘ Sum.inr)
  change Q.label x = h ↔ ∃ y : fieldAssignment 1 Y, Q.map x = (y .vf 0,h)
  exact ⟨fun e => ⟨fieldTupleAssignment (fun _ => (Q.map x).1),Prod.ext rfl e⟩,
    fun ⟨_,e⟩ => congrArg Prod.snd e⟩

theorem taggedContractedSet_definable
    (P : (Fin n → K) → (I → RV0 O) → Prep) (A : Domain)
    (defA : SortedDefinableOver M S.carrier
      {a : SortedAssignment Y (VerticalVariables n I) | (a .vf (.inl ()),a .vf ∘ Sum.inr,a .rv) ∈ A})
    (defH : DefinableRelation M S.carrier (fun (a : SortedAssignment Y (VerticalVariables n I))
      (v : SortedAssignment Y (RVVariables Hist)) =>
      (P (a .vf ∘ Sum.inr) (a .rv)).label (a .vf (.inl ())) = decodeHistory O ℓ (v .rv))) :
    SortedDefinableOver M S.carrier
      {v : SortedAssignment Y (MixedVariables n (Hist ⊕ I)) | mixedTuple v ∈ taggedContractedSet O P A} := by
  let W := MixedVariables n (Hist ⊕ I)
  let T := SumVariables W (MixedVariables 1 Empty)
  let take : (s : TCsort) → VerticalVariables n I s → T s
    | .vf => Sum.elim (fun _ => .inr 0) Sum.inl
    | .rv => Sum.inl ∘ Sum.inr
  let lab : (s : TCsort) → RVVariables Hist s → T s
    | .vf => PEmpty.elim
    | .rv => Sum.inl ∘ Sum.inl
  let rename (s : TCsort) : SumVariables (VerticalVariables n I) (RVVariables Hist) s → T s :=
    Sum.elim (take s) (lab s)
  unfold DefinableRelation at defH
  have raw := definable_project_mixed ((defA.pullback_relabel take).inter (defH.pullback_relabel rename))
  convert raw using 1
  ext v
  let b := v .vf
  let a := v .rv ∘ Sum.inr
  let h := decodeHistory O ℓ (v .rv ∘ Sum.inl)
  change (∃ x, (x,b,a) ∈ A ∧ (P b a).label x = h) ↔
    ∃ x : fieldAssignment 1 Y, (x .vf 0,b,a) ∈ A ∧ (P b a).label (x .vf 0) = h
  exact ⟨fun ⟨x,hx,e⟩ => ⟨fieldTupleAssignment (fun _ => x),hx,e⟩,fun ⟨x,hx,e⟩ => ⟨x .vf 0,hx,e⟩⟩

/-- Finitely many offsets over all tag values give finite fibers over the
retained selected tuple and the new leading term. -/
theorem taggedContractedSet_selected_finite {k : ℕ}
    (P : (Fin n → K) → (I → RV0 O) → Prep) (A : Domain)
    (select : Fin k → I) (last : Hist)
    (lead : ∀ b t h, (P b t).lead (decodeHistory O ℓ h) = h last)
    (finiteOffsets : ∀ b, {o | ∃ t h, (P b t).offset h = o}.Finite)
    (finite : ∀ x b (r : Fin k → RV0 O), {t : I → RV0 O | (x,b,t) ∈ A ∧ t ∘ select = r}.Finite)
    (constant : ∀ b t x y, (P b t).label x = (P b t).label y → ((x,b,t) ∈ A ↔ (y,b,t) ∈ A)) :
    ∀ b (u : RV0 O) (r : Fin k → RV0 O),
      {t : Hist ⊕ I → RV0 O | (b,t) ∈ taggedContractedSet O P A ∧
        t (.inl last) = u ∧ t ∘ Sum.inr ∘ select = r}.Finite := by
  intro b u r
  obtain ⟨y,ry⟩ := rv_surjective O u
  let points := (y + ·) '' {o | ∃ t h, (P b t).offset h = o}
  let F (z : K) := {s : I → RV0 O | (z,b,s) ∈ A ∧ s ∘ select = r}
  have pairs : (⋃ z ∈ points, (fun s => (z,s)) '' F z).Finite :=
    ((finiteOffsets b).image _).biUnion (fun z _ => (finite z b r).image _)
  let rebuild (p : K × (I → RV0 O)) : Hist ⊕ I → RV0 O :=
    Sum.elim (encodeHistory O ℓ ((P b p.2).label p.1)) p.2
  apply (pairs.image rebuild).subset
  rintro t ⟨⟨x,hx,hl⟩,hu,hr⟩
  let s := t ∘ Sum.inr
  let Q := P b s
  let h := decodeHistory O ℓ (t ∘ Sum.inl)
  let z := y + Q.offset h
  have lz : Q.label z = Q.label x := by
    refine (Q.label_eq_iff (x := x) (y := z)).2 ?_
    change rv O (y + Q.offset h - Q.offset (Q.label x)) = Q.lead (Q.label x)
    rw [hl,add_sub_cancel_right,ry,lead b s,← hu]
    rfl
  have mz : (z,b,s) ∈ A := (constant b s z x lz).2 hx
  refine ⟨(z,s),Set.mem_iUnion₂.2 ⟨z,⟨Q.offset h,⟨s,h,rfl⟩,rfl⟩,s,⟨mz,hr⟩,rfl⟩,?_⟩
  funext i
  rcases i with i | i
  · change encodeHistory O ℓ (Q.label z) i = t (.inl i)
    rw [lz,hl,encode_decode_history]
    rfl
  · rfl

end Sets

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M} {n k : ℕ}

/-- One step of a standard contraction in the sense of Definition 5.22.
The unary preparation of the head coordinate is a special bijection whose
foci may depend on the remaining field tuple and on the retained RV tags.
The graph of the prepared map is definable over the fixed base, the fiber
condition depends only on the label, and over each remaining field tuple
only finitely many offsets occur. The last history entry is the leading
term of the contracted coordinate. -/
structure TaggedHeadContractionData (A : RetainedFieldFamily M S (n+1) k) where
  length : ℕ
  preparation : (Fin n → K) → (A.tags → RV0 O) → UnaryPreparation O (PreparationLabels O (RV0 O) length)
  mapGraph : SortedDefinableOver M S.carrier
    {a : SortedAssignment (CanonicalSort O) (TaggedHistoryGraphVariables n length A.tags) |
      (preparation (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr)).map (a .vf (.inl 0)) =
        (a .vf (.inl 1),decodeHistory O length (a .rv ∘ Sum.inl))}
  constant : ∀ b t x y, (preparation b t).label x = (preparation b t).label y →
    ((x,b,t) ∈ A.verticalCarrier ↔ (y,b,t) ∈ A.verticalCarrier)
  finiteOffsets : ∀ b, {o | ∃ t h, (preparation b t).offset h = o}.Finite
  finalLead : ∀ b t q, (preparation b t).lead (decodeHistory O length q) = q (lastIndex length)

namespace TaggedHeadContractionData

variable {A : RetainedFieldFamily M S (n+1) k} (H : TaggedHeadContractionData A)

theorem historyGraph :
    DefinableRelation M S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (VerticalVariables n A.tags))
        (h : SortedAssignment (CanonicalSort O) (RVVariables (HistoryIndex H.length))) =>
          (H.preparation (a .vf ∘ Sum.inr) (a .rv)).label (a .vf (.inl ())) =
            decodeHistory O H.length (h .rv)) :=
  tagged_history_graph_definable O H.preparation H.mapGraph

theorem target_finite (b : Fin n → K) (v : Fin (k+1) → RV0 O) :
    {t : HistoryIndex H.length ⊕ A.tags → RV0 O |
      (b,t) ∈ taggedContractedSet O H.preparation A.verticalCarrier ∧
      t ∘ Fin.lastCases (.inl (lastIndex H.length)) (Sum.inr ∘ A.select) = v}.Finite := by
  have f := taggedContractedSet_selected_finite O H.preparation A.verticalCarrier A.select
    (lastIndex H.length) H.finalLead H.finiteOffsets (fun x b => A.finiteFibers (Fin.cons x b)) H.constant
    b (v (Fin.last k)) (v ∘ Fin.castSucc)
  apply f.subset
  rintro t ⟨ht,eq⟩
  refine ⟨ht,?_,?_⟩
  · have he := congrFun eq (Fin.last k)
    simpa only [Function.comp_apply,Fin.lastCases_last] using he
  · funext i
    have he := congrFun eq (Fin.castSucc i)
    simpa only [Function.comp_apply,Fin.lastCases_castSucc] using he

/-- The family after the step. The old head start occupies its original
positions and the leading term of the contracted coordinate is the final
selected label. -/
@[expose] def target : RetainedFieldFamily M S n (k+1) where
  tags := HistoryIndex H.length ⊕ A.tags
  finiteTags := by
    let := A.finiteTags
    infer_instance
  select := Fin.lastCases (.inl (lastIndex H.length)) (Sum.inr ∘ A.select)
  carrier := taggedContractedSet O H.preparation A.verticalCarrier
  definable := taggedContractedSet_definable O H.preparation A.verticalCarrier
    A.verticalCarrier_definable H.historyGraph
  finiteFibers := H.target_finite

theorem target_mem (b : Fin n → K) (t : HistoryIndex H.length ⊕ A.tags → RV0 O) :
    (b,t) ∈ H.target.carrier ↔ ∃ x, (x,b,t ∘ Sum.inr) ∈ A.verticalCarrier ∧
      (H.preparation b (t ∘ Sum.inr)).label x = decodeHistory O H.length (t ∘ Sum.inl) := Iff.rfl

theorem target_select_last : H.target.select (Fin.last k) = .inl (lastIndex H.length) := by
  change Fin.lastCases (motive := fun _ => HistoryIndex H.length ⊕ A.tags)
    (.inl (lastIndex H.length)) (Sum.inr ∘ A.select) (Fin.last k) = _
  exact Fin.lastCases_last

theorem target_select_castSucc (i : Fin k) : H.target.select (Fin.castSucc i) = .inr (A.select i) := by
  change Fin.lastCases (motive := fun _ => HistoryIndex H.length ⊕ A.tags)
    (.inl (lastIndex H.length)) (Sum.inr ∘ A.select) (Fin.castSucc i) = _
  exact Fin.lastCases_castSucc i

variable (D : Set (A.tags → RV0 O)) (defD : isRVSet M S D)

/-- A restriction to a definable set of retained tags keeps the step. -/
@[expose] def restrictTags : TaggedHeadContractionData (A.restrictTags D defD) where
  length := H.length
  preparation := H.preparation
  mapGraph := H.mapGraph
  constant b t x y e := and_congr_left' (H.constant b t x y e)
  finiteOffsets := H.finiteOffsets
  finalLead := H.finalLead

theorem restrictTags_target :
    (H.restrictTags D defD).target =
      H.target.restrictTags {q | q ∘ Sum.inr ∈ D} (isRVSet_precomp Sum.inr defD) := by
  have carrier : (H.restrictTags D defD).target.carrier =
      (H.target.restrictTags {q | q ∘ Sum.inr ∈ D} (isRVSet_precomp Sum.inr defD)).carrier := by
    ext x
    change (∃ a, ((a,x.1,x.2 ∘ Sum.inr) ∈ A.verticalCarrier ∧ x.2 ∘ Sum.inr ∈ D) ∧
      (H.preparation x.1 (x.2 ∘ Sum.inr)).label a = decodeHistory O H.length (x.2 ∘ Sum.inl)) ↔
      ((∃ a, (a,x.1,x.2 ∘ Sum.inr) ∈ A.verticalCarrier ∧
      (H.preparation x.1 (x.2 ∘ Sum.inr)).label a = decodeHistory O H.length (x.2 ∘ Sum.inl)) ∧
        x.2 ∘ Sum.inr ∈ D)
    exact ⟨fun ⟨a,⟨ha,h⟩,eq⟩ => ⟨⟨a,ha,eq⟩,h⟩,fun ⟨⟨a,ha,eq⟩,h⟩ => ⟨a,⟨ha,h⟩,eq⟩⟩
  unfold TaggedHeadContractionData.target RetainedFieldFamily.restrictTags at carrier ⊢
  congr

end TaggedHeadContractionData

/-- Every head contraction with a tag-independent preparation is a tagged
head contraction with the same target family. -/
@[expose] def HeadContractionData.toTagged {A : RetainedFieldFamily M S (n+1) k}
    (H : HeadContractionData A) : TaggedHeadContractionData A where
  length := H.length
  preparation b _ := H.preparation b
  mapGraph := by
    let take : (s : TCsort) → HistoryGraphVariables n H.length s →
        TaggedHistoryGraphVariables n H.length A.tags s
      | .vf => id
      | .rv => Sum.inl
    exact H.mapGraph.pullback_relabel take
  constant b _ x y e := H.constant b x y _ e
  finiteOffsets b := (H.finiteOffsets b).subset (by
    rintro _ ⟨_,h,rfl⟩
    exact ⟨h,rfl⟩)
  finalLead b _ q := H.finalLead b q

theorem HeadContractionData.toTagged_target {A : RetainedFieldFamily M S (n+1) k}
    (H : HeadContractionData A) : H.toTagged.target = H.target := rfl

/-- A standard contraction in the sense of Definition 5.22: a sequence of
tagged head contractions ending with no field coordinates. The terminal
family retains every original selected RV coordinate and one leading term
for each contracted field coordinate. -/
inductive TaggedHeadContractionRun : {n k l : ℕ} →
    RetainedFieldFamily M S n k → RetainedFieldFamily M S 0 l → Prop
  | done {k : ℕ} (A : RetainedFieldFamily M S 0 k) : TaggedHeadContractionRun A A
  | next {n k l : ℕ} {A : RetainedFieldFamily M S (n+1) k} {B : RetainedFieldFamily M S 0 l}
    (H : TaggedHeadContractionData A) (tail : TaggedHeadContractionRun H.target B) :
    TaggedHeadContractionRun A B

/-- Ordinary runs are the tagged runs whose preparations do not depend on
the tags. -/
theorem HeadContractionRun.toTagged {A : RetainedFieldFamily M S n k} {l : ℕ}
    {B : RetainedFieldFamily M S 0 l} (run : HeadContractionRun A B) :
    TaggedHeadContractionRun A B := by
  induction run with
  | done A => exact .done A
  | next H _ ih => exact .next H.toTagged ih

namespace TaggedHeadContractionRun

theorem selected_count {A : RetainedFieldFamily M S n k} {l : ℕ} {B : RetainedFieldFamily M S 0 l}
    (r : TaggedHeadContractionRun A B) : l = k+n := by
  induction r with
  | done => simp
  | next _ _ ih => omega

/-- Restricting the retained tags commutes with every step of a tagged run.
Every terminal point comes from a point of the original family with the
same old tags. -/
theorem restrictRuns_with_source {A : RetainedFieldFamily M S n k} {l : ℕ}
    {B : RetainedFieldFamily M S 0 l} (run : TaggedHeadContractionRun A B) :
    ∃ old : A.tags → B.tags,
    (∀ t : B.tags → RV0 O, (Fin.elim0,t) ∈ B.carrier → ∃ b, (b,t ∘ old) ∈ A.carrier) ∧
    ∀ (D : Set (A.tags → RV0 O)) (defD : isRVSet M S D),
      TaggedHeadContractionRun (A.restrictTags D defD)
        (B.restrictTags {t | t ∘ old ∈ D} (isRVSet_precomp old defD)) := by
  induction run with
  | done A =>
    refine ⟨id,fun t ht => ⟨Fin.elim0,ht⟩,?_⟩
    intro D defD
    exact .done _
  | next H tail ih =>
    obtain ⟨old,source,all⟩ := ih
    refine ⟨old ∘ Sum.inr,?_,?_⟩
    · intro t ht
      obtain ⟨b,hb⟩ := source t ht
      obtain ⟨x,hx,_⟩ := hb
      exact ⟨Fin.cons x b,hx⟩
    · intro D defD
      refine .next (H.restrictTags D defD) ?_
      rw [H.restrictTags_target]
      exact all _ _

end TaggedHeadContractionRun

section Translation

variable [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S₀ : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The map graph of a translation by a fixed-base definable function of the
remaining field tuple and the RV tags, followed by regularization. -/
theorem tagged_translated_mapGraph_definable {I : Type}
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (c : (Fin n → K) → (I → RV0 O) → K)
    (defC : DefinableRelation 𝓜 S₀.carrier (fun (a : SortedAssignment Z (MixedVariables n I))
      (b : fieldAssignment 1 Z) => c (a .vf) (a .rv) = b .vf 0)) :
    SortedDefinableOver 𝓜 S₀.carrier {a : SortedAssignment Z (TaggedHistoryGraphVariables n 0 I) |
      (UnaryPreparation.translated O (c (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr))).map (a .vf (.inl 0)) =
        (a .vf (.inl 1),decodeHistory O 0 (a .rv ∘ Sum.inl))} := by
  let U := TaggedHistoryGraphVariables n 0 I
  let V := MixedVariables 1 Empty
  let W := SumVariables U V
  let take : (s : TCsort) → SumVariables (MixedVariables n I) V s → W s
    | .vf => Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
    | .rv => Sum.elim (Sum.inl ∘ Sum.inr) Empty.elim
  let source : SortedTerm L E (WithBase S₀.carrier W) .vf := .var (.inr (.inl (.inl 0)))
  let target : SortedTerm L E (WithBase S₀.carrier W) .vf := .var (.inr (.inl (.inl 1)))
  let center : SortedTerm L E (WithBase S₀.carrier W) .vf := .var (.inr (.inr 0))
  have difference := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S₀.carrier) (Var := W)
    .vf (.inl (.inl 1)) (subVF F source center)
  have lead := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S₀.carrier) (Var := W)
    .rv (.inl (.inl ())) (rvOfVF target)
  unfold DefinableRelation at defC
  convert definable_project_mixed ((defC.pullback_relabel take).inter (difference.inter lead)) using 1
  ext a
  have sub (u : SortedAssignment Z V) : (subVF F source center).realize 𝓜 (fun s => Sum.elim Subtype.val
      (appendAssignments a u s)) = a .vf (.inl 0) - u .vf 0 := by
    rw [eval_subVF O hO power F minusOne hm hF]
    rfl
  have leading (u : SortedAssignment Z V) : (rvOfVF target).realize 𝓜 (fun s => Sum.elim Subtype.val
      (appendAssignments a u s)) = rv O (a .vf (.inl 1)) := eval_rvOfVF O hO power _ _
  change (_ = _) ↔ ∃ u : SortedAssignment Z V, c (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr) = u .vf 0 ∧
    a .vf (.inl 1) = (subVF F source center).realize 𝓜 (fun s => Sum.elim Subtype.val (appendAssignments a u s)) ∧
    a .rv (.inl ()) = (rvOfVF target).realize 𝓜 (fun s => Sum.elim Subtype.val (appendAssignments a u s))
  simp only [sub,leading]
  change (((a .vf (.inl 0))-c (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr)),
      ULift.up (rv O (a .vf (.inl 0)-c (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr)))) =
      (a .vf (.inl 1),ULift.up (a .rv (.inl ()))) ↔
    ∃ u : SortedAssignment Z V, c (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr) = u .vf 0 ∧
      a .vf (.inl 1) = a .vf (.inl 0)-u .vf 0 ∧ a .rv (.inl ()) = rv O (a .vf (.inl 1))
  constructor
  · intro eq
    obtain ⟨a₁,a₂⟩ := Prod.mk.inj eq
    refine ⟨fieldTupleAssignment (fun _ => c (a .vf ∘ Sum.inr) (a .rv ∘ Sum.inr)),rfl,a₁.symm,?_⟩
    exact (congrArg ULift.down a₂).symm.trans (congrArg (rv O) a₁)
  · rintro ⟨u,hc,hx,hv⟩
    apply Prod.ext
    · rw [hc,hx]
    · rw [hc,← hx,hv]

/-- A centripetal translation of the head coordinate by a fixed-base
definable function of the remaining field tuple and the RV tags, followed by
regularization. The fiber condition must depend only on the new leading
term, and each remaining field tuple has finitely many centers. -/
@[expose] def TaggedHeadContractionData.ofTranslation
    (A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S₀ (n+1) k)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (c : (Fin n → K) → (A.tags → RV0 O) → K)
    (defC : DefinableRelation 𝓜 S₀.carrier (fun (a : SortedAssignment Z (MixedVariables n A.tags))
      (b : fieldAssignment 1 Z) => c (a .vf) (a .rv) = b .vf 0))
    (finite : ∀ b, (Set.range (c b)).Finite)
    (stable : ∀ b t x y, rv O (x - c b t) = rv O (y - c b t) →
      ((x,b,t) ∈ A.verticalCarrier ↔ (y,b,t) ∈ A.verticalCarrier)) :
    TaggedHeadContractionData A where
  length := 0
  preparation b t := UnaryPreparation.translated O (c b t)
  mapGraph := tagged_translated_mapGraph_definable hO power S₀ F minusOne hm hF c defC
  constant b t x y h := stable b t x y (congrArg ULift.down h)
  finiteOffsets b := (finite b).subset (by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩)
  finalLead _ _ _ := rfl

theorem TaggedHeadContractionData.ofTranslation_target_mem
    (A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S₀ (n+1) k)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (c : (Fin n → K) → (A.tags → RV0 O) → K)
    (defC : DefinableRelation 𝓜 S₀.carrier (fun (a : SortedAssignment Z (MixedVariables n A.tags))
      (b : fieldAssignment 1 Z) => c (a .vf) (a .rv) = b .vf 0))
    (finite : ∀ b, (Set.range (c b)).Finite)
    (stable : ∀ b t x y, rv O (x - c b t) = rv O (y - c b t) →
      ((x,b,t) ∈ A.verticalCarrier ↔ (y,b,t) ∈ A.verticalCarrier))
    (b : Fin n → K) (t : Unit ⊕ A.tags → RV0 O) :
    (b,t) ∈ (TaggedHeadContractionData.ofTranslation hO power S₀ A F minusOne hm hF c defC finite stable).target.carrier ↔
      ∃ x, (x,b,t ∘ Sum.inr) ∈ A.verticalCarrier ∧ rv O (x - c b (t ∘ Sum.inr)) = t (.inl ()) := by
  change (∃ x, (x,b,t ∘ Sum.inr) ∈ A.verticalCarrier ∧
    ULift.up (rv O (x - c b (t ∘ Sum.inr))) = ULift.up (t (.inl ()))) ↔ _
  exact exists_congr fun x => and_congr_right fun _ => ⟨fun h => congrArg ULift.down h,fun h => congrArg ULift.up h⟩

end Translation

end GeneralizedEuler.Section5
