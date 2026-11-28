module

public import Section5.TwoCellDefinition
public import Section5.PositionedAnnotationsFromHeads
public import Section5.PositioningChartHypotheses
public import Section5.PositioningLeafLabelFunctions
public import Section5.PositioningLeafSemantics
public import Section5.RecordedFieldLabels
public import Section5.FieldOrderIsomorphisms
import all Section3.AffineSlopes

/-! Lemma 5.20. Record the leading terms of both field coordinates,
position the second coordinate over the first with the recorded head
history, and record a leaf label chosen uniformly over the original base.
The resulting definable RV label map on the original set fixes the field
coordinates, retains every old RV coordinate, and every fiber is a 2-cell
in the sense of Definition 5.19. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder
  FirstOrder.Language

universe z

section Leaves

variable {K : Type z} [Field K] (O : ValuationSubring K) {P : TCsort → Type}

local notation "Z" => CanonicalSort O
local notation "U" => MixedVariables 1 Empty

/-- The first-order leaf tests also record the shape of the leaf itself:
it is empty, a point, or an open disc on which the positioning map is
constant or rv-affine onto an open disc. -/
theorem positioningLeafValid.cellShape
    {D : Set (SortedAssignment Z (SumVariables P U))}
    {G : Set (SortedAssignment Z (SumVariables (SumVariables P U) U))}
    {p : SortedAssignment Z P} (h : positioningLeafValid O D G p)
    (A : Set K) (f : K → K)
    (dom : ∀ x : fieldAssignment 1 Z, appendAssignments p x ∈ D ↔ x .vf 0 ∈ A)
    (graph : ∀ x y : fieldAssignment 1 Z, x .vf 0 ∈ A →
      (appendAssignments (appendAssignments p x) y ∈ G ↔ f (x .vf 0) = y .vf 0)) :
    A = ∅ ∨ (∃ a, A = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ A = openDisc O c r ∧
      ((∀ x ∈ A, ∀ y ∈ A, f x = f y) ∨
        ∃ (b : K) (s : O.ValueGroup) (u : RV O), s ≠ 0 ∧ f '' A = openDisc O b s ∧ RVAffineOn O A f u) := by
  let a (x : K) : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => x)
  have defined (x : K) (hx : x ∈ A) : appendAssignments (appendAssignments p (a x)) (a (f x)) ∈ G :=
    (graph (a x) (a (f x)) hx).2 rfl
  rcases h with empty | point | ⟨⟨x,r,hr,ball⟩,part⟩
  · exact Or.inl (Set.eq_empty_of_forall_notMem (fun x hx => empty (a x) ((dom (a x)).2 hx)))
  · obtain ⟨x,point⟩ := point
    refine Or.inr (Or.inl ⟨x,Set.ext fun y => ?_⟩)
    exact (dom (a y)).symm.trans (point (a y))
  · have disc : A = openDisc O x r := Set.ext fun z => (dom (a z)).symm.trans (ball (a z))
    refine Or.inr (Or.inr ⟨x,r,hr,disc,?_⟩)
    rcases part with constant | ⟨⟨y,s,hs,img⟩,u,un,aff⟩
    · apply Or.inl
      intro x hx y hy
      have same := constant (a x) (a (f x)) (a y) (a (f y))
        ((dom (a x)).2 hx) ((dom (a y)).2 hy) (defined x hx) (defined y hy)
      exact congrFun (congrFun same .vf) 0
    · obtain ⟨w,hw⟩ := WithZero.ne_zero_iff_exists.mp un
      refine Or.inr ⟨y,s,w,hs,?_,?_⟩
      · ext z
        refine Iff.trans ?_ (img (a z))
        constructor
        · rintro ⟨x,hx,e⟩
          exact ⟨a x,(graph (a x) (a z) hx).2 e,(dom (a x)).2 hx⟩
        · rintro ⟨x,hg,hd⟩
          exact ⟨x .vf 0,(dom x).1 hd,(graph x (a z) ((dom x).1 hd)).1 hg⟩
      · intro x hx y hy
        have slope := aff (a x) (a (f x)) (a y) (a (f y))
          ⟨defined x hx,(dom (a x)).2 hx⟩ ⟨defined y hy,(dom (a y)).2 hy⟩
        exact (congrArg (· * rv O (x-y)) hw).symm ▸ slope

end Leaves

section Cells

variable {K : Type z} [Field K] (O : ValuationSubring K)

theorem positionedCell_fst_image (D : Set K) (f : K → K) (t : RV0 O) :
    Prod.fst '' positionedCell O D f t = D := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hx
    obtain ⟨z,hz⟩ := rv_surjective O t
    refine ⟨(x,z + f x),⟨hx,?_⟩,rfl⟩
    change rv O (z + f x - f x) = t
    rw [add_sub_cancel_right,hz]

/-- A positioned cell in a single RV-polydisc over a point or an open
disc, with constant or rv-affine positioning map onto an open disc, is a
2-cell. This is the case analysis at the end of the proof of Lemma 5.20. -/
theorem positionedCell_isTwoCell {D : Set K} {f : K → K} {t : RV0 O}
    (poly : ∃ s₁ s₂ : RV0 O, positionedCell O D f t ⊆ (rv O ⁻¹' {s₁}) ×ˢ (rv O ⁻¹' {s₂}))
    (shape : (∃ a, D = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ D = openDisc O c r ∧
      ((∀ x ∈ D, ∀ y ∈ D, f x = f y) ∨
        ∃ (b : K) (s : O.ValueGroup) (u : RV O), s ≠ 0 ∧ f '' D = openDisc O b s ∧ RVAffineOn O D f u)) :
    IsTwoCell O (positionedCell O D f t) f t ∧
      ((∀ x ∈ D, ∀ y ∈ D, f x = f y) ∨ ∃ u : RV O, RVAffineOn O D f u) := by
  have proj := positionedCell_fst_image O D f t
  have vert (a : K) (ha : a ∈ D) :
      verticalFiber (positionedCell O D f t) a = {y | rv O (y - f a) = t} := by
    ext y
    exact ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩
  obtain ⟨s₁,s₂,sub⟩ := poly
  have inRV : D ⊆ rv O ⁻¹' {s₁} := by
    intro x hx
    obtain ⟨z,hz⟩ := rv_surjective O t
    have m : (x,z + f x) ∈ positionedCell O D f t := ⟨hx,by
      change rv O (z + f x - f x) = t
      rw [add_sub_cancel_right,hz]⟩
    exact (sub m).1
  have positioned : ∀ a ∈ Prod.fst '' positionedCell O D f t,
      verticalFiber (positionedCell O D f t) a = {y | rv O (y - f a) = t} := by
    rw [proj]
    exact vert
  rcases shape with ⟨a,point⟩ | ⟨c,r,hr,disc,constant | ⟨b,s,u,hs,image,affine⟩⟩
  · have const : ∀ x ∈ D, ∀ y ∈ D, f x = f y := by
      intro x hx y hy
      rw [point] at hx hy
      rw [Set.mem_singleton_iff.1 hx,Set.mem_singleton_iff.1 hy]
    refine ⟨⟨⟨s₁,s₂,sub⟩,?_,positioned,?_⟩,Or.inl const⟩
    · rw [proj]
      exact Or.inl ⟨a,point⟩
    · rw [proj]
      exact Or.inl const
  · refine ⟨⟨⟨s₁,s₂,sub⟩,?_,positioned,?_⟩,Or.inl constant⟩
    · rw [proj]
      exact Or.inr ⟨c,r,s₁,hr,disc,inRV⟩
    · rw [proj]
      exact Or.inl constant
  · subst disc
    obtain ⟨g,dtd⟩ := rvAffine_discToDisc O hr affine image
    refine ⟨⟨⟨s₁,s₂,sub⟩,?_,positioned,?_⟩,Or.inr ⟨u,affine⟩⟩
    · rw [proj]
      exact Or.inr ⟨c,r,s₁,hr,rfl,inRV⟩
    rw [proj]
    rcases classify_affine_positioned_disc O c b r s hr hs t u affine dtd with
      ⟨large,ht,_⟩ | ⟨opp,cont,_,trans⟩
    · refine Or.inr (Or.inl ⟨ht,dtd.1.injOn,⟨g,?_⟩,Or.inr ⟨b,s,hs,image,large⟩⟩)
      rw [image]
      exact dtd
    · refine Or.inr (Or.inr ⟨c,b,r,s,g,u,oppositeParadigm O t u,t,hr,hs,proj,?_,dtd,affine,?_⟩)
      · ext y
        constructor
        · rintro ⟨p,hp,rfl⟩
          exact cont p hp
        · intro hy
          obtain ⟨z,hz⟩ := rv_surjective O (oppositeParadigm O t u)
          have m : (z,y) ∈ (rv O ⁻¹' {oppositeParadigm O t u}) ×ˢ openDisc O b s := ⟨hz,hy⟩
          rw [← trans] at m
          obtain ⟨p,hp,e⟩ := m
          exact ⟨p,hp,congrArg Prod.snd e⟩
      · intro a ha
        refine ⟨vert a ha,?_⟩
        rw [← affine_preimage_fiber_openDisc O ha affine opp]
        ext x
        exact ⟨fun ⟨hx,h⟩ => ⟨hx,h.2⟩,fun ⟨hx,h⟩ => ⟨hx,⟨ha,h⟩⟩⟩

end Cells

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
local notation "U" => MixedVariables 1 Empty

namespace RetainedFieldFamily

variable {S}
variable (A : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S 2 k)

/-- The leading terms of the two field coordinates. -/
@[expose] def leadCode (a : SortedAssignment Z (MixedVariables 2 A.tags)) : Fin 2 → RV0 O :=
  fun i => rv O (a .vf i)

theorem leadCode_graph :
    DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (MixedVariables 2 A.tags))
      (r : SortedAssignment Z (RVVariables (Fin 2))) => A.leadCode a = r .rv) := by
  let W := SumVariables (MixedVariables 2 A.tags) (RVVariables (Fin 2))
  let T := WithBase S.carrier W
  have each := SortedDefinableOver.iInter (fun i : Fin 2 => SortedDefinableOver.coordinate_eq_term
    (M := 𝓜) (A := S.carrier) (Var := W) .rv (.inr i)
    (rvOfVF (.var (.inr (.inl i)) : SortedTerm L E T .vf)))
  unfold DefinableRelation
  convert each using 1
  ext z
  rw [Set.mem_iInter]
  constructor
  · intro h i
    have h' : A.leadCode (fun s => z s ∘ Sum.inl) = (fun s => z s ∘ Sum.inr) .rv := h
    change z .rv (.inr i) = SortedTerm.realize 𝓜 (fun s => Sum.elim Subtype.val (z s))
      (rvOfVF (.var (.inr (.inl i)) : SortedTerm L E T .vf))
    rw [eval_rvOfVF O hO power]
    exact (congrFun h' i).symm
  · intro h
    funext i
    have e : z .rv (.inr i) = SortedTerm.realize 𝓜 (fun s => Sum.elim Subtype.val (z s))
        (rvOfVF (.var (.inr (.inl i)) : SortedTerm L E T .vf)) := h i
    rw [eval_rvOfVF O hO power] at e
    exact e.symm

variable {c : ℕ} (enum : Fin c ≃ A.tags)

/-- The selection of all old tags followed by the two new leading terms. -/
@[expose] def leadSelect : Fin (c+2) → Fin 2 ⊕ A.tags := Fin.append (Sum.inr ∘ enum) Sum.inl

theorem leadSelect_castAdd (i : Fin c) : A.leadSelect enum (Fin.castAdd 2 i) = .inr (enum i) :=
  Fin.append_left _ _ i

theorem leadSelect_natAdd (i : Fin 2) : A.leadSelect enum (Fin.natAdd c i) = .inl i :=
  Fin.append_right _ _ i

theorem leadSelect_surjective : Function.Surjective (A.leadSelect enum) := by
  rintro (i | j)
  · exact ⟨Fin.natAdd c i,A.leadSelect_natAdd enum i⟩
  · exact ⟨Fin.castAdd 2 (enum.symm j),(A.leadSelect_castAdd enum _).trans (by rw [enum.apply_symm_apply])⟩

/-- Record both leading terms and select every tag. All original RV
coordinates are thereby retained by any later annotation that keeps the
selected labels. -/
@[expose] def leadRecorded : RetainedFieldFamily 𝓜 S 2 (c+2) :=
  { A.withRecordedLabels A.leadCode A.leadCode_graph with
    select := A.leadSelect enum
    finiteFibers := by
      intro b v
      apply Set.Subsingleton.finite
      rintro q ⟨_,hq⟩ q' ⟨_,hq'⟩
      funext j
      obtain ⟨i,rfl⟩ := A.leadSelect_surjective enum j
      exact (congrFun hq i).trans (congrFun hq' i).symm }

theorem leadRecorded_carrier :
    (A.leadRecorded enum).carrier = (A.withRecordedLabels A.leadCode A.leadCode_graph).carrier := rfl

end RetainedFieldFamily

namespace TaggedPositioningData

variable {S}

/-- The leaf part of Lemma 5.20. A positioned family whose fibers lie in
single RV-polydiscs receives one definable leaf label, chosen uniformly by
compactness over the original base, after which every fiber is a 2-cell
with rv-affine or constant positioning. -/
theorem two_cell_leaf_annotation
    {B : RetainedFieldFamily (canonicalStructure (L := L) O hO power) S 2 k}
    (C : TaggedPositioningData B) (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (i₀ i₁ : B.tags)
    (lead : ∀ b q, (b,q) ∈ B.carrier → rv O (b 0) = q i₀ ∧ rv O (b 1) = q i₁) :
    ∃ (m : ℕ) (label : SortedAssignment Z (MixedVariables 2 B.tags) → Fin m → RV0 O)
      (graph : DefinableRelation 𝓜 S.carrier (fun a (r : SortedAssignment Z (RVVariables (Fin m))) =>
        label a = r .rv)),
      ∃ G : TwoCellFamily (B.withRecordedLabels label graph), G.AffineLeaves := by
  classical
  let P := RVVariables B.tags
  have top : SortedDefinableOver 𝓜 S.carrier (Set.univ : Set (SortedAssignment Z P)) :=
    ⟨.imp .falsum .falsum,fun _ => ⟨fun _ h => h,fun _ => Set.mem_univ _⟩⟩
  obtain ⟨K',parts,defParts,valid,disj,cover⟩ :=
    uniform_positioning_leaf_schemes O hO power S head.fieldTerms head.minusOne head.minusOne_realizes
      head.fieldTerms_realize (chart.saturatedRV B.tags B.finiteTags) Set.univ top
      B.positioningDomainScheme C.graphScheme B.positioningDomainScheme_definable C.graphScheme_definable
      (fun p _ => C.leaf_scheme_exists S head chart he small p)
  let : Fintype K' := Fintype.ofFinite K'
  let N := Fintype.card K'
  let idx := (Fintype.equivFin K').symm
  let W (i : Fin N) : PositioningLeafScheme 𝓜 S P := (idx i).val
  let m := ∑ i, (W i).arity
  have hm (i : Fin N) : (W i).arity ≤ m :=
    Finset.single_le_sum (f := fun i => (W i).arity) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let Q (i : Fin N) : Set (B.tags → RV0 O) := {t | rvAssignment t ∈ parts (idx i)}
  have validQ (i : Fin N) (t : B.tags → RV0 O) (h : t ∈ Q i) :
      (W i).valid O hO power S B.positioningDomainScheme C.graphScheme (rvAssignment t) :=
    valid (idx i) (rvAssignment t) h
  have disjQ (i j : Fin N) (t : B.tags → RV0 O) (hi : t ∈ Q i) (hj : t ∈ Q j) : i = j := by
    by_contra ne
    exact Set.disjoint_left.1 (disj (fun eq => ne (idx.injective eq))) hi hj
  have coverQ (t : B.tags → RV0 O) : ∃ i, t ∈ Q i := by
    have ht : rvAssignment t ∈ ⋃ i, parts i := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 ht
    refine ⟨idx.symm i,?_⟩
    change rvAssignment t ∈ parts (idx (idx.symm i))
    rwa [idx.apply_symm_apply]
  choose part hpart using coverQ
  let leafAt (i : Fin N) (t : B.tags → RV0 O) (r : Fin (W i).arity → RV0 O) (x : K) : Prop :=
    appendAssignments (appendAssignments (rvAssignment t) (rvAssignment r))
      (fieldTupleAssignment (fun _ => x)) ∈ (W i).leaves
  let cut (i : Fin N) (r : Fin m → RV0 O) : Fin (W i).arity → RV0 O := fun j => r (Fin.castLE (hm i) j)
  let padded (i : Fin N) (r : Fin m → RV0 O) : Prop := ∀ j : Fin m, (W i).arity ≤ j.val → r j = 0
  have dom (i : Fin N) (t : B.tags → RV0 O) (h : t ∈ Q i) (x : K) :
      x ∈ B.firstDomain t ↔ ∃ r, leafAt i t r x := by
    refine ((validQ i t h).1 (fieldTupleAssignment (fun _ => x))).trans ?_
    constructor
    · rintro ⟨r,hr⟩
      refine ⟨r .rv,?_⟩
      change appendAssignments (appendAssignments (rvAssignment t) (rvAssignment (r .rv)))
        (fieldTupleAssignment (fun _ => x)) ∈ (W i).leaves
      rwa [rvAssignment_eta]
    · rintro ⟨r,hr⟩
      exact ⟨rvAssignment r,hr⟩
  let F (a : SortedAssignment Z (MixedVariables 2 B.tags))
      (r : SortedAssignment Z (RVVariables (Fin m))) : Prop :=
    ∃ i, a .rv ∈ Q i ∧ leafAt i (a .rv) (cut i (r .rv)) (a .vf 0) ∧ padded i (r .rv)
  have defF : DefinableRelation 𝓜 S.carrier F := by
    let V := SumVariables (MixedVariables 2 B.tags) (RVVariables (Fin m))
    have piece (i : Fin N) : SortedDefinableOver 𝓜 S.carrier {z : SortedAssignment Z V |
        z .rv ∘ Sum.inl ∈ Q i ∧ leafAt i (z .rv ∘ Sum.inl) (cut i (z .rv ∘ Sum.inr)) (z .vf (.inl 0)) ∧
          padded i (z .rv ∘ Sum.inr)} := by
      let old : (s : TCsort) → P s → V s
        | .vf => PEmpty.elim
        | .rv => Sum.inl
      let ren : (s : TCsort) →
          SumVariables (SumVariables P (RVVariables (Fin (W i).arity))) (MixedVariables 1 Empty) s → V s
        | .vf => Sum.elim (Sum.elim PEmpty.elim PEmpty.elim) (fun _ => .inl 0)
        | .rv => Sum.elim (Sum.elim Sum.inl (fun j => .inr (Fin.castLE (hm i) j))) Empty.elim
      have zero := SortedDefinableOver.iInter (fun j : {j : Fin m // (W i).arity ≤ j.val} =>
        SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := V) .rv (.inr j.val)
          rvZeroTerm)
      convert ((defParts (idx i)).pullback_relabel old).inter
        (((W i).definable.pullback_relabel ren).inter zero) using 1
      ext z
      have e₁ : (fun s => z s ∘ old s) = rvAssignment (z .rv ∘ Sum.inl) := by
        funext s j
        cases s
        · exact j.elim
        · rfl
      have e₂ : (fun s => z s ∘ ren s) = appendAssignments (appendAssignments
          (rvAssignment (z .rv ∘ Sum.inl)) (rvAssignment (cut i (z .rv ∘ Sum.inr))))
          (fieldTupleAssignment (fun _ => z .vf (.inl 0))) := by
        funext s j
        cases s
        · rcases j with (j | j) | j
          · exact j.elim
          · exact j.elim
          · rfl
        · rcases j with (j | j) | j
          · rfl
          · rfl
          · exact j.elim
      have ev : (rvZeroTerm : SortedTerm L E (WithBase S.carrier V) .rv).realize 𝓜
          (fun s => Sum.elim Subtype.val (z s)) = 0 := realize_rvZeroTerm O hO power _
      rw [Set.mem_inter_iff,Set.mem_inter_iff,Set.mem_iInter]
      change _ ↔ (fun s => z s ∘ old s) ∈ parts (idx i) ∧ ((fun s => z s ∘ ren s) ∈ (W i).leaves ∧
        ∀ j : {j : Fin m // (W i).arity ≤ j.val}, z .rv (.inr j.val) =
          (rvZeroTerm : SortedTerm L E (WithBase S.carrier V) .rv).realize 𝓜
            (fun s => Sum.elim Subtype.val (z s)))
      rw [e₁,e₂,ev]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      exact ⟨fun h j => h j.val j.property,fun h j hj => h ⟨j,hj⟩⟩
    unfold DefinableRelation
    convert SortedDefinableOver.iUnion piece using 1
    ext z
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    rfl
  have unique (a : SortedAssignment Z (MixedVariables 2 B.tags))
      (r s : SortedAssignment Z (RVVariables (Fin m))) (hr : F a r) (hs : F a s) : r = s := by
    obtain ⟨i,hq,hl,hp⟩ := hr
    obtain ⟨i',hq',hl',hp'⟩ := hs
    obtain rfl := disjQ i i' (a .rv) hq hq'
    have same := (validQ i (a .rv) hq).2.1 (fieldTupleAssignment (fun _ => a .vf 0))
      (rvAssignment (cut i (r .rv))) (rvAssignment (cut i (s .rv))) hl hl'
    have cuts : cut i (r .rv) = cut i (s .rv) := funext (congrFun (congrFun same .rv))
    funext sort j
    cases sort
    · exact j.elim
    · by_cases lt : j.val < (W i).arity
      · have e := congrFun cuts ⟨j.val,lt⟩
        exact e
      · exact (hp j (not_lt.1 lt)).trans (hp' j (not_lt.1 lt)).symm
  obtain ⟨label,ev,graph⟩ := definable_total_rv_label O hO power S F defF unique
  have reads (a : SortedAssignment Z (MixedVariables 2 B.tags)) (i : Fin N) (hq : a .rv ∈ Q i)
      (hx : a .vf 0 ∈ B.firstDomain (a .rv)) (r : Fin m → RV0 O) :
      label a = r ↔ leafAt i (a .rv) (cut i r) (a .vf 0) ∧ padded i r := by
    constructor
    · intro h
      obtain ⟨s,hs⟩ := (dom i (a .rv) hq (a .vf 0)).1 hx
      let r₀ : Fin m → RV0 O := fun j => if h : j.val < (W i).arity then s ⟨j.val,h⟩ else 0
      have cut₀ : cut i r₀ = s := by
        funext j
        change (if h : j.val < (W i).arity then s ⟨j.val,h⟩ else 0) = s j
        exact dite_eq_left j.isLt
      have pad₀ : padded i r₀ := fun j hj => dite_eq_right (not_lt.2 hj)
      have f₀ : F a (rvAssignment r₀) := ⟨i,hq,by rw [show (rvAssignment r₀ : SortedAssignment Z _) .rv = r₀ from rfl,cut₀]; exact hs,pad₀⟩
      have e : label a = r₀ := ev a (rvAssignment r₀) f₀
      rw [h] at e
      rw [e]
      exact ⟨by rw [cut₀]; exact hs,pad₀⟩
    · rintro ⟨hl,hp⟩
      exact ev a (rvAssignment r) ⟨i,hq,hl,hp⟩
  let T := Fin m ⊕ B.tags
  let B₃ := B.withRecordedLabels label graph
  let fields (x y : K) : Fin 2 → K := Fin.cases x (fun _ => y)
  let f (x : K) (w : T → RV0 O) := C.position x (w ∘ Sum.inr)
  let t (w : T → RV0 O) := C.paradigm (w ∘ Sum.inr)
  let D (w : T → RV0 O) : Set K := {x | leafAt (part (w ∘ Sum.inr)) (w ∘ Sum.inr)
    (cut (part (w ∘ Sum.inr)) (w ∘ Sum.inl)) x ∧ padded (part (w ∘ Sum.inr)) (w ∘ Sum.inl)}
  have recorded (w : T → RV0 O) (x y : K) :
      (x,y) ∈ B₃.pairFiber w ↔ (x,y) ∈ B.pairFiber (w ∘ Sum.inr) ∧
        label (mixedAssignment (fields x y) (w ∘ Sum.inr)) = w ∘ Sum.inl :=
    B.recordedCarrier_mem label (mixedAssignment (fields x y) w)
  have pair (w : T → RV0 O) (x y : K) : (x,y) ∈ B₃.pairFiber w ↔ x ∈ D w ∧ rv O (y - f x w) = t w := by
    let q := w ∘ Sum.inr
    let i := part q
    have raw : (x,y) ∈ B.pairFiber q ↔ x ∈ B.firstDomain q ∧ rv O (y - f x w) = t w := by
      rw [C.shapes]
      rfl
    have look (hx : x ∈ B.firstDomain q) : label (mixedAssignment (fields x y) q) = w ∘ Sum.inl ↔
        leafAt i q (cut i (w ∘ Sum.inl)) x ∧ padded i (w ∘ Sum.inl) :=
      reads (mixedAssignment (fields x y) q) i (hpart q) hx (w ∘ Sum.inl)
    constructor
    · intro h
      obtain ⟨hB,hl⟩ := (recorded w x y).1 h
      obtain ⟨hx,he⟩ := raw.1 hB
      exact ⟨(look hx).1 hl,he⟩
    · rintro ⟨hd,he⟩
      have hx : x ∈ B.firstDomain q := (dom i q (hpart q) x).2 ⟨_,hd.1⟩
      exact (recorded w x y).2 ⟨raw.2 ⟨hx,he⟩,(look hx).2 hd⟩
  have shapes (w : T → RV0 O) : B₃.pairFiber w = positionedCell O (D w) (fun x => f x w) (t w) :=
    Set.ext (fun p => pair w p.1 p.2)
  have poly (w : T → RV0 O) : B₃.pairFiber w ⊆ (rv O ⁻¹' {w (.inr i₀)}) ×ˢ (rv O ⁻¹' {w (.inr i₁)}) := by
    rintro ⟨x,y⟩ h
    have hB := ((recorded w x y).1 h).1
    exact lead (fields x y) (w ∘ Sum.inr) hB
  have leafShape (w : T → RV0 O) (ne : (D w).Nonempty) :
      (∃ a, D w = {a}) ∨ ∃ (c : K) (r : O.ValueGroup), r ≠ 0 ∧ D w = openDisc O c r ∧
        ((∀ x ∈ D w, ∀ y ∈ D w, f x w = f y w) ∨
          ∃ (b : K) (s : O.ValueGroup) (u : RV O), s ≠ 0 ∧ (fun x => f x w) '' D w = openDisc O b s ∧
            RVAffineOn O (D w) (fun x => f x w) u) := by
    let q := w ∘ Sum.inr
    let i := part q
    let r' := cut i (w ∘ Sum.inl)
    have pad : padded i (w ∘ Sum.inl) := by
      obtain ⟨x,hx⟩ := ne
      exact hx.2
    have data := (validQ i q (hpart q)).2.2 (rvAssignment r')
    have shape := positioningLeafValid.cellShape O data (D w) (fun x => f x w)
      (fun x => by
        have field : fieldTupleAssignment (fun _ => x .vf 0) = x :=
          fieldAssignment_ext (fun j => by rw [Fin.eq_zero j]; rfl)
        change appendAssignments (appendAssignments (rvAssignment q) (rvAssignment r')) x ∈ (W i).leaves ↔
          appendAssignments (appendAssignments (rvAssignment q) (rvAssignment r'))
            (fieldTupleAssignment (fun _ => x .vf 0)) ∈ (W i).leaves ∧ padded i (w ∘ Sum.inl)
        rw [field]
        exact ⟨fun h => ⟨h,pad⟩,And.left⟩)
      (fun x y _ => Iff.rfl)
    rcases shape with empty | rest
    · exact (Set.nonempty_iff_ne_empty.1 ne empty).elim
    · exact rest
  have fg : DefinableRelation 𝓜 S.carrier (fun
      (a : SortedAssignment Z (MixedVariables 1 T)) (b : fieldAssignment 1 Z) =>
        f (a .vf 0) (a .rv) = b .vf 0) := by
    let ren : (s : TCsort) → SumVariables (MixedVariables 1 B.tags) U s → SumVariables (MixedVariables 1 T) U s
      | .vf => id
      | .rv => Sum.elim (Sum.inl ∘ Sum.inr) Empty.elim
    have g := C.positionDef
    unfold DefinableRelation at g ⊢
    exact g.pullback_relabel ren
  have tg : DefinableRelation 𝓜 S.carrier (fun
      (a : SortedAssignment Z (RVVariables T)) (b : SortedAssignment Z (RVVariables (Fin 1))) =>
        t (a .rv) = b .rv 0) := by
    let ren : (s : TCsort) → SumVariables (RVVariables B.tags) (RVVariables (Fin 1)) s →
      SumVariables (RVVariables T) (RVVariables (Fin 1)) s
      | .vf => id
      | .rv => Sum.map Sum.inr id
    have g := C.paradigmDef
    unfold DefinableRelation at g ⊢
    exact g.pullback_relabel ren
  have nonempty (w : T → RV0 O) (ne : (B₃.pairFiber w).Nonempty) : (D w).Nonempty := by
    obtain ⟨p,hp⟩ := ne
    exact ⟨p.1,((pair w p.1 p.2).1 hp).1⟩
  have cell (w : T → RV0 O) (ne : (B₃.pairFiber w).Nonempty) :=
    positionedCell_isTwoCell O (t := t w) ⟨w (.inr i₀),w (.inr i₁),(shapes w) ▸ poly w⟩
      (leafShape w (nonempty w ne))
  refine ⟨m,label,graph,⟨f,t,fg,tg,?_⟩,?_⟩
  · intro w ne
    change IsTwoCell O (B₃.pairFiber w) (fun x => f x w) (t w)
    rw [shapes w]
    exact (cell w ne).1
  · intro w ne
    change (∀ x ∈ Prod.fst '' B₃.pairFiber w, ∀ y ∈ Prod.fst '' B₃.pairFiber w, f x w = f y w) ∨
      ∃ u : RV O, RVAffineOn O (Prod.fst '' B₃.pairFiber w) (fun x => f x w) u
    rw [shapes w,positionedCell_fst_image]
    exact (cell w ne).2

end TaggedPositioningData

/-- Lemma 5.20 for a family with two field coordinates and arbitrary RV
tags. There is one definable RV label map on the original set, given by a
fixed-base bijection that keeps both field coordinates and every old RV
coordinate, such that every fiber of the annotated family is a 2-cell in
the sense of Definition 5.19. The positioning functions are rv-affine or
constant, and the selected labels are the old selected labels. -/
theorem two_cell_annotation
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (A : RetainedFieldFamily 𝓜 S 2 k) :
    ∃ (B : RetainedFieldFamily 𝓜 S 2 k) (G : TwoCellFamily B) (old : A.tags → B.tags)
      (e : MixedGraphIso 𝓜 S
        {a : SortedAssignment Z (MixedVariables 2 A.tags) | mixedTuple a ∈ A.carrier}
        {b : SortedAssignment Z (MixedVariables 2 B.tags) | mixedTuple b ∈ B.carrier}),
      G.AffineLeaves ∧ B.select = old ∘ A.select ∧
      (∀ a, (e.equiv a).val .vf = a.val .vf) ∧ (∀ a, (e.equiv a).val .rv ∘ old = a.val .rv) := by
  classical
  let : Finite A.tags := A.finiteTags
  let c := Nat.card A.tags
  let enum : Fin c ≃ A.tags := (Finite.equivFin A.tags).symm
  let A₁ := A.leadRecorded enum
  let swap := Equiv.swap (0 : Fin 2) 1
  let A₁' := A₁.permuteVF swap
  obtain ⟨H⟩ := head_contraction_data_exists hO power S head.minusOne head.minusOne_realizes
    head.fieldTerms head.fieldTerms_realize A₁' (head.saturated 1 A₁'.tags A₁'.finiteTags) (head.immediate 1)
  have mem : head.minusOne.realize (Empty.elim : Empty → K) ∈ vfReductOfSortedSubstructure O hO power S :=
    Term.realize_mem _ _ (fun i => i.elim)
  obtain ⟨B,C,e₀,fix₀,keep₀⟩ := positioned_annotation_from_head S head ⟨_,mem⟩ A₁' H
  obtain ⟨p₁,p₁vf,p₁rv⟩ := A₁.permuteVF_iso swap
  obtain ⟨p₂,p₂vf,p₂rv⟩ := A₁'.permuteVF_iso swap
  let : Finite A₁.tags := A₁.finiteTags
  let : Finite A₁'.tags := A₁'.finiteTags
  let : Finite (A₁'.permuteVF swap).tags := (A₁'.permuteVF swap).finiteTags
  let : Finite B.tags := B.finiteTags
  let eB := p₁.trans (p₂.trans e₀)
  have eBvf (x) : (eB.equiv x).val .vf = x.val .vf := by
    have h : (eB.equiv x).val .vf = (x.val .vf ∘ swap) ∘ swap :=
      (fix₀ _).trans ((p₂vf _).trans (congrArg (· ∘ swap) (p₁vf x)))
    rw [h]
    funext i
    simp only [Function.comp_apply,swap,Equiv.swap_apply_self]
  have eBsel (x) : (eB.equiv x).val .rv ∘ B.select = x.val .rv ∘ A₁.select :=
    (keep₀ _).trans (congrArg (· ∘ A₁.select) ((p₂rv _).trans (p₁rv x)))
  have back (b : Fin 2 → K) (q : B.tags → RV0 O) (h : (b,q) ∈ B.carrier) :
      ∃ x : {a : SortedAssignment Z (MixedVariables 2 A₁.tags) | mixedTuple a ∈ A₁.carrier},
        x.val .vf = b ∧ q ∘ B.select = x.val .rv ∘ A₁.select := by
    let y : {b : SortedAssignment Z (MixedVariables 2 B.tags) | mixedTuple b ∈ B.carrier} :=
      ⟨mixedAssignment b q,h⟩
    refine ⟨eB.equiv.symm y,?_,?_⟩
    · have e := eBvf (eB.equiv.symm y)
      rw [eB.equiv.apply_symm_apply] at e
      exact e.symm
    · have e := eBsel (eB.equiv.symm y)
      rw [eB.equiv.apply_symm_apply] at e
      exact e
  have leadB (b : Fin 2 → K) (q : B.tags → RV0 O) (h : (b,q) ∈ B.carrier) :
      rv O (b 0) = q (B.select (Fin.natAdd c 0)) ∧ rv O (b 1) = q (B.select (Fin.natAdd c 1)) := by
    obtain ⟨x,hv,hr⟩ := back b q h
    have hx := (A.recordedCarrier_mem A.leadCode x.val).1 x.property
    have lab (i : Fin 2) : q (B.select (Fin.natAdd c i)) = rv O (b i) := by
      have e₁ : q (B.select (Fin.natAdd c i)) = x.val .rv (A.leadSelect enum (Fin.natAdd c i)) :=
        congrFun hr (Fin.natAdd c i)
      have e₂ := congrFun hx.2 i
      rw [A.leadSelect_natAdd] at e₁
      refine e₁.trans (e₂.symm.trans ?_)
      change rv O (x.val .vf i) = rv O (b i)
      rw [hv]
    exact ⟨(lab 0).symm,(lab 1).symm⟩
  have oldB (b : Fin 2 → K) (q : B.tags → RV0 O) (h : (b,q) ∈ B.carrier) :
      (b,fun j => q (B.select (Fin.castAdd 2 (enum.symm j)))) ∈ A.carrier := by
    obtain ⟨x,hv,hr⟩ := back b q h
    have hx := (A.recordedCarrier_mem A.leadCode x.val).1 x.property
    have e : (fun j => q (B.select (Fin.castAdd 2 (enum.symm j)))) = x.val .rv ∘ Sum.inr := by
      funext j
      have e₁ := congrFun hr (Fin.castAdd 2 (enum.symm j))
      change q (B.select (Fin.castAdd 2 (enum.symm j))) =
        x.val .rv (A.leadSelect enum (Fin.castAdd 2 (enum.symm j))) at e₁
      rw [A.leadSelect_castAdd,enum.apply_symm_apply] at e₁
      exact e₁
    rw [e,← hv]
    exact hx.1
  obtain ⟨m,label,graph,G₃,aff₃⟩ := C.two_cell_leaf_annotation head chart he small
    (B.select (Fin.natAdd c 0)) (B.select (Fin.natAdd c 1)) leadB
  let old (j : A.tags) : Fin m ⊕ B.tags := .inr (B.select (Fin.castAdd 2 (enum.symm j)))
  let B₃ := B.withRecordedLabels label graph
  have fin (b : Fin 2 → K) (v : Fin k → RV0 O) :
      {w : Fin m ⊕ B.tags → RV0 O | (b,w) ∈ B₃.carrier ∧ w ∘ (old ∘ A.select) = v}.Finite := by
    let R := {r : A.tags → RV0 O | (b,r) ∈ A.carrier ∧ r ∘ A.select = v}
    have hR : R.Finite := A.finiteFibers b v
    let target (r : A.tags → RV0 O) : Fin (c+2) → RV0 O := Fin.append (r ∘ enum) (fun i => rv O (b i))
    have big : (⋃ r ∈ R, {q : B.tags → RV0 O | (b,q) ∈ B.carrier ∧ q ∘ B.select = target r}).Finite :=
      hR.biUnion (fun r _ => B.finiteFibers b (target r))
    apply big.of_injOn (f := fun w => w ∘ Sum.inr)
    · rintro w ⟨hw,hv⟩
      obtain ⟨a,ea,ha,_⟩ := hw
      have hB : (b,w ∘ Sum.inr) ∈ B.carrier := ea ▸ ha
      let r : A.tags → RV0 O := fun j => w (old j)
      refine Set.mem_biUnion (x := r) ⟨oldB b (w ∘ Sum.inr) hB,?_⟩ ⟨hB,?_⟩
      · funext i
        exact congrFun hv i
      · funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · change w (.inr (B.select (Fin.castAdd 2 j))) = target r (Fin.castAdd 2 j)
          rw [show target r (Fin.castAdd 2 j) = r (enum j) from Fin.append_left _ _ j]
          change w (.inr (B.select (Fin.castAdd 2 j))) =
            w (.inr (B.select (Fin.castAdd 2 (enum.symm (enum j)))))
          rw [enum.symm_apply_apply]
        · change w (.inr (B.select (Fin.natAdd c j))) = target r (Fin.natAdd c j)
          rw [show target r (Fin.natAdd c j) = rv O (b j) from Fin.append_right _ _ j]
          have l := leadB b (w ∘ Sum.inr) hB
          rcases Fin.exists_fin_two.mp ⟨j,rfl⟩ with rfl | rfl
          · exact l.1.symm
          · exact l.2.symm
    · intro w hw w' hw' eq
      obtain ⟨a,ea,_,ta⟩ := hw.1
      obtain ⟨a',ea',_,ta'⟩ := hw'.1
      have ae : a = a' := mixedTuple_injective (ea.trans ((congrArg (b,·) eq).trans ea'.symm))
      funext j
      rcases j with i | i
      · exact congrFun (ta.symm.trans (ae ▸ ta')) i
      · exact congrFun eq i
  let B₄ : RetainedFieldFamily 𝓜 S 2 k :=
    { B₃ with
      select := old ∘ A.select
      finiteFibers := fin }
  let G₄ : TwoCellFamily B₄ :=
    { position := G₃.position
      paradigm := G₃.paradigm
      positionDef := G₃.positionDef
      paradigmDef := G₃.paradigmDef
      cells := G₃.cells }
  obtain ⟨i₁,i₁vf,i₁rv⟩ := A.withRecordedLabels_iso A.leadCode A.leadCode_graph
  obtain ⟨i₃,i₃vf,i₃rv⟩ := B.withRecordedLabels_iso label graph
  let e : MixedGraphIso 𝓜 S
      {a : SortedAssignment Z (MixedVariables 2 A.tags) | mixedTuple a ∈ A.carrier}
      {b : SortedAssignment Z (MixedVariables 2 B₄.tags) | mixedTuple b ∈ B₄.carrier} :=
    i₁.trans (eB.trans i₃)
  refine ⟨B₄,G₄,old,e,aff₃,rfl,?_,?_⟩
  · intro a
    exact (i₃vf _).trans ((eBvf _).trans (i₁vf a))
  · intro a
    funext j
    change (i₃.equiv (eB.equiv (i₁.equiv a))).val .rv (.inr (B.select (Fin.castAdd 2 (enum.symm j)))) =
      a.val .rv j
    have h₃ := congrFun (i₃rv (eB.equiv (i₁.equiv a))) (B.select (Fin.castAdd 2 (enum.symm j)))
    have h₂ := congrFun (eBsel (i₁.equiv a)) (Fin.castAdd 2 (enum.symm j))
    have h₁ := congrFun (i₁rv a) j
    change (i₃.equiv (eB.equiv (i₁.equiv a))).val .rv (.inr (B.select (Fin.castAdd 2 (enum.symm j)))) =
      (eB.equiv (i₁.equiv a)).val .rv (B.select (Fin.castAdd 2 (enum.symm j))) at h₃
    change (eB.equiv (i₁.equiv a)).val .rv (B.select (Fin.castAdd 2 (enum.symm j))) =
      (i₁.equiv a).val .rv (A.leadSelect enum (Fin.castAdd 2 (enum.symm j))) at h₂
    rw [A.leadSelect_castAdd,enum.apply_symm_apply] at h₂
    exact h₃.trans (h₂.trans h₁)

/-- The conclusion of Lemma 5.20 in the form of the tagged two-cell
geometry used by the contraction comparisons, without any restriction to
a part of the tag space. -/
theorem two_cell_annotation_geometry
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (A : RetainedFieldFamily 𝓜 S 2 k) :
    ∃ (B : RetainedFieldFamily 𝓜 S 2 k) (_ : TaggedTwoCellGeometry B)
      (e : MixedGraphIso 𝓜 S
        {a : SortedAssignment Z (MixedVariables 2 A.tags) | mixedTuple a ∈ A.carrier}
        {b : SortedAssignment Z (MixedVariables 2 B.tags) | mixedTuple b ∈ B.carrier}),
      (∀ a, (e.equiv a).val .vf = a.val .vf) ∧
      (∀ a, (e.equiv a).val .rv ∘ B.select = a.val .rv ∘ A.select) := by
  obtain ⟨B,G,old,e,aff,sel,fix,keep⟩ := two_cell_annotation S head chart he small A
  refine ⟨B,G.toTaggedTwoCellGeometry aff,e,fix,fun a => ?_⟩
  rw [sel,← Function.comp_assoc,keep]

end GeneralizedEuler.Section5
