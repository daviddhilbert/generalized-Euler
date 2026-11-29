module

public import Section5.SpecialBlowupLength

/-! **Lemma 5.33 for objects of `RV[≤k]`.**

An object of `RV[≤k] = ⊕_{i ≤ k} RV[i]` is a family `U` with one summand
`U i ∈ RV[i]` in each degree `i ≤ k`; its class is `∑ i, [U i]`. Its lift
`𝕃_{≤k} U = ⊎_i 𝕃_i (U i)` is realized in `VF^k × RV^J` as
`paddedLiftPoints U`: a point of the lift of `U i` is padded with `k - i`
zero field coordinates and placed in the RV coordinates of the block of
`i`, the other blocks being zero. The degree of a point is recovered from
the support of its field leading terms, so the union is disjoint.

`paddedLift_goodPullback` shows that the padded lift is a definable
RV-pullback with finite fibers over its field leading terms, and
`paddedLift_pullbackClass` that the class of its graded RV object is
`∑ i, [U i]`. The inductive step of Lemma 5.33
(`DefinableSpecialChainOfLength.blowupSteps`) then gives
`graded_lift_special_blowup_exact_length`: a definable special bijection
`T` of length `n` on `𝕃_{≤k} U` gives a blowup of `U` of length exactly `n`
to the class of `U_T`, the part of degree at most `k` of the RV part of
`T(𝕃_{≤k} U)` (`pullbackClass_eq_graded`). Each centripetal transformation
is one simultaneous blowup in the degrees it meets. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "cls" => objectClass 𝓜 S

section Padded

variable {O hO power S}

/-- The RV coordinates of the padded lift: the coordinates of every summand. -/
abbrev paddedTags (U : (i : Fin (k+1)) → RVObject 𝓜 S i) : Type := Σ i : Fin (k+1), Fin (U i).arity

theorem fin_succ_val_le (i : Fin (k+1)) : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt

/-- The labels of the summand of degree `i` in the padded lift: the `i`
leading terms of a point of `U i` followed by zeros, its coordinates in the
block of `i`, and zeros in the other blocks. -/
@[expose] def paddedSummandLabels (U : (i : Fin (k+1)) → RVObject 𝓜 S i) (i : Fin (k+1)) :
    Set (Fin k ⊕ paddedTags U → RV0 O) :=
  {s | (∃ u : (U i).carrier, u.val = (fun c => s (.inr ⟨i,c⟩)) ∧
      (U i).label u = (fun j => s (.inl (Fin.castLE (fin_succ_val_le i) j)))) ∧
    (∀ j : Fin k, (i : ℕ) ≤ j → s (.inl j) = 0) ∧
    (∀ i' : Fin (k+1), ∀ c, i' ≠ i → s (.inr ⟨i',c⟩) = 0)}

/-- The labels of the padded lift: field leading terms followed by the RV
coordinates. -/
@[expose] def paddedLabels (U : (i : Fin (k+1)) → RVObject 𝓜 S i) : Set (Fin k ⊕ paddedTags U → RV0 O) :=
  ⋃ i, paddedSummandLabels U i

/-- **The padded lift `𝕃_{≤k} U`** of an object of `RV[≤k]`, as prepared
points in `VF^k × RV^J`. -/
@[expose] def paddedLiftPoints (U : (i : Fin (k+1)) → RVObject 𝓜 S i) :
    Set (PreparationPoint O (Fin k) (paddedTags U)) :=
  {p | packPullbackLabel p ∈ paddedLabels U}

/-- The initial segment of the field coordinates of degree `i`. -/
@[expose] def degreeSegment (i : Fin (k+1)) : Finset (Fin k) := Finset.univ.filter (fun j => (j : ℕ) < i)

theorem degreeSegment_card (i : Fin (k+1)) : (degreeSegment i).card = i := by
  have e : degreeSegment i = (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb (fin_succ_val_le i)) := by
    ext j
    simp only [degreeSegment,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Fin.castLEEmb_apply]
    constructor
    · intro h
      exact ⟨⟨j,h⟩,Fin.ext rfl⟩
    · rintro ⟨j',rfl⟩
      exact j'.isLt
  rw [e,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem degreeSegment_injective : Function.Injective (degreeSegment (k := k)) :=
  fun i i' e => Fin.ext (by rw [← degreeSegment_card i,← degreeSegment_card i',e])

theorem paddedSummandLabels_support {U : (i : Fin (k+1)) → RVObject 𝓜 S i} {i : Fin (k+1)}
    {s : Fin k ⊕ paddedTags U → RV0 O} (h : s ∈ paddedSummandLabels U i) (j : Fin k) :
    s (.inl j) ≠ 0 ↔ j ∈ degreeSegment i := by
  obtain ⟨⟨u,_,hl⟩,hz,_⟩ := h
  simp only [degreeSegment,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hne
    by_contra hlt
    exact hne (hz j (not_lt.mp hlt))
  · intro hlt
    have e := congrFun hl ⟨j,hlt⟩
    have c : Fin.castLE (fin_succ_val_le i) ⟨j,hlt⟩ = j := Fin.ext rfl
    rw [c] at e
    rw [← e]
    exact (U i).nonzero u _

/-- Two labels of the same summand with the same coordinates in its block
coincide. -/
theorem paddedSummandLabels_eq {U : (i : Fin (k+1)) → RVObject 𝓜 S i} {i : Fin (k+1)}
    {s s' : Fin k ⊕ paddedTags U → RV0 O} (hs : s ∈ paddedSummandLabels U i)
    (hs' : s' ∈ paddedSummandLabels U i) (e : ∀ c, s (.inr ⟨i,c⟩) = s' (.inr ⟨i,c⟩)) : s = s' := by
  obtain ⟨⟨u,hu,hl⟩,hz,ho⟩ := hs
  obtain ⟨⟨u',hu',hl'⟩,hz',ho'⟩ := hs'
  have huu : u = u' := Subtype.ext (hu.trans ((funext e).trans hu'.symm))
  subst huu
  funext y
  rcases y with j | ⟨i',c⟩
  · by_cases hj : (j : ℕ) < i
    · have e₁ := congrFun hl ⟨j,hj⟩
      have e₂ := congrFun hl' ⟨j,hj⟩
      have c : Fin.castLE (fin_succ_val_le i) ⟨j,hj⟩ = j := Fin.ext rfl
      rw [c] at e₁ e₂
      exact e₁.symm.trans e₂
    · exact (hz j (not_lt.mp hj)).trans (hz' j (not_lt.mp hj)).symm
  · by_cases h : i' = i
    · subst h
      exact e c
    · exact (ho i' c h).trans (ho' i' c h).symm

/-- A label of the padded lift lies in exactly one summand, determined by
the support of its field leading terms. -/
theorem paddedLabels_summand {U : (i : Fin (k+1)) → RVObject 𝓜 S i} {s : Fin k ⊕ paddedTags U → RV0 O}
    (hs : s ∈ paddedLabels U) {σ : Finset (Fin k)} (hσ : ∀ j, s (.inl j) ≠ 0 ↔ j ∈ σ) :
    ∃ i, σ = degreeSegment i ∧ s ∈ paddedSummandLabels U i := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hs
  refine ⟨i,?_,hi⟩
  ext j
  exact (hσ j).symm.trans (paddedSummandLabels_support hi j)

/-- The labels of the point of `U i` with coordinates `x`. -/
@[expose] def paddedPointLabels (U : (i : Fin (k+1)) → RVObject 𝓜 S i) (i : Fin (k+1))
    (u : (U i).carrier) : Fin k ⊕ paddedTags U → RV0 O
  | .inl j => if h : (j : ℕ) < i then (U i).label u ⟨j,h⟩ else 0
  | .inr y => if h : y.1 = i then u.val (h ▸ y.2) else 0

theorem paddedPointLabels_mem (U : (i : Fin (k+1)) → RVObject 𝓜 S i) (i : Fin (k+1)) (u : (U i).carrier) :
    paddedPointLabels U i u ∈ paddedSummandLabels U i := by
  refine ⟨⟨u,?_,?_⟩,?_,?_⟩
  · funext c
    change u.val c = if h : i = i then u.val (h ▸ c) else 0
    rw [dite_eq_left rfl]
  · funext j
    change (U i).label u j = if h : ((Fin.castLE (fin_succ_val_le i) j : Fin k) : ℕ) < i then
      (U i).label u ⟨_,h⟩ else 0
    rw [dite_eq_left (show ((Fin.castLE (fin_succ_val_le i) j : Fin k) : ℕ) < i from j.isLt)]
    rfl
  · intro j hj
    change (if h : (j : ℕ) < i then (U i).label u ⟨j,h⟩ else 0) = 0
    rw [dite_eq_right (not_lt.mpr hj)]
  · intro i' c ne
    change (if h : i' = i then u.val (h ▸ c) else 0) = 0
    rw [dite_eq_right ne]

theorem paddedPointLabels_block (U : (i : Fin (k+1)) → RVObject 𝓜 S i) (i : Fin (k+1))
    (u : (U i).carrier) (c : Fin (U i).arity) : paddedPointLabels U i u (.inr ⟨i,c⟩) = u.val c := by
  change (if h : i = i then u.val (h ▸ c) else 0) = u.val c
  rw [dite_eq_left rfl]

variable (O hO power S) in
theorem paddedSummandLabels_definable (U : (i : Fin (k+1)) → RVObject 𝓜 S i) (i : Fin (k+1)) :
    isRVSet 𝓜 S (paddedSummandLabels U i) := by
  let V := RVVariables (Fin k ⊕ paddedTags U)
  let r : (s : TCsort) → RVVariables (Fin (U i).arity ⊕ Fin i) s → V s
    | .vf => PEmpty.elim
    | .rv => Sum.elim (fun c => .inr ⟨i,c⟩) (fun j => .inl (Fin.castLE (fin_succ_val_le i) j))
  have g := (U i).graph.pullback_relabel r
  have z₁ := SortedDefinableOver.iInter (fun j : {j : Fin k // (i : ℕ) ≤ j} =>
    SortedDefinableOver.coordinate_eq_parameter (M := 𝓜) (A := S.carrier) (Var := V)
      .rv (.inl j.val) (baseRVZero S))
  have z₂ := SortedDefinableOver.iInter (fun x : {x : paddedTags U // x.1 ≠ i} =>
    SortedDefinableOver.coordinate_eq_parameter (M := 𝓜) (A := S.carrier) (Var := V)
      .rv (.inr x.val) (baseRVZero S))
  unfold isRVSet
  convert (g.inter z₁).inter z₂ using 1
  ext a
  rw [Set.mem_inter_iff,Set.mem_inter_iff,Set.mem_iInter,Set.mem_iInter]
  change ((∃ u : (U i).carrier, u.val = (fun c => a .rv (.inr ⟨i,c⟩)) ∧
      (U i).label u = (fun j => a .rv (.inl (Fin.castLE (fin_succ_val_le i) j)))) ∧
    (∀ j : Fin k, (i : ℕ) ≤ j → a .rv (.inl j) = 0) ∧
    (∀ i' : Fin (k+1), ∀ c, i' ≠ i → a .rv (.inr ⟨i',c⟩) = 0)) ↔
    ((∃ u : (U i).carrier, u.val = (fun c => a .rv (.inr ⟨i,c⟩)) ∧
      (U i).label u = (fun j => a .rv (.inl (Fin.castLE (fin_succ_val_le i) j)))) ∧
      ∀ j : {j : Fin k // (i : ℕ) ≤ j}, a .rv (.inl j.val) = (baseRVZero S).val) ∧
      ∀ x : {x : paddedTags U // x.1 ≠ i}, a .rv (.inr x.val) = (baseRVZero S).val
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,fun j => h₂ j.val j.property⟩,fun x => h₃ x.val.1 x.val.2 x.property⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,fun j hj => h₂ ⟨j,hj⟩,fun i' c ne => h₃ ⟨⟨i',c⟩,ne⟩⟩

variable (O hO power S) in
theorem paddedLabels_definable (U : (i : Fin (k+1)) → RVObject 𝓜 S i) : isRVSet 𝓜 S (paddedLabels U) :=
  isRVSet_iUnion (fun i => paddedSummandLabels_definable O hO power S U i)

theorem paddedLabels_finite (U : (i : Fin (k+1)) → RVObject 𝓜 S i) : FiniteLabelFibers O (paddedLabels U) := by
  intro v
  have each (i : Fin (k+1)) :
      {t : paddedTags U → RV0 O | Sum.elim v t ∈ paddedSummandLabels U i}.Finite := by
    let g (t : paddedTags U → RV0 O) : Fin (U i).arity → RV0 O := fun c => t ⟨i,c⟩
    apply Set.Finite.of_finite_image (f := g)
    · apply (((U i).finiteFibers (fun j => v (Fin.castLE (fin_succ_val_le i) j))).image Subtype.val).subset
      rintro _ ⟨t,⟨⟨u,hu,hl⟩,_,_⟩,rfl⟩
      exact ⟨u,hl,hu⟩
    · intro t ht t' ht' e
      funext x
      obtain ⟨i',c⟩ := x
      by_cases h : i' = i
      · subst h
        exact congrFun e c
      · exact (ht.2.2 i' c h).trans (ht'.2.2 i' c h).symm
  apply (Set.finite_iUnion each).subset
  intro t ht
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 ht
  exact Set.mem_iUnion.2 ⟨i,hi⟩

theorem paddedLift_pullbackLabels (U : (i : Fin (k+1)) → RVObject 𝓜 S i) :
    pullbackLabels O (paddedLiftPoints U) = paddedLabels U := by
  ext s
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hs
    choose x hx using fun j => rv_surjective O (s (.inl j))
    have e : packPullbackLabel (x,s ∘ Sum.inr) = s := by
      funext y
      cases y with
      | inl j => exact hx j
      | inr t => rfl
    refine ⟨(x,s ∘ Sum.inr),?_,e⟩
    change packPullbackLabel (x,s ∘ Sum.inr) ∈ paddedLabels U
    rw [e]
    exact hs

theorem paddedLift_hull (U : (i : Fin (k+1)) → RVObject 𝓜 S i) :
    preparationHull O (paddedLiftPoints U) = paddedLiftPoints U := by
  refine Set.Subset.antisymm ?_
    (fun p hp => (⟨p,hp,rfl⟩ : preparationLabel p ∈ preparationLabel '' _))
  rintro p ⟨q,hq,he⟩
  have h₁ : (preparationLabel q).1 = (preparationLabel p).1 := congrArg Prod.fst he
  have h₂ : (preparationLabel q).2 = (preparationLabel p).2 := congrArg Prod.snd he
  change rv O ∘ q.1 = rv O ∘ p.1 at h₁
  change q.2 = p.2 at h₂
  have e : packPullbackLabel p = packPullbackLabel q := by
    change Sum.elim (rv O ∘ p.1) p.2 = Sum.elim (rv O ∘ q.1) q.2
    rw [h₁,h₂]
  change packPullbackLabel p ∈ paddedLabels U
  rw [e]
  exact hq

variable (O hO power S) in
/-- The padded lift is a definable RV-pullback with finite fibers over its
field leading terms. -/
theorem paddedLift_goodPullback (U : (i : Fin (k+1)) → RVObject 𝓜 S i) :
    GoodPullback O hO power S (paddedLiftPoints U) := by
  refine ⟨inferInstance,?_,?_,paddedLift_hull U⟩
  · rw [paddedLift_pullbackLabels]
    exact paddedLabels_definable O hO power S U
  · rw [paddedLift_pullbackLabels]
    exact paddedLabels_finite U

variable (O hO power S) in
/-- **The padded lift of an object of `RV[≤k]` has its class.** The graded
RV object of `𝕃_{≤k} U` has the class `∑ i, [U i]`. -/
theorem paddedLift_pullbackClass (U : (i : Fin (k+1)) → RVObject 𝓜 S i) :
    pullbackClass O hO power S (paddedLiftPoints U) = ∑ i : Fin (k+1), cls ⟨i, U i⟩ := by
  classical
  let J := paddedTags U
  let idx : Fin (Fintype.card (Fin k ⊕ J)) ≃ Fin k ⊕ J := (Fintype.equivFin _).symm
  have hD : isRVSet 𝓜 S (pullbackLabels O (paddedLiftPoints U)) := by
    rw [paddedLift_pullbackLabels]
    exact paddedLabels_definable O hO power S U
  have hfin : FiniteLabelFibers O (pullbackLabels O (paddedLiftPoints U)) := by
    rw [paddedLift_pullbackLabels]
    exact paddedLabels_finite U
  have memD (s : Fin k ⊕ J → RV0 O) : s ∈ pullbackLabels O (paddedLiftPoints U) ↔ s ∈ paddedLabels U := by
    rw [paddedLift_pullbackLabels]
  rw [pullbackClass_eq O hO power S hD hfin idx]
  unfold pullbackClassWith
  let P (σ : Finset (Fin k)) :=
    patternRVObject O hO power S (pullbackLabels O (paddedLiftPoints U)) idx (σ : Set (Fin k))
      (supportSelect σ) hD hfin
  have summand {σ : Finset (Fin k)} {t : Fin (Fintype.card (Fin k ⊕ J)) → RV0 O}
      (ht : t ∈ patternLabels O (pullbackLabels O (paddedLiftPoints U)) idx (σ : Set (Fin k))) :
      ∃ i, σ = degreeSegment i ∧ t ∘ idx.symm ∈ paddedSummandLabels U i :=
    paddedLabels_summand ((memD _).1 ht.1) (fun j => ht.2 j)
  have zero (σ : Finset (Fin k)) (hσ : σ ∉ Finset.univ.image degreeSegment) :
      cls ⟨σ.card,P σ⟩ = 0 := by
    apply scissors_sound 𝓜 S (RVRelation.zero _ _)
    apply Set.eq_empty_iff_forall_notMem.2
    intro t ht
    obtain ⟨i,hi,_⟩ := summand ht
    exact hσ (Finset.mem_image.2 ⟨i,Finset.mem_univ _,hi.symm⟩)
  have value (i : Fin (k+1)) : cls ⟨(degreeSegment i).card,P (degreeSegment i)⟩ = cls ⟨i,U i⟩ := by
    apply class_eq_of_rvEquiv O hO power S (degreeSegment_card i)
    show RVDefinablyEquivalent 𝓜 S.carrier
      (patternLabels O (pullbackLabels O (paddedLiftPoints U)) idx ((degreeSegment i : Finset (Fin k)) : Set (Fin k)))
      (U i).carrier
    have inSummand {t} (ht : t ∈ patternLabels O (pullbackLabels O (paddedLiftPoints U)) idx
        ((degreeSegment i : Finset (Fin k)) : Set (Fin k))) : t ∘ idx.symm ∈ paddedSummandLabels U i := by
      obtain ⟨i',hi',ht'⟩ := summand ht
      cases degreeSegment_injective hi'
      exact ht'
    refine rvEquiv_padCoords O hO power S (fun c => some (idx.symm (.inr ⟨i,c⟩)))
      (patternLabels_definable O hO power S _ idx _ hD) ?_ ?_
    · intro t ht t' ht' e
      have eq := paddedSummandLabels_eq (inSummand ht) (inSummand ht') (fun c => congrFun e c)
      funext y
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun eq (idx y)
    · ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨⟨u,hu,_⟩,_,_⟩ := inSummand ht
        change (fun c => t (idx.symm (.inr ⟨i,c⟩))) ∈ (U i).carrier
        have hu' : u.val = fun c => t (idx.symm (.inr ⟨i,c⟩)) := hu
        rw [← hu']
        exact u.property
      · intro hx
        let u : (U i).carrier := ⟨x,hx⟩
        let s := paddedPointLabels U i u
        have hs := paddedPointLabels_mem U i u
        have back : (s ∘ idx) ∘ idx.symm = s := by
          funext y
          simp only [Function.comp_apply,Equiv.apply_symm_apply]
        refine ⟨s ∘ idx,⟨?_,fun j => ?_⟩,?_⟩
        · rw [back,memD]
          exact Set.mem_iUnion.2 ⟨i,hs⟩
        · change (s ∘ idx) (idx.symm (.inl j)) ≠ 0 ↔ j ∈ degreeSegment i
          simp only [Function.comp_apply,Equiv.apply_symm_apply]
          exact paddedSummandLabels_support hs j
        · funext c
          change (s ∘ idx) (idx.symm (.inr ⟨i,c⟩)) = x c
          simp only [Function.comp_apply,Equiv.apply_symm_apply]
          exact paddedPointLabels_block U i u c
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image degreeSegment))
      (fun σ _ hσ => zero σ hσ),
    Finset.sum_image (fun i _ j _ e => degreeSegment_injective e)]
  exact Finset.sum_congr rfl (fun i _ => value i)

end Padded

variable (F : FieldTerms (convexLanguage L))
  (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
  (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
  (sat : ∀ (p : fieldAssignment k (CanonicalSort O)) (I : Type), Finite I →
    RealizesFinitelySatisfiableTypes (canonicalStructure (L := L) O hO power)
      (CenterTestVariables
        ((canonicalStructure (L := L) O hO power).termGenerated (namedTuple S p)).carrier I)
      (CenterTestAssignments
        ((canonicalStructure (L := L) O hO power).termGenerated (namedTuple S p)).carrier I))
  (immediate : ∀ (p : fieldAssignment k (CanonicalSort O)) (x y : K),
    (∀ c : ((canonicalStructure (L := L) O hO power).termGenerated (namedTuple S p)).carrier .vf,
        rv O (x - c.val) = rv O (y - c.val)) →
      SameUnaryType (canonicalStructure (L := L) O hO power)
        (((canonicalStructure (L := L) O hO power).termGenerated (namedTuple S p)).carrier .vf) x y)
  {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
  (hneg : rv O (-1) ∈ S.carrier .rv)

include hm hF sat immediate he small in
/-- **Lemma 5.33.** Let `U` be an object of `RV[≤k]`, with summand `U i` in
degree `i`, and `T` a special bijection of length `n` on its padded lift
`𝕃_{≤k} U` whose centripetal transformations have definable graphs. Then
`T(𝕃_{≤k} U)` is a definable RV-pullback with finite fibers, and the class
of `U_T` (the graded object of `T(𝕃_{≤k} U)` in degrees at most `k`,
`pullbackClass_eq_graded`) is reached from `∑ i, [U i]` by a blowup of
length exactly `n`. Each centripetal transformation is one simultaneous
blowup in the degrees it meets. -/
theorem graded_lift_special_blowup_exact_length (U : (i : Fin (k+1)) → RVObject 𝓜 S i)
    {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (paddedTags U) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (paddedLiftPoints U) f) :
    GoodPullback O hO power S (f '' paddedLiftPoints U) ∧
      BlowupSteps (SimultaneousClassStep O hO power S hneg) n (∑ i : Fin (k+1), cls ⟨i, U i⟩)
        (pullbackClass O hO power S (f '' paddedLiftPoints U)) := by
  have h := T.blowupSteps O hO power S F minusOne hm hF sat immediate he small hneg
    (paddedLift_goodPullback O hO power S U)
  rw [paddedLift_pullbackClass] at h
  exact h

include hm hF sat immediate he small in
/-- The same blowup of an object of `RV[≤k]`, as a sequence of class-level
elementary blowups. -/
theorem graded_lift_special_elementary_blowup (U : (i : Fin (k+1)) → RVObject 𝓜 S i)
    {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (paddedTags U) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (paddedLiftPoints U) f) :
    ∃ m, BlowupSteps (ElementaryClassStep O hO power S hneg) m (∑ i : Fin (k+1), cls ⟨i, U i⟩)
      (pullbackClass O hO power S (f '' paddedLiftPoints U)) :=
  simultaneous_blowupSteps_elementary O hO power S hneg
    (graded_lift_special_blowup_exact_length O hO power S F minusOne hm hF sat immediate he small
      hneg U T).2

section Integration

variable [TopologicalSpace K]

/-- **Lemma 5.33 for objects of `RV[≤k]` over a base with the integration
hypotheses.** -/
theorem graded_lift_special_blowup_of_integration (neg : rv O (-1) ∈ S.carrier .rv)
    (H : IntegrationHypotheses S neg) (U : (i : Fin (k+1)) → RVObject 𝓜 S i) {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (paddedTags U) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (paddedLiftPoints U) f) :
    GoodPullback O hO power S (f '' paddedLiftPoints U) ∧
      BlowupSteps (SimultaneousClassStep O hO power S neg) n (∑ i : Fin (k+1), cls ⟨i, U i⟩)
        (pullbackClass O hO power S (f '' paddedLiftPoints U)) :=
  graded_lift_special_blowup_exact_length O hO power S H.head.fieldTerms H.head.minusOne
    H.head.minusOne_realizes H.head.fieldTerms_realize
    (fun p I hI => (H.fieldwise.unary k p).satTests I hI) (fun p => (H.fieldwise.unary k p).immediate)
    H.infinitesimal_ne H.infinitesimal_small neg U T

end Integration

section FixedBase

variable {F : Type z} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  {J : Language} [J.Structure F] {E' : Type z} {O' : ValuationSubring F} [J.Structure (Residue O')]
  {convex : IsOrderConvex O'} {power' : E' → RV0 O' → RV0 O'}
  {S' : SortedSubstructure (canonicalStructure (L := J) O' convex power')}
  {neg : rv O' (-1) ∈ S'.carrier .rv}

/-- **Lemma 5.33 for objects of `RV[≤k]` over the bases of the main
theorem.** -/
theorem FixedBaseProjectionIntegration.graded_lift_special_blowup
    (H : FixedBaseProjectionIntegration S' neg) {m : ℕ}
    (U : (i : Fin (m+1)) → RVObject (canonicalStructure (L := J) O' convex power') S' i) {n : ℕ} {I : Type}
    {f : PreparationPoint O' (Fin m) (paddedTags U) → PreparationPoint O' (Fin m) I}
    (T : DefinableSpecialChainOfLength O' convex power' S' m n (paddedLiftPoints U) f) :
    GoodPullback O' convex power' S' (f '' paddedLiftPoints U) ∧
      BlowupSteps (SimultaneousClassStep O' convex power' S' neg) n
        (∑ i : Fin (m+1), objectClass (canonicalStructure (L := J) O' convex power') S' ⟨i, U i⟩)
        (pullbackClass O' convex power' S' (f '' paddedLiftPoints U)) :=
  graded_lift_special_blowup_of_integration O' convex power' S' neg H.original U T

end FixedBase

end GeneralizedEuler.Section5
