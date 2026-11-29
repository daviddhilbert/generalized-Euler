module

public import Section5.PullbackGradedClasses
public import Section5.DefinableRelations
public import Section5.SpecialChainUnaryOffsets

/-! The labels of the image of an RV-pullback under a centripetal
transformation in one coordinate, as needed for Lemma 5.33. A label `l`
outside the locus is kept, with the old leading term recorded in the
new RV coordinate. A label in the locus is replaced by the labels whose
new leading term in the translated coordinate is smaller than the old
one, zero included. The image is again an RV-pullback, its labels are
definable when the graph of the transformation is, and its fibers are
finite once the leading terms of the focus are finitely many over the
other coordinates. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

section Labels

variable {K : Type z} [Field K] {O : ValuationSubring K} {k : ℕ} {J : Type}

/-- The label after a centripetal transformation in coordinate `j`: the
new leading term `s` in coordinate `j`, the old leading term recorded as
the new RV coordinate `none`, the other coordinates unchanged. -/
@[expose] def translatedLabel (j : Fin k) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) :
    Fin k ⊕ Option J → RV0 O :=
  Sum.elim (Function.update (l ∘ Sum.inl) j s) (fun o => o.elim (l (Sum.inl j)) (l ∘ Sum.inr))

/-- Where each old coordinate is found in the new label. -/
@[expose] def recoverIndex (j : Fin k) : Fin k ⊕ J → Fin k ⊕ Option J
  | .inl i => if i = j then .inr none else .inl i
  | .inr i => .inr (some i)

theorem translatedLabel_inl_self (j : Fin k) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) :
    translatedLabel j l s (Sum.inl j) = s := by
  simp [translatedLabel]

theorem translatedLabel_inl_ne {j i : Fin k} (h : i ≠ j) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) :
    translatedLabel j l s (Sum.inl i) = l (Sum.inl i) := by
  simp [translatedLabel, h]

theorem translatedLabel_none (j : Fin k) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) :
    translatedLabel j l s (Sum.inr none) = l (Sum.inl j) := rfl

theorem translatedLabel_some (j : Fin k) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) (i : J) :
    translatedLabel j l s (Sum.inr (some i)) = l (Sum.inr i) := rfl

theorem translatedLabel_recover (j : Fin k) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) :
    translatedLabel j l s ∘ recoverIndex j = l := by
  funext i
  rcases i with i | i
  · by_cases h : i = j
    · subst h
      simp [recoverIndex, translatedLabel]
    · simp [recoverIndex, h, translatedLabel_inl_ne h]
  · rfl

theorem recover_translatedLabel (j : Fin k) (l' : Fin k ⊕ Option J → RV0 O) :
    translatedLabel j (l' ∘ recoverIndex j) (l' (Sum.inl j)) = l' := by
  funext i
  rcases i with i | (_ | i)
  · by_cases h : i = j
    · subst h
      exact translatedLabel_inl_self _ _ _
    · rw [translatedLabel_inl_ne h]
      simp [recoverIndex, h]
  · simp [translatedLabel, recoverIndex]
  · rfl

theorem translatedLabel_injective (j : Fin k) {l m : Fin k ⊕ J → RV0 O} {s t : RV0 O}
    (h : translatedLabel j l s = translatedLabel j m t) : l = m ∧ s = t := by
  refine ⟨?_, ?_⟩
  · rw [← translatedLabel_recover j l s, ← translatedLabel_recover j m t, h]
  · rw [← translatedLabel_inl_self j l s, ← translatedLabel_inl_self j m t, h]

/-- Two prepared points with the same packed label have the same label. -/
theorem mem_hull_of_pack {F : Type} {A : Set (PreparationPoint O (Fin k) F)}
    {p q : PreparationPoint O (Fin k) F} (hq : q ∈ A) (h : packPullbackLabel p = packPullbackLabel q) :
    p ∈ preparationHull O A := by
  refine ⟨q, hq, Prod.ext ?_ ?_⟩
  · funext i
    exact (congrFun h (Sum.inl i)).symm
  · funext i
    exact (congrFun h (Sum.inr i)).symm

theorem pack_eq_of_label {F : Type} {p q : PreparationPoint O (Fin k) F}
    (h : preparationLabel p = preparationLabel q) : packPullbackLabel p = packPullbackLabel q := by
  funext i
  rcases i with i | i
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrArg Prod.snd h) i

namespace CoordinatePreparation

variable (C : CoordinatePreparation O (Fin k) J)

/-- The locus of the transformation read on a packed old label. -/
@[expose] def LabelInLocus (l : Fin k ⊕ J → RV0 O) : Prop :=
  ((fun i : {i : Fin k // i ≠ C.coord} => l (Sum.inl i.val), l ∘ Sum.inr), l (Sum.inl C.coord)) ∈
    C.translation.locus

/-- The new leading term `s` allowed over an old label `l`. -/
@[expose] def TranslationCond (l : Fin k ⊕ J → RV0 O) (s : RV0 O) : Prop :=
  (C.LabelInLocus l ∧ unsignedValue O s < unsignedValue O (l (Sum.inl C.coord))) ∨
    (¬ C.LabelInLocus l ∧ s = l (Sum.inl C.coord))

theorem splitSource_fst (p : PreparationPoint O (Fin k) J) :
    (C.splitSource p).1 = (fun i => p.1 i.val, p.2) := rfl

theorem splitSource_snd (p : PreparationPoint O (Fin k) J) :
    (C.splitSource p).2 = p.1 C.coord := rfl

theorem inLocus_iff (p : PreparationPoint O (Fin k) J) :
    (coordinateBaseLabel O C.coord (C.splitSource p).1, rv O (p.1 C.coord)) ∈
      C.translation.locus ↔ C.LabelInLocus (packPullbackLabel p) := Iff.rfl

/-- Validity at a point, with the translated coordinate written directly. -/
theorem valid_at {A : Set (PreparationPoint O (Fin k) J)} (valid : C.ValidOn O A)
    {p : PreparationPoint O (Fin k) J} (hp : p ∈ preparationHull O A)
    (h : C.LabelInLocus (packPullbackLabel p)) :
    rv O (p.1 C.coord) ≠ 0 ∧
      rv O (C.translation.focus (C.splitSource p).1 (rv O (p.1 C.coord))) = rv O (p.1 C.coord) :=
  valid p hp h

theorem offset_of_not (x : ({i : Fin k // i ≠ C.coord} → K) × (J → RV0 O)) (t : RV0 O)
    (h : (coordinateBaseLabel O C.coord x, t) ∉ C.translation.locus) :
    C.translation.offset x t = 0 := by
  simp [RelativeTranslation.offset, h]

theorem offset_of_mem (x : ({i : Fin k // i ≠ C.coord} → K) × (J → RV0 O)) (t : RV0 O)
    (h : (coordinateBaseLabel O C.coord x, t) ∈ C.translation.locus) :
    C.translation.offset x t = C.translation.focus x t := by
  simp [RelativeTranslation.offset, h]

/-- The packed label of an image point. -/
theorem pack_map (p : PreparationPoint O (Fin k) J) :
    packPullbackLabel (C.map p) =
      translatedLabel C.coord (packPullbackLabel p) (rv O ((C.map p).1 C.coord)) := by
  funext i
  rcases i with i | (_ | i)
  · by_cases h : i = C.coord
    · subst h
      rw [translatedLabel_inl_self]
      rfl
    · rw [translatedLabel_inl_ne h]
      change rv O ((C.map p).1 i) = rv O (p.1 i)
      rw [C.untouched p h]
  · rfl
  · rfl

variable {C}

/-- On a point of the hull, the new leading term satisfies the image
condition. -/
theorem cond_map {A : Set (PreparationPoint O (Fin k) J)} (valid : C.ValidOn O A)
    {p : PreparationPoint O (Fin k) J} (hp : p ∈ preparationHull O A) :
    C.TranslationCond (packPullbackLabel p) (rv O ((C.map p).1 C.coord)) := by
  have hcoord := C.map_coord p
  by_cases hl : C.LabelInLocus (packPullbackLabel p)
  · obtain ⟨hn, hc⟩ := C.valid_at valid hp hl
    refine Or.inl ⟨hl, ?_⟩
    rw [C.offset_of_mem _ _ ((C.inLocus_iff p).2 hl)] at hcoord
    change unsignedValue O (rv O ((C.map p).1 C.coord)) < unsignedValue O (rv O (p.1 C.coord))
    rw [hcoord, unsignedValue_rv]
    apply (RelativeTranslation.focus_translation_iff hn hc).1
    rw [sub_add_cancel]
  · refine Or.inr ⟨hl, ?_⟩
    rw [C.offset_of_not _ _ (fun h => hl ((C.inLocus_iff p).1 h)), sub_zero] at hcoord
    rw [hcoord]
    rfl

/-- Every point whose label is allowed over a label of `A` lies in the
image of the hull of `A`. -/
theorem mem_image_of_cond {A : Set (PreparationPoint O (Fin k) J)}
    (valid : C.ValidOn O A) {q : PreparationPoint O (Fin k) (Option J)}
    {l : Fin k ⊕ J → RV0 O} (hl : l ∈ pullbackLabels O A) {s : RV0 O}
    (hq : packPullbackLabel q = translatedLabel C.coord l s) (hc : C.TranslationCond l s) :
    q ∈ C.map '' preparationHull O A := by
  obtain ⟨p₀, hp₀, rfl⟩ := hl
  set j := C.coord with hj
  have lead (i : Fin k) (h : i ≠ j) : rv O (q.1 i) = packPullbackLabel p₀ (Sum.inl i) := by
    have e := congrFun hq (Sum.inl i)
    rw [translatedLabel_inl_ne h] at e
    exact e
  have leadj : rv O (q.1 j) = s := by
    have e := congrFun hq (Sum.inl j)
    rw [translatedLabel_inl_self] at e
    exact e
  have old : q.2 none = packPullbackLabel p₀ (Sum.inl j) := congrFun hq (Sum.inr none)
  have aux (i : J) : q.2 (some i) = packPullbackLabel p₀ (Sum.inr i) := congrFun hq (Sum.inr (some i))
  let x : ({i : Fin k // i ≠ j} → K) × (J → RV0 O) := (fun i => q.1 i.val, q.2 ∘ some)
  have base : coordinateBaseLabel O j x =
      ((fun i : {i : Fin k // i ≠ j} => packPullbackLabel p₀ (Sum.inl i.val)),
        packPullbackLabel p₀ ∘ Sum.inr) := by
    refine Prod.ext ?_ ?_
    · funext i
      exact lead i.val i.property
    · funext i
      exact aux i
  let c := C.translation.offset x (packPullbackLabel p₀ (Sum.inl j))
  have hc' : rv O (q.1 j + c) = packPullbackLabel p₀ (Sum.inl j) := by
    rcases hc with ⟨hloc, hv⟩ | ⟨hloc, hs⟩
    · have hmem : (coordinateBaseLabel O j x, packPullbackLabel p₀ (Sum.inl j)) ∈
          C.translation.locus := by
        rw [base]
        exact hloc
      obtain ⟨z, hz⟩ := rv_surjective O (packPullbackLabel p₀ (Sum.inl j))
      let p'' : PreparationPoint O (Fin k) J := (Function.update q.1 j z, q.2 ∘ some)
      have hpack : packPullbackLabel p'' = packPullbackLabel p₀ := by
        funext i
        rcases i with i | i
        · by_cases h : i = j
          · subst h
            change rv O (Function.update q.1 _ z _) = _
            rw [Function.update_self]
            exact hz
          · change rv O (Function.update q.1 j z i) = _
            rw [Function.update_of_ne h]
            exact lead i h
        · exact aux i
      have hsplit : (C.splitSource p'').1 = x := by
        rw [splitSource_fst]
        refine Prod.ext ?_ rfl
        funext i
        exact Function.update_of_ne i.property _ _
      have hsnd : rv O (C.splitSource p'').2 = packPullbackLabel p₀ (Sum.inl j) := by
        rw [splitSource_snd]
        change rv O (Function.update q.1 j z j) = _
        rw [Function.update_self]
        exact hz
      have hloc'' : (coordinateBaseLabel O C.coord (C.splitSource p'').1,
          rv O (C.splitSource p'').2) ∈ C.translation.locus := by
        rw [hsplit, hsnd]
        exact hmem
      obtain ⟨hn, hfoc⟩ := valid p'' (mem_hull_of_pack hp₀ hpack) hloc''
      rw [hsnd] at hn
      rw [hsplit, hsnd] at hfoc
      have hcf : c = C.translation.focus x (packPullbackLabel p₀ (Sum.inl j)) :=
        C.offset_of_mem _ _ hmem
      rw [hcf]
      apply (RelativeTranslation.focus_translation_iff hn hfoc).2
      rw [← unsignedValue_rv, leadj]
      exact hv
    · have hmem : (coordinateBaseLabel O j x, packPullbackLabel p₀ (Sum.inl j)) ∉
          C.translation.locus := by
        rw [base]
        exact hloc
      have hc0 : c = 0 := C.offset_of_not _ _ hmem
      rw [hc0, add_zero, leadj, hs]
  let p' : PreparationPoint O (Fin k) J := (Function.update q.1 j (q.1 j + c), q.2 ∘ some)
  have hpack : packPullbackLabel p' = packPullbackLabel p₀ := by
    funext i
    rcases i with i | i
    · by_cases h : i = j
      · subst h
        change rv O (Function.update q.1 _ _ _) = _
        rw [Function.update_self]
        exact hc'
      · change rv O (Function.update q.1 j _ i) = _
        rw [Function.update_of_ne h]
        exact lead i h
    · exact aux i
  have hsplit : (C.splitSource p').1 = x := by
    rw [splitSource_fst]
    refine Prod.ext ?_ rfl
    funext i
    exact Function.update_of_ne i.property _ _
  have hsnd : (C.splitSource p').2 = q.1 j + c := by
    rw [splitSource_snd]
    exact Function.update_self _ _ _
  have hp'j : p'.1 C.coord = q.1 j + c := Function.update_self _ _ _
  refine ⟨p', mem_hull_of_pack hp₀ hpack, Prod.ext ?_ ?_⟩
  · funext i
    by_cases h : i = j
    · rw [h, C.map_coord, hsplit, hp'j, hc']
      exact add_sub_cancel_right _ _
    · rw [C.untouched p' h]
      exact Function.update_of_ne h _ _
  · funext o
    rcases o with _ | i
    · rw [C.old_lead]
      change rv O (Function.update q.1 j _ j) = _
      rw [Function.update_self, hc', old]
    · rw [C.old_aux]
      rfl

theorem image_label_iff {A : Set (PreparationPoint O (Fin k) J)}
    (valid : C.ValidOn O A) (hull : preparationHull O A = A) (l' : Fin k ⊕ Option J → RV0 O) :
    l' ∈ pullbackLabels O (C.map '' A) ↔
      ∃ l ∈ pullbackLabels O A, ∃ s, l' = translatedLabel C.coord l s ∧ C.TranslationCond l s := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, C.pack_map p, cond_map valid (hull.symm ▸ hp)⟩
  · rintro ⟨l, hl, s, rfl, hc⟩
    choose x hx using fun i => rv_surjective O (translatedLabel C.coord l s (Sum.inl i))
    let q : PreparationPoint O (Fin k) (Option J) :=
      (x, fun o => translatedLabel C.coord l s (Sum.inr o))
    have hq : packPullbackLabel q = translatedLabel C.coord l s := by
      funext i
      rcases i with i | i
      · exact hx i
      · rfl
    have hmem := mem_image_of_cond valid hl hq hc
    rw [hull] at hmem
    exact ⟨q, hmem, hq⟩

/-- The image of an RV-pullback is an RV-pullback. -/
theorem image_hull {A : Set (PreparationPoint O (Fin k) J)}
    (valid : C.ValidOn O A) (hull : preparationHull O A = A) :
    preparationHull O (C.map '' A) = C.map '' A := by
  refine Set.Subset.antisymm ?_
    (fun p hp => (⟨p, hp, rfl⟩ : preparationLabel p ∈ preparationLabel '' _))
  rintro q ⟨_, ⟨p, hp, rfl⟩, he⟩
  have hpack : packPullbackLabel q = translatedLabel C.coord (packPullbackLabel p)
      (rv O ((C.map p).1 C.coord)) := (pack_eq_of_label he.symm).trans (C.pack_map p)
  have hmem := mem_image_of_cond valid ⟨p, hp, rfl⟩ hpack (cond_map valid (hull.symm ▸ hp))
  rwa [hull] at hmem

/-- A label of the locus has a nonzero leading term in the translated
coordinate. -/
theorem lead_ne_zero {A : Set (PreparationPoint O (Fin k) J)} (valid : C.ValidOn O A)
    {l : Fin k ⊕ J → RV0 O} (hl : l ∈ pullbackLabels O A) (hloc : C.LabelInLocus l) :
    l (Sum.inl C.coord) ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := hl
  exact (C.valid_at valid ⟨p, hp, rfl⟩ hloc).1

/-- The labels of the locus are the labels of the points moved by the
transformation. -/
theorem locus_labels {A : Set (PreparationPoint O (Fin k) J)} (valid : C.ValidOn O A) :
    {l ∈ pullbackLabels O A | C.LabelInLocus l} =
      pullbackLabels O {p ∈ A | (C.map p).1 C.coord ≠ p.1 C.coord} := by
  have sub : A ⊆ preparationHull O A := fun p hp => ⟨p, hp, rfl⟩
  ext l
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hloc⟩
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    obtain ⟨hn, hc⟩ := C.valid_at valid (sub hp) hloc
    rw [C.map_coord, C.offset_of_mem _ _ ((C.inLocus_iff p).2 hloc)]
    intro h
    have h0 : C.translation.focus (C.splitSource p).1 (rv O (p.1 C.coord)) = 0 := sub_eq_self.1 h
    rw [h0, map_zero] at hc
    exact hn hc.symm
  · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    by_contra hloc
    rw [C.map_coord, C.offset_of_not _ _ (fun h => hloc ((C.inLocus_iff p).1 h)), sub_zero] at hne
    exact hne rfl

/-- Over each tuple of the other field leading terms, only finitely many
leading terms of the translated coordinate occur in the locus. -/
@[expose] def FocusDeletionFinite (C : CoordinatePreparation O (Fin k) J)
    (A : Set (PreparationPoint O (Fin k) J)) : Prop :=
  ∀ w : Fin k → RV0 O, {t | ∃ l ∈ pullbackLabels O A, C.LabelInLocus l ∧ l (Sum.inl C.coord) = t ∧
    ∀ i, i ≠ C.coord → l (Sum.inl i) = w i}.Finite

/-- The image has finite RV fibers over its field leading terms. -/
theorem image_finiteLabelFibers {A : Set (PreparationPoint O (Fin k) J)}
    (valid : C.ValidOn O A) (hull : preparationHull O A = A)
    (hfin : FiniteLabelFibers O (pullbackLabels O A)) (fd : FocusDeletionFinite C A) :
    FiniteLabelFibers O (pullbackLabels O (C.map '' A)) := by
  intro v
  set j := C.coord with hj
  let T0 : Set (RV0 O) := insert (v j) {t | ∃ l ∈ pullbackLabels O A, C.LabelInLocus l ∧
    l (Sum.inl C.coord) = t ∧ ∀ i, i ≠ C.coord → l (Sum.inl i) = v i}
  have hT0 : T0.Finite := (fd v).insert _
  let R (t : RV0 O) : Set (J → RV0 O) := {r | Sum.elim (Function.update v j t) r ∈ pullbackLabels O A}
  have big : (⋃ t ∈ T0, (fun r : J → RV0 O => fun o : Option J => o.elim t r) '' R t).Finite :=
    hT0.biUnion fun t _ => ((hfin (Function.update v j t)).image _)
  refine big.subset ?_
  intro s' hs'
  obtain ⟨l, hl, s, he, hc⟩ := (image_label_iff valid hull _).1 hs'
  have hnone : s' none = l (Sum.inl j) := congrFun he (Sum.inr none)
  have hsome (i : J) : s' (some i) = l (Sum.inr i) := congrFun he (Sum.inr (some i))
  have hinl (i : Fin k) (h : i ≠ j) : v i = l (Sum.inl i) := by
    have e := congrFun he (Sum.inl i)
    rw [translatedLabel_inl_ne h] at e
    exact e
  have hvj : v j = s := by
    have e := congrFun he (Sum.inl j)
    rw [translatedLabel_inl_self] at e
    exact e
  refine Set.mem_iUnion₂.2 ⟨s' none, ?_, s' ∘ some, ?_, ?_⟩
  · rcases hc with ⟨hloc, _⟩ | ⟨_, hs⟩
    · exact Or.inr ⟨l, hl, hloc, hnone.symm, fun i h => (hinl i h).symm⟩
    · exact Or.inl (hnone.trans (hs.symm.trans hvj.symm))
  · change Sum.elim (Function.update v j (s' none)) (s' ∘ some) ∈ pullbackLabels O A
    convert hl using 1
    funext i
    rcases i with i | i
    · by_cases h : i = j
      · subst h
        rw [Sum.elim_inl, Function.update_self, hnone]
      · rw [Sum.elim_inl, Function.update_of_ne h]
        exact hinl i h
    · exact hsome i
  · funext o
    rcases o with _ | i <;> rfl

end CoordinatePreparation

end Labels

section Definable

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ} {J : Type}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "X" => CanonicalSort O

/-- The labels of a definable set of prepared points are definable. -/
theorem pullbackLabels_definable_of [Finite J] {A : Set (PreparationPoint O (Fin k) J)}
    (hA : SortedDefinableOver 𝓜 S.carrier
      {a : SortedAssignment X (MixedVariables k J) | mixedTuple a ∈ A}) :
    isRVSet 𝓜 S (pullbackLabels O A) := by
  have h := (packPullbackLabel_definable hO power S (n := k) (I := J)).image hA
  unfold isRVSet
  convert h using 1
  ext a
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨x, rfl⟩ := mixedTuple_surjective (O := O) p
    exact ⟨x, hp, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨mixedTuple x, hx, he⟩

variable {O hO power S}

/-- The graph of a transformation on `A`, as a definable relation of
mixed tuples. -/
abbrev TranslationGraph (A : Set (PreparationPoint O (Fin k) J))
    (C : CoordinatePreparation O (Fin k) J) : Prop :=
  DefinableRelation 𝓜 S.carrier
    (fun (a : SortedAssignment X (MixedVariables k J))
      (b : SortedAssignment X (MixedVariables k (Option J))) =>
      mixedTuple a ∈ A ∧ C.map (mixedTuple a) = mixedTuple b)

theorem TranslationGraph.image_definable [Finite J] {A : Set (PreparationPoint O (Fin k) J)}
    {C : CoordinatePreparation O (Fin k) J} (graph : TranslationGraph (S := S) A C) :
    SortedDefinableOver 𝓜 S.carrier
      {b : SortedAssignment X (MixedVariables k (Option J)) | mixedTuple b ∈ C.map '' A} := by
  have g := graph.transpose
  have h := definable_project_mixed g
  convert h using 1
  ext b
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨a, rfl⟩ := mixedTuple_surjective (O := O) p
    exact ⟨a, hp, he⟩
  · rintro ⟨a, hp, he⟩
    exact ⟨_, hp, he⟩

theorem TranslationGraph.moved_definable [Finite J] {A : Set (PreparationPoint O (Fin k) J)}
    {C : CoordinatePreparation O (Fin k) J} (graph : TranslationGraph (S := S) A C) :
    SortedDefinableOver 𝓜 S.carrier
      {a : SortedAssignment X (MixedVariables k J) |
        mixedTuple a ∈ {p ∈ A | (C.map p).1 C.coord ≠ p.1 C.coord}} := by
  have g := graph
  have hne := (SortedDefinableOver.coordinate_eq (M := 𝓜) (A := S.carrier)
    (Var := SumVariables (MixedVariables k J) (MixedVariables k (Option J)))
    .vf (.inl C.coord) (.inr C.coord)).compl
  have h := definable_project_mixed (g.inter hne)
  convert h using 1
  ext a
  constructor
  · rintro ⟨hp, hne⟩
    obtain ⟨b, hb⟩ := mixedTuple_surjective (O := O) (C.map (mixedTuple a))
    refine ⟨b, ⟨hp, hb.symm⟩, ?_⟩
    intro h
    apply hne
    have e : (C.map (mixedTuple a)).1 C.coord = b .vf C.coord := by
      rw [← hb]
      rfl
    exact e.trans h.symm
  · rintro ⟨b, ⟨hp, hb⟩, hne⟩
    refine ⟨hp, fun h => hne ?_⟩
    have hb' : C.map (mixedTuple a) = mixedTuple b := hb
    have e : (C.map (mixedTuple a)).1 C.coord = b .vf C.coord := by
      rw [hb']
      rfl
    exact (e.symm.trans h).symm

end Definable

end GeneralizedEuler.Section5
