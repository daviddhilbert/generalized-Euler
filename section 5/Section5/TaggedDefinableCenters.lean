module

public import Section5.TaggedStandardContractions
public import Section5.FixedBaseCenters
public import Section5.StandardHeadContractions

/-! A definable family of points and open discs over RV tags has a center
given by a fixed-base definable function of the tags. Every fiber is a union
of translated leading-term fibers about its center. The center is taken from
the finite set of base points supplied by the fixed-base unary preparation
of the family: if no base center lies in the fiber, the nearest one has
distance equal to the radius, so the fiber is a single translated
leading-term fiber about it. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

section Fibers

variable {K : Type z} [Field K] (O : ValuationSubring K) {I : Type}

/-- The fiber of `D` over `q` is a union of translated leading-term fibers
about `a`. -/
@[expose] def CentersFiber (D : Set (K × (I → RV0 O))) (q : I → RV0 O) (a : K) : Prop :=
  ∀ x y, rv O (x - a) = rv O (y - a) → ((x,q) ∈ D ↔ (y,q) ∈ D)

theorem centersFiber_of_empty (D : Set (K × (I → RV0 O))) (q : I → RV0 O)
    (empty : ∀ x, (x,q) ∉ D) (a : K) : CentersFiber O D q a :=
  fun x y _ => ⟨fun h => (empty x h).elim,fun h => (empty y h).elim⟩

/-- An open disc is a union of translated leading-term fibers about each of
its points. -/
theorem centers_openDisc {c a : K} {r : O.ValueGroup} (ha : a ∈ openDisc O c r) {x y : K}
    (h : rv O (x - a) = rv O (y - a)) : x ∈ openDisc O c r ↔ y ∈ openDisc O c r := by
  rw [← openDisc_change_center O ha]
  change O.valuation (x - a) < r ↔ O.valuation (y - a) < r
  rw [← unsignedValue_rv,← unsignedValue_rv,h]

/-- The first center in the list about which the fiber is a union of
translated leading-term fibers, and the default if there is none. -/
@[expose] def firstCenter (D : Set (K × (I → RV0 O))) (d : K) : List K → (I → RV0 O) → K
  | [], _ => d
  | a :: l, q => by
    classical
    exact if CentersFiber O D q a then a else firstCenter D d l q

theorem firstCenter_spec (D : Set (K × (I → RV0 O))) (d : K) (q : I → RV0 O) :
    ∀ l : List K, (∃ a ∈ l, CentersFiber O D q a) → CentersFiber O D q (firstCenter O D d l q)
  | [], ⟨_,h,_⟩ => (List.not_mem_nil h).elim
  | a :: l, ⟨b,hb,hc⟩ => by
    classical
    by_cases h : CentersFiber O D q a
    · change CentersFiber O D q (if CentersFiber O D q a then a else firstCenter O D d l q)
      rw [ite_eq_left h]
      exact h
    · change CentersFiber O D q (if CentersFiber O D q a then a else firstCenter O D d l q)
      rw [ite_eq_right h]
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (h hc).elim
      · exact firstCenter_spec D d q l ⟨b,hb,hc⟩

/-- A point or an open disc with finitely many centers deciding membership
is a union of translated leading-term fibers about one of the centers. -/
theorem exists_center_of_finite_centers (C : Finset K) (D : Set K)
    (stable : ∀ x y, (∀ c ∈ C, rv O (x - c) = rv O (y - c)) → (x ∈ D ↔ y ∈ D))
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (shape : (∃ w, D = {w}) ∨ ∃ c r, r ≠ 0 ∧ D = openDisc O c r) :
    ∃ a ∈ C, ∀ x y, rv O (x - a) = rv O (y - a) → (x ∈ D ↔ y ∈ D) := by
  classical
  have nonempty : C.Nonempty := by
    by_contra hC
    rw [Finset.not_nonempty_iff_eq_empty] at hC
    have all (x y : K) : x ∈ D ↔ y ∈ D := stable x y (by simp [hC])
    rcases shape with ⟨w,rfl⟩ | ⟨c,r,hr,rfl⟩
    · have h := (all (w+1) w).2 rfl
      exact one_ne_zero (add_left_cancel (h.trans (add_zero w).symm))
    · obtain ⟨z,hz⟩ := O.valuation_surjective r
      have h := (all (c+z) c).2 (mem_openDisc_center O hr c)
      change O.valuation (c + z - c) < r at h
      rw [add_sub_cancel_left,hz] at h
      exact lt_irrefl _ h
  rcases shape with ⟨w,rfl⟩ | ⟨c,r,hr,rfl⟩
  · by_cases hw : w ∈ C
    · refine ⟨w,hw,fun x y h => ?_⟩
      change x = w ↔ y = w
      rw [← sub_eq_zero,← sub_eq_zero (a := y),← rv_eq_zero_iff O,← rv_eq_zero_iff O (x := y - w),h]
    exfalso
    obtain ⟨m,hm,least⟩ := C.exists_min_image (fun a => O.valuation (w - a)) nonempty
    have ne (a : K) (ha : a ∈ C) : w - a ≠ 0 := fun e => hw ((sub_eq_zero.1 e) ▸ ha)
    have pos : 0 < O.valuation (w - m) := pos_iff_ne_zero.2 ((map_ne_zero _).2 (ne m hm))
    let y := w + eps * (w - m)
    have same : ∀ a ∈ C, rv O (y - a) = rv O (w - a) := by
      intro a ha
      apply (rv_eq_rv_iff_valuation O (ne a ha)).2
      rw [show y - a - (w - a) = eps * (w - m) by ring,map_mul]
      exact (mul_lt_mul_of_pos_right small pos).trans_le (by simpa only [one_mul] using least a ha)
    have mem : y ∈ ({w} : Set K) := (stable y w same).2 rfl
    have e : eps * (w - m) = 0 := by
      have h : w + eps * (w - m) = w + 0 := (Set.mem_singleton_iff.1 mem).trans (add_zero w).symm
      exact add_left_cancel h
    exact (mul_ne_zero he (ne m hm)) e
  · obtain ⟨m,hm,least⟩ := C.exists_min_image (fun a => O.valuation (c - a)) nonempty
    rcases lt_trichotomy (O.valuation (c - m)) r with lt | eq | gt
    · have inside : m ∈ openDisc O c r := by
        change O.valuation (m - c) < r
        rwa [← O.valuation.map_neg,neg_sub]
      exact ⟨m,hm,fun x y h => centers_openDisc O inside h⟩
    · have ne : c - m ≠ 0 := by
        intro e
        rw [e,map_zero] at eq
        exact hr eq.symm
      refine ⟨m,hm,fun x y h => ?_⟩
      have test (z : K) : z ∈ openDisc O c r ↔ rv O (z - m) = rv O (c - m) := by
        rw [rv_eq_rv_iff_valuation O ne,sub_sub_sub_cancel_right,eq]
        rfl
      rw [test,test,h]
    · exfalso
      obtain ⟨z,hz⟩ := O.valuation_surjective r
      have ne (a : K) (ha : a ∈ C) : c - a ≠ 0 := by
        intro e
        have h := least a ha
        rw [e,map_zero] at h
        exact (lt_of_le_of_lt (zero_le) gt).ne' (le_antisymm h zero_le)
      have same : ∀ a ∈ C, rv O ((c + z) - a) = rv O (c - a) := by
        intro a ha
        apply (rv_eq_rv_iff_valuation O (ne a ha)).2
        rw [show c + z - a - (c - a) = z by ring,hz]
        exact gt.trans_le (least a ha)
      have mem := (stable (c + z) c same).2 (mem_openDisc_center O hr c)
      change O.valuation (c + z - c) < r at mem
      rw [add_sub_cancel_left,hz] at mem
      exact lt_irrefl _ mem

end Fibers

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  {I : Type}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- Being a union of translated leading-term fibers about a base point is a
fixed-base definable condition on the tags. -/
theorem centersFiber_definable
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (D : Set (K × (I → RV0 O)))
    (defD : SortedDefinableOver 𝓜 S.carrier {a : SortedAssignment Z (MixedVariables 1 I) | (a .vf 0,a .rv) ∈ D})
    (c : S.carrier .vf) :
    SortedDefinableOver 𝓜 S.carrier {a : SortedAssignment Z (RVVariables I) | CentersFiber O D (a .rv) c.val} := by
  let W := MixedVariables 2 (Fin 1)
  let T := SumVariables (RVVariables I) W
  let first : (s : TCsort) → MixedVariables 1 I s → T s
    | .vf => fun _ => .inr 0
    | .rv => Sum.inl
  let second : (s : TCsort) → MixedVariables 1 I s → T s
    | .vf => fun _ => .inr 1
    | .rv => Sum.inl
  let x : SortedTerm L E (WithBase S.carrier T) .vf := .var (.inr (.inr 0))
  let y : SortedTerm L E (WithBase S.carrier T) .vf := .var (.inr (.inr 1))
  let center : SortedTerm L E (WithBase S.carrier T) .vf := .var (.inl c)
  have inX := defD.pullback_relabel first
  have outY := (defD.pullback_relabel second).compl
  have lx := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := T)
    .rv (.inr 0) (rvOfVF (subVF F x center))
  have ly := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := T)
    .rv (.inr 0) (rvOfVF (subVF F y center))
  have bad := definable_project_mixed (inX.inter (outY.inter (lx.inter ly)))
  convert bad.compl using 1
  ext a
  have ev (w : SortedAssignment Z W) (t : SortedTerm L E (WithBase S.carrier T) .vf) :
      (rvOfVF (subVF F t center)).realize 𝓜 (fun s => Sum.elim Subtype.val (Sum.elim (a s) (w s))) =
        rv O (t.realize 𝓜 (fun s => Sum.elim Subtype.val (Sum.elim (a s) (w s))) - c.val) := by
    rw [eval_rvOfVF O hO power,eval_subVF O hO power F minusOne hm hF]
    rfl
  change CentersFiber O D (a .rv) c.val ↔
    ¬ ∃ w : SortedAssignment Z W, (w .vf 0,a .rv) ∈ D ∧ (w .vf 1,a .rv) ∉ D ∧
      w .rv 0 = (rvOfVF (subVF F x center)).realize 𝓜 (fun s => Sum.elim Subtype.val (Sum.elim (a s) (w s))) ∧
      w .rv 0 = (rvOfVF (subVF F y center)).realize 𝓜 (fun s => Sum.elim Subtype.val (Sum.elim (a s) (w s)))
  simp only [ev]
  change CentersFiber O D (a .rv) c.val ↔
    ¬ ∃ w : SortedAssignment Z W, (w .vf 0,a .rv) ∈ D ∧ (w .vf 1,a .rv) ∉ D ∧
      w .rv 0 = rv O (w .vf 0 - c.val) ∧ w .rv 0 = rv O (w .vf 1 - c.val)
  constructor
  · rintro h ⟨w,hx,hy,ex,ey⟩
    exact hy ((h _ _ (ex.symm.trans ey)).1 hx)
  · intro h p q e
    have one (u v : K) (he : rv O (u - c.val) = rv O (v - c.val)) (hu : (u,a .rv) ∈ D) : (v,a .rv) ∈ D := by
      by_contra hv
      let w : SortedAssignment Z W
        | .vf => Fin.cases u (fun _ => v)
        | .rv => fun _ => rv O (u - c.val)
      exact h ⟨w,hu,hv,rfl,he⟩
    exact ⟨one p q e,one q p e.symm⟩

/-- The graph of the first valid center among finitely many base points is
fixed-base definable. -/
theorem firstCenter_graph
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (D : Set (K × (I → RV0 O)))
    (defD : SortedDefinableOver 𝓜 S.carrier {a : SortedAssignment Z (MixedVariables 1 I) | (a .vf 0,a .rv) ∈ D})
    (d : S.carrier .vf) :
    ∀ cs : List (S.carrier .vf), DefinableRelation 𝓜 S.carrier
      (fun (a : SortedAssignment Z (RVVariables I)) (b : fieldAssignment 1 Z) =>
        firstCenter O D d.val (cs.map Subtype.val) (a .rv) = b .vf 0)
  | [] => by
    unfold DefinableRelation
    convert SortedDefinableOver.coordinate_eq_parameter (M := 𝓜) (A := S.carrier)
      (Var := SumVariables (RVVariables I) (MixedVariables 1 Empty)) .vf (.inr 0) d using 1
    ext a
    exact eq_comm
  | c :: cs => by
    classical
    have rest := firstCenter_graph F minusOne hm hF D defD d cs
    have test := (centersFiber_definable O hO power S F minusOne hm hF D defD c).pullback_relabel
      (fun _ => (Sum.inl : RVVariables I _ → SumVariables (RVVariables I) (MixedVariables 1 Empty) _))
    have value := SortedDefinableOver.coordinate_eq_parameter (M := 𝓜) (A := S.carrier)
      (Var := SumVariables (RVVariables I) (MixedVariables 1 Empty)) .vf (.inr 0) c
    unfold DefinableRelation at rest ⊢
    convert (test.inter value).union (test.compl.inter rest) using 1
    ext a
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    change (if CentersFiber O D (a .rv ∘ Sum.inl) c.val then c.val else
        firstCenter O D d.val (cs.map Subtype.val) (a .rv ∘ Sum.inl)) = a .vf (.inr 0) ↔
      (CentersFiber O D (a .rv ∘ Sum.inl) c.val ∧ a .vf (.inr 0) = c.val) ∨
        (¬ CentersFiber O D (a .rv ∘ Sum.inl) c.val ∧
          firstCenter O D d.val (cs.map Subtype.val) (a .rv ∘ Sum.inl) = a .vf (.inr 0))
    by_cases h : CentersFiber O D (a .rv ∘ Sum.inl) c.val
    · rw [ite_eq_left h]
      exact ⟨fun e => .inl ⟨h,e.symm⟩,fun e => e.elim (fun e => e.2.symm) (fun e => (e.1 h).elim)⟩
    · rw [ite_eq_right h]
      exact ⟨fun e => .inr ⟨h,e⟩,fun e => e.elim (fun e => (h e.1).elim) (fun e => e.2)⟩

/-- A fixed-base definable family of points and open discs over RV tags has
a fixed-base definable center: every fiber is a union of translated
leading-term fibers about the center of its tag. -/
theorem tagged_definable_center (hyp : HeadPreparationHypotheses O hO power S)
    (sat : RealizesFinitelySatisfiableTypes 𝓜 (CenterTestVariables S.carrier I)
      (CenterTestAssignments S.carrier I))
    (immediate : ∀ x y : K, (∀ c : S.carrier .vf, rv O (x-c.val) = rv O (y-c.val)) →
      SameUnaryType 𝓜 (S.carrier .vf) x y)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (d : S.carrier .vf)
    (D : Set (K × (I → RV0 O)))
    (defD : SortedDefinableOver 𝓜 S.carrier {a : SortedAssignment Z (MixedVariables 1 I) | (a .vf 0,a .rv) ∈ D})
    (shape : ∀ q, (∀ x, (x,q) ∉ D) ∨ (∃ w, {x | (x,q) ∈ D} = {w}) ∨
      ∃ c r, r ≠ 0 ∧ {x | (x,q) ∈ D} = openDisc O c r) :
    ∃ c : (I → RV0 O) → K,
      DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (RVVariables I)) (b : fieldAssignment 1 Z) =>
        c (a .rv) = b .vf 0) ∧ ∀ q, CentersFiber O D q (c q) := by
  classical
  obtain ⟨C,hC⟩ := finite_centers_of_definable O hO power S hyp.minusOne hyp.minusOne_realizes
    hyp.fieldTerms hyp.fieldTerms_realize sat immediate D defD
  let cs := C.toList
  refine ⟨firstCenter O D d.val (cs.map Subtype.val),
    firstCenter_graph O hO power S hyp.fieldTerms hyp.minusOne hyp.minusOne_realizes hyp.fieldTerms_realize
      D defD d cs,fun q => ?_⟩
  rcases shape q with empty | sh
  · exact centersFiber_of_empty O D q empty _
  apply firstCenter_spec
  have stable (x y : K) (h : ∀ c ∈ C.image Subtype.val, rv O (x - c) = rv O (y - c)) :
      x ∈ {x | (x,q) ∈ D} ↔ y ∈ {x | (x,q) ∈ D} :=
    hC x y q (fun c hc => h c.val (Finset.mem_image_of_mem _ hc))
  obtain ⟨a,ha,hc⟩ := exists_center_of_finite_centers O (C.image Subtype.val) {x | (x,q) ∈ D}
    stable he small sh
  obtain ⟨c,hc',rfl⟩ := Finset.mem_image.1 ha
  exact ⟨c.val,List.mem_map.2 ⟨c,Finset.mem_toList.2 hc',rfl⟩,hc⟩

end GeneralizedEuler.Section5
