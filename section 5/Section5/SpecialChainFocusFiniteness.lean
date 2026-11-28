module

public import Section5.SpecialChainTranslationLabels
public import Section5.FiniteRVFieldGraphs
public import Section5.GeneratedParameterSchemes

/-! The deletion bound for a centripetal transformation with a definable
graph. Fix a field tuple `x` with the given leading terms. Over the base
with `x` named, the translation is a definable function of the RV
coordinates, so it has finitely many values. The leading term of the
translated coordinate is the leading term of the focus on the locus, so
it takes finitely many values over the other leading terms. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO power)} {k : ℕ} {J : Type}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "X" => CanonicalSort O

/-- A point of `A` over the field tuple `x` (away from the translated
coordinate) and the RV tuple `r` (the old leading term at `none`),
with its image. -/
@[expose] def FocusWitness (A : Set (PreparationPoint O (Fin k) J))
    (C : CoordinatePreparation O (Fin k) J) (x : Fin k → K) (r : Option J → RV0 O)
    (a : SortedAssignment X (MixedVariables k J)) (b : SortedAssignment X (MixedVariables k (Option J))) :
    Prop :=
  (mixedTuple a ∈ A ∧ C.map (mixedTuple a) = mixedTuple b) ∧
    (∀ i : {i : Fin k // i ≠ C.coord}, a .vf i = x i) ∧ (∀ i, a .rv i = r (some i)) ∧
    r none = rv O (a .vf C.coord)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem FocusWitness.offset {A : Set (PreparationPoint O (Fin k) J)}
    {C : CoordinatePreparation O (Fin k) J} {x : Fin k → K} {r : Option J → RV0 O}
    {a : SortedAssignment X (MixedVariables k J)} {b : SortedAssignment X (MixedVariables k (Option J))}
    (h : FocusWitness A C x r a b) :
    a .vf C.coord - b .vf C.coord = C.translation.offset (fun i => x i.val, r ∘ some) (r none) := by
  obtain ⟨⟨_, hb⟩, hx, hr, hl⟩ := h
  have e : b .vf C.coord = (C.map (mixedTuple a)).1 C.coord := by
    rw [hb]
    rfl
  rw [e, C.map_coord]
  have hs : (C.splitSource (mixedTuple a)).1 = (fun i => x i.val, r ∘ some) := by
    rw [CoordinatePreparation.splitSource_fst]
    refine Prod.ext ?_ ?_
    · funext i
      exact hx i
    · funext i
      exact hr i
  rw [hs]
  change a .vf C.coord - (a .vf C.coord - C.translation.offset _ (rv O (a .vf C.coord))) = _
  rw [← hl, sub_sub_cancel]

variable (F : FieldTerms (convexLanguage L))
  (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
  (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)

local notation "𝓟" => MixedVariables k Empty
local notation "𝓤" => MixedVariables 1 (Option J)
local notation "𝓗" => SumVariables (MixedVariables k J) (MixedVariables k (Option J))
local notation "𝓦" => SumVariables (SumVariables 𝓟 𝓤) 𝓗

include hm hF in
/-- The graph of the translation as a function of the RV coordinates,
with the field tuple as a parameter, is definable over the base. Outside
the labels of `A` the value is the parameter coordinate. -/
theorem focusGraph_definable [Finite J] {A : Set (PreparationPoint O (Fin k) J)}
    {C : CoordinatePreparation O (Fin k) J} (graph : TranslationGraph (S := S) A C) :
    SortedDefinableOver 𝓜 S.carrier
      {v : SortedAssignment X (SumVariables 𝓟 𝓤) |
        (∃ a b, FocusWitness A C (fun i => v .vf (.inl i)) (fun o => v .rv (.inr o)) a b ∧
            v .vf (.inr 0) = a .vf C.coord - b .vf C.coord) ∨
          ((¬ ∃ a b, FocusWitness A C (fun i => v .vf (.inl i)) (fun o => v .rv (.inr o)) a b) ∧
            v .vf (.inr 0) = v .vf (.inl C.coord))} := by
  have g := graph
  unfold TranslationGraph DefinableRelation at g
  have h1 := g.pullback_relabel (W := 𝓦) (fun _ => Sum.inr)
  have h2 := SortedDefinableOver.iInter (fun i : {i : Fin k // i ≠ C.coord} =>
    SortedDefinableOver.coordinate_eq (M := 𝓜) (A := S.carrier) (Var := 𝓦)
      .vf (.inr (.inl i.val)) (.inl (.inl i.val)))
  have h3 := SortedDefinableOver.iInter (fun i : J =>
    SortedDefinableOver.coordinate_eq (M := 𝓜) (A := S.carrier) (Var := 𝓦)
      .rv (.inr (.inl i)) (.inl (.inr (some i))))
  have h4 := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := 𝓦)
    .rv (.inl (.inr none)) (rvOfVF (.var (.inr (.inr (.inl C.coord)))))
  have h5 := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := 𝓦)
    .vf (.inl (.inr 0)) (subVF F (.var (.inr (.inr (.inl C.coord)))) (.var (.inr (.inr (.inr C.coord)))))
  let wit (w : SortedAssignment X 𝓦) : Prop :=
    FocusWitness A C (fun i => w .vf (.inl (.inl i))) (fun o => w .rv (.inl (.inr o)))
      (fun s i => w s (.inr (.inl i))) (fun s i => w s (.inr (.inr i)))
  have hB2 : SortedDefinableOver 𝓜 S.carrier {w : SortedAssignment X 𝓦 | wit w} := by
    convert h1.inter (h2.inter (h3.inter h4)) using 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, eval_rvOfVF O hO power,
      SortedTerm.realize]
    exact Iff.rfl
  have hB1 : SortedDefinableOver 𝓜 S.carrier {w : SortedAssignment X 𝓦 |
      wit w ∧ w .vf (.inl (.inr 0)) = w .vf (.inr (.inl C.coord)) - w .vf (.inr (.inr C.coord))} := by
    convert hB2.inter h5 using 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, eval_subVF O hO power F minusOne hm hF,
      SortedTerm.realize]
    exact Iff.rfl
  have hG1 := definable_project_mixed hB1
  have hG2 := definable_project_mixed hB2
  have hG3 := SortedDefinableOver.coordinate_eq (M := 𝓜) (A := S.carrier)
    (Var := SumVariables 𝓟 𝓤) .vf (.inr 0) (.inl C.coord)
  have proj (v : SortedAssignment X (SumVariables 𝓟 𝓤)) :
      (∃ y : SortedAssignment X 𝓗, wit (fun s => Sum.elim (v s) (y s))) ↔
        ∃ a b, FocusWitness A C (fun i => v .vf (.inl i)) (fun o => v .rv (.inr o)) a b := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨fun s i => y s (.inl i), fun s i => y s (.inr i), hy⟩
    · rintro ⟨a, b, h⟩
      exact ⟨fun s => Sum.elim (a s) (b s), h⟩
  have proj' (v : SortedAssignment X (SumVariables 𝓟 𝓤)) :
      (∃ y : SortedAssignment X 𝓗, wit (fun s => Sum.elim (v s) (y s)) ∧
          v .vf (.inr 0) = y .vf (.inl C.coord) - y .vf (.inr C.coord)) ↔
        ∃ a b, FocusWitness A C (fun i => v .vf (.inl i)) (fun o => v .rv (.inr o)) a b ∧
          v .vf (.inr 0) = a .vf C.coord - b .vf C.coord := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨fun s i => y s (.inl i), fun s i => y s (.inr i), hy, he⟩
    · rintro ⟨a, b, h, he⟩
      exact ⟨fun s => Sum.elim (a s) (b s), h, he⟩
  convert hG1.union (hG2.compl.inter hG3) using 1
  ext v
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  rw [← proj' v, ← proj v]
  exact Iff.rfl

/-- The translation as a function of the RV coordinates over the field
tuple `x`, extended by a coordinate of `x` outside the labels of `A`. -/
@[expose] def focusValue (A : Set (PreparationPoint O (Fin k) J))
    (C : CoordinatePreparation O (Fin k) J) (x : Fin k → K) (r : Option J → RV0 O) : K := by
  classical
  exact if ∃ a b, FocusWitness A C x r a b then
    C.translation.offset (fun i => x i.val, r ∘ some) (r none) else x C.coord

/-- The field assignment of a tuple. -/
@[expose] def fieldPoint (x : Fin k → K) : fieldAssignment k X
  | .vf => x
  | .rv => fun e => e.elim

include hm hF in
theorem focusValue_graph_definable [Finite J] {A : Set (PreparationPoint O (Fin k) J)}
    {C : CoordinatePreparation O (Fin k) J} (graph : TranslationGraph (S := S) A C) (x : Fin k → K) :
    SortedDefinableOver 𝓜 ((𝓜).termGenerated (namedTuple S (fieldPoint x))).carrier
      {u : SortedAssignment X (MixedVariables 1 (Option J)) | u .vf 0 = focusValue A C x (u .rv)} := by
  classical
  have h := definable_scheme_at_fiber (fieldPoint x) _
    (focusGraph_definable F minusOne hm hF graph)
  convert h using 1
  ext u
  change u .vf 0 = focusValue A C x (u .rv) ↔
    (∃ a b, FocusWitness A C x (u .rv) a b ∧ u .vf 0 = a .vf C.coord - b .vf C.coord) ∨
      ((¬ ∃ a b, FocusWitness A C x (u .rv) a b) ∧ u .vf 0 = x C.coord)
  unfold focusValue
  split_ifs with hw
  · obtain ⟨a, b, hab⟩ := hw
    rw [← hab.offset]
    constructor
    · intro he
      exact Or.inl ⟨a, b, hab, he⟩
    · rintro (⟨a', b', hab', he⟩ | ⟨hn, _⟩)
      · rw [he, hab'.offset, hab.offset]
      · exact absurd ⟨a, b, hab⟩ hn
  · constructor
    · intro he
      exact Or.inr ⟨hw, he⟩
    · rintro (⟨a', b', hab', _⟩ | ⟨_, he⟩)
      · exact absurd ⟨a', b', hab'⟩ hw
      · exact he

include hm hF in
/-- **Finite deletion.** If the graph of a valid centripetal
transformation on an RV-pullback is definable, the leading terms of the
translated coordinate on the locus are finitely many over the other
field leading terms. -/
theorem focusDeletionFinite_of_graph [Finite J]
    (sat : ∀ (p : fieldAssignment k X) (I : Type), Finite I →
      RealizesFinitelySatisfiableTypes 𝓜
        (CenterTestVariables ((𝓜).termGenerated (namedTuple S p)).carrier I)
        (CenterTestAssignments ((𝓜).termGenerated (namedTuple S p)).carrier I))
    (immediate : ∀ (p : fieldAssignment k X) (x y : K),
      (∀ c : ((𝓜).termGenerated (namedTuple S p)).carrier .vf, rv O (x - c.val) = rv O (y - c.val)) →
        SameUnaryType 𝓜 (((𝓜).termGenerated (namedTuple S p)).carrier .vf) x y)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    {A : Set (PreparationPoint O (Fin k) J)} {C : CoordinatePreparation O (Fin k) J}
    (valid : C.ValidOn O A) (hull : preparationHull O A = A)
    (graph : TranslationGraph (S := S) A C) :
    C.FocusDeletionFinite A := by
  classical
  intro w
  choose x hx using fun i => rv_surjective O (w i)
  obtain ⟨Cf, hCf⟩ := finite_definable_rv_field_image O hO power
    ((𝓜).termGenerated (namedTuple S (fieldPoint x))) F minusOne hm hF
    (sat (fieldPoint x) (Option J) inferInstance) (immediate (fieldPoint x)) he small
    (focusValue A C x) (focusValue_graph_definable F minusOne hm hF graph x)
  have fin : (Set.range (focusValue A C x)).Finite :=
    ((Cf.finite_toSet.image Subtype.val)).subset hCf
  refine (fin.image (rv O)).subset ?_
  rintro t ⟨l, hl, hloc, hlt, hw⟩
  obtain ⟨p₀, hp₀, rfl⟩ := hl
  let r : Option J → RV0 O := fun o => o.elim t (packPullbackLabel p₀ ∘ Sum.inr)
  obtain ⟨c, hc⟩ := rv_surjective O t
  let p₁ : PreparationPoint O (Fin k) J := (Function.update x C.coord c, p₀.2)
  have hpack : packPullbackLabel p₁ = packPullbackLabel p₀ := by
    funext i
    rcases i with i | i
    · by_cases h : i = C.coord
      · subst h
        change rv O (Function.update x _ c _) = _
        rw [Function.update_self, hc, hlt]
      · change rv O (Function.update x C.coord c i) = _
        rw [Function.update_of_ne h, hx, hw i h]
    · rfl
  have hp₁ : p₁ ∈ A := by
    rw [← hull]
    exact mem_hull_of_pack hp₀ hpack
  obtain ⟨a, ha⟩ := mixedTuple_surjective (O := O) p₁
  obtain ⟨b, hb⟩ := mixedTuple_surjective (O := O) (C.map p₁)
  have wit : FocusWitness A C x r a b := by
    refine ⟨⟨ha ▸ hp₁, by rw [ha, hb]⟩, fun i => ?_, fun i => ?_, ?_⟩
    · have e : a .vf i = p₁.1 i := by rw [← ha]; rfl
      rw [e]
      exact Function.update_of_ne i.property _ _
    · have e : a .rv i = p₁.2 i := by rw [← ha]; rfl
      rw [e]
      rfl
    · have e : a .vf C.coord = p₁.1 C.coord := by rw [← ha]; rfl
      rw [e]
      change t = rv O (Function.update x C.coord c C.coord)
      rw [Function.update_self, hc]
  have hval : focusValue A C x r = C.translation.offset (fun i => x i.val, r ∘ some) (r none) := by
    unfold focusValue
    simp only [show ∃ a b, FocusWitness A C x r a b from ⟨a, b, wit⟩, ↓reduceIte]
  have hsplit : (C.splitSource p₁).1 = (fun i => x i.val, r ∘ some) := by
    rw [CoordinatePreparation.splitSource_fst]
    refine Prod.ext ?_ rfl
    funext i
    exact Function.update_of_ne i.property _ _
  have hlead : rv O (p₁.1 C.coord) = t := by
    change rv O (Function.update x C.coord c C.coord) = t
    rw [Function.update_self, hc]
  have hloc₁ : C.LabelInLocus (packPullbackLabel p₁) := by
    rw [hpack]
    exact hloc
  obtain ⟨_, hfoc⟩ := C.valid_at valid (hull.symm ▸ hp₁) hloc₁
  refine ⟨focusValue A C x r, Set.mem_range_self _, ?_⟩
  rw [hval]
  have hmem := (C.inLocus_iff p₁).2 hloc₁
  rw [hsplit, hlead] at hmem
  rw [hsplit, hlead] at hfoc
  change rv O (C.translation.offset _ t) = t
  rw [C.offset_of_mem _ _ hmem]
  exact hfoc

end GeneralizedEuler.Section5
