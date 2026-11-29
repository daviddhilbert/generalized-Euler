module

public import Section5.SpecialChains
public import Section5.DefinablePullbackLabels
public import Section5.FixedBaseCenters

/-! Lemma 5.3. An arbitrary unary special bijection is inverted on each
RV polydisc of its image by one translation. The translation is a
function of the full final RV label, including the zero stratum, and
its graph is definable over the fixed base when the bijection is. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder

universe u v

section Offsets

variable {K : Type u} [Field K] {O : ValuationSubring K} {F : Type v} {I J : Type}

namespace CoordinatePreparation

/-- The translated coordinate of a centripetal step. -/
theorem map_coord (C : CoordinatePreparation O F I) (p : PreparationPoint O F I) :
    (C.map p).1 C.coord =
      p.1 C.coord - C.translation.offset (C.splitSource p).1 (rv O (p.1 C.coord)) := by
  classical
  simp [map, packTarget, splitSource, RelativeTranslation.map, splitCoordinate]

/-- A centripetal step records the old leading term of the translated
coordinate and keeps all the other coordinates, so the old label is
read from the new one. -/
theorem label_eq_recover [DecidableEq F] (C : CoordinatePreparation O F I)
    (p : PreparationPoint O F I) :
    preparationLabel p =
      (Function.update (rv O ∘ (C.map p).1) C.coord ((C.map p).2 none), (C.map p).2 ∘ some) := by
  refine Prod.ext ?_ rfl
  funext j
  change rv O (p.1 j) = Function.update (rv O ∘ (C.map p).1) C.coord ((C.map p).2 none) j
  by_cases hj : j = C.coord
  · subst j
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hj]
    change rv O (p.1 j) = rv O ((C.map p).1 j)
    rw [C.untouched p hj]

end CoordinatePreparation

/-- On the domain of a special chain, the full label of a point is a
function of the full label of its image. -/
theorem SpecialChain.label_recovery {A : Set (PreparationPoint O F I)}
    {f : PreparationPoint O F I → PreparationPoint O F J}
    (h : SpecialChain O F A f) :
    ∃ φ : (F → RV0 O) × (J → RV0 O) → (F → RV0 O) × (I → RV0 O),
      ∀ p ∈ A, preparationLabel p = φ (preparationLabel (f p)) := by
  classical
  induction h with
  | id A => exact ⟨fun l => l, fun _ _ => rfl⟩
  | translation A C _ =>
    refine ⟨fun l => (Function.update l.1 C.coord (l.2 none), l.2 ∘ some), fun p _ => ?_⟩
    exact C.label_eq_recover p
  | @regularization I' J' A source recover =>
    let φ : (F → RV0 O) × (J' → RV0 O) → (F → RV0 O) × (I' → RV0 O) := fun l =>
      if hl : ∃ a ∈ A, preparationLabel (regularizeBy O source a) = l then
        preparationLabel hl.choose else (fun _ => 0, fun _ => 0)
    refine ⟨φ, fun p hp => ?_⟩
    have ex : ∃ a ∈ A, preparationLabel (regularizeBy O source a) =
        preparationLabel (regularizeBy O source p) := ⟨p, hp, rfl⟩
    have hφ : φ (preparationLabel (regularizeBy O source p)) = preparationLabel ex.choose :=
      dite_eq_left ex
    rw [hφ]
    obtain ⟨ha, he⟩ := ex.choose_spec
    have tags := recover _ ha p hp he
    have lead : rv O ∘ ex.choose.1 = rv O ∘ p.1 := congrArg Prod.fst he
    change (rv O ∘ p.1, p.2) = (rv O ∘ ex.choose.1, ex.choose.2)
    rw [lead, tags]
  | append hf hg ihf ihg =>
    obtain ⟨φ, hφ⟩ := ihf
    obtain ⟨ψ, hψ⟩ := ihg
    exact ⟨φ ∘ ψ, fun p hp => (hφ p hp).trans
      (congrArg φ (hψ _ (Set.mem_image_of_mem _ hp)))⟩
  | congr hf he ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨φ, fun p hp => (hφ p hp).trans (congrArg (φ ∘ preparationLabel) (he hp))⟩

/-- The empty tuple of other field coordinates of a unary point. -/
private theorem other_unary_coordinates_eq {I : Type} (C : CoordinatePreparation O (Fin 1) I)
    (x y : {j : Fin 1 // j ≠ C.coord} → K) : x = y :=
  funext fun j => absurd (Subsingleton.elim j.val C.coord) j.property

/-- Every unary special chain moves its field coordinate by a translation
read from the full label of the image point. -/
theorem SpecialChain.unary_offset {A : Set (PreparationPoint O (Fin 1) I)}
    {f : PreparationPoint O (Fin 1) I → PreparationPoint O (Fin 1) J}
    (h : SpecialChain O (Fin 1) A f) :
    ∃ ε : (Fin 1 → RV0 O) × (J → RV0 O) → K,
      ∀ p ∈ A, p.1 0 = (f p).1 0 + ε (preparationLabel (f p)) := by
  induction h with
  | id A => exact ⟨fun _ => 0, fun p _ => (add_zero _).symm⟩
  | translation A C _ =>
    let none' : {j : Fin 1 // j ≠ C.coord} → K := fun j => absurd (Subsingleton.elim j.val C.coord) j.property
    refine ⟨fun l => C.translation.offset (none', fun i => l.2 (some i)) (l.2 none), fun p _ => ?_⟩
    have e0 : (0 : Fin 1) = C.coord := Subsingleton.elim _ _
    have hs : (C.splitSource p).1 = (none', fun i => (C.map p).2 (some i)) :=
      Prod.ext (other_unary_coordinates_eq C _ _) (funext fun _ => rfl)
    change p.1 0 = (C.map p).1 0 + C.translation.offset (none', fun i => (C.map p).2 (some i))
      ((C.map p).2 none)
    rw [e0, C.map_coord p, hs, C.old_lead p, sub_add_cancel]
  | regularization A source _ => exact ⟨fun _ => 0, fun p _ => (add_zero _).symm⟩
  | @append _ _ _ A f g hf hg ihf ihg =>
    obtain ⟨ε, hε⟩ := ihf
    obtain ⟨δ, hδ⟩ := ihg
    obtain ⟨ψ, hψ⟩ := hg.label_recovery
    refine ⟨fun l => δ l + ε (ψ l), fun p hp => ?_⟩
    have hq : f p ∈ f '' A := Set.mem_image_of_mem f hp
    rw [hε p hp, hδ _ hq, hψ _ hq, add_assoc]
    rfl
  | congr hf he ih =>
    obtain ⟨ε, hε⟩ := ih
    exact ⟨ε, fun p hp => (he hp) ▸ hε p hp⟩

/-- **Lemma 5.3.** Let `f` be a special bijection on `A ⊆ VF × RV^I`.
There is a translation `ε`, read from the full final RV label, such that
`f` moves every field coordinate by it. If `f '' A` is an RV-pullback, the
field coordinates of the inverse image of each RV polydisc `t♯ × s` of
the image are `t♯ + ε(s)`. The zero leading term is allowed, so this
includes the singleton strata. -/
theorem SpecialChain.unary_inverse_translation {A : Set (PreparationPoint O (Fin 1) I)}
    {f : PreparationPoint O (Fin 1) I → PreparationPoint O (Fin 1) J}
    (h : SpecialChain O (Fin 1) A f) :
    ∃ ε : (Fin 1 → RV0 O) × (J → RV0 O) → K,
      (∀ p ∈ A, p.1 0 = (f p).1 0 + ε (preparationLabel (f p))) ∧
      (preparationHull O (f '' A) = f '' A → ∀ q ∈ f '' A,
        (fun p => p.1 0) '' {p ∈ A | preparationLabel (f p) = preparationLabel q} =
          (fun y => y + ε (preparationLabel q)) '' {y | rv O y = rv O (q.1 0)}) := by
  obtain ⟨ε, hε⟩ := h.unary_offset
  refine ⟨ε, hε, fun pullback q _ => ?_⟩
  ext x
  constructor
  · rintro ⟨p, ⟨hp, hl⟩, rfl⟩
    refine ⟨(f p).1 0, congrFun (congrArg Prod.fst hl) 0, ?_⟩
    change (f p).1 0 + ε (preparationLabel q) = p.1 0
    rw [hε p hp, hl]
  · rintro ⟨y, hy, rfl⟩
    let q' : PreparationPoint O (Fin 1) J := (fun _ => y, q.2)
    have hl : preparationLabel q' = preparationLabel q := by
      refine Prod.ext ?_ rfl
      funext i
      rw [Subsingleton.elim i 0]
      exact hy
    have hq' : q' ∈ f '' A := by
      rw [← pullback]
      exact ⟨q, by assumption, hl.symm⟩
    obtain ⟨p, hp, hpq⟩ := hq'
    refine ⟨p, ⟨hp, (congrArg preparationLabel hpq).trans hl⟩, ?_⟩
    change p.1 0 = y + ε (preparationLabel q)
    rw [hε p hp, hpq, hl]

/-- On the zero stratum, the inverse image of an RV polydisc is the
singleton at the offset. -/
theorem SpecialChain.unary_inverse_translation_zero {A : Set (PreparationPoint O (Fin 1) I)}
    {f : PreparationPoint O (Fin 1) I → PreparationPoint O (Fin 1) J}
    {ε : (Fin 1 → RV0 O) × (J → RV0 O) → K}
    (hε : ∀ p ∈ A, p.1 0 = (f p).1 0 + ε (preparationLabel (f p)))
    (_pullback : preparationHull O (f '' A) = f '' A) {q : PreparationPoint O (Fin 1) J}
    (hq : q ∈ f '' A) (zero : rv O (q.1 0) = 0) :
    (fun p => p.1 0) '' {p ∈ A | preparationLabel (f p) = preparationLabel q} =
      {ε (preparationLabel q)} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp, hl⟩, rfl⟩
    have h0 : rv O ((f p).1 0) = 0 := (congrFun (congrArg Prod.fst hl) 0).trans zero
    change p.1 0 = ε (preparationLabel q)
    rw [hε p hp, (rv_eq_zero_iff O).1 h0, zero_add, hl]
  · intro hx
    obtain ⟨p, hp, rfl⟩ := hq
    have h0 : (f p).1 0 = 0 := (rv_eq_zero_iff O).1 zero
    refine ⟨p, ⟨hp, rfl⟩, ?_⟩
    change p.1 0 = x
    rw [hε p hp, h0, zero_add, hx]

end Offsets

section Canonical

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  {I J : Type}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "X" => CanonicalSort O

/-- **Lemma 5.3, fixed base.** If the graph of the special bijection on
`A` is definable over the base, so is the graph of the translation on
the labels of the image. The field operations are those named by the
language. -/
theorem SpecialChain.unary_inverse_translation_definable [Finite I] [Finite J]
    (F : FieldTerms (convexLanguage L))
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {A : Set (PreparationPoint O (Fin 1) I)}
    {f : PreparationPoint O (Fin 1) I → PreparationPoint O (Fin 1) J}
    (h : SpecialChain O (Fin 1) A f)
    (graph : DefinableRelation 𝓜 S.carrier
      (fun (a : SortedAssignment X (MixedVariables 1 I)) (b : SortedAssignment X (MixedVariables 1 J)) =>
        mixedTuple a ∈ A ∧ f (mixedTuple a) = mixedTuple b)) :
    ∃ ε : (Fin 1 → RV0 O) × (J → RV0 O) → K,
      (∀ p ∈ A, p.1 0 = (f p).1 0 + ε (preparationLabel (f p))) ∧
      (preparationHull O (f '' A) = f '' A → ∀ q ∈ f '' A,
        (fun p => p.1 0) '' {p ∈ A | preparationLabel (f p) = preparationLabel q} =
          (fun y => y + ε (preparationLabel q)) '' {y | rv O y = rv O (q.1 0)}) ∧
      DefinableRelation 𝓜 S.carrier
        (fun (t : SortedAssignment X (RVVariables (Fin 1 ⊕ J)))
          (v : SortedAssignment X (MixedVariables 1 Empty)) =>
          ∃ q ∈ f '' A, packPullbackLabel q = t .rv ∧ v .vf 0 = ε (preparationLabel q)) := by
  obtain ⟨ε, hε, fiber⟩ := h.unary_inverse_translation
  refine ⟨ε, hε, fiber, ?_⟩
  let Out := SumVariables (RVVariables (Fin 1 ⊕ J)) (MixedVariables 1 Empty)
  let Hid := SumVariables (MixedVariables 1 I) (MixedVariables 1 J)
  let Big := SumVariables Out Hid
  have g := graph
  unfold DefinableRelation at g
  have h₁ := g.pullback_relabel (W := Big) (fun _ => Sum.inr)
  have hp := packPullbackLabel_definable hO power S (n := 1) (I := J)
  unfold DefinableRelation at hp
  let packRename : ∀ s, SumVariables (MixedVariables 1 J) (RVVariables (Fin 1 ⊕ J)) s → Big s
    | .vf => Sum.elim (fun i => Sum.inr (Sum.inr i)) PEmpty.elim
    | .rv => Sum.elim (fun i => Sum.inr (Sum.inr i)) (fun i => Sum.inl (Sum.inl i))
  have h₂ := hp.pullback_relabel packRename
  have h₃ := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := Big)
    .vf (Sum.inl (Sum.inr 0))
    (subVF F (.var (.inr (Sum.inr (Sum.inl 0)))) (.var (.inr (Sum.inr (Sum.inr 0)))))
  have all := definable_project_mixed (h₁.inter (h₂.inter h₃))
  unfold DefinableRelation
  convert all using 1
  ext x
  let t : SortedAssignment X (RVVariables (Fin 1 ⊕ J)) := fun s => x s ∘ Sum.inl
  let w : SortedAssignment X (MixedVariables 1 Empty) := fun s => x s ∘ Sum.inr
  change (∃ q ∈ f '' A, packPullbackLabel q = t .rv ∧ w .vf 0 = ε (preparationLabel q)) ↔
    ∃ y : SortedAssignment X Hid, _
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpack, hv⟩
    obtain ⟨a, rfl⟩ := mixedTuple_surjective (O := O) p
    obtain ⟨b, hb⟩ := mixedTuple_surjective (O := O) (f (mixedTuple a))
    refine ⟨fun s => Sum.elim (a s) (b s), ⟨hp, hb.symm⟩, ?_, ?_⟩
    · change packPullbackLabel (mixedTuple b) = t .rv
      rw [hb]
      exact hpack
    · simp only [Set.mem_ofPred_eq, SortedTerm.realize, eval_subVF O hO power F minusOne hm hF]
      change w .vf 0 = a .vf 0 - b .vf 0
      have e := hε _ hp
      change a .vf 0 = (f (mixedTuple a)).1 0 + _ at e
      rw [hv, e, ← hb]
      change _ = b .vf 0 + _ - b .vf 0
      ring
  · rintro ⟨y, ⟨hy, hfy⟩, hpack, hv⟩
    let a : SortedAssignment X (MixedVariables 1 I) := fun s => y s ∘ Sum.inl
    let b : SortedAssignment X (MixedVariables 1 J) := fun s => y s ∘ Sum.inr
    change mixedTuple a ∈ A at hy
    change f (mixedTuple a) = mixedTuple b at hfy
    change packPullbackLabel (mixedTuple b) = t .rv at hpack
    simp only [Set.mem_ofPred_eq, SortedTerm.realize, eval_subVF O hO power F minusOne hm hF] at hv
    change w .vf 0 = a .vf 0 - b .vf 0 at hv
    refine ⟨f (mixedTuple a), ⟨_, hy, rfl⟩, hfy ▸ hpack, ?_⟩
    rw [hv]
    have e := hε _ hy
    change a .vf 0 = (f (mixedTuple a)).1 0 + _ at e
    rw [e, hfy]
    change b .vf 0 + ε (preparationLabel (mixedTuple b)) - b .vf 0 = _
    ring

/-- The same conclusion when `A` is definable and the special bijection
is a fixed-base definable point map. -/
theorem SpecialChain.unary_inverse_translation_definable_of_pointMap [Finite I] [Finite J]
    (F : FieldTerms (convexLanguage L))
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {A : Set (PreparationPoint O (Fin 1) I)}
    {f : PreparationPoint O (Fin 1) I → PreparationPoint O (Fin 1) J}
    (h : SpecialChain O (Fin 1) A f)
    (defA : SortedDefinableOver 𝓜 S.carrier
      {a : SortedAssignment X (MixedVariables 1 I) | mixedTuple a ∈ A})
    (deff : PointMapDefinable 𝓜 S f) :
    ∃ ε : (Fin 1 → RV0 O) × (J → RV0 O) → K,
      (∀ p ∈ A, p.1 0 = (f p).1 0 + ε (preparationLabel (f p))) ∧
      (preparationHull O (f '' A) = f '' A → ∀ q ∈ f '' A,
        (fun p => p.1 0) '' {p ∈ A | preparationLabel (f p) = preparationLabel q} =
          (fun y => y + ε (preparationLabel q)) '' {y | rv O y = rv O (q.1 0)}) ∧
      DefinableRelation 𝓜 S.carrier
        (fun (t : SortedAssignment X (RVVariables (Fin 1 ⊕ J)))
          (v : SortedAssignment X (MixedVariables 1 Empty)) =>
          ∃ q ∈ f '' A, packPullbackLabel q = t .rv ∧ v .vf 0 = ε (preparationLabel q)) :=
  h.unary_inverse_translation_definable O hO power S F minusOne hm hF
    ((DefinableRelation.inter_left deff defA).congr fun _ _ => and_comm)

end Canonical

end GeneralizedEuler.Section5
