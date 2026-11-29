module

public import Section5.RVPatternObjects
public import Section5.SpecialChainBlowupLength
public import Section5.SimultaneousClassSteps
public import Section5.RVAppendLabel
import all Section4.Objects

/-! The graded RV object `A_RV` of a definable RV-pullback with finite
fibers, as in Lemma 5.33: the sum over the supports of the nonzero field
leading terms of the pattern objects. Its class does not depend on the
indexing of the labels. The lift of an RV object gives back the class of
the object, and a regularization does not change the class. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "cls" => objectClass 𝓜 S

section Tools

/-- Each output coordinate is an input coordinate or zero. -/
@[expose] def padCoords {I I' : Type} (π : I' → Option I) (x : I → RV0 O) : I' → RV0 O :=
  fun i => (π i).elim 0 x

theorem padCoords_definable {I I' : Type} [Finite I'] (π : I' → Option I) :
    DefinableRelation 𝓜 S.carrier
      (fun (a : SortedAssignment (CanonicalSort O) (RVVariables I))
        (b : SortedAssignment (CanonicalSort O) (RVVariables I')) => padCoords O π (a .rv) = b .rv) := by
  let V := SumVariables (RVVariables I) (RVVariables I')
  have h (i : I') : SortedDefinableOver 𝓜 S.carrier
      {x : SortedAssignment (CanonicalSort O) V | x .rv (.inr i) = (π i).elim 0 (fun l => x .rv (.inl l))} := by
    cases hπ : π i with
    | none =>
      have h₀ := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := V)
        .rv (.inr i) rvZeroTerm
      convert h₀ using 1
      ext x
      simp only [Set.mem_setOf_eq, realize_rvZeroTerm O hO power]
      rfl
    | some l =>
      exact SortedDefinableOver.coordinate_eq (M := 𝓜) (A := S.carrier) (Var := V) .rv (.inr i) (.inl l)
  unfold DefinableRelation
  convert SortedDefinableOver.iInter h using 1
  ext x
  rw [Set.mem_iInter]
  change padCoords O π (x .rv ∘ Sum.inl) = x .rv ∘ Sum.inr ↔
    ∀ i, x .rv (.inr i) = (π i).elim 0 (fun l => x .rv (.inl l))
  constructor
  · intro e i
    exact (congrFun e i).symm
  · intro e
    funext i
    exact (e i).symm

/-- A coordinate map that is injective on a definable set is a definable
bijection onto its image. -/
theorem rvEquiv_padCoords {I I' : Type} [Finite I'] (π : I' → Option I) {D : Set (I → RV0 O)}
    {B : Set (I' → RV0 O)} (hD : isRVSet 𝓜 S D) (inj : Set.InjOn (padCoords O π) D)
    (img : padCoords O π '' D = B) : RVDefinablyEquivalent 𝓜 S.carrier D B := by
  subst img
  refine ⟨Equiv.Set.imageOfInjOn _ D inj, ?_⟩
  have hg := padCoords_definable O hO power S π
  unfold DefinableRelation at hg
  let r : ∀ s, SumVariables (RVVariables I) (RVVariables I') s → RVVariables (I ⊕ I') s
    | .vf => Sum.elim PEmpty.elim PEmpty.elim
    | .rv => id
  have h₁ := hg.pullback_relabel r
  have h₂ := isRVSet_precomp (M := 𝓜) (S := S) (Sum.inl : I → I ⊕ I') hD
  unfold isRVSet at h₂
  convert h₁.inter h₂ using 1
  ext a
  change (∃ x : D, x.val = a .rv ∘ Sum.inl ∧ padCoords O π x.val = a .rv ∘ Sum.inr) ↔
    padCoords O π (a .rv ∘ Sum.inl) = a .rv ∘ Sum.inr ∧ a .rv ∘ Sum.inl ∈ D
  constructor
  · rintro ⟨x, hx, he⟩
    rw [← hx]
    exact ⟨he, x.property⟩
  · rintro ⟨he, hm⟩
    exact ⟨⟨_, hm⟩, rfl, he⟩

/-- Classes of objects of equal degree with definably equivalent carriers agree. -/
theorem class_eq_of_rvEquiv {d e : ℕ} (h : d = e) (U : RVObject 𝓜 S d) (V : RVObject 𝓜 S e)
    (eq : RVDefinablyEquivalent 𝓜 S.carrier U.carrier V.carrier) : cls ⟨d, U⟩ = cls ⟨e, V⟩ := by
  subst h
  exact scissors_sound 𝓜 S (RVRelation.iso U V eq)

/-- Appending the values of a definable map as new coordinates gives a
definably equivalent set. This is the multi-coordinate form of
`rv_equiv_append_label`. -/
theorem rv_equiv_append_labels {k : ℕ} {I : Type} [Finite I] (D : Set (I → RV0 O))
    (g : D → Fin k → RV0 O) (graph : SortedDefinableOver 𝓜 S.carrier (rvGraph g)) :
    RVDefinablyEquivalent 𝓜 S.carrier
      {y : Fin k ⊕ I → RV0 O | ∃ u : D, u.val = y ∘ Sum.inr ∧ g u = y ∘ Sum.inl} D := by
  have hB : isRVSet 𝓜 S {y : Fin k ⊕ I → RV0 O | ∃ u : D, u.val = y ∘ Sum.inr ∧ g u = y ∘ Sum.inl} := by
    unfold isRVSet
    let r : ∀ s, RVVariables (I ⊕ Fin k) s → RVVariables (Fin k ⊕ I) s
      | .vf => PEmpty.elim
      | .rv => Sum.swap
    convert graph.pullback_relabel r using 1
    ext a
    constructor <;> rintro ⟨u, h₁, h₂⟩ <;> exact ⟨u, h₁, h₂⟩
  refine rvEquiv_padCoords O hO power S (fun i => some (Sum.inr i)) hB ?_ ?_
  · rintro y ⟨u, hu, hg⟩ x ⟨w, hw, hg'⟩ e
    have hr : y ∘ Sum.inr = x ∘ Sum.inr := e
    have huw : u = w := Subtype.ext (hu.trans (hr.trans hw.symm))
    subst huw
    funext i
    cases i with
    | inl i => exact (congrFun hg i).symm.trans (congrFun hg' i)
    | inr i => exact congrFun hr i
  · ext x
    constructor
    · rintro ⟨y, ⟨u, hu, _⟩, rfl⟩
      change y ∘ Sum.inr ∈ D
      rw [← hu]
      exact u.property
    · intro hx
      exact ⟨Sum.elim (g ⟨x, hx⟩) x, ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩

end Tools

section Pullbacks

variable {k : ℕ} {J : Type}

/-- The packed labels of a set of prepared points: the leading terms of
the field coordinates followed by the RV coordinates. -/
abbrev pullbackLabels (A : Set (PreparationPoint O (Fin k) J)) : Set (Fin k ⊕ J → RV0 O) :=
  packPullbackLabel '' A

/-- Only finitely many RV tuples occur over each tuple of field leading terms. -/
abbrev FiniteLabelFibers (D : Set (Fin k ⊕ J → RV0 O)) : Prop :=
  ∀ v : Fin k → RV0 O, {s : J → RV0 O | Sum.elim v s ∈ D}.Finite

/-- The increasing enumeration of a support. -/
@[expose] def supportSelect (σ : Finset (Fin k)) : Fin σ.card ≃ (σ : Set (Fin k)) :=
  σ.equivFin.symm

/-- The class of the graded RV object of a label set: each support of the
nonzero field leading terms gives an object in that many coordinates. -/
@[expose] def pullbackClassWith {a : ℕ} (D : Set (Fin k ⊕ J → RV0 O)) (idx : Fin a ≃ Fin k ⊕ J)
    (hD : isRVSet 𝓜 S D) (hfin : FiniteLabelFibers O D) : RVSemiring 𝓜 S :=
  ∑ σ : Finset (Fin k),
    cls ⟨σ.card, patternRVObject O hO power S D idx (σ : Set (Fin k)) (supportSelect σ) hD hfin⟩

/-- A coordinate map preserving the field leading terms, injective on the
labels, carries each pattern onto the pattern with the same support. -/
theorem pattern_rvEquiv_of_fieldMap {a a' : ℕ} {J' : Type} [Finite J']
    (κ : Fin k ⊕ J' → Option (Fin k ⊕ J)) (hκ : ∀ i, κ (Sum.inl i) = some (Sum.inl i))
    {D : Set (Fin k ⊕ J → RV0 O)} {D' : Set (Fin k ⊕ J' → RV0 O)} (hD : isRVSet 𝓜 S D)
    (inj : Set.InjOn (padCoords O κ) D) (img : padCoords O κ '' D = D')
    (idx : Fin a ≃ Fin k ⊕ J) (idx' : Fin a' ≃ Fin k ⊕ J') (σ : Set (Fin k)) :
    RVDefinablyEquivalent 𝓜 S.carrier (patternLabels O D idx σ) (patternLabels O D' idx' σ) := by
  have comp (t : Fin a → RV0 O) :
      padCoords O (fun i => (κ (idx' i)).map idx.symm) t = padCoords O κ (t ∘ idx.symm) ∘ idx' := by
    funext i
    simp only [padCoords, Function.comp_apply]
    cases κ (idx' i) <;> rfl
  have field (l : Fin k ⊕ J → RV0 O) (i : Fin k) : padCoords O κ l (Sum.inl i) = l (Sum.inl i) := by
    simp only [padCoords, hκ]
    rfl
  refine rvEquiv_padCoords O hO power S (fun i => (κ (idx' i)).map idx.symm)
    (patternLabels_definable O hO power S D idx σ hD) ?_ ?_
  · intro t ht u hu e
    rw [comp, comp] at e
    have e' : padCoords O κ (t ∘ idx.symm) = padCoords O κ (u ∘ idx.symm) := by
      funext l
      simpa using congrFun e (idx'.symm l)
    have h := inj ht.1 hu.1 e'
    funext i
    simpa using congrFun h (idx i)
  · ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [comp]
      refine ⟨?_, fun i => ?_⟩
      · have e : (padCoords O κ (t ∘ idx.symm) ∘ idx') ∘ idx'.symm = padCoords O κ (t ∘ idx.symm) := by
          funext l
          simp
        rw [e, ← img]
        exact ⟨_, ht.1, rfl⟩
      · have h := ht.2 i
        simp only [Function.comp_apply, Equiv.apply_symm_apply, field]
        exact h
    · rintro ⟨hy, hp⟩
      rw [← img] at hy
      obtain ⟨l, hl, he⟩ := hy
      refine ⟨l ∘ idx, ⟨?_, fun i => ?_⟩, ?_⟩
      · have e : (l ∘ idx) ∘ idx.symm = l := by
          funext x
          simp
        rw [e]
        exact hl
      · have h := hp i
        have hv : y (idx'.symm (Sum.inl i)) = l (Sum.inl i) :=
          (congrFun he (Sum.inl i)).symm.trans (field l i)
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        rw [← hv]
        exact h
      · rw [comp]
        have e : (l ∘ idx) ∘ idx.symm = l := by
          funext x
          simp
        rw [e, he]
        funext i
        simp

/-- The class of the graded RV object does not depend on the indexing. -/
theorem pullbackClassWith_reindex {a b : ℕ} [Finite J] (D : Set (Fin k ⊕ J → RV0 O))
    (idx : Fin a ≃ Fin k ⊕ J) (idy : Fin b ≃ Fin k ⊕ J) (hD : isRVSet 𝓜 S D)
    (hfin : FiniteLabelFibers O D) :
    pullbackClassWith O hO power S D idx hD hfin = pullbackClassWith O hO power S D idy hD hfin := by
  refine Finset.sum_congr rfl fun σ _ => class_eq_of_rvEquiv O hO power S rfl _ _ ?_
  have inj : Set.InjOn (padCoords O (fun i : Fin k ⊕ J => some i)) D := fun _ _ _ _ e => e
  have img : padCoords O (fun i : Fin k ⊕ J => some i) '' D = D := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  exact pattern_rvEquiv_of_fieldMap O hO power S _ (fun _ => rfl) hD inj img idx idy _

/-- The class of `A_RV` for a set of prepared points. It is zero unless the
labels are definable with finite fibers and finitely many RV coordinates. -/
@[expose] def pullbackClass (A : Set (PreparationPoint O (Fin k) J)) : RVSemiring 𝓜 S := by
  classical
  exact if h : Finite J ∧ isRVSet 𝓜 S (pullbackLabels O A) ∧ FiniteLabelFibers O (pullbackLabels O A) then
    letI : Finite J := h.1
    pullbackClassWith O hO power S (pullbackLabels O A) (Finite.equivFin (Fin k ⊕ J)).symm h.2.1 h.2.2
  else 0

theorem pullbackClass_eq {a : ℕ} [Finite J] {A : Set (PreparationPoint O (Fin k) J)}
    (hD : isRVSet 𝓜 S (pullbackLabels O A)) (hfin : FiniteLabelFibers O (pullbackLabels O A))
    (idx : Fin a ≃ Fin k ⊕ J) :
    pullbackClass O hO power S A = pullbackClassWith O hO power S (pullbackLabels O A) idx hD hfin := by
  unfold pullbackClass
  split_ifs with h
  · exact pullbackClassWith_reindex O hO power S _ _ _ _ _
  · exact absurd ⟨inferInstance, hD, hfin⟩ h

/-! ### The lift of an RV object -/

theorem lift_pullbackLabels (U : RVObject 𝓜 S k) :
    pullbackLabels O (liftPreparationPoints U.carrier U.label) =
      {y : Fin k ⊕ Fin U.arity → RV0 O | ∃ u : U.carrier, u.val = y ∘ Sum.inr ∧ U.label u = y ∘ Sum.inl} := by
  ext y
  constructor
  · rintro ⟨p, ⟨u, hu, hl⟩, rfl⟩
    exact ⟨u, hu, hl⟩
  · rintro ⟨u, hu, hl⟩
    choose x hx using fun i => rv_surjective O (y (Sum.inl i))
    refine ⟨(x, y ∘ Sum.inr), ⟨u, hu, hl.trans (funext fun i => (hx i).symm)⟩, ?_⟩
    funext i
    cases i with
    | inl i => exact hx i
    | inr i => rfl

theorem lift_labels_definable (U : RVObject 𝓜 S k) :
    isRVSet 𝓜 S (pullbackLabels O (liftPreparationPoints U.carrier U.label)) := by
  rw [lift_pullbackLabels]
  exact isRVSet_of_rvEquiv (rv_equiv_append_labels O hO power S U.carrier U.label U.graph).symm

theorem lift_labels_finite (U : RVObject 𝓜 S k) :
    FiniteLabelFibers O (pullbackLabels O (liftPreparationPoints U.carrier U.label)) := by
  intro v
  rw [lift_pullbackLabels]
  refine ((U.finiteFibers v).image Subtype.val).subset ?_
  rintro s ⟨u, hu, hl⟩
  exact ⟨u, hl, hu⟩

/-- **Base case of Lemma 5.33.** The graded RV object of the lift of `U`
has the class of `U`. -/
theorem lift_pullbackClass (U : RVObject 𝓜 S k) :
    pullbackClass O hO power S (liftPreparationPoints U.carrier U.label) = cls ⟨k, U⟩ := by
  classical
  let idx : Fin (k + U.arity) ≃ Fin k ⊕ Fin U.arity := finSumFinEquiv.symm
  have hD := lift_labels_definable O hO power S U
  have hfin := lift_labels_finite O hO power S U
  rw [pullbackClass_eq O hO power S hD hfin idx]
  unfold pullbackClassWith
  rw [Finset.sum_eq_single Finset.univ]
  · apply class_eq_of_rvEquiv O hO power S (Finset.card_fin k)
    show RVDefinablyEquivalent 𝓜 S.carrier (patternLabels O _ idx _) U.carrier
    refine rvEquiv_padCoords O hO power S (fun i => some (idx.symm (Sum.inr i)))
      (patternLabels_definable O hO power S _ idx _ hD) ?_ ?_
    · rintro t ⟨ht, -⟩ t' ⟨ht', -⟩ e
      rw [lift_pullbackLabels] at ht ht'
      obtain ⟨u, hu, hl⟩ := ht
      obtain ⟨w, hw, hl'⟩ := ht'
      have hr : (t ∘ idx.symm) ∘ Sum.inr = (t' ∘ idx.symm) ∘ Sum.inr := e
      have huw : u = w := Subtype.ext (hu.trans (hr.trans hw.symm))
      subst huw
      have h₂ : t ∘ idx.symm = t' ∘ idx.symm := by
        funext i
        cases i with
        | inl i => exact (congrFun hl i).symm.trans (congrFun hl' i)
        | inr i => exact congrFun hr i
      funext i
      simpa using congrFun h₂ (idx i)
    · ext x
      constructor
      · rintro ⟨t, ⟨ht, -⟩, rfl⟩
        rw [lift_pullbackLabels] at ht
        obtain ⟨u, hu, -⟩ := ht
        change (t ∘ idx.symm) ∘ Sum.inr ∈ U.carrier
        rw [← hu]
        exact u.property
      · intro hx
        let y : Fin k ⊕ Fin U.arity → RV0 O := Sum.elim (U.label ⟨x, hx⟩) x
        have e : (y ∘ idx) ∘ idx.symm = y := by
          funext i
          simp
        refine ⟨y ∘ idx, ⟨?_, fun i => ?_⟩, ?_⟩
        · rw [e, lift_pullbackLabels]
          exact ⟨⟨x, hx⟩, rfl, rfl⟩
        · have h₀ : U.label ⟨x, hx⟩ i ≠ 0 := U.nonzero ⟨x, hx⟩ i
          simpa [y] using h₀
        · funext i
          simp [padCoords, y]
  · intro σ _ hσ
    apply scissors_sound 𝓜 S (RVRelation.zero _ _)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ σ := by
      by_contra h
      push_neg at h
      exact hσ (Finset.eq_univ_iff_forall.2 h)
    apply Set.eq_empty_iff_forall_notMem.2
    rintro t ⟨ht, hp⟩
    rw [lift_pullbackLabels] at ht
    obtain ⟨u, _, hl⟩ := ht
    exact hi ((hp i).1 (fun h₀ => U.nonzero u i ((congrFun hl i).trans h₀)))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Regularization -/

theorem regularize_labels (A : Set (PreparationPoint O (Fin k) J)) {J' : Type}
    (source : J' → Fin k ⊕ J) :
    pullbackLabels O (regularizeBy O source '' A) =
      padCoords O (fun i => some (Sum.elim Sum.inl source i)) '' pullbackLabels O A := by
  show packPullbackLabel '' (regularizeBy O source '' A) = _ '' (packPullbackLabel '' A)
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun p _ => ?_
  funext i
  cases i <;> rfl

/-- A regularization of an RV-pullback is an RV-pullback. -/
theorem regularize_hull {A : Set (PreparationPoint O (Fin k) J)} {J' : Type}
    (source : J' → Fin k ⊕ J) (hA : preparationHull O A = A) :
    preparationHull O (regularizeBy O source '' A) = regularizeBy O source '' A := by
  refine Set.Subset.antisymm ?_
    (fun p hp => (⟨p, hp, rfl⟩ : preparationLabel p ∈ preparationLabel '' _))
  rintro q ⟨_, ⟨a, ha, rfl⟩, he⟩
  have lead : (preparationLabel (regularizeBy O source a)).1 = (preparationLabel q).1 :=
    congrArg Prod.fst he
  have tags : (preparationLabel (regularizeBy O source a)).2 = (preparationLabel q).2 :=
    congrArg Prod.snd he
  let b : PreparationPoint O (Fin k) J := (q.1, a.2)
  have hb : b ∈ A := by
    rw [← hA]
    exact ⟨a, ha, Prod.ext lead rfl⟩
  refine ⟨b, hb, Prod.ext rfl ?_⟩
  have tags' : Sum.elim (rv O ∘ a.1) a.2 ∘ source = q.2 := tags
  have lead' : rv O ∘ a.1 = rv O ∘ q.1 := lead
  change Sum.elim (rv O ∘ q.1) a.2 ∘ source = q.2
  rw [← tags', lead']

/-- **Regularization step of Lemma 5.33.** A regularization keeps the
labels definable with finite fibers and does not change the class. -/
theorem regularize_pullbackClass [Finite J] {A : Set (PreparationPoint O (Fin k) J)} {J' : Type}
    [Finite J'] (source : J' → Fin k ⊕ J)
    (recover : ∀ a ∈ A, ∀ b ∈ A,
      preparationLabel (regularizeBy O source a) = preparationLabel (regularizeBy O source b) →
        a.2 = b.2)
    (hD : isRVSet 𝓜 S (pullbackLabels O A)) (hfin : FiniteLabelFibers O (pullbackLabels O A)) :
    isRVSet 𝓜 S (pullbackLabels O (regularizeBy O source '' A)) ∧
      FiniteLabelFibers O (pullbackLabels O (regularizeBy O source '' A)) ∧
      pullbackClass O hO power S (regularizeBy O source '' A) = pullbackClass O hO power S A := by
  let κ : Fin k ⊕ J' → Option (Fin k ⊕ J) := fun i => some (Sum.elim Sum.inl source i)
  have img := regularize_labels O A source
  have inj : Set.InjOn (padCoords O κ) (pullbackLabels O A) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    have lead : rv O ∘ p.1 = rv O ∘ q.1 := funext fun i => congrFun e (Sum.inl i)
    have tags := recover p hp q hq (Prod.ext lead (funext fun j => congrFun e (Sum.inr j)))
    change Sum.elim (rv O ∘ p.1) p.2 = Sum.elim (rv O ∘ q.1) q.2
    rw [lead, tags]
  have hD' : isRVSet 𝓜 S (pullbackLabels O (regularizeBy O source '' A)) := by
    rw [img]
    exact isRVSet_of_rvEquiv (rvEquiv_padCoords O hO power S κ hD inj rfl)
  have hfin' : FiniteLabelFibers O (pullbackLabels O (regularizeBy O source '' A)) := by
    intro v
    rw [img]
    refine ((hfin v).image (fun s => padCoords O κ (Sum.elim v s) ∘ Sum.inr)).subset ?_
    rintro s' ⟨l, hl, he⟩
    have hv : l ∘ Sum.inl = v := funext fun i => congrFun he (Sum.inl i)
    have hl' : Sum.elim v (l ∘ Sum.inr) = l := by
      rw [← hv]
      funext i
      cases i <;> rfl
    refine ⟨l ∘ Sum.inr, ?_, ?_⟩
    · change Sum.elim v (l ∘ Sum.inr) ∈ pullbackLabels O A
      rw [hl']
      exact hl
    · change padCoords O κ (Sum.elim v (l ∘ Sum.inr)) ∘ Sum.inr = s'
      rw [hl']
      funext j
      exact congrFun he (Sum.inr j)
  refine ⟨hD', hfin', ?_⟩
  rw [pullbackClass_eq O hO power S hD' hfin' (Finite.equivFin (Fin k ⊕ J')).symm,
    pullbackClass_eq O hO power S hD hfin (Finite.equivFin (Fin k ⊕ J)).symm]
  refine Finset.sum_congr rfl fun σ _ => (class_eq_of_rvEquiv O hO power S rfl _ _ ?_).symm
  exact pattern_rvEquiv_of_fieldMap O hO power S κ (fun _ => rfl) hD inj img.symm _ _ _

end Pullbacks

/-- Common blowups by simultaneous steps are common blowups by the
class-level elementary blowups, as used for Proposition 5.39. -/
theorem simultaneous_commonBlowup_elementary (hneg : rv O (-1) ∈ S.carrier .rv)
    {a b : RVSemiring 𝓜 S}
    (h : CommonBlowup (SimultaneousClassStep O hO power S hneg) a b) :
    CommonBlowup (ElementaryClassStep O hO power S hneg) a b := by
  obtain ⟨c, m, n, ha, hb⟩ := h
  obtain ⟨m', ha'⟩ := simultaneous_blowupSteps_elementary O hO power S hneg ha
  obtain ⟨n', hb'⟩ := simultaneous_blowupSteps_elementary O hO power S hneg hb
  exact ⟨c, m', n', ha', hb'⟩

end GeneralizedEuler.Section5
