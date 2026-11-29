module

public import Section5.SpecialChainFocusFiniteness
public import Section5.GluedDegreeObjects
public import Section5.TranslatedBlowupObjects
import all Section4.Objects
import all Section4.FiniteScissors

/-! **Translation step of Lemma 5.33.** A centripetal transformation in
coordinate `j` on a definable RV-pullback with finite fibers changes the
class of the graded object `A_RV` by one simultaneous blowup.

For each support `τ ∋ j` of the field leading terms, the labels of `τ`
in the locus form an object `U_τ` of degree `|τ|`, blown up in the
coordinate `j`. After the transformation its zero stratum has support
`τ \ {j}` and its positive stratum has support `τ`, with the new leading
term in coordinate `j`. The labels outside the locus keep their support.
The objects `U_τ` with `|τ| = d` are glued to one object, so that the
blown-up summands have pairwise distinct degrees. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

section Support

variable {K : Type z} [Field K] {O : ValuationSubring K} {k : ℕ} {β J : Type}

/-- The nonzero field leading terms of a packed label are those in `σ`. -/
@[expose] def HasSupport (l : Fin k ⊕ β → RV0 O) (σ : Finset (Fin k)) : Prop :=
  ∀ i, l (Sum.inl i) ≠ 0 ↔ i ∈ σ

theorem HasSupport.unique {l : Fin k ⊕ β → RV0 O} {σ τ : Finset (Fin k)}
    (h : HasSupport l σ) (h' : HasSupport l τ) : σ = τ :=
  Finset.ext fun i => (h i).symm.trans (h' i)

theorem hasSupport_iff_split (l : Fin k ⊕ β → RV0 O) (σ : Finset (Fin k)) (j : Fin k) :
    HasSupport l σ ↔ (l (Sum.inl j) ≠ 0 ↔ j ∈ σ) ∧ ∀ i, i ≠ j → (l (Sum.inl i) ≠ 0 ↔ i ∈ σ) := by
  constructor
  · intro h
    exact ⟨h j, fun i _ => h i⟩
  · rintro ⟨hj, hi⟩ i
    by_cases h : i = j
    · subst h
      exact hj
    · exact hi i h

theorem hasSupport_translated (j : Fin k) (l : Fin k ⊕ J → RV0 O) (s : RV0 O) (σ : Finset (Fin k)) :
    HasSupport (translatedLabel j l s) σ ↔ (s ≠ 0 ↔ j ∈ σ) ∧ ∀ i, i ≠ j → (l (Sum.inl i) ≠ 0 ↔ i ∈ σ) := by
  rw [hasSupport_iff_split _ σ j, translatedLabel_inl_self]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun i hi => ?_⟩
    rw [← translatedLabel_inl_ne hi l s]
    exact h1 i hi
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun i hi => ?_⟩
    rw [translatedLabel_inl_ne hi l s]
    exact h1 i hi

theorem hasSupport_translated_self (j : Fin k) (l : Fin k ⊕ J → RV0 O) (σ : Finset (Fin k)) :
    HasSupport (translatedLabel j l (l (Sum.inl j))) σ ↔ HasSupport l σ := by
  rw [hasSupport_translated, hasSupport_iff_split _ σ j]

theorem hasSupport_translated_erase {j : Fin k} {l : Fin k ⊕ J → RV0 O} {s : RV0 O}
    {τ : Finset (Fin k)} (hj : j ∈ τ) (hl : l (Sum.inl j) ≠ 0) :
    HasSupport (translatedLabel j l s) (τ.erase j) ↔ s = 0 ∧ HasSupport l τ := by
  rw [hasSupport_translated, hasSupport_iff_split _ τ j]
  simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ⟨fun _ => hj, fun _ => hl⟩, fun i hi => ?_⟩
    rw [h1 i hi]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
  · rintro ⟨h0, -, h1⟩
    refine ⟨h0, fun i hi => ?_⟩
    rw [h1 i hi]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩

theorem hasSupport_translated_mem {j : Fin k} {l : Fin k ⊕ J → RV0 O} {s : RV0 O}
    {τ : Finset (Fin k)} (hj : j ∈ τ) (hl : l (Sum.inl j) ≠ 0) :
    HasSupport (translatedLabel j l s) τ ↔ s ≠ 0 ∧ HasSupport l τ := by
  rw [hasSupport_translated, hasSupport_iff_split _ τ j]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0.2 hj, ⟨fun _ => hj, fun _ => hl⟩, h1⟩
  · rintro ⟨h0, -, h1⟩
    exact ⟨⟨fun _ => hj, fun _ => h0⟩, h1⟩

end Support

section Sums

variable {R : Type*} [AddCommMonoid R] {k : ℕ}

/-- Group the supports containing `j` by their cardinality. -/
theorem sum_supports_by_card (j : Fin k) (f : Finset (Fin k) → R) :
    ∑ σ ∈ Finset.univ.filter (fun σ => j ∈ σ), f σ =
      ∑ i : Fin k, ∑ τ : {τ : Finset (Fin k) // j ∈ τ ∧ τ.card = i.val + 1}, f τ.val := by
  classical
  have hk : 0 < k := j.pos
  let g : Finset (Fin k) → Fin k := fun σ => ⟨σ.card - 1, by
    have := σ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun σ => j ∈ σ))
    (t := Finset.univ) (g := g) (fun _ _ => Finset.mem_univ _) f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_subtype _ (fun τ => ?_) f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff]
  constructor
  · rintro ⟨h, e⟩
    have := Finset.card_pos.2 ⟨j, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, e⟩
    exact ⟨h, by omega⟩

/-- The supports without `j` correspond to those with `j`. -/
theorem sum_supports_not_mem (j : Fin k) (f : Finset (Fin k) → R) :
    ∑ σ ∈ Finset.univ.filter (fun σ => j ∉ σ), f σ =
      ∑ τ ∈ Finset.univ.filter (fun τ => j ∈ τ), f (Finset.erase τ j) := by
  classical
  refine Finset.sum_nbij' (insert j) (fun τ : Finset (Fin k) => τ.erase j) ?_ ?_ ?_ ?_ ?_
  · intro σ _
    simp
  · intro τ _
    simp
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Finset.erase_insert hσ
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact Finset.insert_erase hτ
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [Finset.erase_insert hσ]

end Sums

section Classes

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "cls" => objectClass 𝓜 S

/-- Tuples indexed by an enumeration of a finite type are definably the
functions on that type. -/
theorem tuple_label_rvEquiv {α : Type} {a : ℕ} (idx : Fin a ≃ α) {X : Set (α → RV0 O)}
    (hT : isRVSet 𝓜 S {t : Fin a → RV0 O | t ∘ idx.symm ∈ X}) :
    RVDefinablyEquivalent 𝓜 S.carrier {t : Fin a → RV0 O | t ∘ idx.symm ∈ X} X := by
  have : Finite α := Finite.of_equiv _ idx
  refine rvEquiv_padCoords O hO power S (fun l => some (idx.symm l)) hT ?_ ?_
  · intro t _ u _ e
    funext r
    have h := congrFun e (idx r)
    simpa [padCoords] using h
  · ext l
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hl
      refine ⟨l ∘ idx, ?_, ?_⟩
      · change (l ∘ idx) ∘ idx.symm ∈ X
        have e : (l ∘ idx) ∘ idx.symm = l := by
          funext x
          simp
        rw [e]
        exact hl
      · funext x
        simp [padCoords]

/-- Splitting an object along a definable partition of its carrier. -/
theorem class_split {d : ℕ} (U : RVObject 𝓜 S d) (P Q : Set (Fin U.arity → RV0 O))
    (hP : isRVSet 𝓜 S P) (hQ : isRVSet 𝓜 S Q) (sP : P ⊆ U.carrier) (sQ : Q ⊆ U.carrier)
    (disj : Disjoint P Q) (cover : P ∪ Q = U.carrier) :
    cls ⟨d, U⟩ = cls ⟨d, U.restrict sP hP⟩ + cls ⟨d, U.restrict sQ hQ⟩ :=
  scissors_sound 𝓜 S (RVRelation.cut U _ _ P Q hP hQ disj cover
    ⟨Equiv.refl _, definable_identity_label 𝓜 S hP⟩
    ⟨Equiv.refl _, definable_identity_label 𝓜 S hQ⟩)

/-- The graph of an object, written with a total label function. -/
theorem object_graph_set {d : ℕ} (U : RVObject 𝓜 S d) (lab : (Fin U.arity → RV0 O) → Fin d → RV0 O)
    (hl : ∀ x, U.label x = lab x.val) :
    SortedDefinableOver 𝓜 S.carrier
      {v : ∀ s, RVVariables (Fin U.arity ⊕ Fin d) s → CanonicalSort O s |
        v .rv ∘ Sum.inl ∈ U.carrier ∧ lab (v .rv ∘ Sum.inl) = v .rv ∘ Sum.inr} := by
  convert U.graph using 1
  ext v
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨⟨_, hx⟩, rfl, (hl _).trans he⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨hx ▸ x.2, ?_⟩
    rw [← hx]
    exact (hl x).symm.trans he

variable {O hO power S}

variable {k : ℕ} {J : Type} [Finite J]

/-- The labels of the locus. -/
abbrev locusLabels (A : Set (PreparationPoint O (Fin k) J)) (C : CoordinatePreparation O (Fin k) J) :
    Set (Fin k ⊕ J → RV0 O) :=
  {l ∈ pullbackLabels O A | C.LabelInLocus l}

variable (A : Set (PreparationPoint O (Fin k) J)) (C : CoordinatePreparation O (Fin k) J)

/-- Old labels of support `σ` outside the locus. -/
@[expose] def keptOld (σ : Finset (Fin k)) : Set (Fin k ⊕ J → RV0 O) :=
  {l | (l ∈ pullbackLabels O A ∧ HasSupport l σ) ∧ l ∉ locusLabels A C}

/-- Old labels of support `σ` in the locus. -/
@[expose] def movedOld (σ : Finset (Fin k)) : Set (Fin k ⊕ J → RV0 O) :=
  {l | (l ∈ pullbackLabels O A ∧ HasSupport l σ) ∧ l ∈ locusLabels A C}

/-- New labels of support `σ` coming from outside the locus. -/
@[expose] def keptNew (σ : Finset (Fin k)) : Set (Fin k ⊕ Option J → RV0 O) :=
  {l | (l ∈ pullbackLabels O (C.map '' A) ∧ HasSupport l σ) ∧ l ∘ recoverIndex C.coord ∉ locusLabels A C}

/-- New labels of support `σ` coming from the locus. -/
@[expose] def movedNew (σ : Finset (Fin k)) : Set (Fin k ⊕ Option J → RV0 O) :=
  {l | (l ∈ pullbackLabels O (C.map '' A) ∧ HasSupport l σ) ∧ l ∘ recoverIndex C.coord ∈ locusLabels A C}

variable {A C}

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite J] in
theorem cond_not_locus {l : Fin k ⊕ J → RV0 O} (hl : l ∈ pullbackLabels O A) (n : l ∉ locusLabels A C)
    {s : RV0 O} (c : C.TranslationCond l s) : s = l (Sum.inl C.coord) := by
  rcases c with ⟨h, _⟩ | ⟨_, h⟩
  · exact absurd ⟨hl, h⟩ n
  · exact h

theorem keptNew_rvEquiv (valid : C.ValidOn O A) (hull : preparationHull O A = A) (σ : Finset (Fin k))
    (hX : isRVSet 𝓜 S (keptNew A C σ)) :
    RVDefinablyEquivalent 𝓜 S.carrier (keptNew A C σ) (keptOld A C σ) := by
  refine rvEquiv_padCoords O hO power S (fun i => some (recoverIndex C.coord i)) hX ?_ ?_
  · rintro l₁ ⟨⟨h₁, _⟩, n₁⟩ l₂ ⟨⟨h₂, _⟩, n₂⟩ e
    have e' : l₁ ∘ recoverIndex C.coord = l₂ ∘ recoverIndex C.coord := e
    obtain ⟨m₁, hm₁, s₁, rfl, c₁⟩ := (C.image_label_iff valid hull _).1 h₁
    obtain ⟨m₂, hm₂, s₂, rfl, c₂⟩ := (C.image_label_iff valid hull _).1 h₂
    rw [translatedLabel_recover] at n₁ n₂
    rw [translatedLabel_recover, translatedLabel_recover] at e'
    rw [cond_not_locus hm₁ n₁ c₁, cond_not_locus hm₂ n₂ c₂, e']
  · ext l
    constructor
    · rintro ⟨l', ⟨⟨h', hs⟩, n⟩, rfl⟩
      obtain ⟨m, hm, s, rfl, c⟩ := (C.image_label_iff valid hull _).1 h'
      change translatedLabel C.coord m s ∘ recoverIndex C.coord ∈ keptOld A C σ
      rw [translatedLabel_recover] at n ⊢
      rw [cond_not_locus hm n c] at hs
      exact ⟨⟨hm, (hasSupport_translated_self _ _ _).1 hs⟩, n⟩
    · rintro ⟨⟨hm, hs⟩, n⟩
      refine ⟨translatedLabel C.coord l (l (Sum.inl C.coord)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact (C.image_label_iff valid hull _).2
          ⟨l, hm, _, rfl, Or.inr ⟨fun h => n ⟨hm, h⟩, rfl⟩⟩
      · exact (hasSupport_translated_self _ _ _).2 hs
      · rw [translatedLabel_recover]
        exact n
      · exact translatedLabel_recover _ _ _

theorem movedNew_erase_rvEquiv (valid : C.ValidOn O A) (hull : preparationHull O A = A)
    {τ : Finset (Fin k)} (hj : C.coord ∈ τ) (hX : isRVSet 𝓜 S (movedNew A C (τ.erase C.coord))) :
    RVDefinablyEquivalent 𝓜 S.carrier (movedNew A C (τ.erase C.coord)) (movedOld A C τ) := by
  refine rvEquiv_padCoords O hO power S (fun i => some (recoverIndex C.coord i)) hX ?_ ?_
  · rintro l₁ ⟨⟨h₁, hs₁⟩, n₁⟩ l₂ ⟨⟨h₂, hs₂⟩, n₂⟩ e
    have e' : l₁ ∘ recoverIndex C.coord = l₂ ∘ recoverIndex C.coord := e
    obtain ⟨m₁, hm₁, s₁, rfl, -⟩ := (C.image_label_iff valid hull _).1 h₁
    obtain ⟨m₂, hm₂, s₂, rfl, -⟩ := (C.image_label_iff valid hull _).1 h₂
    rw [translatedLabel_recover] at n₁ n₂
    rw [translatedLabel_recover, translatedLabel_recover] at e'
    have z₁ := ((hasSupport_translated_erase hj (C.lead_ne_zero valid hm₁ n₁.2)).1 hs₁).1
    have z₂ := ((hasSupport_translated_erase hj (C.lead_ne_zero valid hm₂ n₂.2)).1 hs₂).1
    rw [z₁, z₂, e']
  · ext l
    constructor
    · rintro ⟨l', ⟨⟨h', hs⟩, n⟩, rfl⟩
      obtain ⟨m, hm, s, rfl, -⟩ := (C.image_label_iff valid hull _).1 h'
      change translatedLabel C.coord m s ∘ recoverIndex C.coord ∈ movedOld A C τ
      rw [translatedLabel_recover] at n ⊢
      exact ⟨⟨hm, ((hasSupport_translated_erase hj (C.lead_ne_zero valid hm n.2)).1 hs).2⟩, n⟩
    · rintro ⟨⟨hm, hs⟩, n⟩
      have hl0 := C.lead_ne_zero valid hm n.2
      refine ⟨translatedLabel C.coord l 0, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · refine (C.image_label_iff valid hull _).2 ⟨l, hm, _, rfl, Or.inl ⟨n.2, ?_⟩⟩
        rw [map_zero]
        exact pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hl0)
      · exact (hasSupport_translated_erase hj hl0).2 ⟨rfl, hs⟩
      · rw [translatedLabel_recover]
        exact n
      · exact translatedLabel_recover _ _ _


/-- The enumeration of the old label coordinates used for the patterns. -/
abbrev oldIndex (k : ℕ) (J : Type) [Finite J] : Fin (Nat.card (Fin k ⊕ J)) ≃ Fin k ⊕ J :=
  (Finite.equivFin (Fin k ⊕ J)).symm

/-- The enumeration of the new label coordinates used for the patterns. -/
abbrev newIndex (k : ℕ) (J : Type) [Finite J] :
    Fin (Nat.card (Fin k ⊕ Option J)) ≃ Fin k ⊕ Option J :=
  (Finite.equivFin (Fin k ⊕ Option J)).symm

local notation "ιo" => oldIndex k J
local notation "ιn" => newIndex k J

/-- An enumeration of a support of cardinality `m + 1`. -/
@[expose] def blockSelect {m : ℕ} (τ : Finset (Fin k)) (h : τ.card = m + 1) :
    Fin (m + 1) ≃ (τ : Set (Fin k)) :=
  (finCongr h.symm).trans (supportSelect τ)

/-- The position of the translated coordinate in the enumeration. -/
@[expose] def blockCoord {m : ℕ} {τ : Finset (Fin k)} (h : τ.card = m + 1) {j : Fin k} (hj : j ∈ τ) :
    Fin (m + 1) :=
  (blockSelect τ h).symm ⟨j, Finset.mem_coe.2 hj⟩

theorem blockSelect_blockCoord {m : ℕ} {τ : Finset (Fin k)} (h : τ.card = m + 1) {j : Fin k}
    (hj : j ∈ τ) : ((blockSelect τ h (blockCoord h hj) : (τ : Set (Fin k))) : Fin k) = j := by
  simp [blockCoord]

variable (hD : isRVSet (canonicalStructure (L := L) O hO power) S (pullbackLabels O A))
  (hfin : FiniteLabelFibers O (pullbackLabels O A))
  (hD' : isRVSet (canonicalStructure (L := L) O hO power) S (pullbackLabels O (C.map '' A)))
  (hfin' : FiniteLabelFibers O (pullbackLabels O (C.map '' A)))
  (hLc : isRVSet (canonicalStructure (L := L) O hO power) S (locusLabels A C))

include hD hLc in
theorem movedPiece_definable (σ : Finset (Fin k)) :
    isRVSet 𝓜 S {t : Fin (Nat.card (Fin k ⊕ J)) → RV0 O | t ∘ (ιo).symm ∈ movedOld A C σ} :=
  (patternLabels_definable O hO power S _ ιo (σ : Set (Fin k)) hD).inter (isRVSet_precomp (ιo).symm hLc)

include hD hLc in
theorem keptPiece_definable (σ : Finset (Fin k)) :
    isRVSet 𝓜 S {t : Fin (Nat.card (Fin k ⊕ J)) → RV0 O | t ∘ (ιo).symm ∈ keptOld A C σ} :=
  (patternLabels_definable O hO power S _ ιo (σ : Set (Fin k)) hD).inter
    (isRVSet_precomp (ιo).symm hLc).compl

include hD' hLc in
theorem movedNewPiece_definable (σ : Finset (Fin k)) :
    isRVSet 𝓜 S {t : Fin (Nat.card (Fin k ⊕ Option J)) → RV0 O | t ∘ (ιn).symm ∈ movedNew A C σ} :=
  (patternLabels_definable O hO power S _ ιn (σ : Set (Fin k)) hD').inter
    (isRVSet_precomp ((ιn).symm ∘ recoverIndex C.coord) hLc)

include hD' hLc in
theorem keptNewPiece_definable (σ : Finset (Fin k)) :
    isRVSet 𝓜 S {t : Fin (Nat.card (Fin k ⊕ Option J)) → RV0 O | t ∘ (ιn).symm ∈ keptNew A C σ} :=
  (patternLabels_definable O hO power S _ ιn (σ : Set (Fin k)) hD').inter
    (isRVSet_precomp ((ιn).symm ∘ recoverIndex C.coord) hLc).compl

/-- The labels of support `τ` in the locus, as a projected object. -/
@[expose] def movedProjected {m : ℕ} (τ : Finset (Fin k)) (h : τ.card = m + 1) : RVObject 𝓜 S (m + 1) :=
  projectedRVObject (M := 𝓜) (S := S)
    {t : Fin (Nat.card (Fin k ⊕ J)) → RV0 O | t ∘ (ιo).symm ∈ movedOld A C τ}
    (patternSelect ιo (τ : Set (Fin k)) (blockSelect τ h)) (movedPiece_definable hD hLc τ)
    (fun _ ht i => (ht.1.2 (blockSelect τ h i).val).2 (Finset.mem_coe.1 (blockSelect τ h i).property))
    (fun y => (pattern_structure_finite O (pullbackLabels O A) ιo (τ : Set (Fin k)) (blockSelect τ h)
      hfin y).subset (fun _ ht => ⟨ht.1.1, ht.2⟩))

/-- The labels of support `τ` in the locus, as an object of degree `|τ|`. Its
fields are written out so that its arity reduces syntactically. -/
abbrev movedObject {m : ℕ} (τ : Finset (Fin k)) (h : τ.card = m + 1) : RVObject 𝓜 S (m + 1) where
  arity := Nat.card (Fin k ⊕ J)
  carrier := {t : Fin (Nat.card (Fin k ⊕ J)) → RV0 O | t ∘ (ιo).symm ∈ movedOld A C τ}
  definable := movedPiece_definable hD hLc τ
  label x := x.val ∘ patternSelect ιo (τ : Set (Fin k)) (blockSelect τ h)
  graph := (movedProjected hD hfin hLc τ h).graph
  nonzero := (movedProjected hD hfin hLc τ h).nonzero
  finiteFibers := (movedProjected hD hfin hLc τ h).finiteFibers

theorem movedObject_label {m : ℕ} (τ : Finset (Fin k)) (h : τ.card = m + 1)
    (u : (movedObject hD hfin hLc τ h).carrier) (r : Fin (m + 1)) :
    (movedObject hD hfin hLc τ h).label u r =
      u.val ((ιo).symm (Sum.inl ((blockSelect τ h r : (τ : Set (Fin k))) : Fin k))) := rfl

theorem movedObject_label_coord {m : ℕ} {τ : Finset (Fin k)} (h : τ.card = m + 1) (hj : C.coord ∈ τ)
    (u : (movedObject hD hfin hLc τ h).carrier) :
    (movedObject hD hfin hLc τ h).label u (blockCoord h hj) = u.val ((ιo).symm (Sum.inl C.coord)) := by
  rw [movedObject_label, blockSelect_blockCoord]

/-- The deletion bound for the moved labels of one support. -/
theorem movedObject_finiteDelete (fd : C.FocusDeletionFinite A) {m : ℕ}
    {τ : Finset (Fin k)} (h : τ.card = m + 1) (hj : C.coord ∈ τ) :
    ∀ t : Fin m → RV0 O, {u ∈ Set.range (movedObject hD hfin hLc τ h).label |
      u ∘ (blockCoord h hj).succAbove = t}.Finite := by
  classical
  intro t
  set jτ := blockCoord h hj with hjτ
  let w : Fin k → RV0 O := fun i =>
    if hi : i ∈ τ then Fin.insertNth (α := fun _ => RV0 O) jτ 0 t ((blockSelect τ h).symm ⟨i, Finset.mem_coe.2 hi⟩) else 0
  refine ((fd w).image (fun s => Fin.insertNth (α := fun _ => RV0 O) jτ s t)).subset ?_
  rintro u ⟨⟨x, rfl⟩, hu⟩
  obtain ⟨⟨hlD, hsupp⟩, hloc⟩ := x.property
  refine ⟨(movedObject hD hfin hLc τ h).label x jτ, ⟨x.val ∘ (ιo).symm, hlD, hloc.2, ?_, ?_⟩, ?_⟩
  · rw [hjτ, movedObject_label_coord]
    rfl
  · intro i hi
    by_cases hiτ : i ∈ τ
    · simp only [w, hiτ, ↓reduceDIte]
      have hne : (blockSelect τ h).symm ⟨i, Finset.mem_coe.2 hiτ⟩ ≠ jτ := by
        intro e
        apply hi
        have e' := congrArg (fun r => ((blockSelect τ h r : (τ : Set (Fin k))) : Fin k)) e
        simp only [Equiv.apply_symm_apply] at e'
        rw [e', hjτ, blockSelect_blockCoord]
      obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne
      rw [← hr', Fin.insertNth_apply_succAbove, ← hu]
      change (x.val ∘ (ιo).symm) (Sum.inl i) = (movedObject hD hfin hLc τ h).label x (jτ.succAbove r')
      rw [movedObject_label, hr', Equiv.apply_symm_apply]
      rfl
    · simp only [w, hiτ, ↓reduceDIte]
      by_contra hne
      exact hiτ ((hsupp i).1 hne)
  · rw [← hu]
    exact Fin.insertNth_eq_iff.2 ⟨rfl, rfl⟩

/-- The zero stratum of the blowup of the moved labels of one support. -/
@[expose] def zeroPiece (fd : C.FocusDeletionFinite A) {m : ℕ}
    {τ : Finset (Fin k)} (hτ : C.coord ∈ τ ∧ τ.card = m + 1) : RVObject 𝓜 S m :=
  zeroBlowupObject (movedObject hD hfin hLc τ hτ.2) (blockCoord hτ.2 hτ.1)
    (movedObject_finiteDelete hD hfin hLc fd hτ.2 hτ.1)

/-- The splitting of the tuples of the positive stratum. -/
abbrev positiveSplit (k : ℕ) (J : Type) [Finite J] :
    Fin (Nat.card (Fin k ⊕ J) + 1) ≃ Fin (Nat.card (Fin k ⊕ J)) ⊕ Fin 1 :=
  finSumFinEquiv.symm

/-- The positive stratum, with the new leading term as structure map. -/
@[expose] def positivePiece (hneg : rv O (-1) ∈ S.carrier .rv) (fd : C.FocusDeletionFinite A) {m : ℕ} {τ : Finset (Fin k)} (hτ : C.coord ∈ τ ∧ τ.card = m + 1) :
    RVObject 𝓜 S (m + 1) :=
  translatedPositiveObject O hO power S (movedObject hD hfin hLc τ hτ.2) (positiveSplit k J)
    (blockCoord hτ.2 hτ.1) hneg (movedObject_finiteDelete hD hfin hLc fd hτ.2 hτ.1)

/-- The coordinate map from new labels to the positive stratum. -/
@[expose] def positiveIndex (j : Fin k) (r : Fin (Nat.card (Fin k ⊕ J) + 1)) :
    Option (Fin k ⊕ Option J) :=
  some (Sum.elim (fun r₀ => recoverIndex j (ιo r₀)) (fun _ => Sum.inl j) (positiveSplit k J r))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem positiveIndex_inl (j : Fin k) (l : Fin k ⊕ Option J → RV0 O) (r₀ : Fin (Nat.card (Fin k ⊕ J))) :
    padCoords O (positiveIndex j) l ((positiveSplit k J).symm (Sum.inl r₀)) =
      l (recoverIndex j (ιo r₀)) := by
  simp only [padCoords, positiveIndex, Equiv.apply_symm_apply, Sum.elim_inl]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem positiveIndex_inr (j : Fin k) (l : Fin k ⊕ Option J → RV0 O) (z : Fin 1) :
    padCoords O (positiveIndex j) l ((positiveSplit k J).symm (Sum.inr z)) = l (Sum.inl j) := by
  simp only [padCoords, positiveIndex, Equiv.apply_symm_apply, Sum.elim_inr]
  rfl

theorem movedNew_positive_rvEquiv (valid : C.ValidOn O A) (hull : preparationHull O A = A)
    {m : ℕ} {τ : Finset (Fin k)} (h : τ.card = m + 1) (hj : C.coord ∈ τ)
    (hX : isRVSet 𝓜 S (movedNew A C τ)) :
    RVDefinablyEquivalent 𝓜 S.carrier (movedNew A C τ)
      (translatedPositiveCarrier O hO power S (movedObject hD hfin hLc τ h) (positiveSplit k J)
        (blockCoord h hj)) := by
  have recj : recoverIndex (J := J) C.coord (Sum.inl C.coord) = Sum.inr none := by
    simp [recoverIndex]
  refine rvEquiv_padCoords O hO power S (positiveIndex C.coord) hX ?_ ?_
  · intro l₁ _ l₂ _ e
    have e1 : l₁ ∘ recoverIndex C.coord = l₂ ∘ recoverIndex C.coord := by
      funext x
      have e' := congrFun e ((positiveSplit k J).symm (Sum.inl ((ιo).symm x)))
      rw [positiveIndex_inl, positiveIndex_inl] at e'
      simpa using e'
    have e2 : l₁ (Sum.inl C.coord) = l₂ (Sum.inl C.coord) := by
      have e' := congrFun e ((positiveSplit k J).symm (Sum.inr 0))
      rwa [positiveIndex_inr, positiveIndex_inr] at e'
    rw [← recover_translatedLabel C.coord l₁, ← recover_translatedLabel C.coord l₂, e1, e2]
  · ext y
    constructor
    · rintro ⟨l', ⟨⟨h', hs⟩, n⟩, rfl⟩
      obtain ⟨m', hm, s, rfl, c⟩ := (C.image_label_iff valid hull _).1 h'
      rw [translatedLabel_recover] at n
      have hl0 := C.lead_ne_zero valid hm n.2
      obtain ⟨hs0, hsm⟩ := (hasSupport_translated_mem hj hl0).1 hs
      have hlt : unsignedValue O s < unsignedValue O (m' (Sum.inl C.coord)) := by
        rcases c with ⟨_, hc⟩ | ⟨hc, _⟩
        · exact hc
        · exact absurd n.2 hc
      have mem : (m' ∘ ιo) ∘ (ιo).symm ∈ movedOld A C τ := by
        have e : (m' ∘ ιo) ∘ (ιo).symm = m' := by
          funext x
          simp
        rw [e]
        exact ⟨⟨hm, hsm⟩, n⟩
      have hextra : padCoords O (positiveIndex C.coord) (translatedLabel C.coord m' s)
          (blowupExtraIndex (positiveSplit k J)) = s := by
        rw [blowupExtraIndex, positiveIndex_inr, translatedLabel_inl_self]
      refine ⟨⟨m' ∘ ιo, mem⟩, ?_, ?_, ?_⟩
      · funext r₀
        change m' (ιo r₀) = padCoords O (positiveIndex C.coord) (translatedLabel C.coord m' s)
          ((positiveSplit k J).symm (Sum.inl r₀))
        rw [positiveIndex_inl]
        exact (congrFun (translatedLabel_recover C.coord m' s) (ιo r₀)).symm
      · rw [hextra, movedObject_label_coord]
        simpa using hlt
      · rw [hextra]
        exact hs0
    · rintro ⟨u, hu, hv, hne⟩
      obtain ⟨⟨hm, hsm⟩, n⟩ := u.property
      rw [movedObject_label_coord] at hv
      set s := y (blowupExtraIndex (positiveSplit k J)) with hsdef
      refine ⟨translatedLabel C.coord (u.val ∘ (ιo).symm) s, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact (C.image_label_iff valid hull _).2 ⟨_, hm, s, rfl, Or.inl ⟨n.2, hv⟩⟩
      · exact (hasSupport_translated_mem hj (C.lead_ne_zero valid hm n.2)).2 ⟨hne, hsm⟩
      · rw [translatedLabel_recover]
        exact n
      · have key (z : Fin (Nat.card (Fin k ⊕ J)) ⊕ Fin 1) :
            padCoords O (positiveIndex C.coord) (translatedLabel C.coord (u.val ∘ (ιo).symm) s)
              ((positiveSplit k J).symm z) = y ((positiveSplit k J).symm z) := by
          rcases z with r₀ | z
          · rw [positiveIndex_inl]
            have e' := congrFun hu r₀
            change u.val r₀ = y ((positiveSplit k J).symm (Sum.inl r₀)) at e'
            rw [← e', ← Function.comp_apply (f := translatedLabel C.coord (u.val ∘ (ιo).symm) s),
              translatedLabel_recover]
            simp
          · have hz : z = 0 := Subsingleton.elim _ _
            subst hz
            rw [positiveIndex_inr, translatedLabel_inl_self, hsdef]
        funext r
        have := key (positiveSplit k J r)
        simpa using this


include hD hfin hD' hfin' hLc in
/-- **Translation step of Lemma 5.33.** A valid centripetal transformation
on a definable RV-pullback with finite fibers, whose locus has finite
deletion, changes the class of the graded object by one simultaneous
blowup: in each degree `d`, the moved labels with `d + 1` nonzero field
leading terms are blown up in the translated coordinate. -/
theorem translation_simultaneousStep (hneg : rv O (-1) ∈ S.carrier .rv) (valid : C.ValidOn O A)
    (hull : preparationHull O A = A) (fd : C.FocusDeletionFinite A) :
    SimultaneousClassStep O hO power S hneg (pullbackClass O hO power S A)
      (pullbackClass O hO power S (C.map '' A)) := by
  classical
  set j := C.coord with hjdef
  let PD (σ : Finset (Fin k)) : RVObject 𝓜 S σ.card :=
    patternRVObject O hO power S (pullbackLabels O A) ιo (σ : Set (Fin k)) (supportSelect σ) hD hfin
  let PN (σ : Finset (Fin k)) : RVObject 𝓜 S σ.card :=
    patternRVObject O hO power S (pullbackLabels O (C.map '' A)) ιn (σ : Set (Fin k))
      (supportSelect σ) hD' hfin'
  let Nd (σ : Finset (Fin k)) := (PD σ).restrict (A := {t | t ∘ (ιo).symm ∈ keptOld A C σ})
    (fun _ ht => ht.1) (keptPiece_definable hD hLc σ)
  let Yd (σ : Finset (Fin k)) := (PD σ).restrict (A := {t | t ∘ (ιo).symm ∈ movedOld A C σ})
    (fun _ ht => ht.1) (movedPiece_definable hD hLc σ)
  let Ni (σ : Finset (Fin k)) := (PN σ).restrict (A := {t | t ∘ (ιn).symm ∈ keptNew A C σ})
    (fun _ ht => ht.1) (keptNewPiece_definable hD' hLc σ)
  let Yi (σ : Finset (Fin k)) := (PN σ).restrict (A := {t | t ∘ (ιn).symm ∈ movedNew A C σ})
    (fun _ ht => ht.1) (movedNewPiece_definable hD' hLc σ)
  have splitOld (σ : Finset (Fin k)) :
      cls ⟨σ.card, PD σ⟩ = cls ⟨σ.card, Nd σ⟩ + cls ⟨σ.card, Yd σ⟩ := by
    refine class_split O hO power S (PD σ) _ _ _ _ _ _ ?_ ?_
    · exact Set.disjoint_left.2 fun _ h1 h2 => h1.2 h2.2
    · ext t
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro ht
        by_cases hl : t ∘ (ιo).symm ∈ locusLabels A C
        · exact Or.inr ⟨ht, hl⟩
        · exact Or.inl ⟨ht, hl⟩
  have splitNew (σ : Finset (Fin k)) :
      cls ⟨σ.card, PN σ⟩ = cls ⟨σ.card, Ni σ⟩ + cls ⟨σ.card, Yi σ⟩ := by
    refine class_split O hO power S (PN σ) _ _ _ _ _ _ ?_ ?_
    · exact Set.disjoint_left.2 fun _ h1 h2 => h1.2 h2.2
    · ext t
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro ht
        by_cases hl : (t ∘ (ιn).symm) ∘ recoverIndex C.coord ∈ locusLabels A C
        · exact Or.inr ⟨ht, hl⟩
        · exact Or.inl ⟨ht, hl⟩
  have keep (σ : Finset (Fin k)) : cls ⟨σ.card, Ni σ⟩ = cls ⟨σ.card, Nd σ⟩ := by
    apply class_eq_of_rvEquiv O hO power S rfl
    have e1 := tuple_label_rvEquiv O hO power S ιn (keptNewPiece_definable hD' hLc σ)
    have e2 := keptNew_rvEquiv valid hull σ (isRVSet_of_rvEquiv e1)
    have e3 := (tuple_label_rvEquiv O hO power S ιo (keptPiece_definable hD hLc σ)).symm
    exact e1.trans (e2.trans e3)
  have zeroOld (σ : Finset (Fin k)) (hσ : j ∉ σ) : cls ⟨σ.card, Yd σ⟩ = 0 := by
    apply scissors_sound 𝓜 S (RVRelation.zero _ _)
    apply Set.eq_empty_iff_forall_notMem.2
    rintro t ⟨⟨hm, hs⟩, n⟩
    exact hσ ((hs j).1 (C.lead_ne_zero valid hm n.2))
  have perOld (m : ℕ) (τ : Finset (Fin k)) (hτ : j ∈ τ ∧ τ.card = m + 1) :
      cls ⟨τ.card, Yd τ⟩ = cls ⟨m, zeroPiece hD hfin hLc fd hτ⟩ * residuePointClass O hO power S := by
    rw [class_eq_of_rvEquiv O hO power S hτ.2 (Yd τ) (movedObject hD hfin hLc τ hτ.2)
      ⟨Equiv.refl _, definable_identity_label 𝓜 S (movedPiece_definable hD hLc τ)⟩]
    exact blowup_original_class_factor O hO power S _ _ _
  have perNew (m : ℕ) (τ : Finset (Fin k)) (hτ : j ∈ τ ∧ τ.card = m + 1) :
      cls ⟨(τ.erase j).card, Yi (τ.erase j)⟩ + cls ⟨τ.card, Yi τ⟩ =
        cls ⟨m, zeroPiece hD hfin hLc fd hτ⟩ * (1 + multiplierClass O hO power S hneg) := by
    have h1 : cls ⟨(τ.erase j).card, Yi (τ.erase j)⟩ = cls ⟨m, zeroPiece hD hfin hLc fd hτ⟩ := by
      apply class_eq_of_rvEquiv O hO power S (by rw [Finset.card_erase_of_mem hτ.1, hτ.2]; rfl)
      have e1 := tuple_label_rvEquiv O hO power S ιn (movedNewPiece_definable hD' hLc (τ.erase j))
      have e2 := movedNew_erase_rvEquiv valid hull hτ.1 (isRVSet_of_rvEquiv e1)
      have e3 := (tuple_label_rvEquiv O hO power S ιo (movedPiece_definable hD hLc τ)).symm
      exact e1.trans (e2.trans e3)
    have h2 : cls ⟨τ.card, Yi τ⟩ = cls ⟨m + 1, positivePiece hD hfin hLc hneg fd hτ⟩ := by
      apply class_eq_of_rvEquiv O hO power S hτ.2
      have e1 := tuple_label_rvEquiv O hO power S ιn (movedNewPiece_definable hD' hLc τ)
      have e2 := movedNew_positive_rvEquiv hD hfin hLc valid hull hτ.2 hτ.1 (isRVSet_of_rvEquiv e1)
      exact e1.trans e2
    have h3 : cls ⟨m + 1, positivePiece hD hfin hLc hneg fd hτ⟩ =
        cls ⟨m, zeroPiece hD hfin hLc fd hτ⟩ * multiplierClass O hO power S hneg := by
      unfold positivePiece zeroPiece
      rw [translatedPositiveObject_class, positiveBlowup_class_factor]
      rfl
    rw [h1, h2, h3, mul_add, mul_one]
  have glue (i : Fin k) : ∃ W : RVObject 𝓜 S i, cls ⟨i, W⟩ =
      ∑ τ : {τ : Finset (Fin k) // j ∈ τ ∧ τ.card = i.val + 1}, cls ⟨i, zeroPiece hD hfin hLc fd τ.2⟩ := by
    refine exists_glued_object
      (fun τ : {τ : Finset (Fin k) // j ∈ τ ∧ τ.card = i.val + 1} =>
        {t : Fin (Nat.card (Fin k ⊕ J)) → RV0 O | t ∘ (ιo).symm ∈ movedOld A C τ.val})
      (fun τ x => x ∘ patternSelect ιo (τ.val : Set (Fin k)) (blockSelect τ.val τ.2.2) ∘
        (blockCoord τ.2.2 τ.2.1).succAbove)
      (fun τ => movedPiece_definable hD hLc τ.val) ?_ ?_ ?_ ?_
      (fun τ => zeroPiece hD hfin hLc fd τ.2)
      (fun τ => ⟨Equiv.refl _, definable_identity_label 𝓜 S (movedPiece_definable hD hLc τ.val)⟩)
    · intro τ τ' ne
      exact Set.disjoint_left.2 fun _ h1 h2 => ne (Subtype.ext (h1.1.2.unique h2.1.2))
    · intro τ
      exact object_graph_set O hO power S (zeroPiece hD hfin hLc fd τ.2)
        (fun x => x ∘ patternSelect ιo (τ.val : Set (Fin k)) (blockSelect τ.val τ.2.2) ∘
          (blockCoord τ.2.2 τ.2.1).succAbove) (fun _ => rfl)
    · intro τ x hx r
      exact (zeroPiece hD hfin hLc fd τ.2).nonzero ⟨x, hx⟩ r
    · intro τ y
      exact (((zeroPiece hD hfin hLc fd τ.2).finiteFibers y).image Subtype.val).subset
        (fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩)
  choose W hW using glue
  refine ⟨k, fun i => ⟨i, W i⟩, ∑ σ, cls ⟨σ.card, Nd σ⟩, fun i i' e => Fin.ext e, ?_, ?_⟩
  · rw [pullbackClass_eq O hO power S hD hfin ιo]
    unfold pullbackClassWith
    have eY : ∑ σ, cls ⟨σ.card, Yd σ⟩ = ∑ i : Fin k, cls ⟨i, W i⟩ * residuePointClass O hO power S := by
      rw [← Finset.sum_filter_of_ne (p := fun σ => j ∈ σ)
        (fun σ _ hne => by_contra (fun hσ => hne (zeroOld σ hσ)))]
      rw [sum_supports_by_card j (fun σ => cls ⟨σ.card, Yd σ⟩)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hW i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => perOld i τ.val τ.2
    calc ∑ σ, cls ⟨σ.card, PD σ⟩ = ∑ σ, cls ⟨σ.card, Nd σ⟩ + ∑ σ, cls ⟨σ.card, Yd σ⟩ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => splitOld σ
      _ = _ := by rw [eY, add_comm]
  · rw [pullbackClass_eq O hO power S hD' hfin' ιn]
    unfold pullbackClassWith
    have eY : ∑ σ, cls ⟨σ.card, Yi σ⟩ =
        ∑ i : Fin k, cls ⟨i, W i⟩ * (1 + multiplierClass O hO power S hneg) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => j ∈ σ),
        sum_supports_not_mem j (fun σ => cls ⟨σ.card, Yi σ⟩), add_comm, ← Finset.sum_add_distrib,
        sum_supports_by_card j (fun σ => cls ⟨(σ.erase j).card, Yi (σ.erase j)⟩ + cls ⟨σ.card, Yi σ⟩)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hW i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => perNew i τ.val τ.2
    calc ∑ σ, cls ⟨σ.card, PN σ⟩ = ∑ σ, cls ⟨σ.card, Ni σ⟩ + ∑ σ, cls ⟨σ.card, Yi σ⟩ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun σ _ => splitNew σ
      _ = ∑ σ, cls ⟨σ.card, Nd σ⟩ + ∑ σ, cls ⟨σ.card, Yi σ⟩ := by
          rw [Finset.sum_congr rfl fun σ _ => keep σ]
      _ = _ := by rw [eY, add_comm]

end Classes

end GeneralizedEuler.Section5
