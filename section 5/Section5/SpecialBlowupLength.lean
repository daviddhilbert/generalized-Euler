module

public import Section5.SpecialChainTranslationClasses
public import Section5.CanonicalPreparation

/-! **Lemma 5.33.** Let `U` be an object of `RV[k]` and `T` a special
bijection on its lift `𝕃U` with definable graphs. The graded object
`U_T = (T(𝕃U))_RV`, restricted to degree at most `k`, is reached from `U`
by a blowup of the same length as `T`.

A centripetal transformation on an object of `RV[≤k]` blows up one
summand in each degree that its locus meets, which is one simultaneous
step (`SimultaneousClassStep`). A regularization does not change the
class. The length of `T` is the number of its centripetal
transformations. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) (k : ℕ)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "X" => CanonicalSort O
local notation "cls" => objectClass 𝓜 S

/-- A special chain with its length whose centripetal transformations
have definable graphs over the base and whose regularizations keep
finitely many RV coordinates. -/
inductive DefinableSpecialChainOfLength :
    ℕ → {I J : Type} → Set (PreparationPoint O (Fin k) I) →
      (PreparationPoint O (Fin k) I → PreparationPoint O (Fin k) J) → Prop
  | id {I : Type} (A : Set (PreparationPoint O (Fin k) I)) : DefinableSpecialChainOfLength 0 A id
  | translation {I : Type} (A : Set (PreparationPoint O (Fin k) I))
      (C : CoordinatePreparation O (Fin k) I) (valid : C.ValidOn O A)
      (graph : TranslationGraph (S := S) A C) : DefinableSpecialChainOfLength 1 A C.map
  | regularization {I J : Type} (A : Set (PreparationPoint O (Fin k) I)) (source : J → Fin k ⊕ I)
      (finite : Finite J)
      (recover : ∀ a ∈ A, ∀ b ∈ A,
        preparationLabel (regularizeBy O source a) = preparationLabel (regularizeBy O source b) →
          a.2 = b.2) :
      DefinableSpecialChainOfLength 0 A (regularizeBy O source)
  | append {m n : ℕ} {I J T : Type} {A : Set (PreparationPoint O (Fin k) I)}
      {f : PreparationPoint O (Fin k) I → PreparationPoint O (Fin k) J}
      {g : PreparationPoint O (Fin k) J → PreparationPoint O (Fin k) T}
      (first : DefinableSpecialChainOfLength m A f) (last : DefinableSpecialChainOfLength n (f '' A) g) :
      DefinableSpecialChainOfLength (m + n) A (g ∘ f)
  | congr {n : ℕ} {I J : Type} {A : Set (PreparationPoint O (Fin k) I)}
      {f g : PreparationPoint O (Fin k) I → PreparationPoint O (Fin k) J}
      (hf : DefinableSpecialChainOfLength n A f) (he : Set.EqOn f g A) :
      DefinableSpecialChainOfLength n A g

variable {O hO power S k}

/-- Forgetting the definability data gives a special chain of the same length. -/
theorem DefinableSpecialChainOfLength.toChainOfLength {n : ℕ} {I J : Type}
    {A : Set (PreparationPoint O (Fin k) I)} {f : PreparationPoint O (Fin k) I → PreparationPoint O (Fin k) J}
    (h : DefinableSpecialChainOfLength O hO power S k n A f) : SpecialChainOfLength O (Fin k) n A f := by
  induction h with
  | id A => exact .id A
  | translation A C valid _ => exact .translation A C valid
  | regularization A source _ recover => exact .regularization A source recover
  | append _ _ ihf ihg => exact .append ihf ihg
  | congr _ he ih => exact .congr ih he

variable (O hO power S)

/-- A definable RV-pullback with finite fibers over its field leading
terms and finitely many RV coordinates. -/
abbrev GoodPullback {I : Type} (A : Set (PreparationPoint O (Fin k) I)) : Prop :=
  Finite I ∧ isRVSet 𝓜 S (pullbackLabels O A) ∧ FiniteLabelFibers O (pullbackLabels O A) ∧
    preparationHull O A = A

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
/-- **Translation step.** A valid centripetal transformation with a
definable graph on a good pullback gives a good pullback and one
simultaneous blowup step between the classes. -/
theorem translation_good_step {I : Type} {A : Set (PreparationPoint O (Fin k) I)}
    {C : CoordinatePreparation O (Fin k) I} (valid : C.ValidOn O A)
    (graph : TranslationGraph (S := S) A C) (good : GoodPullback O hO power S A) :
    GoodPullback O hO power S (C.map '' A) ∧
      SimultaneousClassStep O hO power S hneg (pullbackClass O hO power S A)
        (pullbackClass O hO power S (C.map '' A)) := by
  obtain ⟨fin, hD, hfin, hull⟩ := good
  have hD' : isRVSet 𝓜 S (pullbackLabels O (C.map '' A)) :=
    pullbackLabels_definable_of O hO power S graph.image_definable
  have hLc : isRVSet 𝓜 S (locusLabels A C) := by
    rw [locusLabels, C.locus_labels valid]
    exact pullbackLabels_definable_of O hO power S graph.moved_definable
  have fd : C.FocusDeletionFinite A :=
    focusDeletionFinite_of_graph F minusOne hm hF sat immediate he small valid hull graph
  have hfin' := C.image_finiteLabelFibers valid hull hfin fd
  exact ⟨⟨inferInstance, hD', hfin', C.image_hull valid hull⟩,
    translation_simultaneousStep hD hfin hD' hfin' hLc hneg valid hull fd⟩

/-- **Regularization step.** A regularization keeping finitely many RV
coordinates gives a good pullback with the same class. -/
theorem regularization_good_step {I J : Type} [Finite J] {A : Set (PreparationPoint O (Fin k) I)}
    (source : J → Fin k ⊕ I)
    (recover : ∀ a ∈ A, ∀ b ∈ A,
      preparationLabel (regularizeBy O source a) = preparationLabel (regularizeBy O source b) →
        a.2 = b.2)
    (good : GoodPullback O hO power S A) :
    GoodPullback O hO power S (regularizeBy O source '' A) ∧
      pullbackClass O hO power S (regularizeBy O source '' A) = pullbackClass O hO power S A := by
  obtain ⟨fin, hD, hfin, hull⟩ := good
  obtain ⟨hD', hfin', eq⟩ := regularize_pullbackClass O hO power S source recover hD hfin
  exact ⟨⟨inferInstance, hD', hfin', regularize_hull O source hull⟩, eq⟩

include hm hF sat immediate he small in
/-- **Induction for Lemma 5.33.** A definable special chain of length `n`
on a good pullback gives a good pullback whose class is reached by
exactly `n` simultaneous blowup steps. -/
theorem DefinableSpecialChainOfLength.blowupSteps {n : ℕ} {I J : Type}
    {A : Set (PreparationPoint O (Fin k) I)} {f : PreparationPoint O (Fin k) I → PreparationPoint O (Fin k) J}
    (h : DefinableSpecialChainOfLength O hO power S k n A f) (good : GoodPullback O hO power S A) :
    GoodPullback O hO power S (f '' A) ∧
      BlowupSteps (SimultaneousClassStep O hO power S hneg) n (pullbackClass O hO power S A)
        (pullbackClass O hO power S (f '' A)) := by
  induction h with
  | id A =>
    rw [Set.image_id]
    exact ⟨good, rfl⟩
  | translation A C valid graph =>
    obtain ⟨good', step⟩ :=
      translation_good_step O hO power S F minusOne hm hF sat immediate he small hneg valid graph good
    exact ⟨good', _, step, rfl⟩
  | regularization A source finite recover =>
    obtain ⟨good', eq⟩ := regularization_good_step O hO power S source recover good
    exact ⟨good', eq.symm⟩
  | @append m n _ _ _ A f g _ _ ihf ihg =>
    obtain ⟨goodF, hF'⟩ := ihf good
    obtain ⟨goodG, hG⟩ := ihg goodF
    rw [Set.image_comp]
    exact ⟨goodG, blowupSteps_trans _ hF' hG⟩
  | congr _ he ih =>
    rw [← he.image_eq]
    exact ih good

/-- The lift of an object is a good pullback. -/
theorem lift_goodPullback (U : RVObject 𝓜 S k) :
    GoodPullback O hO power S (liftPreparationPoints U.carrier U.label) :=
  ⟨inferInstance, lift_labels_definable O hO power S U, lift_labels_finite O hO power S U,
    liftPreparationPoints_hull U.carrier U.label⟩

include hm hF sat immediate he small in
/-- **Lemma 5.33.** Let `U` be an object of `RV[k]` and `T` a special
bijection on its lift `𝕃U`, with definable centripetal transformations,
of length `n`. Then `T(𝕃U)` is a definable RV-pullback with finite
fibers, and the class of `U_T` (the graded object of `T(𝕃U)` in
degrees at most `k`, `pullbackClass_eq_graded`) is reached from the class
of `U` by a blowup of length exactly `n`. Each centripetal
transformation is one simultaneous blowup of `RV[≤k]`. -/
theorem lift_special_blowup_exact_length (U : RVObject 𝓜 S k) {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (Fin U.arity) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (liftPreparationPoints U.carrier U.label) f) :
    GoodPullback O hO power S (f '' liftPreparationPoints U.carrier U.label) ∧
      BlowupSteps (SimultaneousClassStep O hO power S hneg) n (cls ⟨k, U⟩)
        (pullbackClass O hO power S (f '' liftPreparationPoints U.carrier U.label)) := by
  have h := T.blowupSteps O hO power S F minusOne hm hF sat immediate he small hneg
    (lift_goodPullback O hO power S U)
  rw [lift_pullbackClass] at h
  exact h

include hm hF sat immediate he small in
/-- The same blowup, as a sequence of the class-level elementary blowups. -/
theorem lift_special_elementary_blowup (U : RVObject 𝓜 S k) {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (Fin U.arity) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (liftPreparationPoints U.carrier U.label) f) :
    ∃ m, BlowupSteps (ElementaryClassStep O hO power S hneg) m (cls ⟨k, U⟩)
      (pullbackClass O hO power S (f '' liftPreparationPoints U.carrier U.label)) :=
  simultaneous_blowupSteps_elementary O hO power S hneg
    (lift_special_blowup_exact_length O hO power S F minusOne hm hF sat immediate he small hneg U T).2

include hm hF sat immediate he small in
/-- Two definable special chains on lifts with the same image class give
a common blowup of the two objects, as used for Lemma 5.34. -/
theorem lift_special_commonBlowup (U V : RVObject 𝓜 S k) {m n : ℕ} {J J' : Type}
    {f : PreparationPoint O (Fin k) (Fin U.arity) → PreparationPoint O (Fin k) J}
    {g : PreparationPoint O (Fin k) (Fin V.arity) → PreparationPoint O (Fin k) J'}
    (T : DefinableSpecialChainOfLength O hO power S k m (liftPreparationPoints U.carrier U.label) f)
    (R : DefinableSpecialChainOfLength O hO power S k n (liftPreparationPoints V.carrier V.label) g)
    (eq : pullbackClass O hO power S (f '' liftPreparationPoints U.carrier U.label) =
      pullbackClass O hO power S (g '' liftPreparationPoints V.carrier V.label)) :
    CommonBlowup (ElementaryClassStep O hO power S hneg) (cls ⟨k, U⟩) (cls ⟨k, V⟩) := by
  have hT := (lift_special_blowup_exact_length O hO power S F minusOne hm hF sat immediate he small
    hneg U T).2
  have hR := (lift_special_blowup_exact_length O hO power S F minusOne hm hF sat immediate he small
    hneg V R).2
  rw [eq] at hT
  exact simultaneous_commonBlowup_elementary O hO power S hneg ⟨_, m, n, hT, hR⟩

/-- **The object `U_T`.** The class `pullbackClass` of a good pullback `A`
is the class of the graded object of `RV[≤k]` with one summand for each
support `σ ⊆ {0, …, k-1}` of the nonzero field leading terms: the labels
of `A` (field leading terms followed by the RV coordinates, `pullbackLabels`)
with exactly the leading terms in `σ` nonzero, of degree `|σ|`, with
structure map reading those leading terms (`patternRVObject`). For
`A = T(𝕃U)` this is the object `U_T = (T(𝕃U))_RV` restricted to degrees at
most `k`, as in Lemma 5.33. -/
theorem pullbackClass_eq_graded {I : Type} [Finite I] {a : ℕ} {A : Set (PreparationPoint O (Fin k) I)}
    (hD : isRVSet 𝓜 S (pullbackLabels O A)) (hfin : FiniteLabelFibers O (pullbackLabels O A))
    (idx : Fin a ≃ Fin k ⊕ I) :
    pullbackClass O hO power S A = ∑ σ : Finset (Fin k),
      cls ⟨σ.card, patternRVObject O hO power S (pullbackLabels O A) idx (σ : Set (Fin k))
        (supportSelect σ) hD hfin⟩ :=
  pullbackClass_eq O hO power S hD hfin idx

section Integration

variable [TopologicalSpace K]

/-- **Lemma 5.33 over a base with the integration hypotheses.** The
saturation and immediacy inputs over the bases generated by field tuples,
the field terms and a nonzero infinitesimal are those supplied by
`IntegrationHypotheses`. -/
theorem lift_special_blowup_of_integration (neg : rv O (-1) ∈ S.carrier .rv)
    (H : IntegrationHypotheses S neg) (U : RVObject 𝓜 S k) {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (Fin U.arity) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (liftPreparationPoints U.carrier U.label) f) :
    GoodPullback O hO power S (f '' liftPreparationPoints U.carrier U.label) ∧
      BlowupSteps (SimultaneousClassStep O hO power S neg) n (cls ⟨k, U⟩)
        (pullbackClass O hO power S (f '' liftPreparationPoints U.carrier U.label)) :=
  lift_special_blowup_exact_length O hO power S H.head.fieldTerms H.head.minusOne
    H.head.minusOne_realizes H.head.fieldTerms_realize
    (fun p I hI => (H.fieldwise.unary k p).satTests I hI) (fun p => (H.fieldwise.unary k p).immediate)
    H.infinitesimal_ne H.infinitesimal_small neg U T

/-- The same blowup by class-level elementary steps over such a base. -/
theorem lift_special_elementary_blowup_of_integration (neg : rv O (-1) ∈ S.carrier .rv)
    (H : IntegrationHypotheses S neg) (U : RVObject 𝓜 S k) {n : ℕ} {J : Type}
    {f : PreparationPoint O (Fin k) (Fin U.arity) → PreparationPoint O (Fin k) J}
    (T : DefinableSpecialChainOfLength O hO power S k n (liftPreparationPoints U.carrier U.label) f) :
    ∃ m, BlowupSteps (ElementaryClassStep O hO power S neg) m (cls ⟨k, U⟩)
      (pullbackClass O hO power S (f '' liftPreparationPoints U.carrier U.label)) :=
  simultaneous_blowupSteps_elementary O hO power S neg
    (lift_special_blowup_of_integration O hO power S neg H U T).2

end Integration

section FixedBase

variable {F : Type z} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  {J : Language} [J.Structure F] {E' : Type z} {O' : ValuationSubring F} [J.Structure (Residue O')]
  {convex : IsOrderConvex O'} {power' : E' → RV0 O' → RV0 O'}
  {S' : SortedSubstructure (canonicalStructure (L := J) O' convex power')}
  {neg : rv O' (-1) ∈ S'.carrier .rv}

/-- **Lemma 5.33 over the bases of the main theorem.** Over a base with
fixed-base projection integration (Theorem 5.40), every definable special
bijection of length `n` on the lift of `U` gives a blowup of `U` of length
exactly `n` to the class of `U_T`. -/
theorem FixedBaseProjectionIntegration.lift_special_blowup
    (H : FixedBaseProjectionIntegration S' neg) {m : ℕ}
    (U : RVObject (canonicalStructure (L := J) O' convex power') S' m) {n : ℕ} {I : Type}
    {f : PreparationPoint O' (Fin m) (Fin U.arity) → PreparationPoint O' (Fin m) I}
    (T : DefinableSpecialChainOfLength O' convex power' S' m n
      (liftPreparationPoints U.carrier U.label) f) :
    GoodPullback O' convex power' S' (f '' liftPreparationPoints U.carrier U.label) ∧
      BlowupSteps (SimultaneousClassStep O' convex power' S' neg) n
        (objectClass (canonicalStructure (L := J) O' convex power') S' ⟨m, U⟩)
        (pullbackClass O' convex power' S' (f '' liftPreparationPoints U.carrier U.label)) :=
  lift_special_blowup_of_integration O' convex power' S' neg H.original U T

end FixedBase

end GeneralizedEuler.Section5
