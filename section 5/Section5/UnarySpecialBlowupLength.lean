module

public import Section5.PreparedUnaryKernel
public import Section5.UnaryLiftClassComparison

/-! Lemma 5.33 for unary lifts, with the exact length. A chain of `n`
encoded centripetal transformations on the lift of a degree-one RV
object gives a blowup of its class of length exactly `n`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

section Chains

variable {K : Type z} [Field K] (O : ValuationSubring K)

/-- An encoded unary special bijection together with its length, the
number of centripetal transformations. Each step records the old
leading term as a new RV coordinate, which is the regularization. -/
inductive EncodedFocusChainOfLength
    (cert : ∀ I : Type, RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)) → Prop) :
    ℕ → {I J : Type} → (A : Set (K × (I → RV0 O))) → (B : Set (K × (J → RV0 O))) → (A ≃ B) → Prop
  | nil {I : Type} (A : Set (K × (I → RV0 O))) : EncodedFocusChainOfLength cert 0 A A (Equiv.refl A)
  | cons {n : ℕ} {I J : Type} (A : Set (K × (I → RV0 O)))
      (T : RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)))
      (valid : ∀ r t, (r,t) ∈ T.locus → rv O (T.focus r t) = t)
      (certificate : cert I T)
      {B : Set (K × (J → RV0 O))} (tail : encodedUnaryImage O A T ≃ B)
      (next : EncodedFocusChainOfLength cert n (encodedUnaryImage O A T) B tail) :
      EncodedFocusChainOfLength cert (n+1) A B ((encodedUnaryStep O A T).trans tail)

variable {O} {cert : ∀ I : Type, RelativeTranslation O (id : (I → RV0 O) → (I → RV0 O)) → Prop}

/-- Every encoded chain has a length. -/
theorem EncodedFocusChain.exists_length {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    (chain : EncodedFocusChain O cert A B e) : ∃ n, EncodedFocusChainOfLength O cert n A B e := by
  induction chain with
  | nil A => exact ⟨0, .nil A⟩
  | cons A T valid c tail _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n+1, .cons A T valid c tail h⟩

theorem EncodedFocusChainOfLength.toChain {n : ℕ} {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    (chain : EncodedFocusChainOfLength O cert n A B e) : EncodedFocusChain O cert A B e := by
  induction chain with
  | nil A => exact .nil A
  | cons A T valid c tail _ ih => exact .cons A T valid c tail ih

end Chains

section Canonical

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (F : FieldTerms (convexLanguage L))
  (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
  (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
  (sat : ∀ H : Type, Finite H → RealizesFinitelySatisfiableTypes
    (canonicalStructure (L := L) O hO power) (CenterTestVariables S.carrier H) (CenterTestAssignments S.carrier H))
  (immediate : ∀ x y : K, (∀ c : S.carrier .vf, rv O (x-c.val) = rv O (y-c.val)) →
    SameUnaryType (canonicalStructure (L := L) O hO power) (S.carrier .vf) x y)
  {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
  (hneg : rv O (-1) ∈ S.carrier .rv)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "step" => ElementaryClassStep O hO power S hneg
local notation "cert" => fun _ T => UnaryOffsetDefinable O hO power S T
local notation "uc" => unaryLabelClass O hO power S

include hm hF sat immediate he small in
/-- The target of a chain of encoded steps on a definable pullback with
finite fibers is again such a pullback, with a finite index type. -/
theorem EncodedFocusChainOfLength.target_properties {n : ℕ} {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    (chain : EncodedFocusChainOfLength O cert n A B e) :
    Finite I → UnaryPullbackDefinable O hO power S A → IsUnaryPullback O A → UnaryFiniteFibers A →
      Finite J ∧ UnaryPullbackDefinable O hO power S B ∧ IsUnaryPullback O B ∧ UnaryFiniteFibers B := by
  induction chain with
  | nil A => exact fun fin defA fullA finA => ⟨fin, defA, fullA, finA⟩
  | cons A T valid defT tail next ih =>
    intro fin defA fullA finA
    have defC := unary_mixed_image_definable O hO power S (encodedUnaryStep O A T)
      (encodedUnaryStep_definable O hO power S F minusOne hm hF A T defA defT)
    have fullC := reindexUnaryImage_is_pullback O (unaryTagAppend O) _
      (recodeUnaryTranslation_preserves_pullback O T A fullA valid)
    have offsets := unary_offset_finite_range O hO power S F minusOne hm hF (sat _ inferInstance)
      immediate he small T defT
    have finiteC := encodedUnaryImage_finiteFibers O A T finA offsets
    exact ih inferInstance defC fullC finiteC

include hm hF sat immediate he small in
/-- A chain of exactly `n` encoded centripetal steps gives exactly `n`
elementary class steps between the graded label classes. Empty loci
give identity steps, which are counted. -/
theorem EncodedFocusChainOfLength.label_blowups {n : ℕ} {I J : Type}
    {A : Set (K × (I → RV0 O))} {B : Set (K × (J → RV0 O))} {e : A ≃ B}
    (chain : EncodedFocusChainOfLength O cert n A B e) :
    ∀ [Finite I] [Finite J] {a b : ℕ} (idx : Fin a ≃ Fin 1 ⊕ I) (idy : Fin b ≃ Fin 1 ⊕ J)
      (defA : UnaryPullbackDefinable O hO power S A) (defB : UnaryPullbackDefinable O hO power S B)
      (fullA : IsUnaryPullback O A) (fullB : IsUnaryPullback O B)
      (finA : UnaryFiniteFibers A) (finB : UnaryFiniteFibers B),
      BlowupSteps step n (uc A idx defA fullA finA) (uc B idy defB fullB finB) := by
  induction chain with
  | nil A =>
    intro _ _ _ _ idx idy defA defB fullA fullB finiteA finiteB
    have refl : Contractible (unaryMixedLabel O ∘ Subtype.val) (unaryMixedLabel O ∘ Subtype.val)
        (Equiv.refl A) :=
      fun _ _ h => h
    obtain ⟨z,p⟩ := unary_label_classes_of_mutual_contraction O hO power S idx idy defA defB
      fullA fullB finiteA finiteB (Equiv.refl A) (unaryMixedGraph_refl O hO power S A defA) refl refl
      he small
    exact congrArg₂ (· + ·) z p
  | cons A T valid defT tail next ih =>
    intro _ _ _ _ idx idy defA defB fullA fullB finiteA finiteB
    let C := encodedUnaryImage O A T
    have defC := unary_mixed_image_definable O hO power S (encodedUnaryStep O A T)
      (encodedUnaryStep_definable O hO power S F minusOne hm hF A T defA defT)
    have fullC := reindexUnaryImage_is_pullback O (unaryTagAppend O) _
      (recodeUnaryTranslation_preserves_pullback O T A fullA valid)
    have offsets := unary_offset_finite_range O hO power S F minusOne hm hF (sat _ inferInstance)
      immediate he small T defT
    have finiteC := encodedUnaryImage_finiteFibers O A T finiteA offsets
    have hl := ih (unaryPostIndex idx) idy defC defB fullC fullB finiteC finiteB
    refine ⟨uc C (unaryPostIndex idx) defC fullC finiteC,?_,hl⟩
    exact unary_translation_is_elementary_blowup O hO power S A idx T defT defA fullA finiteA valid
      offsets defC hneg

include hm hF sat immediate he small in
/-- **Lemma 5.33, unary case.** Let `U` be an object of `RV[1]` and let
a special bijection on its lift consist of exactly `n` centripetal
transformations. The image is a definable RV-pullback with finite
fibers, and its graded RV object `U_T` is reached from `U` by a blowup
of length exactly `n`. -/
theorem unary_special_lift_blowup_exact_length (U : RVObject 𝓜 S 1) {n : ℕ} {J : Type} [Finite J]
    {B : Set (K × (J → RV0 O))} {e : unaryLiftSet O hO power S U ≃ B}
    (chain : EncodedFocusChainOfLength O cert n (unaryLiftSet O hO power S U) B e) :
    ∃ (defB : UnaryPullbackDefinable O hO power S B) (fullB : IsUnaryPullback O B)
      (finB : UnaryFiniteFibers B), ∀ {b : ℕ} (idy : Fin b ≃ Fin 1 ⊕ J),
        BlowupSteps step n (objectClass 𝓜 S ⟨1,U⟩) (uc B idy defB fullB finB) := by
  obtain ⟨_, defB, fullB, finB⟩ := chain.target_properties O hO power S F minusOne hm hF sat immediate he
    small inferInstance (unaryLiftSet_definable O hO power S U) (unaryLiftSet_pullback O hO power S U)
    (unaryLiftSet_finite O hO power S U)
  refine ⟨defB, fullB, finB, fun idy => ?_⟩
  have h := chain.label_blowups O hO power S F minusOne hm hF sat immediate he small hneg
    (unaryLiftIndex O hO power S U) idy (unaryLiftSet_definable O hO power S U) defB
    (unaryLiftSet_pullback O hO power S U) fullB (unaryLiftSet_finite O hO power S U) finB
  rwa [unaryLift_labelClass] at h

include hm hF sat immediate he small in
/-- The same statement for an encoded chain of unspecified length: its
length is the number of its centripetal steps. -/
theorem unary_special_lift_blowup (U : RVObject 𝓜 S 1) {J : Type} [Finite J]
    {B : Set (K × (J → RV0 O))} {e : unaryLiftSet O hO power S U ≃ B}
    (chain : EncodedFocusChain O cert (unaryLiftSet O hO power S U) B e) :
    ∃ n, EncodedFocusChainOfLength O cert n (unaryLiftSet O hO power S U) B e ∧
      ∃ (defB : UnaryPullbackDefinable O hO power S B) (fullB : IsUnaryPullback O B)
        (finB : UnaryFiniteFibers B), ∀ {b : ℕ} (idy : Fin b ≃ Fin 1 ⊕ J),
          BlowupSteps step n (objectClass 𝓜 S ⟨1,U⟩) (uc B idy defB fullB finB) := by
  obtain ⟨n, h⟩ := chain.exists_length
  exact ⟨n, h, unary_special_lift_blowup_exact_length O hO power S F minusOne hm hF sat immediate he
    small hneg U h⟩

end Canonical

end GeneralizedEuler.Section5
