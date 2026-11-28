module

public import Section5.CanonicalUnconditionalIntegration
public import Section5.CanonicalIntegrationEulerFull
public import Section5.CanonicalHollyGeometry
public import Section5.EulerIntegrationTheorem
public import Section5.PerDegreeIntegration
public import Section5.TwoPointEulerRing
public import Section5.RelativeFunctionFubini
public import Section5.CanonicalValueModuleOrder
public import Section2.PaperTCVFBridge
import all Section5.CanonicalPreparation

/-! The headline theorem of the formalization: Theorems 5.40, 5.41 and
5.42 for a model of TCVF (Definition 2.7) and a base satisfying
Hypothesis 5.11, from literature inputs only.

* `generalized_euler_main`: the input is an arbitrary two-sorted model
  `M` of the axioms (Ax. 1)–(Ax. 10) and a VF-generated substructure `S`
  with a nontrivial value. By `TCVFAxioms.exists_canonicalQEModel`
  (Proposition 2.13), `M` is isomorphic to a canonical model `d`, by a
  map that is the identity on `VF`; the image of `S` is a base of `d`
  satisfying Hypothesis 5.11.
* `generalized_euler_main_canonical`: the same conclusion for a
  canonical model `d` satisfying TCVF and a base of `d`.

The conclusion is `GeneralizedEulerConclusion`: a canonical elementary
extension `c` of `d`, saturated in the cardinality of the base, in which
the image `B` of the base and every field-generated base `B⟨p⟩` carry
`HasGeneralizedEulerIntegration`. All conclusions are about the same
extension `c`.

The hypotheses are those of `canonical_fixed_base_integration_and_euler`
except `geometry`: the Holly normal form conjunct of
`CanonicalIntegrationGeometry` is derived from van den Dries (1997),
Proposition 7.6 (`canonicalIntegrationGeometry_of_holly`), and only the
four other conjuncts are assumed. Likewise `euler` is replaced by
`euler'`: the first conjunct of `CanonicalEulerGeometry`, that the unsigned
value group is a strictly ordered vector space over the exponent field
(§2.2), is derived (`CanonicalEulerGeometryLiterature.canonicalEulerGeometry`)
from `hmono`, the monotonicity of power functions with positive exponent
(van den Dries), and only the literature conjuncts
`CanonicalEulerGeometryLiterature` are assumed. The ordinary dimension
theory of the saturated extension is derived from Macpherson–Marker–Steinhorn,
Corollary 4.4, Theorem 4.7 and Theorem 4.12 (`mms44`, `mms47`, `mms412`),
as in `canonical_fixed_base_integration_and_euler_unconditional`. The
model version also uses `pairModels`: a `T`-convex pair is a model of
`T_convex`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
open GeneralizedEuler.Section4

universe z

section Package

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {J : Language.{z,z}} [J.Structure K] {E : Type z} [Field E] [LinearOrder E]
  [IsStrictOrderedRing E] {O : ValuationSubring K} [J.Structure (Residue O)]
  {convex : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O convex power

/-- Theorem 5.42 (relative Fubini) for the integration data `H` over the
base `B`. Let `D ⊆ VF^q` be definable over `B`, let `e` split the
coordinates into `b` retained and `n` integrated ones, and let `f` be a
function in `fn₊(D)`.

* The pushforward `relativePositivePushforward H hD e f` is the inner
  integral `a ↦ ∫₊_{D_a} f_a` on the projection `pr_E(D)`: at each retained
  tuple `a` it is the positive integral over the fiber `D_a`, computed over
  the base `B⟨a⟩` with any integration data there.
* Its integral over `pr_E(D)` is `∫₊_D f`.
* Hence the iterated integral does not depend on the retained coordinates. -/
@[expose] def HasRelativeFubini {B : SortedSubstructure M₀} {neg : rv O (-1) ∈ B.carrier .rv}
    (H : FixedBaseProjectionIntegration B neg) : Prop :=
  ∀ {q : ℕ} {D : Set (fieldAssignment q (CanonicalSort O))} (hD : SortedDefinableOver M₀ B.carrier D)
    {b n : ℕ} (e : Fin (b + n) ≃ Fin q),
    -- the inner integral `a ↦ ∫₊_{D_a} F_a`
    (∀ F : RelativeRVFunctionRepresentative M₀ B q D (baseRVZero B),
      ∃ G : RelativeRVFunctionRepresentative M₀ B b (retainedFieldTuple e '' D) (baseRVZero B),
        relativePositivePushforward H hD e (Quotient.mk _ F) = Quotient.mk _ G ∧
        ∀ (p : retainedFieldTuple e '' D)
          (atPoint : FixedBaseProjectionIntegration (relativeBase B p.val) (relativeBase_neg B neg p.val)),
          relativeFunctionFiberClass B neg _ G p =
            relativePositiveIntegral (relativeBase B p.val) (relativeBase_neg B neg p.val)
              (retainedFieldFiber (D := D) e p.val) atPoint.original (atPoint.saturation q)
              (retainedFieldFiber_definable_over_generated hD e p.val)
              (fun x => atPoint.generated q x.val)
              (Quotient.mk _ (retainedFiberRepresentative F e p.val))) ∧
    -- `∫₊_{a ∈ pr_E(D)} ∫₊_{D_a} f_a = ∫₊_D f`
    (∀ f : RelativePositiveFunction B neg D,
      relativePositiveIntegral B neg _ H.original (H.saturation b) (retainedFieldDomain_definable e hD)
          (fun p => H.generated b p.val) (relativePositivePushforward H hD e f) =
        relativePositiveIntegral B neg D H.original (H.saturation q) hD
          (fun p => H.generated q p.val) f) ∧
    -- Theorem 5.42: the same value for any other choice `E'` of retained coordinates
    ∀ {b' n' : ℕ} (e' : Fin (b' + n') ≃ Fin q) (f : RelativePositiveFunction B neg D),
      relativePositiveIntegral B neg _ H.original (H.saturation b) (retainedFieldDomain_definable e hD)
          (fun p => H.generated b p.val) (relativePositivePushforward H hD e f) =
        relativePositiveIntegral B neg _ H.original (H.saturation b')
          (retainedFieldDomain_definable e' hD) (fun p => H.generated b' p.val)
          (relativePositivePushforward H hD e' f)

omit [OrderTopology K] [Field E] [LinearOrder E] [IsStrictOrderedRing E] in
theorem hasRelativeFubini {B : SortedSubstructure M₀} {neg : rv O (-1) ∈ B.carrier .rv}
    (H : FixedBaseProjectionIntegration B neg) : HasRelativeFubini H := by
  intro q D hD b n e
  refine ⟨fun F => ⟨projectedRelativeRepresentative H hD F e, relativePositivePushforward_mk H hD F e,
    fun p atPoint => projectedRelativeRepresentative_eq_fiber_integral H hD F e p atPoint⟩,
    fun f => relativePositiveIntegral_pushforward H hD e f,
    fun e' f => relativePositiveIntegral_pushforward_eq H hD e e' f⟩

/-- Theorems 5.40, 5.41 and 5.42 over the base `B`, for one choice of
integration data `U`:

* `U : FixedBaseUnconditionalIntegration B neg`: the integration data of
  Section 5 together with the dimension statements Lemma 2.26, Lemma 4.2,
  the bound of Definition 5.22, VF-dimension invariance and the filtered
  equivalence of Theorem 5.40, none of them conditional;
* `HasPerDegreePositiveIntegration`: Theorem 5.40, the semiring isomorphism
  `∫₊ : K₊ VF_* ≅ K₊ RV[*]/isp` inverse to the lift, and in every degree `k`
  the isomorphism `K₊ VF[k] ≅ K₊ RV[≤ k]/isp` with
  `∫₊ [A] = [U]/isp ↔ [A] = [𝕃 U]`, where `isp` on objects is Definition 5.31;
* `HasEulerIntegration`: Theorem 5.41, the ring isomorphism
  `∫^G : ggk VF_* ≅ ggk RV[*]/(1_K + [P]) ≅ ℤ^{(2)}[X]` induced by `∫₊` and
  the two Euler maps `∫^R_g`, `∫^R_b`, the only ring homomorphisms to `ℤ`;
* `HasFieldEulerComparison`: `ggk VF_* ≅ ℤ × ℤ` and every ring homomorphism
  to `ℤ` is one of the two projections;
* `HasRelativeFubini`: Theorem 5.42. -/
@[expose] def HasGeneralizedEulerIntegration (B : SortedSubstructure M₀)
    (neg : rv O (-1) ∈ B.carrier .rv) : Prop :=
  ∃ U : FixedBaseUnconditionalIntegration B neg,
    HasPerDegreePositiveIntegration U.integration.original ∧
    HasEulerIntegration U.integration.original ∧
    HasFieldEulerComparison B ∧
    HasRelativeFubini U.integration

end Package

section Canonical

variable {L : Language.{z,z}} {E : Type z} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type z}

set_option linter.style.haveILetI false in
/-- The literature results of `CanonicalIntegrationGeometry` other than
Holly normal form (Remark 2.38): definability of the induced residue
structure, nowhere density of residue sets with empty interior,
RV-cell decomposition, and smooth partitions of unary definable
functions. Holly normal form follows from van den Dries (1997),
Proposition 7.6, by `canonicalIntegrationGeometry_of_holly`. -/
@[expose] def CanonicalIntegrationGeometryWithoutHolly (d : CanonicalQEModel T Tv terms graph K) :
    Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  let M := d.structureOn
  HasInducedResidueDefinability d.ring M ∧
  (∀ n (A : Set (Fin n → Residue d.ring)), (Set.univ : Set (Residue d.ring)).Definable L A →
    interior A = ∅ → IsNowhereDense A) ∧
  HasAmbientRVCellDecomposition M ∧
  (∀ (B : SortedSubstructure M) (g : K → K),
    (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g)

set_option linter.style.haveILetI false in
/-- The conclusion of the headline theorem for a canonical model `d` and
a base `base` of `d`. There are a canonical model `c` of TCVF and an
embedding `e : d → c` such that

* `e` is elementary;
* `c` is `κ`-saturated, as a `T`-convex valued field, for some `κ`
  larger than `ℵ₀`, the language and the base;
* the ordinary dimension theory of `c` holds: the ordered-sort
  projection-rank theorem and the RV projection-dimension laws;
* over the image `B` of the base, which contains `rv(-1)`, and over every
  field-generated base `B⟨p⟩`, Theorems 5.40, 5.41 and 5.42 hold
  (`HasGeneralizedEulerIntegration`). -/
@[expose] def GeneralizedEulerConclusion (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    SortedSubstructure d.structureOn → Prop := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base
  exact ∃ (A : Type z) (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF ∧
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    letI := Preorder.topology A
    letI : OrderTopology A := ⟨rfl⟩
    ∃ e : SortedEmbedding d.structureOn c.structureOn,
      (∀ {Q : TCsort → Type z} (φ : SortedFormula L E Q) (v : ∀ s, Q s → CanonicalSort d.ring s),
        φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
      (∃ κ : Cardinal.{z}, ℵ₀ < κ ∧ #(Σ i, L.Functions i) < κ ∧
        #(TaggedVar (fun s => (base.carrier s : Type z))) < κ ∧
        (letI := convexStructure c.ring L; SaturatedExtension.IsSat (L := convexLanguage L) A κ)) ∧
      HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) ∧
      (letI := rvOrderTopology c.ring c.convex; OrdinaryRVProjectionLaws c.structureOn) ∧
      let B := (e.comp base.inclusion).rangeSubstructure
      ∃ neg : rv c.ring (-1) ∈ B.carrier .rv,
        HasGeneralizedEulerIntegration B neg ∧
        ∀ n (p : fieldAssignment n (CanonicalSort c.ring)),
          HasGeneralizedEulerIntegration (relativeBase B p) (relativeBase_neg B neg p)

set_option linter.style.haveILetI false in
/-- **Theorems 5.40, 5.41 and 5.42 for a canonical model of TCVF.**

Let `d` be a canonical model satisfying TCVF and `base` a substructure of
`d` that is VF-generated and contains an element of nontrivial value
(Hypothesis 5.11, with the standing assumption that `Γ(S)` is nontrivial).
Then `GeneralizedEulerConclusion d base` holds: in a saturated canonical
elementary extension `c` of `d`, over the image `B` of `base` and over
every field-generated base `B⟨p⟩`, there are the integration data of
Section 5 with

* Theorem 5.40: `∫₊ : K₊ VF_* ≅ K₊ RV[*]/isp`, inverse to the lift, and in
  each degree `K₊ VF[k] ≅ K₊ RV[≤ k]/isp` with
  `∫₊ [A] = [U]/isp ↔ [A] = [𝕃 U]` (`HasPerDegreePositiveIntegration`),
  together with Lemma 2.26, Lemma 4.2 and the bound of Definition 5.22
  (`FixedBaseUnconditionalIntegration`);
* Theorem 5.41: `∫^G : ggk VF_* ≅ ℤ^{(2)}[X]` through `E_Γ`, and the two
  Euler maps `∫^R_g`, `∫^R_b`, the only ring homomorphisms to `ℤ`
  (`HasEulerIntegration`, `HasFieldEulerComparison`); the computation of
  `ℤ^{(2)}[X] ≅ ℤ × ℤ` in the proof is `TwoPointEulerFacts`;
* Theorem 5.42: relative Fubini (`HasRelativeFubini`).

The hypotheses are literature inputs: those of
`canonical_fixed_base_integration_and_euler`, with `geometry` replaced by
`geometry'` (its four conjuncts other than Holly normal form) and
van den Dries (1997), Proposition 7.6, with `euler` replaced by `euler'`
(the conjuncts of `CanonicalEulerGeometry` other than the ordered value
module) and `hmono` (power functions with positive exponent are strictly
increasing in models of `T`, van den Dries), and the three results of
Macpherson–Marker–Steinhorn used for the ordinary dimension theory.

The proof is that of `canonical_fixed_base_integration_and_euler_unconditional`,
keeping the saturation of the extension, followed by the per-base
results `perDegreePositiveIntegration`, `canonical_graded_euler_isomorphism`
and `relativePositiveIntegral_pushforward_eq` for the same integration data.
The ordered value module needed there is
`CanonicalQEModel.unsignedValueModule_isStrictOrderedModule`. -/
theorem generalized_euler_main_canonical {generators : ℕ → Type z}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type z) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T)
    (presentation : ContinuousFieldPresentation.{z,z,z,z} T terms generators)
    (pair : ∀ (A : Type z) (V : (convexLanguage L).Structure A),
      letI := V; A ⊨ Tv → Nonempty (ProperTConvexPair T terms A V))
    (residueModel : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T → ∃ g : NamedFieldPowers A graph,
        ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{z,z,z} T)
    (wilkie : OneGeneratorWilkieBounds.{z,z,z,z} hQE terms graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (tyne : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry' : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{z,z,z} T terms)
    (euler' : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (hmono : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
      ∀ (g : NamedFieldPowers A graph) (e : E), 0 < e → StrictMono (g.pow e))
    (mms44 : MMSFiniteUnionDimension.{z}) (mms47 : MMSBijectionDimension.{z})
    (mms412 : MMSRankDimension.{z}) :
    TwoPointEulerFacts ∧
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (base : SortedSubstructure d.structureOn), base.structureOn.IsVFGenerated →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      GeneralizedEulerConclusion d base := by
  refine ⟨twoPointEulerFacts, ?_⟩
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro base gen nontrivial
  classical
  -- Holly normal form (Remark 2.38) from van den Dries (1997), Proposition 7.6
  have geometry {A : Type z} (c : CanonicalQEModel T Tv terms graph A) (hc : c.satisfiesTCVF) :
      CanonicalIntegrationGeometry c := by
    obtain ⟨induced, residueTame, ambientCells, calculus⟩ := geometry' c hc
    exact canonicalIntegrationGeometry_of_holly c hc presentation residueModel powers tyne
      vanDenDries induced residueTame ambientCells calculus
  -- the ordered value module (§2.2) from the monotonicity of positive powers
  have euler {A : Type z} (c : CanonicalQEModel T Tv terms graph A) (hc : c.satisfiesTCVF) :
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base :=
    fun base => (euler' c hc base).canonicalEulerGeometry hmono
  -- a saturated canonical elementary extension
  let μ := max (max ℵ₀ (#(Σ i, L.Functions i))) (#(TaggedVar (fun s => (base.carrier s : Type z))))
  have hμ : ℵ₀ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have hL : #(Σ i, L.Functions i) ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hS : #(TaggedVar (fun s => (base.carrier s : Type z))) ≤ μ := le_max_right _ _
  obtain ⟨A, c, e, hc, _, hSat, elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology A
  letI : OrderTopology A := ⟨rfl⟩
  letI := convexStructure c.ring L
  -- the image of the base satisfies Hypothesis 5.11 and is small
  let B := (e.comp base.inclusion).rangeSubstructure
  have bsmall : #(TaggedVar (fun s => (B.carrier s : Type z))) ≤ μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight (fun s =>
      (Equiv.ofInjective _ ((e.comp base.inclusion).toEmbedding s).injective).symm))).le.trans hS
  have bgen := (e.comp base.inclusion).rangeSubstructure_isVFGenerated gen
  have bnontriv : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1 := by
    obtain ⟨t, ht, hval⟩ := nontrivial
    have mem : e.toEmbedding .rv t.val ∈ B.carrier .rv := by
      refine ⟨t, ?_⟩
      change e.toEmbedding .rv (base.inclusion.toEmbedding .rv t) = _
      rw [SortedSubstructure.inclusion_apply]
    refine ⟨⟨e.toEmbedding .rv t.val, mem⟩, ?_, ?_⟩
    · have zero : e.toEmbedding .rv (0 : RV0 d.ring) = 0 := e.map_fun .rvZero (fun j => j.elim0)
      exact fun eq => ht ((e.toEmbedding .rv).injective (eq.trans zero.symm))
    · let args : SortedArgs (CanonicalSort d.ring) [.rv] := Fin.cases t.val (fun k => k.elim0)
      have preserve := e.map_rel .residueNonzero args
      change (unsignedValue c.ring (e.toEmbedding .rv t.val) = 1) ↔
        (unsignedValue d.ring t.val = 1) at preserve
      exact fun h => hval (preserve.mp h)
  have sat : ∀ Names : Type z, #Names ≤ μ →
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) A Names :=
    fun Names hNames => hSat.realizesFieldTypes (hNames.trans_lt (Order.lt_succ μ))
  -- integration over `B` and over every field-generated base `B⟨p⟩`
  obtain ⟨induced, residueTame, ambientCells, holly, calculus⟩ := geometry c hc
  obtain ⟨neg, ⟨original⟩, generated⟩ := canonical_fixed_base_integration_of_saturation c hc hQE hQEv
    U axioms hOM presentation pair residueModel powers pullback wilkie exchange tyne only hμ hL sat
    induced residueTame ambientCells holly calculus B bsmall bgen bnontriv
  -- the ordinary dimension theory of `c`, from Macpherson–Marker–Steinhorn
  letI := c.models
  obtain ⟨R, repVF, repRV, models⟩ := c.realizes_interpretedTheory hc presentation
  have nd : c.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder c.ring c.convex
    letI := Preorder.topology (Residue c.ring)
    exact hc.1.nontrivial
  have weak := canonical_weak_of_holly c holly
  have closureExchange := termClosure_exchange hQE terms.zero (exchange A)
  let Tc := interpretedValuedTheory (presentation.interpretation graph) terms.minusOne Tv
  have hQEs {W : TCsort → Type z} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have sortedQE {W : TCsort → Type z} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ v, ψ.realize c.structureOn v ↔ φ.realize c.structureOn v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort c.ring, c.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm
  have residue := c.residueRestrictions_of_sections hQE hc pullback
  have adjunction : c.hasAdjunctionInputs c :=
    c.adjunctionInputs_of_residue_sections c hQE hc hc pullback wilkie exchange
  have detect : ∀ (D : L.Substructure A) (a : A),
      (∃ y ∈ adjoinFieldRepresentative D a, rv c.ring y ∉ rv c.ring '' (D : Set A)) →
      ∃ b : D, rv c.ring (a - b.val) ∉ rv c.ring '' (D : Set A) :=
    detects_new_RV_of_tyne terms c.orderedTerms c.ring (tyne c hc)
  have dclSub := canonical_convex_dcl_subset_closure c adjunction hOM hQE sortedQE hμ hL residue
    nd sat detect closureExchange R
  have hκ : ℵ₀ ≤ Order.succ μ := hμ.trans (Order.le_succ μ)
  have rank : HasVFProjectionRankBySingletons (L := L) (hO := c.convex) (power := c.rvPowers.pow) :=
    hasVFProjectionRankBySingletons_of_mms mms44 mms412 R repVF repRV terms c.orderedTerms hSat hκ nd
      weak closureExchange dclSub
  have laws : letI := rvOrderTopology c.ring c.convex; OrdinaryRVProjectionLaws c.structureOn :=
    ordinaryRVProjectionLaws_of_mms R repRV terms c.orderedTerms hSat
      (lt_of_lt_of_le Cardinal.aleph0_pos hκ) weak mms44 mms47
  -- Theorems 5.40, 5.41 and 5.42 for one choice of integration data
  have package (b : SortedSubstructure c.structureOn) (negative : rv c.ring (-1) ∈ b.carrier .rv)
      (I : FixedBaseUnconditionalIntegration b negative) : HasGeneralizedEulerIntegration b negative := by
    obtain ⟨ordered, semi, ⟨value, valueRay⟩, chi, residueRay, ⟨classify⟩⟩ := euler c hc b
    exact ⟨I, perDegreePositiveIntegration I.integration.original I.dimensionInvariant,
      hasEulerIntegration_of I.integration.original
        (canonical_graded_euler_isomorphism c hc hQE only powers b negative I.integration ordered @semi
          value valueRay chi residueRay classify),
      canonical_euler_characters c hc hQE only powers b negative I.integration ordered @semi value
        valueRay chi residueRay classify,
      hasRelativeFubini I.integration⟩
  have saturated : ∃ κ : Cardinal.{z}, ℵ₀ < κ ∧ #(Σ i, L.Functions i) < κ ∧
      #(TaggedVar (fun s => (base.carrier s : Type z))) < κ ∧
      SaturatedExtension.IsSat (L := convexLanguage L) A κ :=
    ⟨Order.succ μ, hμ.trans_lt (Order.lt_succ μ), hL.trans_lt (Order.lt_succ μ),
      hS.trans_lt (Order.lt_succ μ), hSat⟩
  unfold GeneralizedEulerConclusion
  refine ⟨A, c, hc, e, (fun φ v => (elem φ v).symm), saturated, rank, laws, neg,
    package _ neg (original.toUnconditional rank laws), fun n p => ?_⟩
  obtain ⟨H⟩ := generated n p
  exact package _ _ (H.toUnconditional rank laws)

end Canonical

section Model

variable {L : Language.{z,z}} {E : Type z} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- **The main theorem: Theorems 5.40, 5.41 and 5.42 for a model of TCVF.**

`M` is an arbitrary two-sorted structure in the language `L_T^RV` whose
field sort is an ordered field with an `L_T`-structure and whose RV sort
is an ordered commutative group with zero, and `h` says that `M`, with
the valuation ring `O`, satisfies the axioms (Ax. 1)–(Ax. 10) of TCVF
(Definition 2.7). `S` is a substructure of `M` satisfying Hypothesis 5.11:
it is VF-generated, and it contains an element `t` of RV with `t ≠ 0` and
`t ∉ K^×`, i.e. of nontrivial value.

Conclusion (besides `TwoPointEulerFacts`, the computation
`ℤ^{(2)}[X] ≅ ℤ × ℤ` in the proof of Theorem 5.41):

* Proposition 2.13: `M` is isomorphic to the canonical expansion `d` of its
  own `T`-convex valued field `(VF, O)`, which satisfies TCVF, by an
  isomorphism `i` that is the identity on `VF` and sends `rv(x)` to the
  class of `x`;
* `GeneralizedEulerConclusion d (i S)`: for the image `i S` of `S`, there is a
  saturated canonical elementary extension `c` of `d` in which, over the
  image `B` of `S` and over every field-generated base `B⟨p⟩`, Theorems 5.40
  (in total and in each degree), 5.41 and 5.42 hold, together with
  Lemma 2.26, Lemma 4.2 and the bound of Definition 5.22.

The hypotheses are the literature inputs of
`generalized_euler_main_canonical`, and `pairModels`: every `T`-convex
pair is a model of `T_convex` (used to identify `M` with `d`). -/
theorem generalized_euler_main {generators : ℕ → Type z}
    {X : TCsort → Type z} {M : SortedStructure L E X}
    [Field (X .vf)] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)] [L.Structure (X .vf)]
    [CommGroupWithZero (X .rv)] [LinearOrder (X .rv)] {O : ValuationSubring (X .vf)}
    (h : TCVFAxioms T terms graph M O)
    (S : SortedSubstructure M) (gen : S.structureOn.IsVFGenerated)
    (nontrivial : ∃ t : S.carrier .rv, t.val ≠ 0 ∧ ¬M.IsResidueUnit t.val)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (A : Type z) [(convexLanguage L).Structure A],
      A ⊨ Tv ↔ A ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T)
    (presentation : ContinuousFieldPresentation.{z,z,z,z} T terms generators)
    (pair : ∀ (A : Type z) (V : (convexLanguage L).Structure A),
      letI := V; A ⊨ Tv → Nonempty (ProperTConvexPair T terms A V))
    (residueModel : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T → ∃ g : NamedFieldPowers A graph,
        ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{z,z,z} T)
    (wilkie : OneGeneratorWilkieBounds.{z,z,z,z} hQE terms graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (tyne : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry' : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A),
      c.satisfiesTCVF → CanonicalIntegrationGeometryWithoutHolly c)
    (vanDenDries : VanDenDries1997Proposition76.{z,z,z} T terms)
    (euler' : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (hmono : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
      ∀ (g : NamedFieldPowers A graph) (e : E), 0 < e → StrictMono (g.pow e))
    (mms44 : MMSFiniteUnionDimension.{z}) (mms47 : MMSBijectionDimension.{z})
    (mms412 : MMSRankDimension.{z})
    (pairModels : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
      (letI := Preorder.topology A; IsTConvex L O) → O.valuation.IsNontrivial →
      (letI := convexStructure O L; A ⊨ Tv)) :
    TwoPointEulerFacts ∧
    ∃ d : CanonicalQEModel T Tv terms graph (X .vf), d.satisfiesTCVF ∧
      d.field = ‹Field (X .vf)› ∧ d.order = ‹LinearOrder (X .vf)› ∧
      d.languageStructure = ‹L.Structure (X .vf)› ∧
      (letI := d.field; ∀ x : X .vf, x ∈ d.ring ↔ x ∈ O) ∧
      ∃ i : SortedIsomorphism M d.structureOn,
        (∀ x, i.toEmbedding .vf x = x) ∧
        (∀ x, i.toEmbedding .rv (M.rvMap x) = (letI := d.field; rv d.ring x)) ∧
        GeneralizedEulerConclusion d (i.toSortedEmbedding.comp S.inclusion).rangeSubstructure := by
  obtain ⟨d, hd, hfield, horder, hlang, hring, i, hvf, hrv⟩ :=
    h.exists_canonicalQEModel presentation only residueModel powers pairModels
  obtain ⟨facts, main⟩ := generalized_euler_main_canonical d hd hQE hQEv U axioms hOM presentation
    pair residueModel powers pullback wilkie exchange tyne only geometry' vanDenDries euler'
    hmono mms44 mms47 mms412
  refine ⟨facts, d, hd, hfield, horder, hlang, hring, i, hvf, hrv, main _ ?_ ?_⟩
  · exact (i.toSortedEmbedding.comp S.inclusion).rangeSubstructure_isVFGenerated gen
  · obtain ⟨t, ht, hunit⟩ := nontrivial
    have map := i.map_fun .rvZero (fun j => j.elim0)
    rw [h.funMap_rvZero] at map
    letI := d.field
    have mem : i.toEmbedding .rv t.val ∈
        (i.toSortedEmbedding.comp S.inclusion).rangeSubstructure.carrier .rv := by
      refine ⟨t, ?_⟩
      change i.toEmbedding .rv (S.inclusion.toEmbedding .rv t) = _
      rw [SortedSubstructure.inclusion_apply]
    refine ⟨⟨i.toEmbedding .rv t.val, mem⟩, ?_, ?_⟩
    · have zero : i.toEmbedding .rv 0 = 0 := map
      exact fun eq => ht ((i.toEmbedding .rv).injective (eq.trans zero.symm))
    · have preserve := i.map_rel .residueNonzero (oneRV t.val)
      change (unsignedValue d.ring (i.toEmbedding .rv t.val) = 1) ↔ M.IsResidueUnit t.val at preserve
      exact fun eq => hunit (preserve.mp eq)

end Model

end GeneralizedEuler.Section5
