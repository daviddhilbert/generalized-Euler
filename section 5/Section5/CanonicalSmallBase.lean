module

public import Section5.SmallBaseRVInputs
public import Section5.CanonicalSaturatedIntegration

/-! Section 4 over the original small base. A canonical model is replaced
by a saturated elementary extension, and the image of an arbitrary base
with a nontrivial value is used. VF-generation (Hypothesis 5.11) is not
assumed. RV witnesses come from the RV-preserving VF-generated enlargement
of Remark 2.27 and Corollary 2.17, and RV saturation from the field
saturation of the ambient model. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
open GeneralizedEuler.Section4 GeneralizedEuler.Section4.ValueObject
open scoped TensorProduct

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

local instance canonicalSmallBaseAdditiveStructure {O' : Type u} [CommGroup O'] {JG : Language}
    [JG.Structure O'] :
    JG.Structure (Additive O') := inferInstanceAs (JG.Structure O')

set_option linter.style.haveILetI false in
/-- In a canonical model that is saturated over a cardinal `μ`, every base
of size at most `μ` with a nontrivial value carries the Section 4 RV
data, and so does every base generated over it by finitely many RV
points. No VF-generation is assumed. -/
theorem canonical_small_base_rv_inputs_of_saturation [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ neg : rv d.ring (-1) ∈ S.carrier .rv, FixedBaseRVInputs S neg ∧
        ∀ m (y : Fin m → RV0 d.ring) k,
          RealizesFinitelySatisfiableTypes d.structureOn
            (WithBase (d.structureOn.termGenerated
              (namedTuple S (rvTermAssignment (Z := CanonicalSort d.ring) y))).carrier (RVVariables (Fin k)))
            (BaseAssignments (d.structureOn.termGenerated
              (namedTuple S (rvTermAssignment (Z := CanonicalSort d.ring) y))).carrier (RVVariables (Fin k))) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  classical
  intro sat S hS val
  let M := d.structureOn
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have proper := models_interpretedValuedTheory_of_universal_and_proper d.ring d.convex d.rvPowers.pow
    terms d.orderedTerms terms.minusOne d.orderedTerms.realize_minusOne I Tv U hQEv axioms models
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have neg : rv d.ring (-1) ∈ S.carrier .rv := by
    let D := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    have mem : (-1 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure terms d.orderedTerms D _).mp (neg_mem (one_mem _))
    rw [← canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow (L := L)]
    exact S.rvMap_mem mem
  letI : Residue d.ring ⊨ T := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.residueModel
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have sortedQE {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort d.ring, M, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm
  -- Remark 2.27: a VF-generated enlargement with the same RV sort.
  obtain ⟨B', sub, same, gen⟩ := d.exists_vfGenerated_extension hQE hOM adjunction S
  have val' : ∃ t : B'.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1 := by
    obtain ⟨t, ht, hv⟩ := val
    exact ⟨⟨t.val, sub .rv t.property⟩, ht, hv⟩
  -- Corollary 2.17: the enlargement is elementary.
  have elementary {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B'.carrier s) :
      φ.realize B'.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val) :=
    (canonical_elementary_field_bases d hQE Tc hQEs models nd residue proper B' gen val').1 φ v
  have rvPoint {k} (D : Set (Fin k → RV0 d.ring)) (defD : isRVSet M S D) (ne : D.Nonempty) :
      ∃ t ∈ D, ∀ j, t j ∈ S.carrier .rv :=
    rv_base_witness M S B' sub same.le (fun φ v => elementary φ v) defD ne
  refine ⟨neg, ⟨fun k => realizes_fixed_base_types_of_field_saturation R hμ sat S.carrier hS
    (RVVariables (Fin k)), @rvPoint, fun φ => sortedQE φ⟩, ?_⟩
  intro m y k
  letI := finite_tagged_variables (RVVariables (Fin m))
  exact realizes_generated_base_types_of_field_saturation R hμ sat S hS
    (rvTermAssignment (Z := CanonicalSort d.ring) y) (RVVariables (Fin k))

set_option linter.style.haveILetI false in
/-- The base of Section 4. An arbitrary base with a nontrivial value in a
canonical model is carried into a saturated canonical elementary
extension, where its image carries the Section 4 RV data. No
VF-generation is assumed. The same holds for the bases generated over the
image by finitely many RV points. -/
theorem canonical_small_base_rv_inputs [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let B := (e.comp S.inclusion).rangeSubstructure
          (∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1) ∧
          ∃ neg : rv c.ring (-1) ∈ B.carrier .rv, FixedBaseRVInputs B neg ∧
            ∀ m (y : Fin m → RV0 c.ring) k,
              RealizesFinitelySatisfiableTypes c.structureOn
                (WithBase (c.structureOn.termGenerated
                  (namedTuple B (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))
                (BaseAssignments (c.structureOn.termGenerated
                  (namedTuple B (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k))) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S nontrivial
  classical
  let μ := max ℵ₀ (#(TaggedVar (fun s => (S.carrier s : Type u))))
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  have hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ := le_max_right _ _
  obtain ⟨N,c,e,hc,_,hSat,elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := convexStructure c.ring L
  let B := (e.comp S.inclusion).rangeSubstructure
  have bsmall : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight (fun s =>
      (Equiv.ofInjective _ ((e.comp S.inclusion).toEmbedding s).injective).symm))).le.trans hS
  have bnontriv : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1 := by
    obtain ⟨t, ht, hval⟩ := nontrivial
    have mem : e.toEmbedding .rv t.val ∈ B.carrier .rv := by
      refine ⟨t, ?_⟩
      change e.toEmbedding .rv (S.inclusion.toEmbedding .rv t) = _
      rw [SortedSubstructure.inclusion_apply]
    refine ⟨⟨e.toEmbedding .rv t.val, mem⟩, ?_, ?_⟩
    · have zero : e.toEmbedding .rv (0 : RV0 d.ring) = 0 := e.map_fun .rvZero (fun j => j.elim0)
      exact fun eq => ht ((e.toEmbedding .rv).injective (eq.trans zero.symm))
    · let args : SortedArgs (CanonicalSort d.ring) [.rv] := Fin.cases t.val (fun k => k.elim0)
      have preserve := e.map_rel .residueNonzero args
      change (unsignedValue c.ring (e.toEmbedding .rv t.val) = 1) ↔
        (unsignedValue d.ring t.val = 1) at preserve
      exact fun h => hval (preserve.mp h)
  have sat : ∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) N Names :=
    fun Names hNames => hSat.realizesFieldTypes (hNames.trans_lt (Order.lt_succ μ))
  obtain ⟨neg, H, gen⟩ := canonical_small_base_rv_inputs_of_saturation c hc hQE hQEv U axioms hOM
    presentation pair residueModel powers pullback wilkie exchange hμ sat B bsmall bnontriv
  exact ⟨N, c, hc, e, (fun φ v => (elem φ v).symm), bnontriv, neg, H, gen⟩

set_option linter.style.haveILetI false in
private theorem smallBase_powers_continuous (d : CanonicalQEModel T Tv terms graph K)
    (continuousPowers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := Preorder.topology K
    ∀ e, Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := Preorder.topology K
  obtain ⟨g,continuous⟩ := continuousPowers K d.orderedTerms d.models
  intro e
  have eq (x : PositiveField K) : (d.powers.pow e x : K) = g.pow e x := by
    let a : Fin 2 → K := ![x.val, (g.pow e x : K)]
    have h := (d.powers.defines e a).mp ((g.defines e a).mpr (totalFieldPower_positive _ x))
    exact (totalFieldPower_positive _ x).symm.trans h
  rw [funext eq]
  exact continuous e

section Statements

variable [LinearOrder E] [IsStrictOrderedRing E]

set_option linter.style.haveILetI false in
/-- Proposition 4.21 over `base` in a canonical model. The value
parameters are the signed values of the nonzero leading terms of `base`,
in the ordered value language with the canonical powers. The two
well-definedness conditions of the balanced map `D` hold (they are
propositions, so `D` is uniquely determined by the base), `D` is a
bijective semiring homomorphism, and it is graded: it maps the tensor of
residue degree `i` and value degree `j` into RV degree `i + j`. -/
@[expose] def HasCanonicalTensorPresentation (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let A := fixedBaseSignedParameters (S := base) v powers
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ values (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  exact ∃ (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable Jsign D →
        isRVSet N base (sharp N lab D))
      (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable Jsign D →
        A.Definable Jsign C → ∀ e : D ≃ C, A.Definable Jsign {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N base.carrier (sharp N lab D) (sharp N lab C))
      (he : A.Definable Jsign ({1} : Set (Fin 1 → SignedValueGroup O))),
      Function.Bijective (balancedRectangleMap N base lab A defSharp liftIso 1 he) ∧
      letI := (Polynomial.eval₂RingHom (Nat.castRingHom _)
        (residueClass (sharpObject N base lab {1} (defSharp he))
          (sharp_residue N base lab A defSharp {1} (Set.finite_singleton _) he))).toAlgebra
      letI := (Polynomial.eval₂RingHom (Nat.castRingHom _)
        (pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he)).toAlgebra
      ∀ {i j : ℕ} (x : residueDegree (M := N) (S := base) lab i) (y : homogeneousValue (J := Jsign) A j),
        balancedRectangleMap N base lab A defSharp liftIso 1 he (x.val ⊗ₜ[Polynomial ℕ] y.val) ∈
          homogeneousRV N base (i+j)

set_option linter.style.haveILetI false in
/-- Proposition 4.21 over every base of a canonical model that carries the
Section 4 RV data and the semilinear description of its value structure. -/
theorem canonical_tensor_presentation_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg → CanonicalEulerGeometry c base → HasCanonicalTensorPresentation c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O c.convex
  letI := residue_isOrderedRing O c.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hc.1.residueModel
  intro base neg H geometry
  obtain ⟨ordered, semi, -, -⟩ := geometry
  letI := ordered
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have residueTerms := c.residueOrderedTerms hc
  obtain ⟨q,_⟩ := powers (Residue O) residueTerms hc.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v pw c.orderedTerms g P rfl
    (smallBase_powers_continuous c powers) hc.1.matching q residueTerms
  obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hc.1.nontrivial
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ne : t ≠ 1 := fun h => small.ne (congrArg Units.val h)
  letI : Nontrivial (Additive O.ValueGroupˣ) := ⟨⟨Additive.ofMul t,0,ne⟩⟩
  let A := fixedBaseSignedParameters (S := base) v pw
  let J := orderedValueLanguage E
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ
    (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) J
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := J) (H := Jsign)
      (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  let box := fixedBaseValueBoxes v pw p
  have saturation := box.arithmetic.avoidance (fun k => realizes_unsigned_value_types_of_rv_saturation base _ A
    interpret (fixedBaseSharpDefinable v hv pw neg A interpret @semi) k (H.rvSaturation k))
  have affine := signedAffinePartitions_of_semilinearity interpret box.arithmetic @semi saturation
  obtain ⟨liftIso, bij⟩ := H.tensorPresentation v hv pw g.pow P.agrees P.units P.offPositive A interpret @semi
    p affine
  exact ⟨fixedBaseSharpDefinable v hv pw neg A interpret @semi, liftIso,
    fixedBaseSignedUnitDefinable v pw A interpret, bij,
    fun x y => balancedRectangleMap_homogeneous A (fixedBaseSharpDefinable v hv pw neg A interpret @semi) liftIso
      (fixedBaseSignedUnitDefinable v pw A interpret) x y⟩

set_option linter.style.haveILetI false in
/-- Proposition 4.21 over the original small base of Section 4. For an
arbitrary base with a nontrivial value in a canonical model, with no
VF-generation assumption, a saturated canonical elementary extension is
constructed in which the image of the base carries the Section 4 RV data
and the balanced map `D` is a bijective semiring homomorphism. -/
theorem canonical_small_base_tensor_presentation [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    (euler : ∀ {A : Type u} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let B := (e.comp S.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ B.carrier .rv,
            FixedBaseRVInputs B neg ∧ HasCanonicalTensorPresentation c B := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S nontrivial
  obtain ⟨N, c, hc, e, elem, _, neg, H, _⟩ := canonical_small_base_rv_inputs d hd hQE hQEv U axioms hOM
    presentation pair residueModel powers pullback wilkie exchange S nontrivial
  letI := c.field
  exact ⟨N, c, hc, e, elem, neg, H, canonical_tensor_presentation_of_rv_inputs c hc powers _ neg H (euler c hc _)⟩


set_option linter.style.haveILetI false in
/-- Lemma 4.19 over `base` in a canonical model: with the same value
parameters as in `HasCanonicalTensorPresentation`, the balanced map `D`
is defined and surjective. -/
@[expose] def HasCanonicalRectangleSurjectivity (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let A := fixedBaseSignedParameters (S := base) v powers
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ values (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  exact ∃ (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable Jsign D →
        isRVSet N base (sharp N lab D))
      (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable Jsign D →
        A.Definable Jsign C → ∀ e : D ≃ C, A.Definable Jsign {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N base.carrier (sharp N lab D) (sharp N lab C))
      (he : A.Definable Jsign ({1} : Set (Fin 1 → SignedValueGroup O))),
      Function.Surjective (balancedRectangleMap N base lab A defSharp liftIso 1 he)

set_option linter.style.haveILetI false in
omit [LinearOrder E] [IsStrictOrderedRing E] in
/-- The graded positive residue classification of Remark 4.8 over `base`:
for ordinary dimension and Euler characteristic on the residue field over
the residue parameters of `base`, normalized on the positive ray, each
graded piece of the residue semiring is classified by dimension and
Euler characteristic. -/
@[expose] def HasCanonicalPositiveResidueClassification (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  intro base
  exact ∀ (ordinary : OrdinaryResidueClassGeometry.{u} L (fixedBaseResidueParameters c.ring base)),
    (∀ p : (fixedBaseResidueParameters c.ring base).Definable L (residuePositiveRay c.ring c.convex),
      ordinary.measure.weight _ p = ResidueClass.inhabited 1 (-1) (by omega)) →
    ∃ μ : ResidueSemiring c.structureOn base (signedLabel c.ring c.convex) →+* ResidueClass,
      Nonempty (ResidueEulerClassification (M := c.structureOn) (S := base) (signedLabel c.ring c.convex)
        (ResidueClass.eulerHom.comp μ))

set_option linter.style.haveILetI false in
/-- Proposition 4.24 over `base`: a residue Euler map `ordinary`,
normalized by `1` on the residue point and `-1` on the unit line, whose
graded map is an isomorphism onto `ℤ[X]` (these normalizations determine
it as the Euler characteristic of residue objects), and the two
localized Euler maps with the stated range, kernel element and formulas
on homogeneous residue classes. -/
@[expose] def HasCanonicalEulerFormulas (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let A := fixedBaseSignedParameters (S := base) v powers
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ values (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  exact ∃ (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable Jsign D →
        isRVSet N base (sharp N lab D))
      (he : A.Definable Jsign ({1} : Set (Fin 1 → SignedValueGroup O)))
      (ordinary : ResidueSemiring N base lab →+* ℤ),
      ordinary (residueClass (residuePointObject O c.convex P.pow base)
        (residuePoint_finite O c.convex P.pow base lab)) = 1 ∧
      ordinary (residueClass (sharpObject N base lab {1} (defSharp he))
        (sharp_residue N base lab A defSharp {1} (Set.finite_singleton _) he)) = -1 ∧
      Function.Bijective (GradedEuler.residue N base lab ordinary) ∧
      SectionFourEulerFormulas O c.convex P.pow base A defSharp he ordinary

set_option linter.style.haveILetI false in
/-- Question 4.16 and Corollary 4.22a over `base`. The value map
`K₊Γ[*] → K₊RV[*]` is injective, and for a residue object `R` of degree
`i` multiplication by its class is injective on `K₊Γ[k]` exactly when its
residue Euler characteristic is nonzero. The residue Euler map is
normalized as in `HasCanonicalEulerFormulas`. -/
@[expose] def HasCanonicalValueInjectivity (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let A := fixedBaseSignedParameters (S := base) v powers
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ values (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  exact ∃ (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable Jsign D →
        isRVSet N base (sharp N lab D))
      (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable Jsign D →
        A.Definable Jsign C → ∀ e : D ≃ C, A.Definable Jsign {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N base.carrier (sharp N lab D) (sharp N lab C))
      (he : A.Definable Jsign ({1} : Set (Fin 1 → SignedValueGroup O)))
      (ordinary : ResidueSemiring N base lab →+* ℤ),
      ordinary (residueClass (residuePointObject O c.convex P.pow base)
        (residuePoint_finite O c.convex P.pow base lab)) = 1 ∧
      ordinary (residueClass (sharpObject N base lab {1} (defSharp he))
        (sharp_residue N base lab A defSharp {1} (Set.finite_singleton _) he)) = -1 ∧
      Function.Bijective (GradedEuler.residue N base lab ordinary) ∧
      Function.Injective (valueFactorHom N base lab A defSharp liftIso) ∧
      ∀ {i} (R : RVObject N base i) (finite : R.IsResidue N base lab) (k : ℕ),
        Function.Injective (fun x : homogeneousValue (J := Jsign) A k =>
          objectClass N base ⟨i,R⟩ * valueFactorHom N base lab A defSharp liftIso x.val) ↔
          ordinary (residueClass R finite) ≠ 0

set_option linter.style.haveILetI false in
/-- Lemma 4.19 over every base of a canonical model carrying the Section 4
RV data and the semilinear value geometry. -/
theorem canonical_rectangle_surjective_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg → CanonicalEulerGeometry c base →
        HasCanonicalRectangleSurjectivity c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O c.convex
  letI := residue_isOrderedRing O c.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hc.1.residueModel
  intro base neg H geometry
  obtain ⟨ordered, semi, -, -⟩ := geometry
  letI := ordered
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have residueTerms := c.residueOrderedTerms hc
  obtain ⟨q,_⟩ := powers (Residue O) residueTerms hc.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v pw c.orderedTerms g P rfl
    (smallBase_powers_continuous c powers) hc.1.matching q residueTerms
  obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hc.1.nontrivial
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ne : t ≠ 1 := fun h => small.ne (congrArg Units.val h)
  letI : Nontrivial (Additive O.ValueGroupˣ) := ⟨⟨Additive.ofMul t,0,ne⟩⟩
  let A := fixedBaseSignedParameters (S := base) v pw
  let J := orderedValueLanguage E
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ
    (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) J
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := J) (H := Jsign)
      (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  let box := fixedBaseValueBoxes v pw p
  have saturation := box.arithmetic.avoidance (fun k => realizes_unsigned_value_types_of_rv_saturation base _ A
    interpret (fixedBaseSharpDefinable v hv pw neg A interpret @semi) k (H.rvSaturation k))
  have affine := signedAffinePartitions_of_semilinearity interpret box.arithmetic @semi saturation
  obtain ⟨liftIso, _⟩ := H.tensorPresentation v hv pw g.pow P.agrees P.units P.offPositive A interpret @semi
    p affine
  exact ⟨fixedBaseSharpDefinable v hv pw neg A interpret @semi, liftIso,
    fixedBaseSignedUnitDefinable v pw A interpret,
    H.rectangleSurjective v hv pw g.pow P.agrees P.units P.offPositive A interpret @semi p liftIso⟩

set_option linter.style.haveILetI false in
omit [LinearOrder E] [IsStrictOrderedRing E] in
/-- Remark 4.8 (graded positive residue classification) over every base
of a canonical model carrying the Section 4 RV data. -/
theorem canonical_positive_residue_classification_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF) (qe : EliminatesQuantifiers T)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg → HasCanonicalPositiveResidueClassification c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O c.convex
  letI := residue_isOrderedRing O c.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hc.1.residueModel
  intro base neg H ordinary ray
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have residueTerms := c.residueOrderedTerms hc
  obtain ⟨q,_⟩ := powers (Residue O) residueTerms hc.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v pw c.orderedTerms g P rfl
    (smallBase_powers_continuous c powers) hc.1.matching q residueTerms
  exact ⟨H.residuePositiveMeasure v hv pw g.pow P.agrees P.units P.offPositive ordinary p,
    ⟨H.positiveResidueClassification v hv pw g.pow P.agrees P.units P.offPositive qe only ordinary
      residueTerms ray p⟩⟩

set_option linter.style.haveILetI false in
/-- Proposition 4.24 over every base of a canonical model carrying the
Section 4 RV data and the ordinary Euler geometry of its two induced
structures. -/
theorem canonical_euler_formulas_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF) (qe : EliminatesQuantifiers T)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg → CanonicalEulerGeometry c base → HasCanonicalEulerFormulas c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O c.convex
  letI := residue_isOrderedRing O c.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hc.1.residueModel
  intro base neg H geometry
  obtain ⟨ordered, semi, ⟨euler, valueRay⟩, chi, residueRay, ⟨classify⟩⟩ := geometry
  letI := ordered
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have residueTerms := c.residueOrderedTerms hc
  obtain ⟨q,_⟩ := powers (Residue O) residueTerms hc.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v pw c.orderedTerms g P rfl
    (smallBase_powers_continuous c powers) hc.1.matching q residueTerms
  obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hc.1.nontrivial
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ne : t ≠ 1 := fun h => small.ne (congrArg Units.val h)
  letI : Nontrivial (Additive O.ValueGroupˣ) := ⟨⟨Additive.ofMul t,0,ne⟩⟩
  let A := fixedBaseSignedParameters (S := base) v pw
  let J := orderedValueLanguage E
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ
    (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) J
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := J) (H := Jsign)
      (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  have bij := H.residueEulerMeasure_coordinates v hv pw g.pow P.agrees P.units P.offPositive qe only chi
    classify residueTerms p
  exact ⟨fixedBaseSharpDefinable v hv pw neg A interpret @semi, fixedBaseSignedUnitDefinable v pw A interpret,
    H.residueEulerMeasure v hv pw g.pow P.agrees P.units P.offPositive p chi,
    H.residueEulerMeasure_point v hv pw g.pow P.agrees P.units P.offPositive p chi,
    H.residueEulerMeasure_unitLine v hv pw A interpret @semi g.pow P.agrees P.units P.offPositive p chi
      residueRay, bij,
    H.eulerFormulasOfOrdinaryGeometry v hv pw A interpret @semi g.pow P.agrees P.units P.offPositive p chi
      euler valueRay residueRay bij⟩


set_option linter.style.haveILetI false in
/-- Unary saturation of the ordered value space over the values of a base
enlarged by finitely many values. The base is enlarged by positive
leading terms of those values. RV saturation over the enlarged base
realizes the pulled-back types, and its value geometry supplies the
signed lifts. -/
theorem canonical_unary_value_saturation (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    let O := c.ring
    let g := c.powers
    let P := c.rvPowers
    letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
    let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
    ∀ (base : SortedSubstructure c.structureOn), rv O (-1) ∈ base.carrier .rv →
      (∀ m (y : Fin m → RV0 O) k,
        RealizesFinitelySatisfiableTypes c.structureOn
          (WithBase (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort O) y))).carrier (RVVariables (Fin k)))
          (BaseAssignments (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort O) y))).carrier (RVVariables (Fin k)))) →
      (∀ b : SortedSubstructure c.structureOn, CanonicalEulerGeometry c b) →
      ∀ fs : Finset (Additive O.ValueGroupˣ),
        UnaryValueSaturation (orderedValueLanguage E)
          (↑(fixedBaseValueSubmodule O base v powers ⊔ Submodule.span E (fs : Set (Additive O.ValueGroupˣ))) :
            Set (Additive O.ValueGroupˣ)) := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  dsimp only
  intro base neg satGen geometry fs
  classical
  choose t ht using fun γ : Additive O.ValueGroupˣ => positiveValueMap_surjective O γ.toMul
  let y : Fin fs.card → RV0 O := fun i => positiveRVToRV0 O (t (fs.equivFin.symm i).val)
  let p := namedTuple base (rvTermAssignment (Z := CanonicalSort O) y)
  let Tb := c.structureOn.termGenerated p
  have sub (s : TCsort) : base.carrier s ⊆ Tb.carrier s := fun a ha =>
    (c.structureOn.termGeneratedAssignment p s (.inl ⟨a, ha⟩)).property
  have negT : rv O (-1) ∈ Tb.carrier .rv := sub .rv neg
  obtain ⟨ordered, semi, -, -⟩ := geometry Tb
  letI := ordered
  have le : fixedBaseValueSubmodule O base v pw ⊔ Submodule.span E (fs : Set (Additive O.ValueGroupˣ)) ≤
      fixedBaseValueSubmodule O Tb v pw := by
    apply sup_le
    · exact Submodule.map_mono (fun x hx => sub .rv hx)
    · rw [Submodule.span_le]
      intro f hf
      have mem : positiveRVToRV0 O (t f) ∈ Tb.carrier .rv := by
        have e : y (fs.equivFin ⟨f, hf⟩) = positiveRVToRV0 O (t f) := by simp [y]
        rw [← e]
        exact (c.structureOn.termGeneratedAssignment p .rv (.inr (fs.equivFin ⟨f, hf⟩))).property
      exact ⟨Additive.ofMul (t f), mem, (hv _).trans (congrArg Additive.ofMul (ht f))⟩
  let A := fixedBaseSignedParameters (S := Tb) v pw
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ
    (fixedBaseValueSubmodule O Tb v pw : Set (Additive O.ValueGroupˣ)) (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := orderedValueLanguage E) (H := Jsign)
      (fixedBaseValueSubmodule O Tb v pw : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  exact unaryValueSaturation_of_types le
    (realizes_unsigned_value_types_of_rv_saturation Tb _ A interpret
      (fixedBaseSharpDefinable v hv pw negT A interpret @semi) 1 (satGen _ y 1))

set_option linter.style.haveILetI false in
/-- Question 4.16 and Corollary 4.22a over every base of a canonical model
carrying the Section 4 RV data and a nontrivial value, with RV saturation
over its finite RV enlargements and the ordinary Euler geometry of the
induced structures. -/
theorem canonical_value_injectivity_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF) (qe : EliminatesQuantifiers T)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1) →
      (∀ m (y : Fin m → RV0 c.ring) k,
        RealizesFinitelySatisfiableTypes c.structureOn
          (WithBase (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))
          (BaseAssignments (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))) →
      (∀ b : SortedSubstructure c.structureOn, CanonicalEulerGeometry c b) →
      HasCanonicalValueInjectivity c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O c.convex
  letI := residue_isOrderedRing O c.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hc.1.residueModel
  intro base neg H val satGen geometry
  have satUnary := canonical_unary_value_saturation c base neg satGen geometry
  obtain ⟨ordered, semi, ⟨euler, valueRay⟩, chi, residueRay, ⟨classify⟩⟩ := geometry base
  letI := ordered
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have residueTerms := c.residueOrderedTerms hc
  obtain ⟨q,_⟩ := powers (Residue O) residueTerms hc.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v pw c.orderedTerms g P rfl
    (smallBase_powers_continuous c powers) hc.1.matching q residueTerms
  obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hc.1.nontrivial
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ne : t ≠ 1 := fun h => small.ne (congrArg Units.val h)
  letI : Nontrivial (Additive O.ValueGroupˣ) := ⟨⟨Additive.ofMul t,0,ne⟩⟩
  let Gb := fixedBaseValueSubmodule O base v pw
  let A := fixedBaseSignedParameters (S := base) v pw
  let J := orderedValueLanguage E
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ (Gb : Set (Additive O.ValueGroupˣ)) J
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := J) (H := Jsign) (Gb : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  -- A positive value of the base.
  obtain ⟨t0, ht0, hval⟩ := val
  let a := Additive.ofMul (RVValueSection.valueCoordinate t0.val)
  have aG : a ∈ Gb := valueCoordinate_mem_fixedBaseValueSubmodule O base v hv pw neg t0
  have a0 : a ≠ 0 := by
    intro h
    apply hval
    have h1 : RVValueSection.valueCoordinate t0.val = 1 := h
    rw [← RVValueSection.coe_valueCoordinate ht0, h1, Units.val_one]
  have positive : 0 < |a| := abs_pos.mpr a0
  have oldStep : |a| ∈ Gb := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact aG
    · exact Gb.neg_mem aG
  let ordinary := H.residueEulerMeasure v hv pw g.pow P.agrees P.units P.offPositive p chi
  have zeroDouble {i} (R : RVObject c.structureOn base i) (h : R.IsResidue c.structureOn base (signedLabel O c.convex))
      (zero : ordinary (residueClass R h) = 0) : residueClass R h + residueClass R h = residueClass R h :=
    H.residueEuler_zero_double v hv pw g.pow P.agrees P.units P.offPositive qe only chi classify residueTerms
      p R h zero
  have unitLine := H.residueEulerMeasure_unitLine v hv pw A interpret @semi g.pow P.agrees P.units
    P.offPositive p chi residueRay
  obtain ⟨liftIso, inj, cancel⟩ := H.valueInjectivityOfOrdinaryValueGeometry v hv pw A interpret @semi g.pow
    P.agrees P.units P.offPositive p euler valueRay |a| positive oldStep satUnary ordinary @zeroDouble unitLine
  exact ⟨fixedBaseSharpDefinable v hv pw neg A interpret @semi, liftIso, fixedBaseSignedUnitDefinable v pw A interpret,
    ordinary, H.residueEulerMeasure_point v hv pw g.pow P.agrees P.units P.offPositive p chi, unitLine,
    H.residueEulerMeasure_coordinates v hv pw g.pow P.agrees P.units P.offPositive qe only chi classify
      residueTerms p, inj, cancel⟩


set_option linter.style.haveILetI false in
/-- The results of Section 4 over the original small base, with no
VF-generation assumption. For an arbitrary base with a nontrivial value
in a canonical model, a saturated canonical elementary extension is
constructed in which the image of the base carries the Section 4 RV data,
and over it: Remark 4.8 (graded positive residue classification),
Lemma 4.19 (surjectivity of `D`), Proposition 4.21 (bijectivity of `D`),
Question 4.16 with Corollary 4.22a (value injectivity and cancellation by
residue objects), and Proposition 4.24 (the two localized Euler maps). -/
theorem canonical_small_base_section_four [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (euler : ∀ {A : Type u} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let B := (e.comp S.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ B.carrier .rv,
            FixedBaseRVInputs B neg ∧
            HasCanonicalPositiveResidueClassification c B ∧
            HasCanonicalRectangleSurjectivity c B ∧
            HasCanonicalTensorPresentation c B ∧
            HasCanonicalValueInjectivity c B ∧
            HasCanonicalEulerFormulas c B := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S nontrivial
  obtain ⟨N, c, hc, e, elem, val, neg, H, gen⟩ := canonical_small_base_rv_inputs d hd hQE hQEv U axioms hOM
    presentation pair residueModel powers pullback wilkie exchange S nontrivial
  letI := c.field
  exact ⟨N, c, hc, e, elem, neg, H,
    canonical_positive_residue_classification_of_rv_inputs c hc hQE only powers _ neg H,
    canonical_rectangle_surjective_of_rv_inputs c hc powers _ neg H (euler c hc _),
    canonical_tensor_presentation_of_rv_inputs c hc powers _ neg H (euler c hc _),
    canonical_value_injectivity_of_rv_inputs c hc hQE only powers _ neg H val gen (euler c hc),
    canonical_euler_formulas_of_rv_inputs c hc hQE only powers _ neg H (euler c hc _)⟩

end Statements

end GeneralizedEuler.Section5
