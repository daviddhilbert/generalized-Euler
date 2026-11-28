module

public import Section2.CanonicalModel
public import Section2.CanonicalPowerMatching
public import Section2.CanonicalQuantifierElimination
public import Section2.IndependentValues
public import Section2.ResidueInterpretation
import all Section2.ResidueInterpretation
import all Section2.ValuedFieldFormulas

/-! The canonical expansion of Proposition 2.13, using the canonical
residue-field theorem, and its interpretation in Theorems 2.14 and 2.16. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w c z a

variable {L : Language.{u, v}} {E : Type w} [Field E] {G : ℕ → Type c}

/-- The field-language terms, viewed in the language with the ring predicate. -/
@[expose]
def OrderedFieldTerms.valued (F : OrderedFieldTerms L) : OrderedFieldTerms (convexLanguage L) where
  zero := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.zero
  one := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.one
  sub := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.sub
  mul := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.mul
  inv := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm F.inv
  le := .inl F.le

set_option linter.style.haveILetI false in
theorem InterpretsOrderedFieldTerms.valued {K : Type z} [Field K] [LinearOrder K]
    [L.Structure K] {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (O : ValuationSubring K) :
    letI := convexStructure O L
    InterpretsOrderedFieldTerms (A := K) F.valued := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  refine ⟨⟨by simpa only [OrderedFieldTerms.valued, LHom.realize_onTerm] using hF.zero,
      fun x => by simpa only [OrderedFieldTerms.valued, LHom.realize_onTerm] using hF.sub x,
      fun x => by simpa only [OrderedFieldTerms.valued, LHom.realize_onTerm] using hF.mul x,
      fun x => by simpa only [OrderedFieldTerms.valued, LHom.realize_onTerm] using hF.inv x⟩,
    by simpa only [OrderedFieldTerms.valued, LHom.realize_onTerm] using hF.one, ?_⟩
  intro x
  change Structure.RelMap ((LHom.sumInl : L →ᴸ convexLanguage L).onRelation F.le) x ↔ _
  simpa only [LHom.map_onRelation] using hF.le x

@[expose]
def OrderedFieldTerms.minusOne (F : OrderedFieldTerms L) : L.Term Empty :=
  F.sub.subst (Fin.cases F.zero (fun _ => F.one))

theorem InterpretsOrderedFieldTerms.realize_minusOne {K : Type z} [Field K] [LinearOrder K]
    [L.Structure K] {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F) :
    F.minusOne.realize Empty.elim = (-1 : K) := by
  rw [OrderedFieldTerms.minusOne, Term.realize_subst, hF.sub]
  change F.zero.realize Empty.elim - F.one.realize Empty.elim = (-1 : K)
  rw [hF.zero, hF.one, zero_sub]

@[expose]
def continuousLanguageMap (name : ∀ {n}, G n → L.Functions n) (le : L.Relations 2) :
    OrderedFunctionalLanguage G →ᴸ L where
  onFunction _ f := name f
  onRelation _ r := match r with | .le => le

/-- Restrict an `L`-structure to the continuous function symbols and order. -/
@[expose, instance_reducible]
def continuousReduct (name : ∀ {n}, G n → L.Functions n) (le : L.Relations 2)
    (K : Type z) [L.Structure K] : (OrderedFunctionalLanguage G).Structure K :=
  (continuousLanguageMap name le).reduct K

set_option linter.style.haveILetI false in
/-- The choice of continuous language in Remark 2.3. The defining
formulas are fixed at the level of `T`, including those for the extra
symbols added by definitions. -/
structure ContinuousFieldPresentation (T : L.Theory) (F : OrderedFieldTerms L)
    (G : ℕ → Type c) where
  name : ∀ {n}, G n → L.Functions n
  definition : ∀ {n}, L.Functions n → (OrderedFunctionalLanguage G).Formula (Option (Fin n))
  defines : ∀ (K : Type z) [Nonempty K] [L.Structure K], K ⊨ T →
    letI := continuousReduct name F.le K
    ∀ {n} (f : L.Functions n), DefinesTotalFunction (definition f)
      (Structure.funMap f : (Fin n → K) → K)
  continuous : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
    InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
    letI := Preorder.topology K
    ∀ {n} (f : G n), Continuous (Structure.funMap (name f) : (Fin n → K) → K)

set_option linter.style.haveILetI false in
/-- Definitions chosen in one model hold in all models of the complete
theory, by taking the universal closure of each defining equivalence. -/
def ContinuousFieldPresentation.of_complete_theory {T : L.Theory} {F : OrderedFieldTerms L}
    (hT : T.IsComplete) (M : Type z) [Nonempty M] [L.Structure M] [M ⊨ T]
    (name : ∀ {n}, G n → L.Functions n)
    (definition : ∀ {n}, L.Functions n → (OrderedFunctionalLanguage G).Formula (Option (Fin n)))
    (hDefinitions : letI := continuousReduct name F.le M
      ∀ {n} (f : L.Functions n), DefinesTotalFunction (definition f)
        (Structure.funMap f : (Fin n → M) → M))
    (hContinuous : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      letI := Preorder.topology K
      ∀ {n} (f : G n), Continuous (Structure.funMap (name f) : (Fin n → K) → K)) :
    ContinuousFieldPresentation.{u,v,c,z} T F G := by
  refine ⟨name, definition, ?_, hContinuous⟩
  intro K _ _ hK n f
  letI := hK
  let map := continuousLanguageMap name F.le
  let definitionalGraph := (f.term.relabel some).equal (.var none)
  let φ := (map.onFormula (definition f)).iff definitionalGraph
  let sentence : L.Sentence := (φ.relabel (Sum.inr : Option (Fin n) → Empty ⊕ _)).iAlls _
  have realize (A : Type z) [L.Structure A] :
      letI := continuousReduct name F.le A
      A ⊨ sentence ↔ DefinesTotalFunction (definition f) (Structure.funMap f : (Fin n → A) → A) := by
    letI := continuousReduct name F.le A
    letI : map.IsExpansionOn A := map.isExpansionOn_reduct A
    have h (v : Option (Fin n) → A) :
        φ.Realize v ↔ ((definition f).Realize v ↔ Structure.funMap f (v ∘ some) = v none) := by
      simp only [φ, definitionalGraph, Formula.realize_iff, LHom.realize_onFormula,
        Formula.realize_equal, Term.realize_relabel, Term.realize_function_term, Term.realize_var]
    simp only [Sentence.Realize, sentence, Formula.realize_iAlls, Formula.realize_relabel,
      Function.comp_def, Sum.elim_inr, h]
    exact ⟨DefinesTotalFunction.of_realize, fun hs _ => hs.realize_iff _⟩
  have hM := (realize M).mpr (hDefinitions f)
  exact (realize K).mp ((hT.realize_sentence_iff sentence K).mpr
    ((hT.realize_sentence_iff sentence M).mp hM))

set_option linter.style.haveILetI false in
/-- Algebraic data of a proper T-convex pair on the given carrier. The
equality requires that the ring and all the field symbols are those of
the given one-sorted structure. -/
structure ProperTConvexPair (T : L.Theory) (F : OrderedFieldTerms L) (K : Type z)
    (V : (convexLanguage L).Structure K) where
  field : Field K
  order : LinearOrder K
  orderedRing : letI := field; letI := order; IsStrictOrderedRing K
  languageStructure : L.Structure K
  models : letI := languageStructure; K ⊨ T
  orderedTerms : letI := field; letI := order; letI := languageStructure
    InterpretsOrderedFieldTerms (A := K) F
  ring : letI := field; ValuationSubring K
  proper : letI := field; ring.valuation.IsNontrivial
  tConvex : letI := field; letI := order; letI := languageStructure
    letI := orderedRing; letI := Preorder.topology K
    IsTConvex L ring
  structure_eq : letI := field; letI := languageStructure; V = convexStructure ring L

set_option linter.style.haveILetI false in
/-- The residue-model input of van den Dries–Lewenberg (1995), Remark 2.16,
with the continuous-function compatibility used in the manuscript. -/
structure TConvexResidueModel (T : L.Theory) (F : OrderedFieldTerms L) {K : Type z}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) (hO : IsOrderConvex O) where
  structureOn : L.Structure (Residue O)
  models : letI := structureOn; Residue O ⊨ T
  order : letI := structureOn; letI := residueLinearOrder O hO
    ∀ x : Fin 2 → Residue O, Structure.RelMap F.le x ↔ x 0 ≤ x 1
  matching : letI := structureOn; letI := residueLinearOrder O hO
    letI := Preorder.topology K; letI := Preorder.topology (Residue O)
    MatchesContinuousFunctions L O
  sections : letI := structureOn; HasResidueSections (L := L) O

variable {T : L.Theory} {Tconvex : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- The model conditions of Proposition 2.13 on a canonical presentation. -/
@[expose]
def CanonicalQEModel.satisfiesTCVF {K : Type z} (d : CanonicalQEModel T Tconvex F graph K) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology K
  letI := Preorder.topology (Residue d.ring)
  CanonicalTCVFModel d.ring T d.powers.pow d.rvPowers.pow ∧
    (∀ x : Fin 2 → Residue d.ring, Structure.RelMap F.le x ↔ x 0 ≤ x 1) ∧
    HasResidueSections (L := L) d.ring

set_option linter.style.haveILetI false in
/-- An elementary residue section transports the named ordered-field
operations to the canonical residue structure. -/
theorem CanonicalQEModel.residueOrderedTerms {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.residueStructure
    letI := residueLinearOrder d.ring d.convex
    InterpretsOrderedFieldTerms (A := Residue d.ring) F := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology K
  letI := Preorder.topology (Residue d.ring)
  obtain ⟨D, s, range⟩ := hd.2.2.exists_section
  letI := fieldOnFieldSubstructure F d.orderedTerms D
  let incl := ringInclusionOfFieldSubstructure F d.orderedTerms D
  have integral (x : D) : incl x ∈ d.ring := by
    have hx : x.val ∈ Set.range s.lift := range.symm ▸ x.property
    obtain ⟨r, hr⟩ := hx
    rw [ringInclusionOfFieldSubstructure_apply, ← hr]
    exact s.integral r
  let j : D →+* d.ring := incl.codRestrict d.ring.toSubring integral
  let red := (IsLocalRing.residue d.ring).comp j
  have liftRed (r : Residue d.ring) (h : s.lift r ∈ D) : red ⟨s.lift r, h⟩ = r := by
    change IsLocalRing.residue d.ring (j ⟨s.lift r, h⟩) = r
    refine (congrArg _ (Subtype.ext ?_)).trans (s.reduce r)
    exact ringInclusionOfFieldSubstructure_apply F d.orderedTerms D _
  have liftMem (r : Residue d.ring) : s.lift r ∈ D := by
    change s.lift r ∈ (D : Set K)
    rw [← range]
    exact Set.mem_range_self r
  let e : D ≃+* Residue d.ring := RingEquiv.ofBijective red
    ⟨red.injective, fun r => ⟨⟨s.lift r, liftMem r⟩, liftRed r (liftMem r)⟩⟩
  let i := incl.comp e.symm.toRingHom
  have equal (r : Residue d.ring) : s.lift r = i r := by
    have he : e.symm r = ⟨s.lift r, liftMem r⟩ :=
      e.symm_apply_eq.mpr (liftRed r (liftMem r)).symm
    change s.lift r = incl (e.symm r)
    rw [he, ringInclusionOfFieldSubstructure_apply]
  have mono : StrictMono i := by
    intro x y h
    have hred : IsLocalRing.residue d.ring (j (e.symm x)) < IsLocalRing.residue d.ring (j (e.symm y)) :=
      (e.apply_symm_apply x).symm ▸ (e.apply_symm_apply y).symm ▸ h
    exact ((residue_lt_residue_iff d.ring d.convex).mp hred).1
  exact InterpretsOrderedFieldTerms.of_embedding F d.orderedTerms s.lift i equal mono

set_option linter.style.haveILetI false in
theorem CanonicalQEModel.residueRestrictions_of_sections {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) [T.IsUniversal]
    (hQE : EliminatesQuantifiers T) (hd : d.satisfiesTCVF)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T) :
    d.HasResidueRestrictions := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  intro B
  letI := fieldOnFieldSubstructure F d.orderedTerms B
  letI := strictOrderedRingOnFieldSubstructure F d.orderedTerms B
  let f := ringInclusionOfFieldSubstructure F d.orderedTerms B
  let i : B ↪ₑ[L] K := elementaryEmbeddingOfQE hQE B.subtype
  have hi (x : B) : i x = f x := (ringInclusionOfFieldSubstructure_apply F d.orderedTerms B x).symm
  have mono : StrictMono f := fun _ _ h => by
    rwa [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply]
  obtain ⟨R⟩ := pullback B K d.models F d.orderedTerms i f hi mono d.ring hd.1.tConvex
  letI := R.structureOn
  exact ⟨R.structureOn, exists_residueEmbedding_of_sections _ d.ring f (fun _ => Iff.rfl)
    i.toEmbedding hi R.sections hd.2.2⟩

set_option linter.style.haveILetI false in
theorem CanonicalQEModel.adjunctionInputs_of_residue_sections {K J : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (e : CanonicalQEModel T Tconvex F graph J)
    [T.IsUniversal] (hQE : EliminatesQuantifiers T) (hd : d.satisfiesTCVF) (he : e.satisfiesTCVF)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE F graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A) :
    d.hasAdjunctionInputs e := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := e.field
  letI := e.order
  letI := e.orderedRing
  letI := e.languageStructure
  letI := e.residueStructure
  letI := e.models
  letI := Preorder.topology K
  letI := Preorder.topology J
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  letI := residueLinearOrder e.ring e.convex
  letI := Preorder.topology (Residue e.ring)
  intro R A a b t fresh ha hb
  exact hasOneGeneratorTConvexInputs_of_residue_sections F d.orderedTerms e.orderedTerms d.ring e.ring
    d.powers e.powers d.rvPowers e.rvPowers d.convex e.convex A hQE pullback wilkie exchange
    hd.1.tConvex he.1.tConvex hd.2.2 he.2.2 a b t fresh ha hb

/-- The formulas of the canonical expansion depend only on the language
presentations, hence can be used for every model of the valued theory. -/
@[expose]
def ContinuousFieldPresentation.interpretation (d : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (graph : E → L.Formula (Fin 2)) : QuotientInterpretation (convexLanguage L) L E :=
  canonicalQuotientInterpretation F.valued
    (translatedResidueGraphFamily F.valued (continuousSymbolTerm d.name) d.definition)
    (fun e => (LHom.sumInl : L →ᴸ convexLanguage L).onFormula (graph e))

set_option linter.style.haveILetI false in
/-- The model recovered in Proposition 2.13 realizes the fixed
two-sorted interpretation and its theory, with the quotient map as
its interpretation of RV. -/
theorem CanonicalQEModel.realizes_interpretedTheory {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G) :
    letI := d.field
    letI := d.languageStructure
    letI := convexStructure d.ring L
    ∃ R : RealizesQuotientInterpretation (presentation.interpretation graph) (A := K) d.structureOn,
      (∀ x, R.rep .vf x = x) ∧ (∀ x, R.rep .rv x = rv d.ring x) ∧
      ∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex,
        φ.realize d.structureOn := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  letI := continuousReduct presentation.name F.le (Residue d.ring)
  letI := convexStructure d.ring L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion d.ring
  have hterm : ResidueTermPresentation d.ring (continuousSymbolTerm presentation.name) :=
    residueTermPresentation_of_matching d.ring hd.1.matching presentation.name
      (fun f => presentation.continuous K d.orderedTerms d.models f) (fun _ _ => rfl)
  have hpower (e : E) (x : Fin 2 → K) :
      Formula.Realize ((LHom.sumInl : L →ᴸ convexLanguage L).onFormula (graph e)) x ↔
        totalFieldPower (d.powers.pow e) (x 0) = x 1 := by
    rw [LHom.realize_onFormula]
    exact d.powers.defines e x
  let R := realizesCanonicalInterpretationOfResidueDefinitions d.ring d.convex F.valued
    (d.orderedTerms.valued d.ring) (continuousSymbolTerm presentation.name) hterm hd.2.1
    presentation.definition (presentation.defines (Residue d.ring) hd.1.residueModel)
    (fun e => (LHom.sumInl : L →ᴸ convexLanguage L).onFormula (graph e))
    d.powers.pow d.rvPowers.pow hpower d.rvPowers.agrees d.rvPowers.offPositive
  exact ⟨R, fun _ => rfl, fun _ => rfl,
    models_interpretedValuedTheory_canonical (presentation.interpretation graph) F.minusOne
      d.ring d.convex d.rvPowers.pow Tconvex d.orderedTerms.realize_minusOne d.modelsValued
      R (fun _ => rfl) (fun _ => rfl)⟩

set_option linter.style.haveILetI false in
/-- Remark 2.27 in a saturated canonical ambient model. The two
independent values at a trivial base come from one-parameter saturation. -/
theorem CanonicalQEModel.rvDefinablyClosed_of_saturation {K : Type (max u v w a)}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,v,c,max u v w a} T F G)
    [T.IsUniversal]
    (hQE : EliminatesQuantifiers T) (hOM : IsOMinimalFieldTheory.{u,v,max u v w a} T)
    (adjunction : d.hasAdjunctionInputs d) (Tsorted : SortedTheory L E)
    (hQEs : ∀ {Var : TCsort → Type (max u v w a)} (φ : SortedFormula L E Var),
      ∃ ψ, ψ.IsQF ∧ ∀ N : Tsorted.PointedModel Var, N.realizes φ ↔ N.realizes ψ)
    (hM : ∀ φ ∈ Tsorted, φ.realize d.structureOn) :
    letI := d.field
    letI := d.languageStructure
    letI := convexStructure d.ring L
    RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Unit →
    (∀ S : SortedSubstructure d.structureOn, S.structureOn.IsVFGenerated →
      (∃ t ∈ S.carrier .rv, t ≠ 0 ∧ unsignedValue d.ring t ≠ 1) →
      ∀ φ ∈ Tsorted, φ.realize S.structureOn) →
    ∀ S : SortedSubstructure d.structureOn, RVDefinablyClosed d.structureOn (S.carrier .rv) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  intro sat proper S
  obtain ⟨R, _, rep, _⟩ := d.realizes_interpretedTheory hd presentation
  obtain ⟨a, b, independent⟩ := exists_independent_positiveFieldValues
    d.ring d.convex d.powers.pow d.rvPowers.pow d.rvPowers.agrees
    d.powers.zero d.powers.one d.powers.add d.powers.mul d.rvPowers.units hd.1.nontrivial R rep sat
  exact CanonicalQEModel.rvDefinablyClosed.{u,v,w,a} d
    hQE hOM adjunction Tsorted hQEs hM proper a b independent S

set_option linter.style.haveILetI false in
/-- Proposition 2.13 with the fixed interpretation used in Theorem 2.14.
The residue field is supplied by the cited T-convex residue theorem.
Build the RV powers and verify the interpretation on the given field. -/
theorem exists_canonical_expansion_of_proper_pair {K : Type z} {V : (convexLanguage L).Structure K}
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (p : ProperTConvexPair T F K V) (hV : letI := V; K ⊨ Tconvex) :
    letI := p.field
    letI := p.order
    letI := p.orderedRing
    letI := p.languageStructure
    letI := Preorder.topology K
    ∀ (_ : TConvexResidueModel T F p.ring p.tConvex.isOrderConvex)
      (powers : NamedFieldPowers K graph),
    (∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K))) →
    ∃ d : CanonicalQEModel T Tconvex F graph K,
      letI := d.field
      letI := d.languageStructure
      letI := convexStructure d.ring L
      d.satisfiesTCVF ∧ V = convexStructure d.ring L ∧
          ∃ R : RealizesQuotientInterpretation (presentation.interpretation graph) (A := K) d.structureOn,
            (∀ x, R.rep .vf x = x) ∧ (∀ x, R.rep .rv x = rv d.ring x) ∧
            ∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex,
              φ.realize d.structureOn := by
  letI := p.field
  letI := p.order
  letI := p.orderedRing
  letI := p.languageStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  intro residue powers continuousPower
  let hO := p.tConvex.isOrderConvex
  letI := residue.structureOn
  letI := residueLinearOrder p.ring hO
  letI := Preorder.topology (Residue p.ring)
  letI := convexStructure p.ring L
  obtain ⟨rvPowers⟩ := exists_namedRVPowers_of_matching p.ring hO F p.orderedTerms
    powers continuousPower residue.matching
  have hv : K ⊨ Tconvex :=
    (congrArg (fun S : (convexLanguage L).Structure K => letI := S; K ⊨ Tconvex) p.structure_eq).mp hV
  let d : CanonicalQEModel T Tconvex F graph K :=
    ⟨p.field, p.order, p.orderedRing, p.languageStructure, p.models, p.orderedTerms,
      p.ring, hO, hv, residue.structureOn, powers, rvPowers⟩
  have hd : d.satisfiesTCVF := ⟨⟨p.models, residue.models, p.proper, p.tConvex, residue.matching,
    fun e => ⟨rvPowers.agrees e, rvPowers.offPositive e⟩⟩, residue.order, residue.sections⟩
  exact ⟨d, hd, p.structure_eq, d.realizes_interpretedTheory hd presentation⟩

set_option linter.style.haveILetI false in
/-- Recover the canonical presentation and sorted isomorphism of a
model of the interpreted theory using Proposition 2.13. -/
theorem exists_canonical_model_of_interpretedValuedTheory
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (hPair : ∀ (K : Type (z)) (V : (convexLanguage L).Structure K),
      letI := V
      K ⊨ Tconvex → Nonempty (ProperTConvexPair T F K V))
    (hResidue : ∀ (K : Type (z)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (hPowers : ∀ (K : Type (z)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    {X : TCsort → Type (z)} (M : SortedStructure L E X)
    (hM : ∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex,
      φ.realize M) :
    ∃ d : CanonicalQEModel T Tconvex F graph (X .vf), d.satisfiesTCVF ∧
      Nonempty (SortedIsomorphism M d.structureOn) := by
  let I := presentation.interpretation graph
  let K := X .vf
  let V := valuedStructureOfSorted M (recoveredRing M F.minusOne)
  letI := V
  have hV : K ⊨ Tconvex :=
    ((models_interpretedValuedTheory_iff M I F.minusOne Tconvex).mp hM).1
  obtain ⟨p⟩ := hPair K V hV
  letI := p.field
  letI := p.order
  letI := p.orderedRing
  letI := p.languageStructure
  letI := Preorder.topology K
  obtain ⟨residue⟩ := hResidue K p.ring p.tConvex p.orderedTerms p.models p.proper
  obtain ⟨powers, hContinuous⟩ := hPowers K p.orderedTerms p.models
  obtain ⟨d, hTCVF, hEq, R, hVF, hRV, _⟩ :=
    exists_canonical_expansion_of_proper_pair presentation p hV residue powers hContinuous
  exact ⟨d, hTCVF, d.exists_isomorphism_of_recovery M I F.minusOne hM hEq R hVF hRV⟩

set_option linter.style.haveILetI false in
/-- Theorem 2.16 for the interpretation from Proposition 2.13. The model
presentation follows from the proper-pair data, the cited residue-model
theorem, and the fixed field language and exponent presentations. -/
theorem exists_qf_equivalent_of_proper_tconvex_inputs
    [T.IsUniversal] (hQE : EliminatesQuantifiers T) (hQEconvex : EliminatesQuantifiers Tconvex)
    (hOM : IsOMinimalFieldTheory.{u, v, max u v w a} T)
    (presentation : ContinuousFieldPresentation.{u,v,c,max u v w a} T F G)
    (hPair : ∀ (K : Type (max u v w a)) (V : (convexLanguage L).Structure K),
      letI := V
      K ⊨ Tconvex → Nonempty (ProperTConvexPair T F K V))
    (hResidue : ∀ (K : Type (max u v w a)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (hPowers : ∀ (K : Type (max u v w a)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,max u v w a} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,max u v w a} hQE F graph)
    (exchange : ∀ (A : Type (max u v w a)) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    {Var : TCsort → Type a} (φ : SortedFormula L E Var) :
    ∃ ψ : SortedFormula L E Var, ψ.IsQF ∧
      ∀ P : (interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex).PointedModel Var,
        P.realizes φ ↔ P.realizes ψ := by
  let I := presentation.interpretation graph
  refine exists_qf_equivalent_of_tconvex_adjunction_inputs_on hQE hQEconvex hOM I F.minusOne
    (fun d => d.satisfiesTCVF) ?_
    (fun d e hd he => d.adjunctionInputs_of_residue_sections e hQE hd he pullback wilkie exchange) φ
  intro X M hM
  exact exists_canonical_model_of_interpretedValuedTheory presentation hPair hResidue hPowers M hM

end GeneralizedEuler.Section2
