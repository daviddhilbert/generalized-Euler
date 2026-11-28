module

public import Section3.RVBoundaryTheorem
public import Section3.DefinableCutPoints
public import Section3.PolydiscTypes
public import Section3.CanonicalImmediatePolydiscs
public import Section3.DiscMapPartitions
public import Section2.CanonicalRecovery
public import Section2.ResidueTopology
import all Section3.FiberPartitions
import all Section2.RecoveredValuedField

public section

noncomputable section

namespace GeneralizedEuler.Section3

open Set GeneralizedEuler.Section2 FirstOrder FirstOrder.Language

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tconvex : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {X V : TCsort → Type u}

set_option linter.style.haveILetI false in
/-- Interpret a compactness model in the canonical presentation. The
comparison uses only simple field adjunctions in that presentation. -/
structure CanonicalBoundaryExtension (T : L.Theory) (Tconvex : (convexLanguage L).Theory)
    (terms : OrderedFieldTerms L) (graph : E → L.Formula (Fin 2))
    (M : SortedStructure L E X) where
  K : Type u
  model : CanonicalQEModel T Tconvex terms graph K
  embedding : SortedEmbedding M model.structureOn
  elementary : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → X s),
    φ.realize model.structureOn (embedding.mapAssignment v) ↔ φ.realize M v
  proper : letI := model.field; model.ring.valuation.IsNontrivial
  adjunction : model.hasAdjunctionInputs model
  qf : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
    ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, φ.realize model.structureOn v ↔ ψ.realize model.structureOn v
  detectsTranslate : letI := model.field; letI := model.languageStructure
    ∀ (D : L.Substructure K) (a : K),
      (∃ y ∈ adjoinFieldRepresentative D a, rv model.ring y ∉ rv model.ring '' (D : Set K)) →
      ∃ c : D, rv model.ring (a - c.val) ∉ rv model.ring '' (D : Set K)

set_option linter.style.haveILetI false in
/-- A recovered canonical model serves as the comparison model via the
isomorphism of Proposition 2.13. -/
def CanonicalBoundaryExtension.of_isomorphism
    (Tc : SortedTheory L E)
    (hQEs : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ, ψ.IsQF ∧
      ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ)
    (M : SortedStructure L E X) (hT : ∀ φ ∈ Tc, φ.realize M)
    {K : Type u} (d : CanonicalQEModel T Tconvex terms graph K)
    (e : SortedIsomorphism M d.structureOn)
    (hd : d.satisfiesTCVF) (adjunction : d.hasAdjunctionInputs d)
    (detect : letI := d.field; letI := d.languageStructure
      ∀ (D : L.Substructure K) (a : K),
        (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
        ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K)) :
    CanonicalBoundaryExtension T Tconvex terms graph M := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  have hd' := hd
  unfold CanonicalQEModel.satisfiesTCVF at hd'
  refine ⟨K, d, e.toSortedEmbedding, fun φ v => e.realize_iff φ v, hd'.1.nontrivial, adjunction, ?_, detect⟩
  intro W φ
  obtain ⟨ψ, hq, hψ⟩ := hQEs φ
  refine ⟨ψ, hq, fun v => ?_⟩
  let P : Tc.PointedModel W :=
    ⟨CanonicalSort d.ring, d.structureOn, v, (fun s => by cases s <;> exact ⟨0⟩),
      fun χ hχ => (e.realize_sentence χ).mp (hT χ hχ)⟩
  exact hψ P

set_option linter.style.haveILetI false in
/-- The comparison model in Lemma 3.26 is obtained by recovering the
canonical presentation of the compactness model itself. -/
theorem canonical_boundary_extension_of_interpreted_model [T.IsUniversal] {G : ℕ → Type u}
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (K : Type u) (V : (convexLanguage L).Structure K),
      letI := V; K ⊨ Tconvex → Nonempty (ProperTConvexPair T terms K V))
    (residue : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O hO.isOrderConvex))
    (powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (A : Type u) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (detect : ∀ {K : Type u} (d : CanonicalQEModel T Tconvex terms graph K), d.satisfiesTCVF →
      letI := d.field; letI := d.languageStructure
      ∀ (D : L.Substructure K) (a : K),
        (∃ y ∈ adjoinFieldRepresentative D a, rv d.ring y ∉ rv d.ring '' (D : Set K)) →
        ∃ c : D, rv d.ring (a - c.val) ∉ rv d.ring '' (D : Set K))
    (qe : let Tc := interpretedValuedTheory (presentation.interpretation graph) terms.minusOne Tconvex
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
        ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ)
    (M : SortedStructure L E X)
    (hM : ∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) terms.minusOne Tconvex,
      φ.realize M) : Nonempty (CanonicalBoundaryExtension T Tconvex terms graph M) := by
  obtain ⟨d, hd, ⟨e⟩⟩ := exists_canonical_model_of_interpretedValuedTheory presentation pair residue powers M hM
  exact ⟨CanonicalBoundaryExtension.of_isomorphism
    (interpretedValuedTheory (presentation.interpretation graph) terms.minusOne Tconvex)
    qe M hM d e hd (d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange) (detect d hd)⟩

set_option linter.style.haveILetI false in
private theorem rvMap_model {K : Type u} (d : CanonicalQEModel T Tconvex terms graph K) :
    letI := d.field
    ∀ x, d.structureOn.rvMap x = rv d.ring x := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  exact canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow

set_option linter.style.haveILetI false in
private theorem lift_canonical_field_term {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K) {I : Type u}
    (t : L.Term I) (names : I → SortedTerm L E V .vf)
    (v : ∀ s, V s → (letI := d.field; CanonicalSort d.ring) s) :
    letI := d.languageStructure
    (liftValuedTerm names ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm t)).realize d.structureOn v =
      t.realize (fun i => (names i).realize d.structureOn v) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := valuedStructureOfSorted d.structureOn (∅ : Set K)
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K :=
    valuedStructureOfSorted_expansion d.ring d.convex d.rvPowers.pow ∅
  rw [realize_liftValuedTerm d.structureOn (∅ : Set K), LHom.realize_onTerm]

set_option linter.style.haveILetI false in
/-- Corollary 3.21 for RV fibers in an arbitrary model. In the
canonical extension the cut-point argument uses the field closure of
the original field names and leaves all RV parameters in RV. A term
for the resulting point evaluates back in the original model. -/
theorem cut_fiber_has_field_closure_point_of_extension [T.IsUniversal]
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (M : SortedStructure L E X) (v : ∀ s, V s → X s)
    (ext : CanonicalBoundaryExtension T Tconvex terms graph M)
    (φ : SortedFormula L E (AddSortedVar V .vf)) (label : V .rv)
    (hcut : (cutFiberFormula φ label).realize M v) :
    letI := valuedStructureOfSorted M ∅
    ∃ z ∈ Substructure.closure (convexLanguage L) (range (v .vf)), M.rvMap z = v .rv label := by
  classical
  let d := ext.model
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  let w := ext.embedding.mapAssignment v
  let B := Substructure.closure L (range (w .vf))
  let full : SortedSubstructure d.structureOn := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩
  let S := enlargeVF d.ring d.convex d.rvPowers.pow full B (fun _ _ => mem_univ _)
  have hcut' := (ext.elementary (cutFiberFormula φ label) v).mpr hcut
  obtain ⟨⟨a, ha, harv⟩, b, hbrv, hb⟩ := (cutFiberFormula_realize _ _ _ _).mp hcut'
  rw [rvMap_model d] at harv hbrv
  have hane : a ≠ 0 := by
    intro ha0
    rw [ha0, map_zero] at harv
    have hb0 := (rv_eq_zero_iff d.ring).mp (hbrv.trans harv.symm)
    exact hb (by rwa [hb0, ← ha0])
  have hFiber := rv_fiber_eq_openDisc d.ring hane
  have hAdisc : a ∈ openDisc d.ring a (d.ring.valuation a) := by
    rw [← hFiber]; rfl
  have hBdisc : b ∈ openDisc d.ring a (d.ring.valuation a) := by
    rw [← hFiber]
    exact hbrv.trans harv.symm
  have hz : (S.carrier .vf ∩ openDisc d.ring a (d.ring.valuation a)).Nonempty := by
    by_contra hmiss
    obtain ⟨ψ, hq, hψ⟩ := ext.qf φ
    have same := realize_qf_of_matching_translates d ext.adjunction hOM hQE ψ hq
      ext.detectsTranslate S w (fun i => Substructure.subset_closure (mem_range_self i)) a b
      (fun c => rv_translate_constant_off_disc d.ring hAdisc hBdisc
        (fun h => hmiss ⟨c.val, c.property, h⟩))
    exact hb ((hψ _).mpr (same.mp ((hψ _).mp ha)))
  obtain ⟨z, hz, hzdisc⟩ := hz
  rw [← hFiber] at hzdisc
  change rv d.ring z = rv d.ring a at hzdisc
  change z ∈ B at hz
  obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp hz
  let pick (x : range (w .vf)) : V .vf := x.property.choose
  have hpick : w .vf ∘ pick = Subtype.val := funext fun x => x.property.choose_spec
  let fieldTerm := (LHom.sumInl : L →ᴸ convexLanguage L).onTerm (t.relabel pick)
  let sortedTerm : SortedTerm L E V .vf :=
    liftValuedTerm (fun i => SortedTerm.var (s := .vf) i) fieldTerm
  have hEval : sortedTerm.realize d.structureOn w = z := by
    change (liftValuedTerm (fun i => SortedTerm.var (s := .vf) i)
      ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm (t.relabel pick))).realize d.structureOn w = z
    rw [lift_canonical_field_term d, Term.realize_relabel]
    change t.realize (w .vf ∘ pick) = z
    rwa [hpick]
  letI := valuedStructureOfSorted M (∅ : Set (X .vf))
  let source := sortedTerm.realize M v
  have hSource : source = fieldTerm.realize (v .vf) :=
    realize_liftValuedTerm M ∅ _ fieldTerm v
  refine ⟨source, ?_, ?_⟩
  · apply Substructure.mem_closure_iff_exists_term.mpr
    let vals (i : V .vf) : range (v .vf) := ⟨v .vf i, mem_range_self i⟩
    exact ⟨fieldTerm.relabel vals, by rw [Term.realize_relabel, hSource]; rfl⟩
  · apply (ext.embedding.toEmbedding .rv).injective
    rw [ext.embedding.map_rv, rvMap_model d]
    have hmap := ext.embedding.realize_term v sortedTerm
    change ext.embedding.toEmbedding .vf source = sortedTerm.realize d.structureOn w at hmap
    rw [hmap, hEval, hzdisc, harv]
    rfl

omit [Field E] in
private theorem fiber_formula_constant_in_extension
    {Y : TCsort → Type u} {M : SortedStructure L E X} {N : SortedStructure L E Y}
    (e : SortedEmbedding M N)
    (elem : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → X s),
      φ.realize N (e.mapAssignment v) ↔ φ.realize M v)
    {n : ℕ} (p : ∀ s, FiberTestVars V n s → X s)
    (χ : SortedFormula L E (AddSortedBlock V .vf n))
    (same : ∀ a b : Fin n → X .vf, M.rvMap ∘ a = p .rv ∘ fiberInput →
      M.rvMap ∘ b = p .rv ∘ fiberInput →
      (χ.realize M (appendSortedBlock (baseOf p) a) ↔
        χ.realize M (appendSortedBlock (baseOf p) b)))
    (a b : Fin n → Y .vf) (ha : N.rvMap ∘ a = (e.mapAssignment p) .rv ∘ fiberInput)
    (hb : N.rvMap ∘ b = (e.mapAssignment p) .rv ∘ fiberInput) :
    χ.realize N (appendSortedBlock (baseOf (e.mapAssignment p)) a) ↔
      χ.realize N (appendSortedBlock (baseOf (e.mapAssignment p)) b) := by
  let ψ := χ.relabel addLabelNames
  have hSource : ¬ (fiberSplit ψ).realize M p := by
    rw [fiberSplit_realize]
    rintro ⟨⟨x, hx, hyes⟩, y, hy, hno⟩
    simp only [ψ, SortedFormula.realize_relabel, baseAssignment] at hyes hno
    exact hno ((same x y hx hy).mp hyes)
  have hTarget : ¬ (fiberSplit ψ).realize N (e.mapAssignment p) :=
    fun h => hSource ((elem (fiberSplit ψ) p).mp h)
  rw [fiberSplit_realize] at hTarget
  simp only [ψ, SortedFormula.realize_relabel, baseAssignment] at hTarget
  constructor <;> intro hy <;> by_contra hn
  · exact hTarget ⟨⟨a, ha, hy⟩, b, hb, hn⟩
  · exact hTarget ⟨⟨b, hb, hy⟩, a, ha, hn⟩

def pureFieldBlockFormula (minusOne : L.Term Empty) {n : ℕ}
    (φ : L.Formula (V .vf ⊕ Fin n)) : SortedFormula L E (AddSortedBlock V .vf n) :=
  let names : V .vf ⊕ Fin n → SortedTerm L E (AddSortedBlock V .vf n) .vf
    | .inl i => .var (.inl i)
    | .inr j => .var (.inr ⟨j, ⟨rfl⟩⟩)
  liftValuedFormula minusOne ((LHom.sumInl : L →ᴸ convexLanguage L).onFormula φ)
    (Sum.elim names Fin.elim0)

set_option linter.style.haveILetI false in
theorem realize_pureFieldBlockFormula {K : Type u}
    (d : CanonicalQEModel T Tconvex terms graph K) {n : ℕ} (φ : L.Formula (V .vf ⊕ Fin n))
    (v : ∀ s, V s → (letI := d.field; CanonicalSort d.ring) s) (a : Fin n → K) :
    letI := d.languageStructure
    (pureFieldBlockFormula (E := E) terms.minusOne φ).realize d.structureOn (appendSortedBlock v a) ↔
      φ.Realize (Sum.elim (v .vf) a) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  let O := recoveredRing d.structureOn terms.minusOne
  letI := valuedStructureOfSorted d.structureOn O
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K :=
    valuedStructureOfSorted_expansion d.ring d.convex d.rvPowers.pow O
  rw [pureFieldBlockFormula, realize_liftValuedFormula]
  rw [Formula.boundedFormula_realize_eq_realize, LHom.realize_onFormula]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

set_option linter.style.haveILetI false in
/-- Lemma 3.15 in the form needed by boundary compactness. The entire
fiber has one type in the extension by elementarity of the test for a
split fiber. Its nonzero coordinate fibers are the open discs of 3.15. -/
theorem immediate_fiber_comparison_of_extension [T.IsUniversal]
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    {n : ℕ} (M : SortedStructure L E X) (p : ∀ s, FiberTestVars V n s → X s)
    (ext : CanonicalBoundaryExtension T Tconvex terms graph M)
    (hnz : ∀ j, p .rv (fiberInput j) ≠ rvZeroTerm.realize M p)
    (same : ∀ χ : SortedFormula L E (AddSortedBlock V .vf n), ∀ a b : Fin n → X .vf,
      M.rvMap ∘ a = p .rv ∘ fiberInput → M.rvMap ∘ b = p .rv ∘ fiberInput →
      (χ.realize M (appendSortedBlock (baseOf p) a) ↔ χ.realize M (appendSortedBlock (baseOf p) b)))
    (a b : Fin n → X .vf) (ha : M.rvMap ∘ a = p .rv ∘ fiberInput)
    (hb : M.rvMap ∘ b = p .rv ∘ fiberInput) :
    ∀ t : SortedTerm L E (AddSortedBlock V .vf n) .vf,
      branchAt M (baseOf p) t a = branchAt M (baseOf p) t b := by
  classical
  intro t
  let d := ext.model
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  let w := ext.embedding.mapAssignment p
  let x := ext.embedding.toEmbedding .vf ∘ a
  let y := ext.embedding.toEmbedding .vf ∘ b
  have hx (j) : rv d.ring (x j) = w .rv (fiberInput j) := by
    rw [← rvMap_model d, show x j = ext.embedding.toEmbedding .vf (a j) from rfl,
      ← ext.embedding.map_rv]
    exact congrArg (ext.embedding.toEmbedding .rv) (congrFun ha j)
  have hy (j) : rv d.ring (y j) = w .rv (fiberInput j) := by
    rw [← rvMap_model d, show y j = ext.embedding.toEmbedding .vf (b j) from rfl,
      ← ext.embedding.map_rv]
    exact congrArg (ext.embedding.toEmbedding .rv) (congrFun hb j)
  have hxne (j) : x j ≠ 0 := by
    intro h
    have heq := hx j
    rw [h, map_zero] at heq
    have hz := ext.embedding.realize_term p (rvZeroTerm (L := L) (E := E))
    rw [show rvZeroTerm.realize d.structureOn w = 0 from
      realize_rvZeroTerm d.ring d.convex d.rvPowers.pow w] at hz
    apply hnz j ((ext.embedding.toEmbedding .rv).injective _)
    exact heq.symm.trans hz.symm
  let r (j : Fin n) := d.ring.valuation (x j)
  have discNontrivial (j : Fin n) : (openDisc d.ring (x j) (r j)).Nontrivial := by
    obtain ⟨eps, hn, hsmall⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp ext.proper
    have hr : r j ≠ 0 := (map_ne_zero d.ring.valuation).mpr (hxne j)
    refine ⟨x j + x j * eps, ?_, x j, mem_openDisc_center d.ring hr _, ?_⟩
    · change d.ring.valuation (x j + x j * eps - x j) < r j
      rw [add_sub_cancel_left, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hr) hsmall
    · exact fun h => mul_ne_zero (hxne j) hn (add_left_cancel (h.trans (add_zero (x j)).symm))
  have hFiber (j) : rv d.ring ⁻¹' {w .rv (fiberInput j)} = openDisc d.ring (x j) (r j) := by
    rw [← hx j]
    exact rv_fiber_eq_openDisc d.ring (hxne j)
  have hLift (z : Fin n → ext.K) (hz : ∀ j, z j ∈ openDisc d.ring (x j) (r j)) :
      d.structureOn.rvMap ∘ z = w .rv ∘ fiberInput := by
    funext j
    have hj := hz j
    rw [← hFiber j] at hj
    exact (rvMap_model d _).trans hj
  have htype (c : Fin n → ext.K) (hc : ∀ j, c j ∈ openDisc d.ring (x j) (r j))
      (z : Fin n → ext.K) (hz : ∀ j, z j ∈ openDisc d.ring (x j) (r j))
      (φ : L.Formula (V .vf ⊕ Fin n)) :
      φ.Realize (Sum.elim (baseOf w .vf) c) ↔ φ.Realize (Sum.elim (baseOf w .vf) z) := by
    rw [← realize_pureFieldBlockFormula d φ (baseOf w) c,
      ← realize_pureFieldBlockFormula d φ (baseOf w) z]
    exact fiber_formula_constant_in_extension ext.embedding ext.elementary p _ (same _) c z
      (hLift c hc) (hLift z hz)
  let lead (z : Fin n → ext.K) := branchAt d.structureOn (baseOf w) t z
  have sameLead : lead x = lead y := by
    apply transitive_on_rectangle (D := fun j => openDisc d.ring (x j) (r j))
      (fun z z' => lead z = lead z') (fun _ => rfl) (fun h h' => h.trans h')
      _ x y (fun j => by rw [← hFiber]; exact hx j) (fun j => by rw [← hFiber]; exact hy j)
    intro z hz i u hu
    let names := Sum.elim (baseOf w .vf) (fun j : {j : Fin n // j ≠ i} => z j)
    let B := Substructure.closure L (range names)
    let full : SortedSubstructure d.structureOn := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩
    let S := enlargeVF d.ring d.convex d.rvPowers.pow full B (fun _ _ => mem_univ _)
    have disj := factor_disjoint_field_closure (baseOf w .vf) (fun j => openDisc d.ring (x j) (r j))
      discNontrivial
      htype z hz i
    obtain ⟨C, _, ⟨hi, hu'⟩, fixedVF, fixedRV⟩ :=
      immediate_adjunction_of_matching_translates d ext.adjunction hOM hQE ext.detectsTranslate S
        (z i) u (fun c => rv_translate_constant_off_disc d.ring (hz i) hu
          (fun h => Set.disjoint_left.mp disj h c.property))
    let oldField (j : V .vf) : S.carrier .vf :=
      ⟨baseOf w .vf j, Substructure.subset_closure ⟨.inl j, rfl⟩⟩
    let oldCoord (j : Fin n) (ne : j ≠ i) : S.carrier .vf :=
      ⟨z j, Substructure.subset_closure ⟨.inr ⟨j, ne⟩, rfl⟩⟩
    let coord (j : Fin n) : C.source.carrier .vf :=
      if h : j = i then ⟨z j, h.symm ▸ hi⟩ else ⟨z j, (fixedVF (oldCoord j h)).choose⟩
    let v (s : TCsort) : AddSortedBlock V .vf n s → C.source.carrier s
      | .inl j => match s, j with
        | .vf, j => ⟨baseOf w .vf j, (fixedVF (oldField j)).choose⟩
        | .rv, j => ⟨baseOf w .rv j, C.rv_eq.symm ▸ mem_univ _⟩
      | .inr ⟨j, ⟨hs⟩⟩ => hs ▸ coord j
    have src : C.source.inclusion.mapAssignment v = appendSortedBlock (baseOf w) z := by
      funext s j
      rw [SortedEmbedding.mapAssignment_apply, SortedSubstructure.inclusion_apply]
      rcases j with j | ⟨j, ⟨hs⟩⟩
      · cases s <;> rfl
      · cases hs
        change (coord j).val = z j
        unfold coord
        split <;> rfl
    have dst : C.embedding.mapAssignment v = appendSortedBlock (baseOf w) (Function.update z i u) := by
      funext s j
      rw [SortedEmbedding.mapAssignment_apply]
      rcases j with j | ⟨j, ⟨hs⟩⟩
      · cases s
        · exact (fixedVF (oldField j)).choose_spec
        · exact fixedRV _
      · cases hs
        change C.embedding.toEmbedding .vf (coord j) = Function.update z i u j
        by_cases h : j = i
        · subst j
          simp only [coord, dite_eq_left rfl, Function.update_self]
          exact hu'
        · simp only [coord, dite_eq_right h, Function.update_of_ne h]
          exact (fixedVF (oldCoord j h)).choose_spec
    rw [show lead z = d.structureOn.rvMap (t.realize d.structureOn (appendSortedBlock (baseOf w) z)) from rfl,
      show lead (Function.update z i u) =
        d.structureOn.rvMap (t.realize d.structureOn (appendSortedBlock (baseOf w) (Function.update z i u))) from rfl,
      ← src, ← dst, ← C.source.inclusion.realize_term, ← C.embedding.realize_term,
      ← C.source.inclusion.map_rv, ← C.embedding.map_rv, SortedSubstructure.inclusion_apply]
    exact (fixedRV _).symm
  apply (ext.embedding.toEmbedding .rv).injective
  simp only [branchAt, SortedEmbedding.map_rv, SortedEmbedding.realize_term]
  have assignment (c : Fin n → X .vf) :
      ext.embedding.mapAssignment (appendSortedBlock (baseOf p) c) =
        appendSortedBlock (baseOf w) (ext.embedding.toEmbedding .vf ∘ c) := by
    funext s j
    rw [SortedEmbedding.mapAssignment_apply]
    rcases j with j | ⟨j, ⟨hs⟩⟩
    · rfl
    · cases hs
      rfl
  rw [assignment a, assignment b]
  exact sameLead

set_option linter.style.haveILetI false in
/-- Lemma 3.15 preserves every test naming additional RV elements on a
nonzero fiber whose original-base type is constant. -/
theorem fiber_test_uniform_of_polydisc_transitivity
    {K : Type u} (d : CanonicalQEModel T Tconvex terms graph K)
    (proper : letI := d.field; d.ring.valuation.IsNontrivial)
    {μ : Cardinal.{u}} (small : Cardinal.mk (V .vf) ≤ μ)
    (move : HasImmediatePolydiscTransitivity d μ)
    {M : SortedStructure L E X} (e : SortedEmbedding M d.structureOn)
    (elem : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → X s),
      φ.realize d.structureOn (e.mapAssignment v) ↔ φ.realize M v)
    {n : ℕ} (p : ∀ s, FiberTestVars V n s → X s)
    (hnz : ∀ j, p .rv (fiberInput j) ≠ rvZeroTerm.realize M p)
    (same : ∀ χ : SortedFormula L E (AddSortedBlock V .vf n), ∀ a b : Fin n → X .vf,
      M.rvMap ∘ a = p .rv ∘ fiberInput → M.rvMap ∘ b = p .rv ∘ fiberInput →
      (χ.realize M (appendSortedBlock (baseOf p) a) ↔ χ.realize M (appendSortedBlock (baseOf p) b)))
    (test : SortedFormula L E (AddSortedBlock (FiberTestVars V n) .vf n))
    (a b : Fin n → X .vf) (ha : M.rvMap ∘ a = p .rv ∘ fiberInput)
    (hb : M.rvMap ∘ b = p .rv ∘ fiberInput) :
    test.realize M (appendSortedBlock p a) ↔ test.realize M (appendSortedBlock p b) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  let w := e.mapAssignment p
  let x := e.toEmbedding .vf ∘ a
  let y := e.toEmbedding .vf ∘ b
  have label {c : Fin n → X .vf} (hc : M.rvMap ∘ c = p .rv ∘ fiberInput) (j : Fin n) :
      rv d.ring (e.toEmbedding .vf (c j)) = w .rv (fiberInput j) := by
    rw [← rvMap_model d, ← e.map_rv]
    exact congrArg (e.toEmbedding .rv) (congrFun hc j)
  have hxne (j : Fin n) : x j ≠ 0 := by
    intro h
    have heq := label ha j
    change rv d.ring (x j) = _ at heq
    rw [h, map_zero] at heq
    have hz := e.realize_term p (rvZeroTerm (L := L) (E := E))
    rw [show rvZeroTerm.realize d.structureOn w = 0 from
      realize_rvZeroTerm d.ring d.convex d.rvPowers.pow w] at hz
    exact hnz j ((e.toEmbedding .rv).injective (heq.symm.trans hz.symm))
  let r (j : Fin n) := d.ring.valuation (x j)
  have discs (j : Fin n) : (openDisc d.ring (x j) (r j)).Nontrivial := by
    obtain ⟨eps,hn,hsmall⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp proper
    have hr : r j ≠ 0 := (map_ne_zero d.ring.valuation).mpr (hxne j)
    refine ⟨x j + x j * eps,?_,x j,mem_openDisc_center d.ring hr _,?_⟩
    · change d.ring.valuation (x j + x j * eps - x j) < r j
      rw [add_sub_cancel_left,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hr) hsmall
    · exact fun eq => mul_ne_zero (hxne j) hn (add_left_cancel (eq.trans (add_zero (x j)).symm))
  have onFiber (z : Fin n → K) :
      (∀ j, z j ∈ openDisc d.ring (x j) (r j)) ↔ d.structureOn.rvMap ∘ z = w .rv ∘ fiberInput := by
    simp only [funext_iff,Function.comp_apply,rvMap_model]
    exact forall_congr' fun j => by
      rw [← label ha j, ← rv_fiber_eq_openDisc d.ring (hxne j)]
      rfl
  have samePure (c) (hc : ∀ j, c j ∈ openDisc d.ring (x j) (r j))
      (z) (hz : ∀ j, z j ∈ openDisc d.ring (x j) (r j))
      (φ : L.Formula (V .vf ⊕ Fin n)) :
      φ.Realize (Sum.elim (baseOf w .vf) c) ↔ φ.Realize (Sum.elim (baseOf w .vf) z) := by
    rw [← realize_pureFieldBlockFormula d φ (baseOf w) c,
      ← realize_pureFieldBlockFormula d φ (baseOf w) z]
    exact fiber_formula_constant_in_extension e (fun ψ v => elem ψ v) p _ (same _) c z
      ((onFiber c).mp hc) ((onFiber z).mp hz)
  obtain ⟨g,hit,fix,fixRV⟩ := move (baseOf w .vf) small x r discs samePure x y
    ((onFiber x).mpr (funext fun j => (rvMap_model d _).trans (label ha j)))
    ((onFiber y).mpr (funext fun j => (rvMap_model d _).trans (label hb j)))
  have assignment (c : Fin n → X .vf) :
      e.mapAssignment (appendSortedBlock p c) =
        appendSortedBlock w (e.toEmbedding .vf ∘ c) := by
    funext s j
    rcases j with j | ⟨j,⟨rfl⟩⟩ <;> rfl
  have maps : g.toSortedEmbedding.mapAssignment (appendSortedBlock w x) = appendSortedBlock w y := by
    funext s j
    rcases j with j | ⟨j,⟨rfl⟩⟩
    · cases s
      · rcases j with (j | j) | j
        · exact fix j
        · exact False.elim (by have eq := j.2.down; contradiction)
        · exact False.elim (by have eq := j.down; contradiction)
      · exact fixRV _
    · exact hit j
  rw [← elem, ← elem, assignment, assignment, ← maps]
  exact (g.realize_iff test (appendSortedBlock w x)).symm

set_option linter.style.haveILetI false in
/-- Lemma 3.26. Work in canonical presentations of the compactness
models and compare points using only their simple field adjunctions. -/
theorem rv_boundary_dimension_lt_of_canonical_extensions [T.IsUniversal]
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (Tc : SortedTheory L E)
    (extend : ∀ {Y : TCsort → Type u} (N : SortedStructure L E Y),
      (∀ s, Nonempty (Y s)) → (∀ φ ∈ Tc, φ.realize N) →
      Nonempty (CanonicalBoundaryExtension T Tconvex terms graph N))
    (M : SortedStructure L E X) (v : ∀ s, V s → X s) (hne : ∀ s, Nonempty (X s))
    (hT : ∀ φ ∈ Tc, φ.realize M)
    [Zero (X .rv)] [TopologicalSpace (X .rv)] [LinearOrder (X .rv)] [DenselyOrdered (X .rv)]
    [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)] [OrderTopology (X .rv)]
    (zero : ∀ {W : TCsort → Type u} (p : ∀ s, W s → X s), rvZeroTerm.realize M p = 0)
    (tame : ∀ d (B : Set (Fin d → X .rv)), BlockDefinable M v .rv B → interior B = ∅ → IsNowhereDense B)
    {d : ℕ} (A : Set (Fin d → X .vf)) (hA : BlockDefinable M v .vf A) :
    projectionDimensionWithBot (rvBoundary (fun a => M.rvMap ∘ a) A) < (d : WithBot ℕ) := by
  apply rv_boundary_dimension_lt Tc M v hne hT (fun p => zero p) ?_ ?_ tame A hA
  · intro W φ label P hcut
    obtain ⟨ext⟩ := extend P.model P.nonempty P.models
    exact cut_fiber_has_field_closure_point_of_extension hOM hQE P.model P.point ext φ label hcut
  · intro n P hnz same a b ha hb t
    obtain ⟨ext⟩ := extend P.model P.nonempty P.models
    exact immediate_fiber_comparison_of_extension hOM hQE P.model P.point ext hnz same a b ha hb t

set_option linter.style.haveILetI false in
/-- Lemma 3.26 in the canonical model. The topology step uses induced
residue definability and the ordinary o-minimal closure theorem. -/
theorem canonical_rv_boundary_dimension_lt [T.IsUniversal]
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (Tc : SortedTheory L E)
    (extend : ∀ {Y : TCsort → Type u} (N : SortedStructure L E Y),
      (∀ s, Nonempty (Y s)) → (∀ φ ∈ Tc, φ.realize N) →
      Nonempty (CanonicalBoundaryExtension T Tconvex terms graph N))
    {K : Type u} (m : CanonicalQEModel T Tconvex terms graph K) :
    letI := m.field
    letI := m.order
    letI := m.orderedRing
    letI := m.languageStructure
    letI := m.residueStructure
    letI := rvLinearOrder m.ring m.convex
    letI := rvOrderTopology m.ring m.convex
    letI := residueOrderTopology m.ring m.convex
    DenselyOrdered (RV0 m.ring) → NoMinOrder (RV0 m.ring) → NoMaxOrder (RV0 m.ring) →
    (∀ φ ∈ Tc, φ.realize m.structureOn) →
    HasInducedResidueDefinability m.ring m.structureOn →
    (∀ n (R : Set (Fin n → Residue m.ring)), (univ : Set (Residue m.ring)).Definable L R →
      interior R = ∅ → IsNowhereDense R) →
    ∀ (v : ∀ s, V s → CanonicalSort m.ring s) (n : ℕ)
      (A : Set (Fin n → K)), BlockDefinable m.structureOn v .vf A →
      projectionDimensionWithBot (rvBoundary (fun a => m.structureOn.rvMap ∘ a) A) < (n : WithBot ℕ) := by
  letI := m.field
  letI := m.order
  letI := m.orderedRing
  letI := m.languageStructure
  letI := m.residueStructure
  letI := rvLinearOrder m.ring m.convex
  letI := rvOrderTopology m.ring m.convex
  letI := residueOrderTopology m.ring m.convex
  intro dense min max hm induced residueTame v n A hA
  letI : DenselyOrdered (RV0 m.ring) := dense
  letI : NoMinOrder (RV0 m.ring) := min
  letI : NoMaxOrder (RV0 m.ring) := max
  letI : OrderTopology (RV0 m.ring) := ⟨rfl⟩
  have hne (s : TCsort) : Nonempty (CanonicalSort m.ring s) := by
    cases s
    · exact ⟨(0 : K)⟩
    · exact ⟨(0 : RV0 m.ring)⟩
  exact rv_boundary_dimension_lt_of_canonical_extensions hOM hQE Tc extend
    m.structureOn v hne hm (fun p => realize_rvZeroTerm m.ring m.convex m.rvPowers.pow p)
    (fun _ B hB => rv_nowhereDense_of_empty_interior m.ring m.convex m.rvPowers.pow
      induced residueTame B (hB.sortedDefinableOver_univ_rv _ _)) A hA

end GeneralizedEuler.Section3
