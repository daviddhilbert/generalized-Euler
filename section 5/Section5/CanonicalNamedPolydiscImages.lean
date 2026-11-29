module

public import Section5.CanonicalNamedDiscComparison
public import Section5.CanonicalPolydiscImages
import all Section5.CanonicalPreparation
import all Section5.CanonicalSaturatedIntegration
import all Section3.DiscParameters

/-! Lemma 3.13 and Corollary 3.14 over a small nontrivially valued base
with arbitrary named disc codes, singleton codes included. Singleton
codes are removed by naming their centers, as for 3.34 and 3.36. The
corollary applies 3.13 over the base with the polydisc codes appended. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

section Reindex

variable {K₀ : Type u} [Field K₀] [LinearOrder K₀] [IsStrictOrderedRing K₀]
  {L₀ : Language} [L₀.Structure K₀] {E₀ : Type*} {O : ValuationSubring K₀} [L₀.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E₀ → RV0 O → RV0 O}

/-- Definability over named disc codes survives enlarging the tuple of
codes, for instance by appending further codes. -/
theorem definableWithDiscParameters_reindex {P : ∀ s, Set (CanonicalSort O s)}
    {m k : ℕ} {closed : Fin m → Bool} {D : Fin m → DiscCode O}
    {closed' : Fin k → Bool} {D' : Fin k → DiscCode O} (σ : Fin m → Fin k)
    (hc : ∀ i, closed' (σ i) = closed i) (hD : ∀ i, D' (σ i) = D i)
    {V : TCsort → Type*} {A : Set (∀ s, V s → CanonicalSort O s)}
    (h : definableWithDiscParameters (L := L₀) O hO power P closed D A) :
    definableWithDiscParameters (L := L₀) O hO power P closed' D' A := by
  obtain ⟨φ,hφ⟩ := h
  let rename (s : TCsort) : (P s : Type u) ⊕ (Fin m ⊕ V s) → (P s : Type u) ⊕ (Fin k ⊕ V s) :=
    Sum.map id (Sum.map σ id)
  refine ⟨φ.relabel rename,fun c t rep x => ?_⟩
  have rep' : representsDiscTuple O closed D (c ∘ σ) (t ∘ σ) := by
    intro i
    have h := rep (σ i)
    rw [hc,hD] at h
    exact h
  rw [hφ (c ∘ σ) (t ∘ σ) rep' x,SortedFormula.realize_relabel]
  apply Iff.of_eq
  congr 1
  funext s j
  rcases j with p | i | v
  · rfl
  · cases s <;> rfl
  · rfl

theorem definableWithDiscParameters_inter {P : ∀ s, Set (CanonicalSort O s)}
    {m : ℕ} {closed : Fin m → Bool} {D : Fin m → DiscCode O}
    {V : TCsort → Type*} {A B : Set (∀ s, V s → CanonicalSort O s)}
    (hA : definableWithDiscParameters (L := L₀) O hO power P closed D A)
    (hB : definableWithDiscParameters (L := L₀) O hO power P closed D B) :
    definableWithDiscParameters (L := L₀) O hO power P closed D (A ∩ B) := by
  obtain ⟨φ,hφ⟩ := hA
  obtain ⟨ψ,hψ⟩ := hB
  exact ⟨φ.conjunction ψ,fun c t rep x =>
    ((hφ c t rep x).and (hψ c t rep x)).trans (SortedFormula.realize_conjunction _ _ φ ψ).symm⟩

end Reindex

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Lemma 3.13 and Corollary 3.14 over every small base with a
nontrivial value. The named disc codes `C` are arbitrary, singleton
codes included. In 3.14 the definable proper subset uses the base, the
codes `C` and the codes of the polydisc. -/
@[expose] def CanonicalNamedPolydiscImages
    (d : CanonicalQEModel T Tv terms graph K) (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
  ∀ {m : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode d.ring)
    (c : Fin m → K) (t : Fin m → RV0 d.ring), representsDiscTuple d.ring closed C c t →
  ∀ {n : ℕ} (a : Fin n → K) (r : Fin n → d.ring.ValueGroup) (hr : ∀ j, r j ≠ 0)
    (f : (Fin n → K) → K),
  let A := {x : Fin n → K | ∀ j, x j ∈ openDisc d.ring (a j) (r j)}
  (GeneratesType {U : Set (Fin n → K) | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier closed C {v : fieldAssignment n (CanonicalSort d.ring) | v .vf ∈ U}} A →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
      {v : fieldAssignment (n+1) (CanonicalSort d.ring) | (v .vf ∘ Fin.castSucc) ∈ A ∧
        f (v .vf ∘ Fin.castSucc) = v .vf (Fin.last n)} →
    IsPointOrOpen d.ring (f '' A) ∧ ∃ t, ∀ y ∈ f '' A, rv d.ring y = t) ∧
  (definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
      {v : fieldAssignment (n+1) (CanonicalSort d.ring) |
        f (v .vf ∘ Fin.castSucc) = v .vf (Fin.last n)} →
    (¬ ∃ t, ∀ x ∈ A, rv d.ring (f x) = t) →
    ∃ B ⊆ A, B.Nonempty ∧ B ≠ A ∧
      definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier
        (Fin.append closed (fun _ : Fin n => false))
        (Fin.append C (fun j => openDiscCode d.ring (a j) (r j) (hr j)))
        {v : fieldAssignment n (CanonicalSort d.ring) | v .vf ∈ B})

set_option linter.style.haveILetI false in
/-- Lemmas 3.13 and 3.14 in a saturated and valued-homogeneous
canonical model. The field closure over disc codes, the positioning
charts and the unary Holly decomposition are constructed exactly as for
3.34 and 3.36. -/
theorem canonical_named_polydisc_images_of_saturation {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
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
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry : CanonicalIntegrationGeometry d)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ)
    (moves : HasSmallImmediateAutomorphisms d.structureOn κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    CanonicalNamedPolydiscImages d μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := convexStructure d.ring L
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  classical
  intro sat hom cells S hS val
  obtain ⟨induced,_,_,holly,calculus⟩ := geometry
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I terms.minusOne Tv
  obtain ⟨R, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have nd : d.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have realizes (Names : Type u) (h : #Names ≤ μ) :
      RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names :=
    sat.realizesFieldTypes (h.trans_lt hκ)
  have critical {P : Type u} (W : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality terms d.orderedTerms W (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ realizes R S hS)
  have hQEs {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange φ
  have sortedQE {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v := by
    obtain ⟨ψ, hψ, eq⟩ := hQEs φ
    refine ⟨ψ, hψ, fun v => ?_⟩
    exact (eq (⟨CanonicalSort d.ring, d.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel W)).symm
  have eps : ∃ x : K, 0 < x ∧ d.ring.valuation x < 1 := by
    obtain ⟨x,hx,hs⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
    exact ⟨|x|,abs_pos.mpr hx,by rwa [valuation_abs]⟩
  have detect := detects_new_RV_of_tyne terms d.orderedTerms d.ring (tyne d hd)
  have charts := canonical_positioning_charts d adjunction hOM hQE only sortedQE
    hμ realizes detect R eps critical holly calculus
  letI := d.powers.value_denselyOrdered d.ring nd
  have closure : HasDiscParameterFieldClosure d μ :=
    disc_parameter_field_closure_of_homogeneity d hd hQE hOM pullback wilkie exchange
      hμ hκ hL moves sat (tyne d hd)
  have noMax : NoMaxOrder d.ring.ValueGroup := by
    obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp nd
    have large : 1 < (d.ring.valuation x)⁻¹ :=
      (one_lt_inv₀ (pos_iff_ne_zero.mpr ((map_ne_zero d.ring.valuation).mpr hx))).mpr small
    refine ⟨fun v => ?_⟩
    by_cases hv : v = 0
    · exact ⟨1,hv ▸ zero_lt_one⟩
    · exact ⟨v * (d.ring.valuation x)⁻¹,
        by simpa only [mul_one] using mul_lt_mul_of_pos_left large (pos_iff_ne_zero.mpr hv)⟩
  -- Lemma 3.13 with arbitrary named codes: name the singleton centers.
  have image : ∀ {m : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode d.ring)
      (c : Fin m → K) (t : Fin m → RV0 d.ring), representsDiscTuple d.ring closed C c t →
      ∀ {n : ℕ} (a : Fin n → K) (r : Fin n → d.ring.ValueGroup), (∀ j, r j ≠ 0) →
      ∀ f : (Fin n → K) → K,
      let A := {x : Fin n → K | ∀ j, x j ∈ openDisc d.ring (a j) (r j)}
      GeneratesType {U : Set (Fin n → K) | definableWithDiscParameters (L := L) d.ring d.convex
        d.rvPowers.pow S.carrier closed C {v : fieldAssignment n (CanonicalSort d.ring) | v .vf ∈ U}} A →
      definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
        {v : fieldAssignment (n+1) (CanonicalSort d.ring) | (v .vf ∘ Fin.castSucc) ∈ A ∧
          f (v .vf ∘ Fin.castSucc) = v .vf (Fin.last n)} →
      IsPointOrOpen d.ring (f '' A) ∧ ∃ t, ∀ y ∈ f '' A, rv d.ring y = t := by
    intro m closed C c t rep n a r hr f A atom graphDef
    let fld := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    have zeroBase : (0 : K) ∈ S.carrier .vf :=
      (mem_subfieldOfFieldSubstructure terms d.orderedTerms fld _).mp (zero_mem _)
    obtain ⟨p,cl,D',a',b',nonzero,rep',same⟩ := remove_singleton_disc_parameters S zeroBase closed C c t rep
    let B := d.structureOn.termGenerated (namedFieldAssignment S p)
    have valB : ∃ t : B.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1 := by
      obtain ⟨t,ht,hu⟩ := val
      exact ⟨d.structureOn.termGeneratedAssignment (namedFieldAssignment S p) .rv (.inl t),ht,hu⟩
    have hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
      small_sorted_base_of_field_generators d hQE residue hμ hL
        (card_named_tuple_le S (MixedVariables m Empty) hμ hS) (namedTuple S p)
    exact canonical_atomic_polydisc_image d hd presentation hQE residue hμ hκ hL closure
      inferInstance noMax sat hom (canonical_holly_of_field_definition d holly) cells charts
      B hB valB cl D' a' b' nonzero rep' a r hr f
      ⟨atom.nonempty,fun U hU => atom.uniform U ((same _).mpr hU)⟩ ((same _).mp graphDef)
  intro m closed C c t rep n a r hr f A
  refine ⟨image closed C c t rep a r hr f,?_⟩
  -- Corollary 3.14: apply 3.13 over the codes of the polydisc.
  intro graphDef nonconstant
  let O := d.ring
  let codes (j : Fin n) : DiscCode O := openDiscCode O (a j) (r j) (hr j)
  let closed₂ : Fin (m+n) → Bool := Fin.append closed (fun _ : Fin n => false)
  let C₂ : Fin (m+n) → DiscCode O := Fin.append C codes
  choose z hz using fun j => O.valuation_surjective (r j)
  let τ (j : Fin n) : RV0 O := rv O (z j)
  have rep₂ : representsDiscTuple O closed₂ C₂ (Fin.append c a) (Fin.append t τ) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [closed₂,C₂,Fin.append_left]
      exact rep i
    · simp only [closed₂,C₂,Fin.append_right,codes,openDiscCode_points,τ,unsignedValue_rv,hz,
        Bool.false_eq_true,ite_false]
  have left (i : Fin m) : closed₂ (Fin.castAdd n i) = closed i := Fin.append_left _ _ i
  have leftC (i : Fin m) : C₂ (Fin.castAdd n i) = C i := Fin.append_left _ _ i
  have right (j : Fin n) : closed₂ (Fin.natAdd m j) = false := Fin.append_right _ _ j
  have rightC (j : Fin n) : C₂ (Fin.natAdd m j) = codes j := Fin.append_right _ _ j
  have defA : definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier closed₂ C₂
      {v : fieldAssignment n (CanonicalSort O) | v .vf ∈ A} := by
    have h := definableWithDiscParameters_reindex (Fin.natAdd m) right rightC
      (named_open_polydisc_definition d S codes id)
    convert h using 1
    ext v
    change (∀ j, v .vf j ∈ openDisc O (a j) (r j)) ↔ ∀ i, v .vf i ∈ (codes i).points O
    simp only [codes, openDiscCode_points]
  have graphA : definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier closed₂ C₂
      {v : fieldAssignment (n+1) (CanonicalSort O) | (v .vf ∘ Fin.castSucc) ∈ A ∧
        f (v .vf ∘ Fin.castSucc) = v .vf (Fin.last n)} := by
    have dom := definableWithDiscParameters_reindex (Fin.natAdd m) right rightC
      (named_open_polydisc_definition d S codes Fin.castSucc)
    have gr := definableWithDiscParameters_reindex (Fin.castAdd n) left leftC graphDef
    convert definableWithDiscParameters_inter dom gr using 1
    ext v
    change ((∀ j, (v .vf ∘ Fin.castSucc) j ∈ openDisc O (a j) (r j)) ∧ _) ↔
      (∀ i, v .vf i.castSucc ∈ (codes i).points O) ∧ _
    simp only [codes, openDiscCode_points, Function.comp_apply]
    rfl
  have center : a ∈ A := fun j => mem_openDisc_center O (hr j) (a j)
  by_contra no
  have atom : GeneratesType {U : Set (Fin n → K) | definableWithDiscParameters (L := L) O d.convex
      d.rvPowers.pow S.carrier closed₂ C₂ {v : fieldAssignment n (CanonicalSort O) | v .vf ∈ U}} A := by
    refine ⟨⟨a,center⟩,fun U hU => ?_⟩
    have key (x : Fin n → K) (hx : x ∈ A) (y : Fin n → K) (hy : y ∈ A) (hxU : x ∈ U) : y ∈ U := by
      by_contra hyU
      apply no
      refine ⟨A ∩ U,inter_subset_left,⟨x,hx,hxU⟩,fun e => hyU (e.symm ▸ hy : y ∈ A ∩ U).2,?_⟩
      exact definableWithDiscParameters_inter defA hU
    exact fun x hx y hy => ⟨key x hx y hy,key y hy x hx⟩
  obtain ⟨_,t₀,ht₀⟩ := image closed₂ C₂ (Fin.append c a) (Fin.append t τ) rep₂ a r hr f atom graphA
  exact nonconstant ⟨t₀,fun x hx => ht₀ (f x) ⟨x,hx,rfl⟩⟩

set_option linter.style.haveILetI false in
/-- Lemmas 3.13 and 3.14 in the canonical saturated elementary
extension constructed in Section 2. -/
theorem canonical_elementary_extension_named_polydisc_images {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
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
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (geometry : ∀ {N : Type u} (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF →
      CanonicalIntegrationGeometry c)
    (cells : ∀ {N : Type u} (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF →
      letI := c.field
      letI := c.order
      letI := c.orderedRing
      letI := c.languageStructure
      ∀ A, ValueDefinable (L := L) c.ring univ A → ∃ Q : Finset (Set c.ring.ValueGroup),
        (∀ V ∈ Q, IsUnaryCell V) ∧ A = ⋃ V ∈ Q, V)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      CanonicalNamedPolydiscImages c μ ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N,c,e,hc,moves,⟨sat,hom⟩,elem⟩ := canonical_extension_with_valued_homogeneity
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange
  exact ⟨N,c,e,hc,canonical_named_polydisc_images_of_saturation c hc hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange tyne only (geometry c hc)
    hμ (Order.lt_succ μ) hL moves sat hom (cells c hc),elem⟩

end GeneralizedEuler.Section5
