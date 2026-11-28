module

public import Section3.CanonicalImmediatePolydiscs
public import Mathlib.ModelTheory.Encoding
public import Section3.SmallParameterGerms
public import Section3.Atomicity
public import Section2.DefinableCharts
import all Section3.DiscParameters
import all Section2.RecoveredValuedField
public import Section3.FieldCalculusDefinability
public import Section2.DefinableHolly
import all Section3.FieldCalculusDefinability

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal Set

universe u

abbrev SmallFieldTestVars (P : TCsort → Type u) (n : ℕ) (s : TCsort) :=
  (P s ⊕ Fin n) ⊕ UnaryVFVariables s

@[expose] def smallFieldTestAssignment {X : TCsort → Type u} {P : TCsort → Type u} {n : ℕ}
    (p : ∀ s, P s → X s) (x : ∀ s, Fin n → X s) (e : X .vf) :
    ∀ s, SmallFieldTestVars P n s → X s
  | .vf => Sum.elim (Sum.elim (p .vf) (x .vf)) (fun _ => e)
  | .rv => Sum.elim (Sum.elim (p .rv) (x .rv)) Empty.elim

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {P : TCsort → Type u} {n : ℕ}

/-- Lemma 3.18 with formulas indexed by the named parameters. The
centers in the tests are the input points themselves. -/
theorem infinitesimal_field_tests_of_polydisc_transitivity
    (d : CanonicalQEModel T Tv terms graph K)
    {μ κ : Cardinal.{u}} (small : #(P .vf) ≤ μ)
    (formulaSize : #(Option ((convexLanguage L).Formula (TaggedVar (SmallFieldTestVars P n)))) < κ)
    (moves : HasImmediatePolydiscTransitivity d μ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    HasValuedUnaryConvexity L d.ring →
    ∀ (R : RealizesQuotientInterpretation I (A := K) d.structureOn),
      (∀ x, R.rep .vf x = x) →
    ∀ (p : ∀ s, P s → CanonicalSort d.ring s) (c : Fin n → K) (t : Fin n → RV0 d.ring),
    let D := {x : Fin n → K | ∀ j, x j ∈ openDisc d.ring (c j) (unsignedValue d.ring (t j))}
    (∀ j, (openDisc d.ring (c j) (unsignedValue d.ring (t j))).Nontrivial) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ φ : L.Formula (P .vf ⊕ Fin n),
      φ.Realize (Sum.elim (p .vf) x) ↔ φ.Realize (Sum.elim (p .vf) y)) →
    ∃ β : d.ring.ValueGroup, 0 < β ∧ ∀ e, d.ring.valuation e < β → e ≠ 0 →
      ∀ x ∈ D, ∀ y ∈ D, ∀ φ : SortedFormula L E (SmallFieldTestVars P n),
        φ.realize d.structureOn (smallFieldTestAssignment p (discAssignment d.ring x t) e) ↔
          φ.realize d.structureOn (smallFieldTestAssignment p (discAssignment d.ring y t) e) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density sat weak R idVF p c t D discs same
  classical
  let O := d.ring
  let M := d.structureOn
  let translate : SortedFormula L E (SmallFieldTestVars P n) → _ := I.translate
  let Tests := range translate
  let pick (φ : Tests) := φ.property.choose
  have agree (φ ψ : SortedFormula L E (SmallFieldTestVars P n)) (eq : translate φ = translate ψ)
      (v : ∀ s, SmallFieldTestVars P n s → CanonicalSort O s) :
      φ.realize M v ↔ ψ.realize M v := by
    let repr (i : TaggedVar (SmallFieldTestVars P n)) := (R.surjective i.1 (v i.1 i.2)).choose
    have assigned : R.assignment repr = v := by
      funext s i
      rw [RealizesQuotientInterpretation.assignment_apply]
      exact (R.surjective s (v s i)).choose_spec
    rw [← assigned, ← R.realize_translate, ← R.realize_translate]
    change (translate φ).Realize repr ↔ (translate ψ).Realize repr
    rw [eq]
  let Q (φ : Tests) (x : Fin n → K) (z : K) :=
    (pick φ).realize M (smallFieldTestAssignment p (discAssignment O x t) z)
  have hc : c ∈ D := fun i => mem_openDisc_center O
    (by
      intro zero
      obtain ⟨a,ha,_,_,_⟩ := discs i
      exact (not_lt_of_ge (zero_le : 0 ≤ O.valuation (a - c i))) (zero ▸ ha)) (c i)
  have definable (φ : Tests) :
      (univ : Set K).Definable₁ (convexLanguage L) {e | Q φ c e} := by
    let base (s : TCsort) (j : P s ⊕ Fin n) : (univ : Set (CanonicalSort O s)) :=
      ⟨Sum.elim (p s) (discAssignment O c t s) j,mem_univ _⟩
    let rename (s : TCsort) : SmallFieldTestVars P n s →
        (univ : Set (CanonicalSort O s)) ⊕ UnaryVFVariables s :=
      Sum.map (base s) id
    apply definable₁_of_sorted_vf_definability O R idVF
    refine ⟨(pick φ).relabel rename,fun w => ?_⟩
    rw [SortedFormula.realize_relabel]
    have assignment : (fun s => Sum.elim Subtype.val (w s) ∘ rename s) =
        smallFieldTestAssignment p (discAssignment O c t) (w .vf 0) := by
      funext s j
      rcases j with j | j
      · cases s <;> rfl
      · cases s
        · fin_cases j
          rfl
        · exact j.elim
    rw [assignment]
    rfl
  have cells (φ : Tests) (s w : Bool) :
      FiniteConvexUnion {z ∈ Ioo (0 : K) 1 | (Q φ c (if s then -z else z) ↔ w = true)} := by
    let T := {z : K | Q φ c z ↔ w = true}
    have defT : (univ : Set K).Definable₁ (convexLanguage L) T := by
      cases w
      · change (univ : Set K).Definable (convexLanguage L) {x : Fin 1 → K | x 0 ∈ T}
        have eq : {x : Fin 1 → K | x 0 ∈ T} = {x : Fin 1 → K | Q φ c (x 0)}ᶜ := by
          ext v
          simp [T]
        exact eq ▸ (definable φ).compl
      · simpa only [T,iff_true] using definable φ
    obtain ⟨k,C,convex,union⟩ := weak T defT
    let reflect (z : K) := if s then -z else z
    let B (i : Fin k) := Ioo (0 : K) 1 ∩ reflect ⁻¹' C i
    refine ⟨k,B,fun j => Set.OrdConnected.inter inferInstance ?_,?_⟩
    · cases s
      · exact convex j
      · exact (convex j).preimage_anti (fun _ _ h => neg_le_neg h)
    · ext z
      change (z ∈ Ioo 0 1 ∧ reflect z ∈ T) ↔ z ∈ ⋃ j, B j
      rw [union]
      simp [B]
  choose bound pos aPos aNeg germ using fun φ => signed_valuative_germ O d.convex (Q φ c) (cells φ)
  let embed : Option Tests ↪ Option ((convexLanguage L).Formula (TaggedVar (SmallFieldTestVars P n))) :=
    ⟨Option.map Subtype.val,fun x y h => by
      cases x <;> cases y <;> simp_all
      exact Subtype.ext h⟩
  have card : #(Option Tests) < κ := (Cardinal.mk_le_of_injective embed.injective).trans_lt formulaSize
  obtain ⟨β,hβ,below⟩ := positive_value_below_family O terms.valued.toFieldTerms bound pos
    (d.orderedTerms.valued O).toInterpretsFieldTerms (sat.realizesFieldTypes card)
  refine ⟨β,hβ,fun e he ne x hx y hy φ => ?_⟩
  let code : Tests := ⟨translate φ,⟨φ,rfl⟩⟩
  have transfer (z : Fin n → K) (hz : z ∈ D) : Q code z e ↔ if 0 < e then aPos code else aNeg code := by
    obtain ⟨g,hit,fix,fixRV⟩ := moves (p .vf) small c (unsignedValue O ∘ t) discs same c z hc hz
    obtain ⟨e₀,rfl⟩ := g.surjective .vf e
    have rv_eq : rv O (g.toEmbedding .vf e₀) = rv O e₀ := by
      have h := g.map_rv e₀
      change g.toEmbedding .rv (M.rvMap e₀) = M.rvMap (g.toEmbedding .vf e₀) at h
      have rvMap : M.rvMap = rv O := funext (canonicalStructure_rvMap O d.convex d.rvPowers.pow)
      rw [rvMap,fixRV] at h
      exact h.symm
    have value : O.valuation (g.toEmbedding .vf e₀) = O.valuation e₀ := by
      simpa only [unsignedValue_rv] using congrArg (unsignedValue O) rv_eq
    have sign : 0 < g.toEmbedding .vf e₀ ↔ 0 < e₀ := by
      rw [← isPositiveRV_rv_iff O d.convex, ← isPositiveRV_rv_iff O d.convex, rv_eq]
    have ne₀ : e₀ ≠ 0 := by
      intro eq
      exact ne ((map_eq_zero O.valuation).mp (value.trans (eq ▸ map_zero O.valuation)))
    have assignment :
        g.toSortedEmbedding.mapAssignment (smallFieldTestAssignment p (discAssignment O c t) e₀) =
          smallFieldTestAssignment p (discAssignment O z t) (g.toEmbedding .vf e₀) := by
      funext s i
      rw [SortedEmbedding.mapAssignment_apply]
      rcases i with (j | j) | j
      · cases s
        · exact fix j
        · exact fixRV _
      · cases s
        · exact hit j
        · exact fixRV _
      · cases s
        · rfl
        · exact j.elim
    have comp := g.realize_iff (pick code) (smallFieldTestAssignment p (discAssignment O c t) e₀)
    rw [assignment] at comp
    change Q code z (g.toEmbedding .vf e₀) ↔ Q code c e₀ at comp
    exact comp.trans (by simpa only [sign] using germ code e₀ ((value ▸ he).trans (below code)) ne₀)
  have semantics (z : Fin n → K) :=
    agree φ (pick code) code.property.choose_spec.symm (smallFieldTestAssignment p (discAssignment O z t) e)
  exact (semantics x).trans ((transfer x hx).trans ((transfer y hy).symm.trans (semantics y).symm))

private def fieldPoint {X : TCsort → Type u} {n : ℕ} (x : Fin n → X .vf) :
    ∀ s, MixedVariables n Empty s → X s
  | .vf => x
  | .rv => Empty.elim

/-- The common cutoff preserves atomicity over the disc codes and the
original base after naming any sufficiently small nonzero field element. -/
theorem atomic_over_named_discs_with_infinitesimal
    (d : CanonicalQEModel T Tv terms graph K)
    {μ κ : Cardinal.{u}} (moves : HasImmediatePolydiscTransitivity d μ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    HasValuedUnaryConvexity L d.ring →
    ∀ (R : RealizesQuotientInterpretation I (A := K) d.structureOn),
      (∀ x, R.rep .vf x = x) →
    ∀ (P : ∀ s, Set (CanonicalSort d.ring s)), #(P .vf) ≤ μ →
    #(Option ((convexLanguage L).Formula
      (TaggedVar (SmallFieldTestVars (fun s => (P s : Type u)) n)))) < κ →
    ∀ (D : Fin n → DiscCode d.ring) (c : Fin n → K) (t : Fin n → RV0 d.ring),
      representsDiscTuple d.ring (fun _ => false) D c t →
      (∀ j, (D j).points d.ring |>.Nontrivial) →
    let A := {x : Fin n → K | ∀ i, x i ∈ (D i).points d.ring}
    let tests (Q : ∀ s, Set (CanonicalSort d.ring s)) :=
      {U : Set (Fin n → K) | definableWithDiscParameters (L := L)
        d.ring d.convex d.rvPowers.pow Q (fun _ => false) D
        {z : ∀ s, MixedVariables n Empty s → CanonicalSort d.ring s | z .vf ∈ U}}
    GeneratesType (tests P) A →
    ∃ β : d.ring.ValueGroup, 0 < β ∧ ∀ e, d.ring.valuation e < β → e ≠ 0 →
      GeneratesType (tests (fun | .vf => insert e (P .vf) | .rv => P .rv)) A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density sat weak R idVF P small size D c t rep nontrivial A tests atom
  classical
  let O := d.ring
  let M := d.structureOn
  have points (i : Fin n) : (D i).points O = openDisc O (c i) (unsignedValue O (t i)) := rep i
  have equiv (x : Fin n → K) : x ∈ A ↔ ∀ i, x i ∈ openDisc O (c i) (unsignedValue O (t i)) := by
    change (∀ i, x i ∈ (D i).points O) ↔ _
    simp only [points]
  have same (x : Fin n → K) (hx : x ∈ A) (y : Fin n → K) (hy : y ∈ A)
      (φ : L.Formula ((P .vf : Type u) ⊕ Fin n)) :
      φ.Realize (Sum.elim Subtype.val x) ↔ φ.Realize (Sum.elim Subtype.val y) := by
    let U := {x : Fin n → K | φ.Realize (Sum.elim Subtype.val x)}
    apply atom.uniform U _ x hx y hy
    let names : (P .vf : Type u) ⊕ Fin n → SortedTerm L E
        (fun s => (P s : Type u) ⊕ (Fin n ⊕ MixedVariables n Empty s)) .vf :=
      Sum.elim (fun b => .var (.inl b)) (fun i => .var (.inr (.inr i)))
    refine ⟨liftValuedFormula terms.minusOne
      ((LHom.sumInl : L →ᴸ convexLanguage L).onFormula φ) (Sum.elim names Fin.elim0),
      fun c' t' _ z => ?_⟩
    let B := recoveredRing M terms.minusOne
    letI := valuedStructureOfSorted M B
    letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K :=
      valuedStructureOfSorted_expansion O d.convex d.rvPowers.pow B
    let vals (s : TCsort) : (P s : Type u) ⊕ (Fin n ⊕ MixedVariables n Empty s) →
        CanonicalSort O s := Sum.elim Subtype.val (Sum.elim (discAssignment O c' t' s) (z s))
    have h := realize_liftValuedFormula M terms.minusOne
      ((LHom.sumInl : L →ᴸ convexLanguage L).onFormula φ) (Sum.elim names Fin.elim0) vals
    rw [Formula.boundedFormula_realize_eq_realize] at h
    rw [LHom.realize_onFormula (M := K)] at h
    simp only [Sum.elim_inl] at h
    suffices eq : (fun i => (names i).realize M vals) = Sum.elim Subtype.val (z .vf) by
      rw [eq] at h
      exact h.symm
    funext i
    cases i <;> rfl
  obtain ⟨β,hβ,uniform⟩ := infinitesimal_field_tests_of_polydisc_transitivity d small size moves
    density sat weak R idVF (fun s => Subtype.val) c t
    (fun i => points i ▸ nontrivial i) (fun x hx y hy => same x ((equiv x).mpr hx) y ((equiv y).mpr hy))
  refine ⟨β,hβ,fun e he ne => ⟨atom.nonempty,?_⟩⟩
  intro U hU x hx y hy
  obtain ⟨φ,hφ⟩ := hU
  let Q : ∀ s, Set (CanonicalSort O s) := fun | .vf => insert e (P .vf) | .rv => P .rv
  let lift : ∀ s, (Q s : Type u) ⊕ (Fin n ⊕ MixedVariables n Empty s) →
      SmallFieldTestVars (fun s => (P s : Type u)) n s
    | .vf => fun
      | .inl b => if h : b.val = e then .inr 0 else .inl (.inl ⟨b.val,
          (mem_insert_iff.mp b.property).resolve_left h⟩)
      | .inr (.inl i) | .inr (.inr i) => .inl (.inr i)
    | .rv => fun
      | .inl b => .inl (.inl b)
      | .inr (.inl i) => .inl (.inr i)
      | .inr (.inr i) => i.elim
  have eval (z : Fin n → K) (hz : z ∈ A) :
      z ∈ U ↔ (φ.relabel lift).realize M
        (smallFieldTestAssignment (fun _ => Subtype.val) (discAssignment O z t) e) := by
    have repZ : representsDiscTuple O (fun _ => false) D z t :=
      fun i => (points i).trans (openDisc_change_center O ((equiv z).mp hz i)).symm
    rw [SortedFormula.realize_relabel]
    have assign : (fun s => smallFieldTestAssignment (fun _ => Subtype.val) (discAssignment O z t) e s ∘ lift s) =
        fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O z t s) (fieldPoint z s)) := by
      funext s i
      cases s with
      | vf =>
        rcases i with b | (j | j)
        · by_cases h : b.val = e <;> simp [lift,smallFieldTestAssignment,h]
        · rfl
        · rfl
      | rv => rcases i with b | (j | j); exacts [rfl,rfl,j.elim]
    rw [assign]
    exact hφ z t repZ (fieldPoint z)
  exact (eval x hx).trans ((uniform e he ne x ((equiv x).mp hx) y ((equiv y).mp hy)
    (φ.relabel lift)).trans (eval y hy).symm)

private theorem card_smallFieldTestVars (P : TCsort → Type u) (n : ℕ)
    {μ : Cardinal.{u}} (infinite : ℵ₀ ≤ μ) (small : #(TaggedVar P) ≤ μ) :
    #(TaggedVar (SmallFieldTestVars P n)) ≤ μ := by
  let I := TaggedVar P ⊕ ((Fin n ⊕ Fin n) ⊕ Fin 1)
  let encode : TaggedVar (SmallFieldTestVars P n) → I
    | ⟨s,.inl (.inl p)⟩ => .inl ⟨s,p⟩
    | ⟨.vf,.inl (.inr i)⟩ => .inr (.inl (.inl i))
    | ⟨.rv,.inl (.inr i)⟩ => .inr (.inl (.inr i))
    | ⟨.vf,.inr j⟩ => .inr (.inr j)
    | ⟨.rv,.inr j⟩ => j.elim
  let decode : I → TaggedVar (SmallFieldTestVars P n)
    | .inl ⟨s,p⟩ => ⟨s,.inl (.inl p)⟩
    | .inr (.inl (.inl i)) => ⟨.vf,.inl (.inr i)⟩
    | .inr (.inl (.inr i)) => ⟨.rv,.inl (.inr i)⟩
    | .inr (.inr j) => ⟨.vf,.inr j⟩
  have inv : Function.LeftInverse decode encode := by
    rintro ⟨(_ | _),(p | p) | j⟩ <;> first | rfl | exact j.elim
  have finite₀ : #((Fin n ⊕ Fin n) ⊕ Fin 1) ≤ ℵ₀ :=
    (Cardinal.mk_lt_aleph0_iff.mpr inferInstance).le
  have finite : Cardinal.lift.{u,0} (#((Fin n ⊕ Fin n) ⊕ Fin 1)) ≤ μ := by
    apply LE.le.trans _ infinite
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr finite₀
  have hI : #I ≤ μ := by
    simpa only [I,Cardinal.mk_sum,Cardinal.lift_uzero,Cardinal.lift_id] using
      (Cardinal.add_le_of_le infinite small finite)
  exact (Cardinal.mk_le_of_injective inv.injective).trans hI

private theorem card_option_valuedFormula_le {I : Type u} {μ : Cardinal.{u}}
    (infinite : ℵ₀ ≤ μ) (small : #I ≤ μ) (language : (convexLanguage L).card ≤ μ) :
    #(Option ((convexLanguage L).Formula I)) ≤ μ := by
  let encode : (convexLanguage L).Formula I ↪ Σ n, (convexLanguage L).BoundedFormula I n :=
    ⟨fun φ => ⟨0,φ⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have bound : #((convexLanguage L).Formula I) ≤ μ :=
    (Cardinal.mk_le_of_injective encode.injective).trans (BoundedFormula.card_le.trans (by
      rw [Cardinal.lift_id,Cardinal.lift_id]
      exact max_le infinite (Cardinal.add_le_of_le infinite small language)))
  rw [Cardinal.mk_option]
  exact Cardinal.add_le_of_le infinite bound (one_le_aleph0.trans infinite)

/-- Choose a saturated canonical extension for the fixed parameter
indices. Its saturation bound includes all translated tests. -/
theorem canonical_elementary_extension_infinitesimal_parameters [T.IsUniversal]
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (K : Type u) (V : (convexLanguage L).Structure K),
      letI := V; K ⊨ Tv → Nonempty (ProperTConvexPair T terms K V))
    (residueModel : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O hO.isOrderConvex))
    (powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (K : Type u) [L.Structure K] [K ⊨ T], HasDefinableClosureExchange L K)
    (tyne : ∀ {K : Type u} (d : CanonicalQEModel T Tv terms graph K), d.satisfiesTCVF →
      letI := d.field
      letI := d.order
      letI := d.languageStructure
      HasTyneAdjunctionProperties terms d.orderedTerms d.ring)
    (weak : ∀ {N : Type u} (m : CanonicalQEModel T Tv terms graph N), m.satisfiesTCVF →
      letI := m.field
      letI := m.order
      letI := m.languageStructure
      HasValuedUnaryConvexity L m.ring) :
    letI := d.field
    ∃ (N : Type u) (m : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn m.structureOn), m.satisfiesTCVF ∧
      (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize m.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v) ∧
      (letI := m.field
       letI := m.order
       letI := m.orderedRing
       letI := m.languageStructure
       ∀ (p : ∀ s, P s → CanonicalSort m.ring s) (c : Fin n → N) (t : Fin n → RV0 m.ring),
       let D := {x : Fin n → N | ∀ j, x j ∈ openDisc m.ring (c j) (unsignedValue m.ring (t j))}
       (∀ j, (openDisc m.ring (c j) (unsignedValue m.ring (t j))).Nontrivial) →
       (∀ x ∈ D, ∀ y ∈ D, ∀ φ : L.Formula (P .vf ⊕ Fin n),
         φ.Realize (Sum.elim (p .vf) x) ↔ φ.Realize (Sum.elim (p .vf) y)) →
       ∃ β : m.ring.ValueGroup, 0 < β ∧ ∀ e, m.ring.valuation e < β → e ≠ 0 →
         ∀ x ∈ D, ∀ y ∈ D, ∀ φ : SortedFormula L E (SmallFieldTestVars P n),
           φ.realize m.structureOn (smallFieldTestAssignment p (discAssignment m.ring x t) e) ↔
             φ.realize m.structureOn (smallFieldTestAssignment p (discAssignment m.ring y t) e)) := by
  letI := d.field
  let μ := max (max ℵ₀ (#(Σ i, L.Functions i)))
    (max (#(P .vf)) (#(Option ((convexLanguage L).Formula (TaggedVar (SmallFieldTestVars P n))))))
  obtain ⟨N,m,e,hm,moves,sat,elem⟩ := canonical_elementary_extension_polydisc_automorphisms d hd
    ((le_max_left _ _).trans (le_max_left _ _) : ℵ₀ ≤ μ)
    ((le_max_right _ _).trans (le_max_left _ _) : #(Σ i, L.Functions i) ≤ μ)
    hQE hQEv hOM presentation pair residueModel powers pullback wilkie exchange tyne
  refine ⟨N,m,e,hm,elem,?_⟩
  letI := m.field
  letI := m.order
  letI := m.orderedRing
  letI := m.languageStructure
  letI := m.residueStructure
  have proper : m.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder m.ring m.convex
    letI := Preorder.topology N
    letI := Preorder.topology (Residue m.ring)
    exact hm.1.nontrivial
  obtain ⟨R,idVF,_,_⟩ := m.realizes_interpretedTheory hm presentation
  exact infinitesimal_field_tests_of_polydisc_transitivity m
    ((le_max_left _ _).trans (le_max_right _ _) : #(P .vf) ≤ μ)
    (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ μ))
    moves (m.powers.value_denselyOrdered m.ring proper) sat (weak m hm) R idVF

/-- Lemma 3.18 in a single canonical elementary extension for every
base within the specified cardinal bound. -/
theorem canonical_elementary_extension_preserves_disc_atomicity [T.IsUniversal]
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (K : Type u) (V : (convexLanguage L).Structure K),
      letI := V; K ⊨ Tv → Nonempty (ProperTConvexPair T terms K V))
    (residueModel : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O hO.isOrderConvex))
    (powers : ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) terms → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (K : Type u) [L.Structure K] [K ⊨ T], HasDefinableClosureExchange L K)
    (tyne : ∀ {K : Type u} (d : CanonicalQEModel T Tv terms graph K), d.satisfiesTCVF →
      letI := d.field
      letI := d.order
      letI := d.languageStructure
      HasTyneAdjunctionProperties terms d.orderedTerms d.ring)
    (weak : ∀ {N : Type u} (m : CanonicalQEModel T Tv terms graph N), m.satisfiesTCVF →
      letI := m.field
      letI := m.order
      letI := m.languageStructure
      HasValuedUnaryConvexity L m.ring) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (m : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn m.structureOn), m.satisfiesTCVF ∧
      (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize m.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v) ∧
      (letI := m.field
       letI := m.order
       letI := m.orderedRing
       letI := m.languageStructure
       letI := m.residueStructure
       ∀ (P : ∀ s, Set (CanonicalSort m.ring s)), #(TaggedVar (fun s => (P s : Type u))) ≤ μ →
       ∀ {n : ℕ} (D : Fin n → DiscCode m.ring) (c : Fin n → N) (t : Fin n → RV0 m.ring),
         representsDiscTuple m.ring (fun _ => false) D c t →
         (∀ j, ((D j).points m.ring).Nontrivial) →
       let A := {x : Fin n → N | ∀ i, x i ∈ (D i).points m.ring}
       let tests (Q : ∀ s, Set (CanonicalSort m.ring s)) :=
         {U : Set (Fin n → N) | definableWithDiscParameters (L := L)
           m.ring m.convex m.rvPowers.pow Q (fun _ => false) D
           {z : ∀ s, MixedVariables n Empty s → CanonicalSort m.ring s | z .vf ∈ U}}
       GeneratesType (tests P) A →
       ∃ β : m.ring.ValueGroup, 0 < β ∧ ∀ e, m.ring.valuation e < β → e ≠ 0 →
         GeneratesType (tests (fun | .vf => insert e (P .vf) | .rv => P .rv)) A) := by
  letI := d.field
  let bound := max (max μ (#(Σ i, L.Functions i))) (convexLanguage L).card
  have old : μ ≤ bound := (le_max_left _ _).trans (le_max_left _ _)
  have inf : ℵ₀ ≤ bound := hμ.trans old
  have hL : #(Σ i, L.Functions i) ≤ bound := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨N,m,e,hm,moves,sat,elem⟩ := canonical_elementary_extension_polydisc_automorphisms d hd
    inf hL hQE hQEv hOM presentation pair residueModel powers pullback wilkie exchange tyne
  refine ⟨N,m,e,hm,elem,?_⟩
  letI := m.field
  letI := m.order
  letI := m.orderedRing
  letI := m.languageStructure
  letI := m.residueStructure
  have proper : m.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder m.ring m.convex
    letI := Preorder.topology N
    letI := Preorder.topology (Residue m.ring)
    exact hm.1.nontrivial
  obtain ⟨R,idVF,_,_⟩ := m.realizes_interpretedTheory hm presentation
  intro P small n
  have hP : #(P .vf) ≤ bound :=
    (Cardinal.mk_le_of_injective (f := fun i : P .vf => (⟨.vf,i⟩ :
      TaggedVar (fun s => (P s : Type u)))) (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2)).trans
      (small.trans old)
  have card := card_smallFieldTestVars (fun s => (P s : Type u)) n inf (small.trans old)
  exact atomic_over_named_discs_with_infinitesimal m moves
    (m.powers.value_denselyOrdered m.ring proper) sat (weak m hm) R idVF P hP
    ((card_option_valuedFormula_le inf card (le_max_right _ _)).trans_lt (Order.lt_succ bound))

end GeneralizedEuler.Section3
