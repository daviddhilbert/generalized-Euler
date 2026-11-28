module

public import Section3.PolydiscTypes
public import Section3.DiscParameters
public import Section2.CanonicalImmediateExtension
import all Section3.DiscParameters

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

/-- In the canonical extension, any two points of a polydisc lying in a
single pure field type over the small base are conjugate over that base
by an automorphism fixing all of RV. -/
@[expose] def HasImmediatePolydiscTransitivity {K : Type u}
    (d : CanonicalQEModel T Tv terms graph K) (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.languageStructure
  ∀ {P : Type u} (p : P → K), #P ≤ μ →
    ∀ {n : ℕ} (c : Fin n → K) (r : Fin n → d.ring.ValueGroup),
    (∀ i, (openDisc d.ring (c i) (r i)).Nontrivial) →
    (∀ x, (∀ j, x j ∈ openDisc d.ring (c j) (r j)) →
      ∀ y, (∀ j, y j ∈ openDisc d.ring (c j) (r j)) →
      ∀ φ : L.Formula (P ⊕ Fin n),
        φ.Realize (Sum.elim p x) ↔ φ.Realize (Sum.elim p y)) →
    ∀ x y : Fin n → K, (∀ j, x j ∈ openDisc d.ring (c j) (r j)) →
      (∀ j, y j ∈ openDisc d.ring (c j) (r j)) →
      ∃ e : SortedIsomorphism d.structureOn d.structureOn,
        (∀ j, e.toEmbedding .vf (x j) = y j) ∧
        (∀ a, e.toEmbedding .vf (p a) = p a) ∧
        ∀ t, e.toEmbedding .rv t = t

/-- The second assertion of Lemma 3.15 in the same ambient model.
The polydisc codes and any named RV elements give a uniform type. -/
theorem HasImmediatePolydiscTransitivity.uniform_over_disc_codes {K : Type u}
    {d : CanonicalQEModel T Tv terms graph K} {μ : Cardinal.{u}}
    (move : HasImmediatePolydiscTransitivity d μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (P : ∀ s, Set (CanonicalSort d.ring s)), #(P .vf) ≤ μ →
    ∀ {n : ℕ} (D : Fin n → DiscCode d.ring) (c : Fin n → K) (t : Fin n → RV0 d.ring),
    representsDiscTuple d.ring (fun _ => false) D c t →
    (∀ i, ((D i).points d.ring).Nontrivial) →
    (∀ x, (∀ j, x j ∈ (D j).points d.ring) → ∀ y, (∀ j, y j ∈ (D j).points d.ring) →
      ∀ φ : L.Formula ((P .vf : Type u) ⊕ Fin n),
        φ.Realize (Sum.elim Subtype.val x) ↔ φ.Realize (Sum.elim Subtype.val y)) →
    ∀ {V : TCsort → Type u} (coords : V .vf ≃ Fin n) [IsEmpty (V .rv)]
      {A : Set (∀ s, V s → CanonicalSort d.ring s)},
      definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow P (fun _ => false) D A →
      ∀ x y : ∀ s, V s → CanonicalSort d.ring s,
        (∀ i, x .vf (coords.symm i) ∈ (D i).points d.ring) →
        (∀ i, y .vf (coords.symm i) ∈ (D i).points d.ring) → (x ∈ A ↔ y ∈ A) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro P hP n D c t rep hD same V coords hEmpty A hA x y hx hy
  refine polydisc_uniform_over_its_codes d.ring d.convex d.rvPowers.pow P D c t rep coords hA
    (fun a b ha hb => ?_) x y hx hy
  let r := unsignedValue d.ring ∘ t
  have asDiscs (i) : (D i).points d.ring = openDisc d.ring (c i) (r i) := rep i
  have onDiscs (a : Fin n → K) : (∀ i, a i ∈ openDisc d.ring (c i) (r i)) ↔
      (∀ i, a i ∈ (D i).points d.ring) := by simp only [asDiscs]
  obtain ⟨g,hg,hfix,hRV⟩ := move (Subtype.val : P .vf → K) hP c r
    (fun i => asDiscs i ▸ hD i)
    (fun a ha b hb => same a ((onDiscs a).mp ha) b ((onDiscs b).mp hb))
    a b ((onDiscs a).mpr ha) ((onDiscs b).mpr hb)
  exact ⟨g,hg,fun a ha => hfix ⟨a,ha⟩,hRV⟩

/-- Lemma 3.15 in the canonical elementary extension furnished by Lemma
2.20. The translate detector is supplied by Tyne's valuation and
residue properties. -/
theorem canonical_elementary_extension_polydisc_automorphisms [T.IsUniversal]
    {K : Type u} (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hL : #(Σ i, L.Functions i) ≤ μ)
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
      HasTyneAdjunctionProperties terms d.orderedTerms d.ring) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      HasImmediatePolydiscTransitivity c μ ∧
      (letI := c.field; letI := c.languageStructure; letI := convexStructure c.ring L
       SaturatedExtension.IsSat (L := convexLanguage L) N (Order.succ μ)) ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N,c,e,hc,immediate,sat,elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  refine ⟨N,c,e,hc,?_,sat,elem⟩
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  have inputs : c.hasAdjunctionInputs c :=
    c.adjunctionInputs_of_residue_sections c hQE hc hc pullback wilkie exchange
  intro P p
  exact immediate_automorphism_on_polydisc_of_homogeneity c inputs hOM hQE hμ (Order.lt_succ μ)
    immediate hL (detects_new_RV_of_tyne terms c.orderedTerms c.ring (tyne c hc)) p

end GeneralizedEuler.Section3
