module

public import Section3.DefinableRegularity
public import Section3.ValueChartLocus
public import Section3.CanonicalBoundary
public import Section3.CriticalFamilies
public import Section2.ImmediateTranslateLift
import all Section2.FieldCellTransfer
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set FirstOrder FirstOrder.Language

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- The pure piecewise representation of Lemma 3.3 for total valued
graphs and for the graphs of their definable partial derivatives. -/
theorem canonical_pure_branches_of_valued_definability [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    ∀ {P : Set K} {n : ℕ},
      (∀ U : ((P ⊕ Fin n) → K) → Finset K,
        (∅ : Set K).Definable L {w : Option (P ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
        ∃ N, ∀ a, (U a).card ≤ N) →
      ∀ f : (Fin n → K) → K, P.DefinableFun (convexLanguage L) f →
        ∃ (N : ℕ) (b : Fin N → (Fin n → K) → K),
          (∀ i, P.DefinableFun L (b i)) ∧ ∀ a, ∃ i, b i a = f a := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.models
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  letI := convexStructure d.ring L
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro continuity P n uniform
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (ψ : SortedFormula L E W) :
      ∃ χ : SortedFormula L E W, χ.IsQF ∧ ∀ P : Tc.PointedModel W, P.realizes ψ ↔ P.realizes χ :=
    exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation pair residueModel
      powers pullback wilkie exchange ψ
  obtain ⟨ε₀,ne,he₀⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp hd.1.nontrivial
  have hε : d.ring.valuation |ε₀| < 1 := by simpa only [valuation_abs] using he₀
  have critical (terms : Finset (L.Term (Option (P ⊕ Fin n)))) :=
    critical_family_of_ominimality F d.orderedTerms terms (hOM K _ d.orderedTerms) continuity uniform
  have sortedQE {V : TCsort → Type u} (φ : SortedFormula L E V) :
      ∃ ψ : SortedFormula L E V, ψ.IsQF ∧ ∀ v, ψ.realize d.structureOn v ↔ φ.realize d.structureOn v := by
    obtain ⟨ψ,q,eq⟩ := qe φ
    refine ⟨ψ,q,fun v => ?_⟩
    exact (eq ⟨_,d.structureOn,v,(fun s => by cases s <;> exact ⟨0⟩),models⟩).symm
  exact pure_branches_of_valued_graph d.ring F d.orderedTerms d.rvPowers.pow
    only sortedQE (abs_pos.mpr ne) hε critical

/-- Remark 3.29 for canonical mixed definable maps. The rank argument
uses the ordinary constant-rank theorem on a pure branch. -/
theorem canonical_generic_mixed_smoothness [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := Preorder.topology K
    letI := convexStructure d.ring L
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    ∀ {n : ℕ},
      (∀ U : (((univ : Set K) ⊕ Fin n) → K) → Finset K,
        (∅ : Set K).Definable L {w : Option ((univ : Set K) ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
        ∃ N, ∀ a, (U a).card ≤ N) →
    (∀ {k : ℕ} (D : Fin k → Set (Fin n → K)),
      (∀ i, (univ : Set K).Definable (convexLanguage L) (D i)) →
      (∀ i, interior (D i) = ∅) → interior (⋃ i, D i) = ∅) →
    (∀ {m : ℕ} (p : ℕ) (g : (Fin n → K) → Fin m → K), (univ : Set K).DefinableMap L g →
      ∃ V : Set (Fin n → K), (univ : Set K).Definable L V ∧ IsOpen V ∧
        interior Vᶜ = ∅ ∧ Nonempty (OrderJetOn g p V)) →
    (∀ {m : ℕ} (p : ℕ) (f : (Fin n → K) → Fin m → K),
      (univ : Set K).DefinableMap (convexLanguage L) f →
      ∃ U : Set (Fin n → K), (univ : Set K).Definable (convexLanguage L) U ∧ IsOpen U ∧
        projectionDimensionWithBot Uᶜ < (n : WithBot ℕ) ∧
        ∀ x ∈ U, ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ Nonempty (OrderJetOn f p W)) ∧
    ((∀ p (g : (Fin n → K) → Fin n → K), (univ : Set K).DefinableMap L g →
      ∀ W, IsOpen W → W.Nonempty → ∀ (J : OrderJetOn g (p+1) W) r, r < n →
      (∀ x ∈ W, (J.jacobian x).rank = r) → ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ g x = g y) →
    ∀ p (f : (Fin n → K) → Fin n → K) (A : Set (Fin n → K)),
      (univ : Set K).DefinableMap (convexLanguage L) f → LocallyInjectiveOn f A →
      projectionDimensionWithBot (A \ regularLocus f (p+1)) < (n : WithBot ℕ) ∧
      projectionDimensionWithBot (A \ regularLocus f 0) < (n : WithBot ℕ)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  intro continuity n uniform unions smooth
  have branches := canonical_pure_branches_of_valued_definability d hd hQE hQEv hOM presentation
    pair residueModel powers pullback wilkie exchange only continuity uniform
  constructor
  · intro m p f df
    obtain ⟨U,dU,op,dim,jets⟩ := definable_mixed_order_jets d.ring F d.orderedTerms p f
      (smooth p) branches df (fun _ => unions _)
    refine ⟨U,dU,op,dim,fun x hx => ?_⟩
    obtain ⟨W,sub,opW,mem,g,_,same,⟨J⟩⟩ := jets x hx
    exact ⟨W,sub,opW,mem,⟨J.congr_on_open opW Subset.rfl same⟩⟩
  · intro rank p f A df inj
    exact definable_mixed_regularLocus_dimension d.ring F d.orderedTerms p f A inj
      (smooth (p+1)) (rank p) branches df (fun _ => unions _)

end GeneralizedEuler.Section3
