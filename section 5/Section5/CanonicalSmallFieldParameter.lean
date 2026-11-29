module

public import Section5.CanonicalPolydiscImages
public import Section3.CanonicalSmallParameters
import all Section3.DiscParameters

/-! Lemma 3.18 in the form of the paper. An open polydisc that is atomic
over the original small base and its own codes stays atomic after naming
any nonzero field element of sufficiently small valuation. The value
transfer used in the paper's proof (3.12 over the code) is supplied by
the immediate automorphisms of Lemma 3.15, which fix every RV element;
the two germs come from weak o-minimality, and the common bound from
field saturation. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

section Mono

variable {K₀ : Type u} [Field K₀] [LinearOrder K₀] [IsStrictOrderedRing K₀]
  {L₀ : Language} [L₀.Structure K₀] {E₀ : Type*} {O : ValuationSubring K₀} [L₀.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E₀ → RV0 O → RV0 O}

/-- Definability over named disc codes survives enlarging the base. -/
theorem definableWithDiscParameters_mono {P Q : ∀ s, Set (CanonicalSort O s)} (hPQ : ∀ s, P s ⊆ Q s)
    {m : ℕ} {closed : Fin m → Bool} {D : Fin m → DiscCode O}
    {V : TCsort → Type*} {A : Set (∀ s, V s → CanonicalSort O s)}
    (h : definableWithDiscParameters (L := L₀) O hO power P closed D A) :
    definableWithDiscParameters (L := L₀) O hO power Q closed D A := by
  obtain ⟨φ,hφ⟩ := h
  let rename (s : TCsort) : (P s : Type u) ⊕ (Fin m ⊕ V s) → (Q s : Type u) ⊕ (Fin m ⊕ V s) :=
    Sum.map (fun x => ⟨x.val,hPQ s x.property⟩) id
  refine ⟨φ.relabel rename,fun c t rep x => ?_⟩
  rw [hφ c t rep x,SortedFormula.realize_relabel]
  apply Iff.of_eq
  congr 1
  funext s j
  rcases j with p | j <;> rfl

end Mono

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- Lemma 3.18. In the canonical saturated elementary extension, for
every small base `S` and every open polydisc that generates a type over
`S` and its codes, there is a positive value `β` such that the polydisc
is atomic over `S`, its codes and `e`, for every nonzero `e` with
valuation below `β` (that is, `|e| > β` in the paper's additive order). -/
theorem canonical_elementary_extension_atomic_after_small_field_parameter [T.IsUniversal]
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
       ∀ (S : SortedSubstructure m.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
       ∀ {n : ℕ} (a : Fin n → N) (r : Fin n → m.ring.ValueGroup) (hr : ∀ j, r j ≠ 0),
       let D (j : Fin n) : DiscCode m.ring := openDiscCode m.ring (a j) (r j) (hr j)
       let A := {x : Fin n → N | ∀ j, x j ∈ openDisc m.ring (a j) (r j)}
       let tests (Q : ∀ s, Set (CanonicalSort m.ring s)) :=
         {U : Set (Fin n → N) | definableWithDiscParameters (L := L)
           m.ring m.convex m.rvPowers.pow Q (fun _ => false) D
           {z : fieldAssignment n (CanonicalSort m.ring) | z .vf ∈ U}}
       GeneratesType (tests S.carrier) A →
       AtomicOver (tests S.carrier) A ∧
       ∃ β : m.ring.ValueGroup, 0 < β ∧ ∀ e : N, e ≠ 0 → m.ring.valuation e < β →
         AtomicOver (tests (fun | .vf => insert e (S.carrier .vf) | .rv => S.carrier .rv)) A) := by
  letI := d.field
  obtain ⟨N,m,e,hm,elem,H⟩ := canonical_elementary_extension_preserves_disc_atomicity d hd hQE hQEv
    hOM presentation pair residueModel powers pullback wilkie exchange tyne weak hμ
  refine ⟨N,m,e,hm,elem,?_⟩
  letI := m.field
  letI := m.order
  letI := m.orderedRing
  letI := m.languageStructure
  letI := m.residueStructure
  intro S hS n a r hr D A tests atom
  have proper : m.ring.valuation.IsNontrivial := by
    letI := residueLinearOrder m.ring m.convex
    letI := Preorder.topology N
    letI := Preorder.topology (Residue m.ring)
    exact hm.1.nontrivial
  letI := m.powers.value_denselyOrdered m.ring proper
  choose z hz using fun j => m.ring.valuation_surjective (r j)
  let t (j : Fin n) : RV0 m.ring := rv m.ring (z j)
  have points (j : Fin n) : (D j).points m.ring = openDisc m.ring (a j) (r j) :=
    openDiscCode_points m.ring (a j) (r j) (hr j)
  have rep : representsDiscTuple m.ring (fun _ => false) D a t := by
    intro j
    change (D j).points m.ring = openDisc m.ring (a j) (unsignedValue m.ring (t j))
    rw [points j]
    simp only [t,unsignedValue_rv,hz]
  have nontrivial (j : Fin n) : ((D j).points m.ring).Nontrivial := by
    rw [points j]
    exact openDisc_nontrivial m.ring (a j) (hr j)
  have hA : {x : Fin n → N | ∀ i, x i ∈ (D i).points m.ring} = A := by
    ext x
    simp only [points,A,mem_ofPred_eq]
  have defA : A ∈ tests S.carrier := by
    have h := named_open_polydisc_definition m S D id
    change definableWithDiscParameters (L := L) m.ring m.convex m.rvPowers.pow S.carrier (fun _ => false) D
      {z : fieldAssignment n (CanonicalSort m.ring) | z .vf ∈ A}
    rw [← hA]
    exact h
  obtain ⟨β,hβ,uniform⟩ := H S.carrier hS D a t rep nontrivial (by rw [hA]; exact atom)
  refine ⟨⟨defA,atom⟩,β,hβ,fun e ne small => ⟨?_,?_⟩⟩
  · exact definableWithDiscParameters_mono (fun s => by cases s; exacts [subset_insert _ _,Subset.rfl]) defA
  · have u := uniform e small ne
    rw [hA] at u
    exact u

end GeneralizedEuler.Section5
