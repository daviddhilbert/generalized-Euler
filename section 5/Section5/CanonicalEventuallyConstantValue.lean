module

public import Section5.CanonicalOuterDiscGerms
public import Section5.DefinableRelations
public import Section3.CofinalValues
public import Section2.CanonicalHollyNormalForm
import all Section5.CanonicalPreparation
import all Section5.CanonicalTensorPresentation
import all Section2.RVCoordinatePrimitives
import all Section2.NativeCoordinateGraphs
import all Section2.ResiduePowerGraph
import all Section2.RecoveredValuedField
import all Section2.SortedStructure

set_option linter.style.haveILetI false

/-! Lemma 3.2 for every definable function on the valuation ring of a
canonical model. The two inputs of the Section 3 argument are derived
from definability of the graph. The separation of the value of the
output from the residue of the input is Lemma 2.23 (the value--residue
separation of RV formulas in Section 2), and the convex fibres come from
weak o-minimality, which follows from Holly normal form (Remark 2.38). -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)

/-- The order argument of Lemma 3.2. The rectangles cover all residues
of the input, so one unsigned value of the output occurs at unbounded
residues. Splitting by the sign of the output gives one signed value at
unbounded inputs, and a convex fibre then contains a tail of `O`. -/
theorem eventuallyConstantValue_of_unsigned_separation (σ : RVValueSection O) (f : K → K)
    (hsep : SeparatedSets (fun _ => True) (fun _ => True)
      {z : O.ValueGroupˣ × Residue O | ∃ x : K, x ∈ O ∧ rv O x = residueRV O z.2 ∧
        ((z.1 : O.ValueGroup) = unsignedValue O (rv O (f x)) ∨
          (rv O (f x) = 0 ∧ σ.representative z.1 = 1))})
    (htame : ∀ c : K,
      FiniteConvexUnion {x : O | signedValue O hO (rv O (f x)) = signedValue O hO (rv O c)}) :
    EventuallyConstantValue O hO (fun x : O => f x) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  set Y := {z : O.ValueGroupˣ × Residue O | ∃ x : K, x ∈ O ∧ rv O x = residueRV O z.2 ∧
    ((z.1 : O.ValueGroup) = unsignedValue O (rv O (f x)) ∨
      (rv O (f x) = 0 ∧ σ.representative z.1 = 1))} with hY
  have hproj : Prod.snd '' Y = univ := by
    apply eq_univ_of_forall
    intro r
    obtain ⟨x, hxO, hx⟩ : ∃ x : K, x ∈ O ∧ rv O x = residueRV O r := by
      by_cases hr : r = 0
      · exact ⟨0, O.zero_mem, by rw [hr, residueRV_zero, map_zero]⟩
      · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
        exact ⟨x, x.property, (residueRV_residue_of_ne_zero O x hr).symm⟩
    by_cases hf : rv O (f x) = 0
    · exact ⟨(1, r), ⟨x, hxO, hx, Or.inr ⟨hf, σ.representative_one⟩⟩, rfl⟩
    · have hne : unsignedValue O (rv O (f x)) ≠ 0 := by
        rw [unsignedValue_rv]
        exact (map_ne_zero O.valuation).mpr (fun h => hf ((rv_eq_zero_iff O).mpr h))
      exact ⟨(Units.mk0 _ hne, r), ⟨x, hxO, hx, Or.inl rfl⟩, rfl⟩
  have hu : ¬ BddAbove (Prod.snd '' Y) := by rw [hproj]; exact not_bddAbove_univ
  obtain ⟨γ, hγ⟩ := unbounded_section_of_separation hsep hu
  let A : Set O := {x | (γ : O.ValueGroup) = unsignedValue O (rv O (f x)) ∨
    (rv O (f x) = 0 ∧ σ.representative γ = 1)}
  have hA : ¬ BddAbove A := by
    rintro ⟨b, hb⟩
    apply hγ
    refine ⟨IsLocalRing.residue O b, ?_⟩
    rintro r ⟨x, hxO, hx, hc⟩
    have hres : IsLocalRing.residue O ⟨x, hxO⟩ = r := by
      have h := congrArg (rvResidue O) hx
      rwa [rvResidue_rv, totalResidue_of_mem O hxO, rvResidue_residueRV] at h
    rw [← hres]
    exact residue_monotone O hO (hb (show (⟨x, hxO⟩ : O) ∈ A from hc))
  have hsign : ∃ s : SignType, ¬ BddAbove {x : O | x ∈ A ∧ SignType.sign (f x) = s} := by
    by_contra! hb
    apply hA
    have hU : BddAbove (⋃ s : SignType, {x : O | x ∈ A ∧ SignType.sign (f x) = s}) := by
      simpa using (finite_univ.bddAbove_biUnion
        (S := fun s : SignType => {x : O | x ∈ A ∧ SignType.sign (f x) = s})).mpr (fun s _ => hb s)
    exact hU.mono (fun x hx => mem_iUnion.mpr ⟨SignType.sign (f x), (⟨hx, rfl⟩ : x ∈ A ∧ _)⟩)
  obtain ⟨s, hs⟩ := hsign
  obtain ⟨x₀, hx₀, -⟩ := not_bddAbove_iff.mp hs (0 : O)
  have nz {y : O} (hy : SignType.sign (f y) = s) (hz : s ≠ 0) : rv O (f y) ≠ 0 := by
    rw [Ne, rv_eq_zero_iff]
    intro h
    rw [h, sign_zero] at hy
    exact hz hy.symm
  have hsub : {x : O | x ∈ A ∧ SignType.sign (f x) = s} ⊆
      {x : O | signedValue O hO (rv O (f x)) = signedValue O hO (rv O (f x₀))} := by
    rintro x ⟨hxA, hxs⟩
    change signedValuation O hO (f x) = signedValuation O hO (f x₀)
    rw [signedValuation_eq_iff]
    refine ⟨hxs.trans hx₀.2.symm, ?_⟩
    rw [← unsignedValue_rv, ← unsignedValue_rv]
    by_cases hz : s = 0
    · rw [sign_eq_zero_iff.mp (hxs.trans hz), sign_eq_zero_iff.mp (hx₀.2.trans hz)]
    · rcases hxA with h | h
      · rcases hx₀.1 with h' | h'
        · exact h.symm.trans h'
        · exact (nz hx₀.2 hz h'.1).elim
      · exact (nz hxs hz h.1).elim
  have hfib : ¬ BddAbove
      {x : O | signedValue O hO (rv O (f x)) = signedValue O hO (rv O (f x₀))} :=
    fun h => hs (h.mono hsub)
  obtain ⟨b, hb⟩ := tail_of_unbounded_convex_union (htame (f x₀)) hfib
  exact ⟨b, fun x y hx hy => (hb x hx).trans (hb y hy).symm⟩

end Order

section Pieces

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- Lemma 2.23 for the value of the output against the residue of the
input. The RV relation between the leading term of the input and the
unsigned value of the output (with a marker for the output zero) is
definable, so its value--residue pullback is a finite union of
rectangles. Slice at residue one in the output and at value one in the
input. -/
theorem tail_value_residue_separated {JG JH : Language} [JG.Structure O.ValueGroupˣ]
    [JH.Structure (Residue O)]
    (Pr : RVCoordinatePresentation M JG JH univ univ)
    (σ : RVValueSection O) (decode : ∀ γ a, Pr.decode (γ,a) = σ.join γ a)
    (qe : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ χ : SortedFormula L E W, χ.IsQF ∧ ∀ v, χ.realize M v ↔ φ.realize M v)
    (inputs : ∀ i : Fin 2, SplitDefinable JG JH univ univ
      (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) (Fin 2) =>
        Pr.encode (Pr.decode (x.1 i,x.2 i)))))
    {P : ∀ s, Set (Z s)} (f : K → K)
    (graph : DefinableRelation M P (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ O ∧ f (a .vf 0) = b .vf 0)) :
    SeparatedSets (fun _ => True) (fun _ => True)
      {z : O.ValueGroupˣ × Residue O | ∃ x : K, x ∈ O ∧ rv O x = residueRV O z.2 ∧
        ((z.1 : O.ValueGroup) = unsignedValue O (rv O (f x)) ∨
          (rv O (f x) = 0 ∧ σ.representative z.1 = 1))} := by
  let C : SortedSubstructure M := ⟨fun _ => univ,fun _ _ _ => mem_univ _⟩
  let D : Set (Fin 2 → RV0 O) := {t | ∃ x y : K, (x ∈ O ∧ f x = y) ∧ rv O x = t 1 ∧
    (unsignedValue O (t 0) = unsignedValue O (rv O y) ∨ (rv O y = 0 ∧ t 0 = 1))}
  have hD : SortedDefinableOver M C.carrier {x : ∀ s, RVVariables (Fin 2) s → Z s | x .rv ∈ D} := by
    let V := RVVariables (Fin 2)
    let W := MixedVariables 2 Empty
    let Var := SumVariables V W
    let ren : ∀ s, SumVariables (MixedVariables 1 Empty) (MixedVariables 1 Empty) s → Var s
      | .vf => Sum.elim (fun _ => .inr 0) (fun _ => .inr 1)
      | .rv => Sum.elim Empty.elim Empty.elim
    have g₁ := (SortedDefinableOver.mono graph (fun _ => subset_univ _)).pullback_relabel ren
    let T := fun s => ((univ : Set (Z s)) : Type u) ⊕ Var s
    let xT : SortedTerm L E T .vf := .var (.inr (.inr 0))
    let yT : SortedTerm L E T .vf := .var (.inr (.inr 1))
    let t₀ : SortedTerm L E T .rv := .var (.inr (.inl 0))
    let t₁ : SortedTerm L E T .rv := .var (.inr (.inl 1))
    have g₂ : SortedDefinableOver M (fun _ => univ)
        {w : ∀ s, Var s → Z s | rv O (w .vf (.inr 0)) = w .rv (.inl 1)} := by
      refine ⟨.equal (rvOfVF xT) t₁, fun w => ?_⟩
      rw [SortedFormula.realize, eval_rvOfVF O hO power]
      rfl
    have g₃ : SortedDefinableOver M (fun _ => univ)
        {w : ∀ s, Var s → Z s |
          unsignedValue O (w .rv (.inl 0)) = unsignedValue O (rv O (w .vf (.inr 1)))} := by
      refine ⟨rvSameUnsignedValueFormula t₀ (rvOfVF yT),
        fun w => Iff.trans ?_ (realize_rvSameUnsignedValueFormula (L := L) O hO power _ _ _).symm⟩
      rw [eval_rvOfVF O hO power]
      rfl
    have g₄ : SortedDefinableOver M (fun _ => univ)
        {w : ∀ s, Var s → Z s | rv O (w .vf (.inr 1)) = 0} := by
      refine ⟨.equal (rvOfVF yT) rvZeroTerm, fun w => ?_⟩
      rw [SortedFormula.realize, eval_rvOfVF O hO power]
      rfl
    have g₅ : SortedDefinableOver M (fun _ => univ)
        {w : ∀ s, Var s → Z s | w .rv (.inl 0) = 1} :=
      ⟨.equal t₀ rvOneTerm, fun _ => Iff.rfl⟩
    have proj := definable_project_mixed (g₁.inter (g₂.inter (g₃.union (g₄.inter g₅))))
    convert proj using 1
    ext t
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, h₁, h₂⟩
      refine ⟨fieldTupleAssignment ![x, y], ⟨hx, hy⟩, h₁, ?_⟩
      rcases h₂ with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro ⟨y, ⟨hx, hy⟩, h₁, h₂⟩
      refine ⟨y .vf 0, y .vf 1, ⟨hx, hy⟩, h₁, ?_⟩
      rcases h₂ with h | h
      · exact Or.inl h
      · exact Or.inr h
  have separated := Pr.separated_rv_pullback C hD (fun φ => qe φ)
    (fun _ => ⟨mem_univ _,mem_univ _⟩) inputs
  let g (γ : O.ValueGroupˣ) : Fin 2 → O.ValueGroupˣ := Fin.cases γ (fun _ => 1)
  let q (a : Residue O) : Fin 2 → Residue O := Fin.cases 1 (fun _ => a)
  have split := SeparatedSets.preimage g q (left' := fun _ => True) (right' := fun _ => True)
    (fun _ => trivial) (fun _ => trivial) separated
  convert split using 1
  have dec₀ (γ : O.ValueGroupˣ) (a : Residue O) : Pr.decode (g γ 0,q a 0) = σ.representative γ := by
    rw [decode]
    change σ.representative γ * residueRV O 1 = _
    rw [residueRV_one]
    exact @mul_one (RV0 O) _ _
  have dec₁ (γ : O.ValueGroupˣ) (a : Residue O) : Pr.decode (g γ 1,q a 1) = residueRV O a := by
    rw [decode]
    exact σ.join_one a
  ext ⟨γ,a⟩
  change _ ↔ (fun i => Pr.decode (g γ i,q a i)) ∈ D
  simp only [D, mem_ofPred_eq, dec₀, dec₁, σ.unsignedValue_representative]
  constructor
  · rintro ⟨x, hx, h₁, h₂⟩
    exact ⟨x, f x, ⟨hx, rfl⟩, h₁, h₂⟩
  · rintro ⟨x, y, ⟨hx, rfl⟩, h₁, h₂⟩
    exact ⟨x, hx, h₁, h₂⟩

/-- Weak o-minimality for the fibres of the signed value of the output.
Each fibre is definable with one field parameter, so it is a finite
union of convex sets. -/
theorem tail_signed_fibre_convex {I : QuotientInterpretation (convexLanguage L) L E}
    {P : ∀ s, Set (Z s)} (f : K → K)
    (graph : DefinableRelation M P (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ O ∧ f (a .vf 0) = b .vf 0)) :
    letI := convexStructure O L
    (∀ B : Set K, (univ : Set K).Definable₁ (convexLanguage L) B → FiniteConvexUnion B) →
    ∀ (R : RealizesQuotientInterpretation I (A := K) M), (∀ x, R.rep .vf x = x) →
    ∀ c : K,
      FiniteConvexUnion {x : O | signedValue O hO (rv O (f x)) = signedValue O hO (rv O c)} := by
  letI := convexStructure O L
  intro weak R idVF c
  have hR : DefinableRelation M (fun _ => univ) (fun a b : fieldAssignment 1 Z =>
      a .vf 0 ∈ O ∧ f (a .vf 0) = b .vf 0) :=
    SortedDefinableOver.mono graph (fun _ => subset_univ _)
  have hc : SortedDefinableOver M (fun _ => univ)
      {y : fieldAssignment 1 Z | signedValue O hO (rv O (y .vf 0)) = signedValue O hO (rv O c)} := by
    let T := fun s => ((univ : Set (Z s)) : Type u) ⊕ MixedVariables 1 Empty s
    let yT : SortedTerm L E T .vf := .var (.inr 0)
    let cT : SortedTerm L E T .vf := .var (.inl ⟨c,mem_univ _⟩)
    refine ⟨rvSameSignedValueFormula (rvOfVF yT) (rvOfVF cT),
      fun y => Iff.trans ?_ (realize_rvSameSignedValueFormula (L := L) O hO power _ _ _).symm⟩
    rw [eval_rvOfVF O hO power, eval_rvOfVF O hO power]
    rfl
  have pre := hR.preimage hc
  let B := {z : K | z ∈ O ∧ signedValue O hO (rv O (f z)) = signedValue O hO (rv O c)}
  have dB : SortedDefinableOver M (fun _ => univ)
      {w : ∀ s, MixedVariables 1 Empty s → Z s | w .vf 0 ∈ B} := by
    convert pre using 1
    ext w
    constructor
    · rintro ⟨hw, hv⟩
      exact ⟨fieldTupleAssignment (fun _ => f (w .vf 0)), hv, hw, rfl⟩
    · rintro ⟨y, hy, hw, he⟩
      refine ⟨hw, ?_⟩
      change signedValue O hO (rv O (y .vf 0)) = _ at hy
      rw [he]
      exact hy
  obtain ⟨n,C,conv,eqB⟩ := weak B (valued_definable_of_sorted_field_set O hO power B dB R idVF)
  refine ⟨n,fun i => Subtype.val ⁻¹' C i,
    fun i => ⟨fun a ha a' ha' z hz => (conv i).out ha ha' ⟨hz.1,hz.2⟩⟩,?_⟩
  ext z
  rw [mem_iUnion]
  change _ ↔ ∃ i, z.val ∈ C i
  rw [← mem_iUnion (s := C), ← eqB]
  exact ⟨fun h => ⟨z.property, h⟩, fun h => h.2⟩

end Pieces

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E] {K : Type u}
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

/-- Lemma 3.2 for a function whose graph on `O` is definable with any
parameters `P`. The inputs are those of the main theorem: the canonical
quantifier elimination for the value--residue separation (Lemma 2.23),
and van den Dries (1997), Proposition 7.6, with Tyne's valuation
property for Holly normal form (Remark 2.38), which gives weak
o-minimality. -/
theorem canonical_eventuallyConstantValue_of_parameters [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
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
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (P : ∀ s, Set (CanonicalSort d.ring s)) (f : K → K),
      DefinableRelation d.structureOn P (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
        a .vf 0 ∈ d.ring ∧ f (a .vf 0) = b .vf 0) →
      EventuallyConstantValue d.ring d.convex (fun x : d.ring => f x) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := convexStructure d.ring L
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  intro P f graph
  let O := d.ring
  let M := d.structureOn
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨R,idVF,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ,q,eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ,q,fun v => (eq (⟨_,M,v,fun s => by cases s <;> exact ⟨0⟩,models⟩ : Tc.PointedModel W)).symm⟩
  -- weak o-minimality from Holly normal form (Remark 2.38)
  have holly := d.canonical_unaryValuativeSet hd presentation residueModel powers tyne vanDenDries
  have weak := canonical_weak_of_holly d holly
  -- the value--residue coordinates of Lemma 2.23
  have residueTerms := d.residueOrderedTerms hd
  obtain ⟨residuePowers,_⟩ := powers (Residue O) residueTerms hd.1.residueModel
  let g := d.powers
  let Pw := d.rvPowers
  letI := unsignedValueModule O g.pow Pw.pow Pw.agrees g.zero g.one g.add g.mul Pw.units
  letI := positiveRVModule O g.pow Pw.pow Pw.agrees g.zero g.one g.add g.mul
  obtain ⟨σ,_,commutes⟩ := exists_rvValueSection_preserving_base_and_powers O g.pow Pw.pow
    Pw.agrees g.zero g.one g.add g.mul Pw.units (⊥ : Submodule E (Additive (PositiveRV O)))
  have dpow (e : E) (r : Fin 2 → Residue O) :
      (powerGraph e).Realize r ↔ rvResidue O (Pw.pow e (residueRV O (r 0))) = r 1 := by
    rw [namedRVPower_residue_eq O d.convex d.orderedTerms g Pw (canonical_powers_continuous d powers)
      hd.1.matching residuePowers residueTerms]
    exact residuePowers.defines e r
  let defCoords := nativeRVCoordinateDefinability O d.convex univ univ (mem_univ _) (mem_univ _)
    (mem_univ _) Pw.pow powerGraph residueTerms dpow
  let coords := σ.canonicalCoordinatePresentation defCoords g.pow Pw.agrees Pw.offPositive Pw.units
    commutes
  exact eventuallyConstantValue_of_unsigned_separation d.ring d.convex σ f
    (tail_value_residue_separated d.ring d.convex d.rvPowers.pow coords σ (fun _ _ => rfl) qe
      (fun i => σ.separated_decoded_coordinate_graph defCoords i) f graph)
    (tail_signed_fibre_convex d.ring d.convex d.rvPowers.pow f graph weak R idVF)

/-- Lemma 3.2 over the fixed two-sorted base. Let `f` be a function on
the valuation ring `O` whose graph is definable over the base `S`. Then
there is `a ∈ O` such that the signed value of `f` is constant on all
`b > a` in `O`. The inputs are those of the main theorem
`generalized_euler_main_canonical`. The proof works for any parameters
(`canonical_eventuallyConstantValue_of_parameters`), and it does not use
that the base has a nontrivial value. -/
theorem canonical_eventuallyConstantValue [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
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
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T F) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn) (f : K → K),
      DefinableRelation d.structureOn S.carrier (fun a b : fieldAssignment 1 (CanonicalSort d.ring) =>
        a .vf 0 ∈ d.ring ∧ f (a .vf 0) = b .vf 0) →
      ∃ a : d.ring, ∀ b c : d.ring, a < b → a < c →
        signedValue d.ring d.convex (rv d.ring (f b)) = signedValue d.ring d.convex (rv d.ring (f c)) :=
  fun S f graph => canonical_eventuallyConstantValue_of_parameters d hd hQE hQEv hOM presentation
    pair residueModel powers pullback wilkie exchange tyne vanDenDries S.carrier f graph

end Canonical

end GeneralizedEuler.Section5
