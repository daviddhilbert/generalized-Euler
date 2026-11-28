module

public import Section5.CanonicalTensorPresentation
public import Section3.SeparatedDiscGerms
public import Section3.FixedBaseOrientation
import all Section5.CanonicalTensorPresentation
import all Section2.RVCoordinatePrimitives
import all Section2.NativeCoordinateGraphs
import all Section2.ResiduePowerGraph
import all Section2.RecoveredValuedField
import all Section2.SortedStructure
import all Section3.FieldCalculusDefinability

set_option linter.style.haveILetI false

/-! Lemma 3.9 for a definable residue-valued function on an open disc.
The two inputs of `outer_disc_germs_of_separation` are derived from
definability of the graph: weak o-minimality of the valued field gives
the convex cells, and the value–residue separation of RV formulas
(Section 2) gives the finite rectangle decomposition. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

section Pieces

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- A set of field elements defined in the two-sorted structure, with
any parameters, is definable in the one-sorted valued field. RV
parameters are replaced by field representatives. -/
theorem valued_definable_of_sorted_field_set {I : QuotientInterpretation (convexLanguage L) L E}
    {Q : ∀ s, Set (Z s)} (B : Set K)
    (hB : SortedDefinableOver M Q {w : ∀ s, MixedVariables 1 Empty s → Z s | w .vf 0 ∈ B}) :
    letI := convexStructure O L
    ∀ (R : RealizesQuotientInterpretation I (A := K) M), (∀ x, R.rep .vf x = x) →
      (univ : Set K).Definable₁ (convexLanguage L) B := by
  letI := convexStructure O L
  intro R idVF
  obtain ⟨φ,hφ⟩ := hB
  let V := fun s => (Q s : Type u) ⊕ MixedVariables 1 Empty s
  let ren : TaggedVar V → (univ : Set K) ⊕ Fin 1
    | ⟨.vf,.inl q⟩ => .inl ⟨q.val,mem_univ _⟩
    | ⟨.rv,.inl q⟩ => .inl ⟨(R.surjective .rv q.val).choose,mem_univ _⟩
    | ⟨.vf,.inr i⟩ => .inr i
    | ⟨.rv,.inr e⟩ => e.elim
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨(I.translate φ).relabel ren,Set.ext fun a => ?_⟩
  change a 0 ∈ B ↔ ((I.translate φ).relabel ren).Realize (Sum.elim Subtype.val a)
  rw [Formula.realize_relabel,R.realize_translate]
  let w : ∀ s, MixedVariables 1 Empty s → Z s
    | .vf => a
    | .rv => Empty.elim
  have same : R.assignment (Sum.elim Subtype.val a ∘ ren) = fun s => Sum.elim Subtype.val (w s) := by
    funext s j
    rw [RealizesQuotientInterpretation.assignment_apply]
    cases s with
    | vf =>
      rcases j with q | i
      · exact idVF _
      · exact idVF _
    | rv =>
      rcases j with q | e
      · exact (R.surjective .rv q.val).choose_spec
      · exact e.elim
  rw [same]
  exact hφ w

/-- The convex cells on either side of the centre, from weak
o-minimality of the valued field (van den Dries–Lewenberg). -/
theorem disc_side_cells (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {I : QuotientInterpretation (convexLanguage L) L E}
    {P : ∀ s, Set (Z s)} (c : K) (r : O.ValueGroup) (f : K → Residue O)
    (graph : SortedDefinableOver M P {w : ∀ s, MixedVariables 1 (Fin 1) s → Z s |
      w .vf 0 ∈ openDisc O c r ∧ w .rv 0 = residueRV O (f (w .vf 0))}) :
    letI := convexStructure O L
    HasValuedUnaryConvexity L O →
    ∀ (R : RealizesQuotientInterpretation I (A := K) M), (∀ x, R.rep .vf x = x) →
    ∀ (b : Bool) (w : Residue O),
      FiniteConvexUnion {x : positiveDiscSide O r | f (if b then c - x.val else c + x.val) = w} := by
  letI := convexStructure O L
  intro weak R idVF b w
  obtain ⟨φ,hφ⟩ := graph
  let V := fun s => ((univ : Set (Z s)) : Type u) ⊕ MixedVariables 1 Empty s
  let x : SortedTerm L E V .vf := .var (.inr 0)
  let cT : SortedTerm L E V .vf := .var (.inl ⟨c,mem_univ _⟩)
  let y : SortedTerm L E V .vf := if b then vfSubTerm F cT x else vfAddTerm F cT x
  have hy (v : ∀ s, MixedVariables 1 Empty s → Z s) :
      y.realize M (fun s => Sum.elim Subtype.val (v s)) = if b then c - v .vf 0 else c + v .vf 0 := by
    cases b
    · change (vfAddTerm F cT x).realize M _ = _
      rw [realize_vfAddTerm O hO power hF]
      rfl
    · change (vfSubTerm F cT x).realize M _ = _
      rw [realize_vfSubTerm O hO power hF]
      rfl
  let sub : ∀ s, (P s : Type u) ⊕ MixedVariables 1 (Fin 1) s → SortedTerm L E V s
    | _, .inl p => .var (.inl ⟨p.val,mem_univ _⟩)
    | .vf, .inr _ => y
    | .rv, .inr _ => .var (.inl ⟨residueRV O w,mem_univ _⟩)
  obtain ⟨pos,hpos⟩ := exists_pos_formula O hO power F hF x
  let B := {z : K | 0 < z ∧ (if b then c - z else c + z) ∈ openDisc O c r ∧
    f (if b then c - z else c + z) = w}
  have dB : SortedDefinableOver M (fun _ => univ)
      {v : ∀ s, MixedVariables 1 Empty s → Z s | v .vf 0 ∈ B} := by
    refine ⟨pos.conjunction (substituteSortedTerms sub φ),fun v => ?_⟩
    rw [SortedFormula.realize_conjunction,realize_substituteSortedTerms,hpos]
    let g : ∀ s, MixedVariables 1 (Fin 1) s → Z s
      | .vf => fun _ => if b then c - v .vf 0 else c + v .vf 0
      | .rv => fun _ => residueRV O w
    have eq : (fun s i => (sub s i).realize M (fun s => Sum.elim Subtype.val (v s))) =
        fun s => Sum.elim Subtype.val (g s) := by
      funext s i
      rcases i with p | i
      · cases s <;> rfl
      · cases s
        · exact hy _
        · rfl
    rw [eq,← hφ g]
    change 0 < v .vf 0 ∧ (if b then c - v .vf 0 else c + v .vf 0) ∈ openDisc O c r ∧
        f (if b then c - v .vf 0 else c + v .vf 0) = w ↔
      0 < v .vf 0 ∧ (if b then c - v .vf 0 else c + v .vf 0) ∈ openDisc O c r ∧
        residueRV O w = residueRV O (f (if b then c - v .vf 0 else c + v .vf 0))
    rw [(residueRV_injective O).eq_iff,eq_comm (a := w)]
  obtain ⟨n,C,conv,eqB⟩ := weak B (valued_definable_of_sorted_field_set O hO power B dB R idVF)
  refine ⟨n,fun i => Subtype.val ⁻¹' C i,fun i => ⟨fun a ha a' ha' z hz => (conv i).out ha ha' ⟨hz.1,hz.2⟩⟩,?_⟩
  ext z
  rw [mem_iUnion]
  change f _ = w ↔ ∃ i, z.val ∈ C i
  rw [← mem_iUnion (s := C),← eqB]
  have disc : (if b then c - z.val else c + z.val) ∈ openDisc O c r := by
    cases b
    · change O.valuation (c + z.val - c) < r
      simpa only [add_sub_cancel_left] using z.property.2
    · change O.valuation (c - z.val - c) < r
      simpa only [sub_sub_cancel_left,Valuation.map_neg] using z.property.2
  exact ⟨fun h => ⟨z.property.1,disc,h⟩,fun h => h.2.2⟩

/-- Orthogonality of value group and residue field for the shell value
and the residue output, from the separation of RV formulas into value
and residue coordinates (Section 2). -/
theorem disc_side_separated {JG JH : Language} [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)]
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (Pr : RVCoordinatePresentation M JG JH univ univ)
    (S : RVValueSection O) (decode : ∀ γ a, Pr.decode (γ,a) = S.join γ a)
    (qe : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
      ∃ χ : SortedFormula L E W, χ.IsQF ∧ ∀ v, χ.realize M v ↔ φ.realize M v)
    (inputs : ∀ i : Fin 2, SplitDefinable JG JH univ univ
      (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) (Fin 2) =>
        Pr.encode (Pr.decode (x.1 i,x.2 i)))))
    {P : ∀ s, Set (Z s)} (c : K) (r : O.ValueGroup) (f : K → Residue O)
    (graph : SortedDefinableOver M P {w : ∀ s, MixedVariables 1 (Fin 1) s → Z s |
      w .vf 0 ∈ openDisc O c r ∧ w .rv 0 = residueRV O (f (w .vf 0))}) (b : Bool) :
    SeparatedSets (fun _ => True) (fun _ => True)
      (range fun x : positiveDiscSide O r => (O.valuation x.val,f (if b then c - x.val else c + x.val))) := by
  let C : SortedSubstructure M := ⟨fun _ => univ,fun _ _ _ => mem_univ _⟩
  let side (y : K) : Prop := if b then y < c else c < y
  let D : Set (Fin 2 → RV0 O) := {t | ∃ y : K, (y ∈ openDisc O c r ∧ t 1 = residueRV O (f y)) ∧
    side y ∧ unsignedValue O (t 0) = unsignedValue O (rv O (y - c))}
  have hD : SortedDefinableOver M C.carrier {x : ∀ s, RVVariables (Fin 2) s → Z s | x .rv ∈ D} := by
    let W := AddSortedVar (RVVariables (Fin 2)) .vf
    let ren : ∀ s, MixedVariables 1 (Fin 1) s → W s
      | .vf => fun _ => .inr ⟨rfl⟩
      | .rv => fun _ => .inl 1
    have g₁ := (graph.mono (fun _ => subset_univ _)).pullback_relabel ren
    let yT : SortedTerm L E (fun s => ((univ : Set (Z s)) : Type u) ⊕ W s) .vf := .var (.inr (.inr ⟨rfl⟩))
    let cT : SortedTerm L E (fun s => ((univ : Set (Z s)) : Type u) ⊕ W s) .vf :=
      .var (.inl ⟨c,mem_univ _⟩)
    have g₂ : SortedDefinableOver M (fun _ => univ)
        {x : ∀ s, W s → Z s | side (x .vf (.inr ⟨rfl⟩))} := by
      cases b
      · obtain ⟨ψ,hψ⟩ := exists_lt_formula O hO power F hF cT yT
        refine ⟨ψ,fun x => ?_⟩
        rw [hψ]
        simp only [side,mem_ofPred_eq,Bool.false_eq_true,↓reduceIte]
        rfl
      · obtain ⟨ψ,hψ⟩ := exists_lt_formula O hO power F hF yT cT
        refine ⟨ψ,fun x => ?_⟩
        rw [hψ]
        simp only [side,mem_ofPred_eq,↓reduceIte]
        rfl
    have g₃ : SortedDefinableOver M (fun _ => univ) {x : ∀ s, W s → Z s |
        unsignedValue O (x .rv (.inl 0)) = unsignedValue O (rv O (x .vf (.inr ⟨rfl⟩) - c))} := by
      refine ⟨rvSameUnsignedValueFormula (.var (.inr (.inl 0))) (rvOfVF (vfSubTerm F yT cT)),
        fun x => Iff.trans ?_ (realize_rvSameUnsignedValueFormula (L := L) O hO power _ _ _).symm⟩
      have hr : (rvOfVF (vfSubTerm F yT cT)).realize M (fun s => Sum.elim Subtype.val (x s)) =
          rv O (x .vf (.inr ⟨rfl⟩) - c) := by
        rw [eval_rvOfVF O hO power,realize_vfSubTerm O hO power hF]
        rfl
      rw [hr]
      rfl
    have proj := (g₁.inter (g₂.inter g₃)).project_one .vf
    convert proj using 1
    ext x
    exact Iff.rfl
  have separated := Pr.separated_rv_pullback C hD (fun φ => qe φ) (fun _ => ⟨mem_univ _,mem_univ _⟩) inputs
  let g (γ : O.ValueGroupˣ) : Fin 2 → O.ValueGroupˣ := Fin.cases γ (fun _ => 1)
  let q (a : Residue O) : Fin 2 → Residue O := Fin.cases 1 (fun _ => a)
  have split := SeparatedSets.preimage g q (left' := fun _ => True) (right' := fun _ => True)
    (fun _ => trivial) (fun _ => trivial) separated
  have img := SeparatedSets.image (fun γ : O.ValueGroupˣ => (γ : O.ValueGroup)) id
    (left' := fun _ => True) (right' := fun _ => True) (fun _ => trivial) (fun _ => trivial) split
  convert img using 1
  have dec₀ (γ : O.ValueGroupˣ) (a : Residue O) :
      unsignedValue O (Pr.decode (g γ 0,q a 0)) = γ := by
    rw [decode]
    change unsignedValue O (S.join γ 1) = _
    rw [RVValueSection.join,map_mul,residueRV_one,map_one,mul_one,S.unsignedValue_representative]
  have dec₁ (γ : O.ValueGroupˣ) (a : Residue O) : Pr.decode (g γ 1,q a 1) = residueRV O a := by
    rw [decode]
    exact S.join_one a
  ext ⟨γ,a⟩
  constructor
  · rintro ⟨x,hx⟩
    simp only [Prod.mk.injEq] at hx
    have nz : O.valuation x.val ≠ 0 := (map_ne_zero O.valuation).mpr x.property.1.ne'
    refine ⟨(Units.mk0 _ nz,a),?_,Prod.ext hx.1 rfl⟩
    show (fun i => Pr.decode (g (Units.mk0 _ nz) i,q a i)) ∈ D
    refine ⟨if b then c - x.val else c + x.val,⟨?_,?_⟩,?_,?_⟩
    · cases b
      · change O.valuation (c + x.val - c) < r
        simpa only [add_sub_cancel_left] using x.property.2
      · change O.valuation (c - x.val - c) < r
        simpa only [sub_sub_cancel_left,Valuation.map_neg] using x.property.2
    · show Pr.decode (g (Units.mk0 _ nz) 1,q a 1) = _
      rw [dec₁,hx.2]
    · cases b
      · exact lt_add_of_pos_right c x.property.1
      · exact sub_lt_self c x.property.1
    · show unsignedValue O (Pr.decode (g (Units.mk0 _ nz) 0,q a 0)) = _
      rw [dec₀,unsignedValue_rv]
      cases b
      · simp only [Units.val_mk0,Bool.false_eq_true,ite_false,add_sub_cancel_left]
      · simp only [Units.val_mk0,ite_true,sub_sub_cancel_left,Valuation.map_neg]
  · rintro ⟨⟨γ',a'⟩,mem,eq⟩
    simp only [Prod.map,id,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨y,⟨disc,out⟩,hs,val⟩ := mem
    replace out : Pr.decode (g γ' 1,q a' 1) = residueRV O (f y) := out
    replace val : unsignedValue O (Pr.decode (g γ' 0,q a' 0)) = unsignedValue O (rv O (y - c)) := val
    rw [dec₁,(residueRV_injective O).eq_iff] at out
    rw [dec₀,unsignedValue_rv] at val
    have disc' : O.valuation (y - c) < r := disc
    cases b
    · have pos : 0 < y - c := sub_pos.mpr hs
      refine ⟨⟨y - c,pos,disc'⟩,Prod.ext val.symm ?_⟩
      change f (c + (y - c)) = a'
      rw [add_sub_cancel,out]
    · have pos : 0 < c - y := sub_pos.mpr hs
      have v : O.valuation (c - y) = O.valuation (y - c) := by
        rw [← neg_sub y c,Valuation.map_neg]
      refine ⟨⟨c - y,pos,v ▸ disc'⟩,Prod.ext (v.trans val.symm) ?_⟩
      change f (c - (c - y)) = a'
      rw [sub_sub_cancel,out]

end Pieces

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E] {K : Type u}
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)}

/-- Lemma 3.9. Let `f` be a residue-valued function on the open disc of
radius `r ≠ 0` about `c`, whose graph on the disc is definable with
parameters `P` (any parameters are allowed; the conclusion does not
mention definability). Then there is a proper open subdisc about `c`
outside of which `f` is constant on each side of `c`. The inputs are
weak o-minimality of the valued field (`HasValuedUnaryConvexity`,
van den Dries–Lewenberg) and the canonical quantifier elimination. -/
theorem canonical_outer_disc_germs [T.IsUniversal]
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
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    HasValuedUnaryConvexity L d.ring →
    ∀ (P : ∀ s, Set (CanonicalSort d.ring s)) (c : K) {r : d.ring.ValueGroup}, r ≠ 0 →
    ∀ f : K → Residue d.ring,
      SortedDefinableOver d.structureOn P
        {w : ∀ s, MixedVariables 1 (Fin 1) s → CanonicalSort d.ring s |
          w .vf 0 ∈ openDisc d.ring c r ∧ w .rv 0 = residueRV d.ring (f (w .vf 0))} →
      ∃ β, β ≠ 0 ∧ openDisc d.ring c β ⊂ openDisc d.ring c r ∧ ∃ u v : Residue d.ring,
        (∀ x ∈ openDisc d.ring c r \ openDisc d.ring c β, x < c → f x = u) ∧
        (∀ x ∈ openDisc d.ring c r \ openDisc d.ring c β, c < x → f x = v) := by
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
  intro weak P c r hr f graph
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
  have proper : d.ring.valuation.IsNontrivial := hd.1.nontrivial
  letI := d.powers.value_denselyOrdered d.ring proper
  exact outer_disc_germs_of_separation d.ring d.convex hr c f
    (fun b => disc_side_separated d.ring d.convex d.rvPowers.pow F d.orderedTerms coords σ
      (fun _ _ => rfl) qe (fun i => σ.separated_decoded_coordinate_graph defCoords i) c r f graph b)
    (disc_side_cells d.ring d.convex d.rvPowers.pow F d.orderedTerms c r f graph weak R idVF)

end Canonical

end GeneralizedEuler.Section5
