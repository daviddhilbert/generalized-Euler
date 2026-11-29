module

public import Section5.CanonicalNamedPolydiscImages
public import Section3.SaturatedAtomicDisc
public import Section2.CanonicalHollyNormalForm
import all Section5.CanonicalPreparation
import all Section3.DiscParameters
import all Section3.DiscAtomicSlices
import all Section3.DiscGraphImages
import all Section3.SaturatedAtomicDisc
import all Section2.DiscCodes

/-! Lemma 3.22 over the fixed two-sorted base. The base may name RV
elements without field representatives in the base. Fixing a field
representative of each of them gives a small field parameter set `P`;
a sorted formula over the base and named disc codes becomes a field
formula over `P` that works for every choice of field representatives
of the codes (centers and radius representatives). The saturated form
of the lemma over `P` then gives the atom, and the translation transfers
its atomicity back to the two-sorted base, the code of the disc and the
value `β`. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

/-- Field representatives of a tuple of disc codes: a center and a field
element whose valuation is the radius, for each code. -/
@[expose] def discCodeRepresentatives {K : Type*} [Field K] (O : ValuationSubring K) {n : ℕ}
    (closed : Fin n → Bool) (D : Fin n → DiscCode O) : Set (Fin n ⊕ Fin n → K) :=
  {a | ∀ i, (D i).points O = (if closed i then closedDisc else openDisc) O
    (a (.inl i)) (O.valuation (a (.inr i)))}

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- A sorted definition over a two-sorted base and named disc codes is a
field definition over any field parameter set containing the base field
and a representative of every base RV element, uniformly in the field
representatives of the codes. -/
theorem overRepresentativeClass_of_definableWithDiscParameters {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (S : SortedSubstructure d.structureOn) (P : Set K), S.carrier .vf ⊆ P →
      (∀ t ∈ S.carrier .rv, ∃ p ∈ P, rv d.ring p = t) →
    ∀ {n m : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring) (U : Set (Fin m → K)),
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment m (CanonicalSort d.ring) | w .vf ∈ U} →
    OverRepresentativeClass (L := convexLanguage L) P (discCodeRepresentatives d.ring closed D) U := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S P sub reps n m closed D U hU
  classical
  obtain ⟨φ, hφ⟩ := hU
  obtain ⟨R, idVF, repRV, _⟩ := d.realizes_interpretedTheory hd presentation
  let O := d.ring
  let V (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables m Empty s)
  let θ := (presentation.interpretation graph).translate φ
  choose lift liftMem liftRv using reps
  let ren : TaggedVar V → (P : Type u) ⊕ (Fin m ⊕ (Fin n ⊕ Fin n))
    | ⟨.vf, .inl b⟩ => .inl ⟨b.val, sub b.property⟩
    | ⟨.rv, .inl t⟩ => .inl ⟨lift t.val t.property, liftMem t.val t.property⟩
    | ⟨.vf, .inr (.inl i)⟩ => .inr (.inr (.inl i))
    | ⟨.rv, .inr (.inl i)⟩ => .inr (.inr (.inr i))
    | ⟨.vf, .inr (.inr j)⟩ => .inr (.inl j)
    | ⟨.rv, .inr (.inr j)⟩ => j.elim
  refine ⟨θ.relabel ren, fun x a ha => ?_⟩
  let c : Fin n → K := fun i => a (.inl i)
  let t : Fin n → RV0 O := fun i => rv O (a (.inr i))
  have rep : representsDiscTuple O closed D c t := fun i => by
    simpa only [c, t, unsignedValue_rv] using ha i
  let z := fieldTupleAssignment (X := CanonicalSort O) x
  have eq : R.assignment (Sum.elim Subtype.val (Sum.elim x a) ∘ ren) =
      fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (z s)) := by
    funext s i
    rw [RealizesQuotientInterpretation.assignment_apply]
    cases s with
    | vf =>
      rcases i with b | i | j
      · exact idVF _
      · exact idVF _
      · exact idVF _
    | rv =>
      rcases i with b | i | j
      · exact (repRV _).trans (liftRv b.val b.property)
      · exact repRV _
      · exact j.elim
  rw [Formula.realize_relabel, R.realize_translate, eq]
  exact hφ c t rep z

set_option linter.style.haveILetI false in
/-- Lemma 3.22 over every small two-sorted base of a canonical model:
if a set `A ⊆ VF` definable over the base `S` contains infinitely many
open discs of radius `β`, then one of these discs `𝔞` is atomic over
`S`, its code `⌜𝔞⌝` and `β`. The value `β` is named as the code of the
closed disc of radius `β` about `0`; it is also determined by `⌜𝔞⌝`. -/
@[expose] def CanonicalAtomicOpenDiscs (d : CanonicalQEModel T Tv terms graph K)
    (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
  ∀ (A : Set K), SortedDefinableOver d.structureOn S.carrier
      {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ A} →
  ∀ (β : d.ring.ValueGroup) (hβ : β ≠ 0),
    {B : Set K | ∃ c, openDisc d.ring c β = B ∧ B ⊆ A}.Infinite →
    ∃ c : K, openDisc d.ring c β ⊆ A ∧
      AtomicOver {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow
          S.carrier ![false, true] ![openDiscCode d.ring c β hβ, closedDiscCode d.ring 0 β]
          {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} (openDisc d.ring c β)

set_option linter.style.haveILetI false in
/-- Lemma 3.22 in a canonical model that is saturated as a valued field,
from Holly normal form for unary sets with arbitrary parameters. -/
theorem canonical_atomic_open_discs_of_saturation {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier
        {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    CanonicalAtomicOpenDiscs d μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat holly S small A defA β hβ many
  classical
  let O := d.ring
  let J := convexLanguage L
  have hF : InterpretsFieldTerms (K := K) terms.valued.toFieldTerms :=
    (d.orderedTerms.valued O).toInterpretsFieldTerms
  -- a small field parameter set with representatives of the base RV elements
  choose lift liftRv using fun t : S.carrier .rv => rv_surjective O t.val
  let P : Set K := S.carrier .vf ∪ range lift
  have sub : S.carrier .vf ⊆ P := subset_union_left
  have reps : ∀ t ∈ S.carrier .rv, ∃ p ∈ P, rv O p = t :=
    fun t ht => ⟨lift ⟨t, ht⟩, Or.inr (mem_range_self _), liftRv ⟨t, ht⟩⟩
  have vfSmall : #(S.carrier .vf) ≤ μ :=
    (Cardinal.mk_le_of_injective (f := fun x : S.carrier .vf =>
      (⟨.vf, x⟩ : TaggedVar (fun s => (S.carrier s : Type u))))
      (fun _ _ h => by cases h; rfl)).trans small
  have rvSmall : #(S.carrier .rv) ≤ μ :=
    (Cardinal.mk_le_of_injective (f := fun x : S.carrier .rv =>
      (⟨.rv, x⟩ : TaggedVar (fun s => (S.carrier s : Type u))))
      (fun _ _ h => by cases h; rfl)).trans small
  have pSmall : #P ≤ μ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hμ vfSmall
      (Cardinal.mk_range_le.trans rvSmall))
  have namesSmall : #(P ⊕ Unit) ≤ μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_one, Cardinal.lift_uzero]
    exact Cardinal.add_le_of_le hμ pSmall (one_le_aleph0.trans hμ)
  -- the set `A` over the field parameters
  have dA : P.Definable₁ J A := by
    have h := overRepresentativeClass_of_definableWithDiscParameters d hd presentation S P sub reps
      (n := 0) (m := 1) Fin.elim0 Fin.elim0 {x : Fin 1 → K | x 0 ∈ A} (by
        obtain ⟨φ, hφ⟩ := defA
        let ren (s : TCsort) : (S.carrier s : Type u) ⊕ MixedVariables 1 Empty s →
            (S.carrier s : Type u) ⊕ (Fin 0 ⊕ MixedVariables 1 Empty s) :=
          Sum.map id Sum.inr
        refine ⟨φ.relabel ren, fun c t _ x => ?_⟩
        rw [SortedFormula.realize_relabel]
        refine (hφ x).trans (Iff.of_eq ?_)
        congr 1
        funext s j
        rcases j with b | j <;> rfl)
    obtain ⟨φ, hφ⟩ := h
    let ren : (P : Type u) ⊕ (Fin 1 ⊕ (Fin 0 ⊕ Fin 0)) → (P : Type u) ⊕ Fin 1 :=
      Sum.elim Sum.inl (Sum.elim Sum.inr (fun i => i.elim (fun j => j.elim0) (fun j => j.elim0)))
    refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel ren, ?_⟩
    ext x
    change x 0 ∈ A ↔ (φ.relabel ren).Realize (Sum.elim Subtype.val x)
    rw [Formula.realize_relabel]
    have empty : (fun i : Fin 0 ⊕ Fin 0 => i.elim (fun j => x j.elim0) (fun j => x j.elim0)) ∈
        discCodeRepresentatives O Fin.elim0 Fin.elim0 := fun i => i.elim0
    refine (hφ x _ empty).trans (Iff.of_eq ?_)
    congr 1
    funext i
    rcases i with p | j | i
    · rfl
    · rfl
    · rcases i with i | i <;> exact i.elim0
  -- weak o-minimality for unary sets with arbitrary parameters
  have hollyAll := canonical_holly_of_field_definition d holly
  obtain ⟨b, hb⟩ := O.valuation_surjective β
  have bn : b ≠ 0 := fun h => hβ (by rw [← hb, h, map_zero])
  have hnf (φ : J.Formula ((P ⊕ Unit) ⊕ Unit)) :
      FiniteConvexUnion {x : K | φ.Realize (Sum.elim (Sum.elim Subtype.val (fun _ => b)) (fun _ => x))} := by
    apply UnaryValuativeSet.finiteConvexUnion O d.convex
    apply hollyAll
    let ren : (P ⊕ Unit) ⊕ Unit → ((univ : Set K) : Type u) ⊕ Fin 1 :=
      Sum.elim (Sum.elim (fun p => .inl ⟨p.val, mem_univ _⟩) (fun _ => .inl ⟨b, mem_univ _⟩))
        (fun _ => .inr 0)
    refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel ren, ?_⟩
    ext x
    change φ.Realize (Sum.elim (Sum.elim Subtype.val (fun _ => b)) (fun _ => x 0)) ↔
      (φ.relabel ren).Realize (Sum.elim Subtype.val x)
    rw [Formula.realize_relabel]
    apply Iff.of_eq
    congr 1
    funext i
    rcases i with (p | i) | i <;> rfl
  -- the infinitely many discs as an injective family
  let Idx := {B : Set K | ∃ c, openDisc O c β = B ∧ B ⊆ A}
  haveI : Infinite Idx := many.to_subtype
  let centers (i : Idx) : K := i.property.choose
  have centerSpec (i : Idx) : openDisc O (centers i) β = i.val ∧ i.val ⊆ A := i.property.choose_spec
  have inj : Function.Injective (fun i : Idx => openDisc O (centers i) (O.valuation b)) := by
    intro i j h
    simp only [hb] at h
    exact Subtype.ext ((centerSpec i).1.symm.trans (h.trans (centerSpec j).1))
  have inside (i : Idx) : openDisc O (centers i) (O.valuation b) ⊆ A := by
    rw [hb, (centerSpec i).1]; exact (centerSpec i).2
  obtain ⟨c, inA, atom⟩ := saturated_atomic_open_disc O d.convex P A b bn centers inj inside
    terms.valued.toFieldTerms hF dA hnf (sat.realizesFieldTypes (namesSmall.trans_lt hκ))
  rw [hb] at inA atom
  refine ⟨c, inA, ?_, ?_⟩
  · -- the disc is definable over its own code
    have h := named_open_polydisc_definition d S (n := 1) (k := 1) ![openDiscCode O c β hβ] id
    have h' := definableWithDiscParameters_reindex (closed' := ![false, true])
      (D' := ![openDiscCode O c β hβ, closedDiscCode O 0 β]) (fun _ : Fin 1 => (0 : Fin 2))
      (fun _ => rfl) (fun i => by fin_cases i; rfl) h
    have hs : {w : fieldAssignment 1 (CanonicalSort O) |
        ∀ i : Fin 1, w .vf (id i) ∈ (![openDiscCode O c β hβ] i).points O} =
        {w | w .vf 0 ∈ openDisc O c β} := by
      ext w
      change (∀ i : Fin 1, w .vf i ∈ (![openDiscCode O c β hβ] i).points O) ↔ w .vf 0 ∈ openDisc O c β
      simp only [Fin.forall_fin_one, Matrix.cons_val_zero, openDiscCode_points]
    rw [hs] at h'
    exact h'
  · refine ⟨atom.2.nonempty, fun U hU => atom.2.uniform U ?_⟩
    obtain ⟨ψ, hψ⟩ := overRepresentativeClass_of_definableWithDiscParameters d hd presentation S P
      sub reps ![false, true] ![openDiscCode O c β hβ, closedDiscCode O 0 β]
      {x : Fin 1 → K | x 0 ∈ U} hU
    let ren : (P : Type u) ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) → (P : Type u) ⊕ (Unit ⊕ Fin 2) :=
      Sum.elim Sum.inl (Sum.elim (fun _ => .inr (.inl ()))
        (Sum.elim (fun i => .inr (.inr i)) (fun _ => .inr (.inr 1))))
    refine ⟨ψ.relabel ren, fun x w hw => ?_⟩
    rw [Formula.realize_relabel]
    let a : Fin 2 ⊕ Fin 2 → K := Sum.elim w (fun _ => w 1)
    have ha : a ∈ discCodeRepresentatives O ![false, true]
        ![openDiscCode O c β hβ, closedDiscCode O 0 β] := by
      intro i
      fin_cases i
      · change openDisc O c β = openDisc O (w 0) (O.valuation (w 1))
        rw [hw.2, ← hw.1, hw.2]
      · change closedDisc O 0 β = closedDisc O (w 1) (O.valuation (w 1))
        rw [hw.2, closedDisc_change_center O (show w 1 ∈ closedDisc O 0 β from by
          change O.valuation (w 1 - 0) ≤ β
          rw [sub_zero, hw.2])]
    refine (hψ (fun _ => x ()) a ha).trans (Iff.of_eq ?_)
    congr 1
    funext i
    rcases i with p | j | i | i
    · rfl
    · rfl
    · rfl
    · rfl

set_option linter.style.haveILetI false in
/-- Lemma 3.22 over the fixed two-sorted base: in the canonical saturated
elementary extension of Section 2, for every small two-sorted base `S`,
if a set `A ⊆ VF` definable over `S` contains infinitely many open discs
of radius `β`, then one of these discs `𝔞` is atomic over `S`, `⌜𝔞⌝` and
`β`. The inputs are those of the headline theorem; Holly normal form
comes from van den Dries (1997), Proposition 7.6. -/
theorem canonical_elementary_extension_atomic_open_discs [T.IsUniversal] {G : ℕ → Type u}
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
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T terms)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      CanonicalAtomicOpenDiscs c μ ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N, c, e, hc, _, sat, elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange
  exact ⟨N, c, e, hc, canonical_atomic_open_discs_of_saturation c hc presentation hμ
    (Order.lt_succ μ) sat (c.canonical_unaryValuativeSet hc presentation residueModel powers tyne
      vanDenDries), elem⟩

end GeneralizedEuler.Section5
