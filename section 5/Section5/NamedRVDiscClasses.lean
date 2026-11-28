module

public import Section5.NamedDiscDefinitions
public import Section3.DiscGraphImages
import all Section3.DiscGraphImages
import all Section3.DiscParameters
import all Section3.DiscAtomicSlices
import all Section3.AtomicUnaryComparison
import all Section2.QuotientInterpretation
import all Section2.RecoveredValuedField

set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u
variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {G : ℕ → Type u}

/-- Field representatives of the disc codes and of finitely many RV
names. The latter may have no field representative in the base. -/
@[expose] def DiscRVRepresentativeClass [Field K] (O : ValuationSubring K)
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O) {Q : Type}
    (names : Q → RV0 O) : Set ((Fin n ⊕ (Fin n ⊕ Q)) → K) :=
  {a | (∀ i, (D i).points O = (if closed i then closedDisc else openDisc) O
      (a (.inl i)) (O.valuation (a (.inr (.inl i))))) ∧
    ∀ j, rv O (a (.inr (.inr j))) = names j}

theorem discRVRepresentativeClass_nonempty [Field K] (O : ValuationSubring K)
    {n : ℕ} {closed : Fin n → Bool} {D : Fin n → DiscCode O}
    {c : Fin n → K} {t : Fin n → RV0 O} (rep : representsDiscTuple O closed D c t)
    {Q : Type} (names : Q → RV0 O) : (DiscRVRepresentativeClass O closed D names).Nonempty := by
  choose radii hr using fun i => rv_surjective O (t i)
  choose tags ht using fun j => rv_surjective O (names j)
  refine ⟨Sum.elim c (Sum.elim radii tags),fun i => ?_,fun j => ht j⟩
  simpa [← unsignedValue_rv O (radii i),hr i] using rep i

theorem discRVRepresentativeClass_formula [Field K] [L.Structure K]
    (O : ValuationSubring K) {Fv : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) Fv)
    {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    {Q : Type} [Finite Q] (names : Q → RV0 O) :
    letI := convexStructure O L
    let I := Fin n ⊕ (Fin n ⊕ Q)
    let C := DiscRVRepresentativeClass O closed D names
    ∃ φ : (convexLanguage L).Formula (I ⊕ I), ∀ c ∈ C, ∀ b, φ.Realize (Sum.elim c b) ↔ b ∈ C := by
  letI := convexStructure O L
  let I := Fin n ⊕ (Fin n ⊕ Q)
  let C := DiscRVRepresentativeClass O closed D names
  obtain ⟨disc,hd⟩ := disc_representative_class_formula O hF closed (fun i => (D i).points O)
  let lift : Fin n ⊕ Fin n → I := Sum.map id Sum.inl
  let rvTest (j : Q) : (convexLanguage L).Formula (I ⊕ I) := rvEqualFormula Fv
    (.var (.inl (.inr (.inr j)))) (.var (.inr (.inr (.inr j))))
  letI := Fintype.ofFinite Q
  refine ⟨(disc.relabel (Sum.map lift lift)) ⊓ Formula.iInf rvTest,fun c hc b => ?_⟩
  rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_iInf]
  have ev : Sum.elim c b ∘ Sum.map lift lift = Sum.elim (c ∘ lift) (b ∘ lift) :=
    funext (fun i => by cases i <;> rfl)
  rw [ev,hd (c ∘ lift) hc.1]
  change (_ ∧ _) ↔ _ ∧ _
  apply and_congr_right
  intro _
  refine forall_congr' fun j => ?_
  dsimp only [rvTest]
  rw [realize_rvEqualFormula O hF, Term.realize_var,Term.realize_var]
  change (rv O (c _) = rv O (b _)) ↔ rv O (b _) = names j
  rw [hc.2 j,eq_comm]

set_option maxHeartbeats 1000000 in
/-- A sorted definition uses only finitely many of the old RV names.
An additional prescribed RV name can be kept in the same class. -/
theorem named_disc_definition_with_RV_representatives
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (S : SortedSubstructure d.structureOn) (extra : S.carrier .rv)
      {n m : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring) (U : Set (Fin m → K)),
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment m (CanonicalSort d.ring) | w .vf ∈ U} →
    ∃ (Q : Type) (_ : Fintype Q) (name : Q → S.carrier .rv) (j : Q), name j = extra ∧
      OverRepresentativeClass (L := convexLanguage L) (S.carrier .vf)
        (DiscRVRepresentativeClass d.ring closed D (Subtype.val ∘ name)) U := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S extra n m closed D U hU
  classical
  obtain ⟨φ,hφ⟩ := hU
  obtain ⟨R,idVF,repRV,_⟩ := d.realizes_interpretedTheory hd presentation
  let O := d.ring
  let Z := CanonicalSort O
  let V (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables m Empty s)
  let θ := (presentation.interpretation graph).translate φ
  let X := ↥θ.freeVarFinset
  let J := Fin (Fintype.card X)
  let f := Fintype.equivFin X
  let oldRV : TaggedVar V → S.carrier .rv
    | ⟨.rv,.inl a⟩ => a
    | _ => extra
  let name : Option J → S.carrier .rv := fun j => j.elim extra (fun k => oldRV (f.symm k).val)
  let W := (S.carrier .vf : Type u) ⊕ (Fin m ⊕ (Fin n ⊕ (Fin n ⊕ Option J)))
  let dest (j : X) : W :=
    match j.val with
    | ⟨.vf,.inl a⟩ => .inl a
    | ⟨.vf,.inr (.inl i)⟩ => .inr (.inr (.inl i))
    | ⟨.vf,.inr (.inr i)⟩ => .inr (.inl i)
    | ⟨.rv,.inl _⟩ => .inr (.inr (.inr (.inr (some (f j)))))
    | ⟨.rv,.inr (.inl i)⟩ => .inr (.inr (.inr (.inl i)))
    | ⟨.rv,.inr (.inr i)⟩ => i.elim
  refine ⟨Option J,inferInstance,name,none,rfl,θ.restrictFreeVar dest,fun x a ha => ?_⟩
  let c : Fin n → K := fun i => a (.inl i)
  let t : Fin n → RV0 O := fun i => rv O (a (.inr (.inl i)))
  have rep : representsDiscTuple O closed D c t := fun i => by simpa only [c,t,unsignedValue_rv] using ha.1 i
  let z := fieldTupleAssignment (X := Z) x
  let values (s : TCsort) : V s → Z s :=
    Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (z s))
  let defaultRep (i : TaggedVar V) := (R.surjective i.1 (values i.1 i.2)).choose
  let v : TaggedVar V → K := fun i => if h : i ∈ θ.freeVarFinset then
    Sum.elim Subtype.val (Sum.elim x a) (dest ⟨i,h⟩) else defaultRep i
  have eq : R.assignment v = values := by
    funext s i
    rw [RealizesQuotientInterpretation.assignment_apply]
    by_cases yes : (⟨s,i⟩ : TaggedVar V) ∈ θ.freeVarFinset
    · rw [show v ⟨s,i⟩ = Sum.elim Subtype.val (Sum.elim x a) (dest ⟨⟨s,i⟩,yes⟩) from dite_eq_left yes]
      cases s with
      | vf =>
        rcases i with b | (i | i)
        · exact idVF _
        · exact idVF _
        · exact idVF _
      | rv =>
        rcases i with b | (i | i)
        · change R.rep .rv (a (.inr (.inr (some (f ⟨⟨.rv,.inl b⟩,yes⟩))))) = b.val
          rw [repRV]
          simpa [name,oldRV] using ha.2 (some (f ⟨⟨.rv,.inl b⟩,yes⟩))
        · exact repRV _
        · exact i.elim
    · rw [show v ⟨s,i⟩ = defaultRep ⟨s,i⟩ from dite_eq_right yes]
      exact (R.surjective s (values s i)).choose_spec
  let ψ : (convexLanguage L).Formula W := θ.restrictFreeVar dest
  have ev : ψ.Realize (Sum.elim Subtype.val (Sum.elim x a)) ↔ θ.Realize v := by
    have h := BoundedFormula.realize_restrictFreeVar (φ := θ) (f := dest)
      (v := Sum.elim Subtype.val (Sum.elim x a)) (xs := default) v
      (by intro j; simp [v,j.property])
    simpa only [Formula.boundedFormula_realize_eq_realize] using h
  exact (hφ c t rep z).trans (by rw [ev,R.realize_translate,eq]; rfl)

/-- Quantifying field representatives of the RV names and the disc
radii produces tests over the original two-sorted parameters. -/
theorem named_disc_definition_of_RV_representatives
    (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (S : SortedSubstructure d.structureOn) {Q : Type} [Fintype Q] (name : Q → S.carrier .rv)
      {n m : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring) (U : Set (Fin m → K)),
    OverRepresentativeClass (L := convexLanguage L) (S.carrier .vf)
      (DiscRVRepresentativeClass d.ring closed D (Subtype.val ∘ name)) U →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment m (CanonicalSort d.ring) | w .vf ∈ U} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S Q finite name n m closed D U hU
  classical
  let O := d.ring
  let N := d.structureOn
  let Z := CanonicalSort O
  let V (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables m Empty s)
  let I := Fin n ⊕ Q
  let k := Fintype.card I
  let e := Fintype.equivFin I
  let W := AddSortedBlock V .vf k
  let extra (i : I) : SortedTerm L E W .vf := .var (.inr ⟨e i,⟨rfl⟩⟩)
  let tag (i : I) : SortedTerm L E W .rv :=
    .var (.inl (Sum.elim (fun j => .inr (.inl j)) (fun j => .inl (name j)) i))
  let eqn (j : Fin k) : SortedFormula L E W := .equal
    (.app .rv (Fin.cases (extra (e.symm j)) (fun j => j.elim0))) (tag (e.symm j))
  let checks := SortedFormula.allOf (List.ofFn eqn)
  obtain ⟨φ,hφ⟩ := hU
  let vars : (S.carrier .vf : Type u) ⊕ (Fin m ⊕ (Fin n ⊕ I)) → SortedTerm L E W .vf
    | .inl b => .var (.inl (.inl b))
    | .inr (.inl j) => .var (.inl (.inr (.inr j)))
    | .inr (.inr (.inl i)) => .var (.inl (.inr (.inl i)))
    | .inr (.inr (.inr i)) => extra i
  let ψ := liftValuedFormula F.minusOne φ (Sum.elim vars Fin.elim0)
  refine ⟨(checks.conjunction ψ).exBlock .vf k,fun c t rep x => ?_⟩
  let v (s : TCsort) : V s → Z s :=
    Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (x s))
  let tagVal : I → RV0 O := Sum.elim t (Subtype.val ∘ name)
  have checked (a : Fin k → K) :
      checks.realize N (appendSortedBlock v a) ↔ ∀ i, rv O (a (e i)) = tagVal i := by
    simp only [checks,SortedFormula.realize_allOf,List.mem_ofFn,forall_exists_index]
    have ev (j : Fin k) : (eqn j).realize N (appendSortedBlock v a) ↔
        rv O (a j) = tagVal (e.symm j) := by
      simp only [eqn,SortedFormula.realize,SortedTerm.realize,SortedStructure.funMap_rv,
        Fin.cases_zero,extra,appendSortedBlock,Equiv.apply_symm_apply,tag]
      rw [show N.rvMap (a j) = rv O (a j) from canonicalStructure_rvMap O d.convex d.rvPowers.pow (a j)]
      cases e.symm j <;> rfl
    constructor
    · intro all i
      simpa using (ev (e i)).mp (all _ (e i) rfl)
    · intro all _ j eq
      subst eq
      exact (ev j).mpr (by simpa only [Equiv.apply_symm_apply] using all (e.symm j))
  have value (a : Fin k → K) : ψ.realize N (appendSortedBlock v a) ↔
      φ.Realize (Sum.elim Subtype.val (Sum.elim (x .vf) (Sum.elim c (a ∘ e)))) := by
    dsimp only [ψ]
    rw [realize_liftValuedFormula,
      show valuedStructureOfSorted N (recoveredRing N F.minusOne) = convexStructure O L from
        recoveredValuedStructure_canonical_eq O d.convex d.rvPowers.pow F.minusOne
          d.orderedTerms.realize_minusOne,Formula.boundedFormula_realize_eq_realize]
    apply Iff.of_eq
    congr 1
    funext j
    rcases j with b | (j | (i | i)) <;> rfl
  have represents (a : Fin k → K) (ha : ∀ i, rv O (a (e i)) = tagVal i) :
      Sum.elim c (a ∘ e) ∈ DiscRVRepresentativeClass O closed D (Subtype.val ∘ name) := by
    refine ⟨fun i => ?_,fun j => ha (.inr j)⟩
    have eq := (unsignedValue_rv O (a (e (.inl i)))).symm.trans
      (congrArg (unsignedValue O) (ha (.inl i)))
    change (D i).points O = (if closed i then closedDisc else openDisc) O (c i) (O.valuation (a (e (.inl i))))
    rw [eq]
    exact rep i
  change x .vf ∈ U ↔ ((checks.conjunction ψ).exBlock .vf k).realize N v
  rw [SortedFormula.realize_exBlock]
  simp only [SortedFormula.realize_conjunction,checked,value]
  constructor
  · intro hx
    choose a ha using fun j : Fin k => rv_surjective O (tagVal (e.symm j))
    have h (i : I) : rv O (a (e i)) = tagVal i := by simpa using ha (e i)
    exact ⟨a,h,(hφ _ _ (represents a h)).mp hx⟩
  · rintro ⟨a,ha,h⟩
    exact (hφ _ _ (represents a ha)).mpr h

/-- The coordinate of an RV representative has a fixed unsigned value
under every automorphism preserving its representative class. -/
theorem fixed_value_step_of_discRVRepresentativeClass
    {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) {n : ℕ} {closed : Fin n → Bool} {D : Fin n → DiscCode O}
    {Q : Type} (names : Q → RV0 O) (j : Q) (nonzero : names j ≠ 0)
    (nontrivial : unsignedValue O (names j) ≠ 1)
    (nonempty : (DiscRVRepresentativeClass O closed D names).Nonempty) :
    ∃ γ : O.ValueGroup, 1 < γ ∧ ∀ (e : K ≃+* K) (ring : RespectsValuationRing O O e.toRingHom),
      (fun z : (Fin n ⊕ (Fin n ⊕ Q)) → K => e ∘ z) '' DiscRVRepresentativeClass O closed D names =
        DiscRVRepresentativeClass O closed D names →
      valuationRingEquiv O e ring γ = γ := by
  obtain ⟨a,ha⟩ := nonempty
  let x := a (.inr (.inr j))
  have hval : O.valuation x = unsignedValue O (names j) :=
    (unsignedValue_rv O x).symm.trans (congrArg (unsignedValue O) (ha.2 j))
  have ne : x ≠ 0 := fun h => nonzero ((ha.2 j).symm.trans ((congrArg (rv O) h).trans (map_zero _)))
  have fix (e : K ≃+* K) (ring : RespectsValuationRing O O e.toRingHom)
      (cls : (fun z => e ∘ z) '' DiscRVRepresentativeClass O closed D names =
        DiscRVRepresentativeClass O closed D names) :
      valuationRingEquiv O e ring (O.valuation x) = O.valuation x := by
    rw [valuationRingEquiv_valuation]
    have h : e ∘ a ∈ DiscRVRepresentativeClass O closed D names := cls ▸ mem_image_of_mem _ ha
    exact (unsignedValue_rv O _).symm.trans
      ((congrArg (unsignedValue O) (h.2 j)).trans hval.symm)
  rcases lt_or_gt_of_ne (hval.trans_ne nontrivial) with low | high
  · refine ⟨(O.valuation x)⁻¹,(one_lt_inv₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr ne))).mpr low,
      fun e ring cls => ?_⟩
    rw [map_inv₀,fix e ring cls]
  · exact ⟨O.valuation x,high,fix⟩

set_option linter.style.haveILetI false in
/-- Break a unary graph over arbitrary two-sorted names into pure
terms by applying Lemma 3.8 after specializing the input. -/
theorem field_term_on_atom_of_canonical_disc_parameter_closure
    (d : CanonicalQEModel T Tv F graph K) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (closure : HasDiscParameterFieldClosure d μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
    ∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
      (c : Fin n → K) (t : Fin n → RV0 d.ring),
    (∀ i, unsignedValue d.ring (t i) ≠ 0) → representsDiscTuple d.ring closed D c t →
    ∀ (A : Set K) (f : K → K),
    GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier closed D {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 2 (CanonicalSort d.ring) | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1} →
    ∃ τ : L.Term ((S.carrier .vf : Type u) ⊕ Unit),
      EqOn (fun x => τ.realize (Sum.elim Subtype.val (fun _ => x))) f A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S small n closed D c t proper rep A f atom defGraph
  apply field_term_on_atom_over_disc_codes_of_pointwise S closed D _ atom defGraph
  intro x hx
  apply field_graph_value_of_disc_parameter_closure S closed D _ defGraph hx
  intro x a da
  let P : ∀ s, Set (CanonicalSort d.ring s) :=
    fun | .vf => insert x (S.carrier .vf) | .rv => S.carrier .rv
  have hP : #(P .vf) ≤ μ := Cardinal.mk_insert_le.trans
    (Cardinal.add_le_of_le hμ small (one_le_aleph0.trans hμ))
  let V (s : TCsort) := ULift.{u} (MixedVariables 1 Empty s)
  let z (s : TCsort) (j : V s) : CanonicalSort d.ring s :=
    fieldTupleAssignment (X := CanonicalSort d.ring) (fun _ : Fin 1 => a) s j.down
  change definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow P closed D
    {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 = a} at da
  obtain ⟨φ,truth⟩ := da
  let put (s : TCsort) := Sum.map (id : P s → P s) (Sum.map (id : Fin n → Fin n) (ULift.up : MixedVariables 1 Empty s → V s))
  have defz : definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow P closed D {z} := by
    refine ⟨φ.relabel put,fun c t rep w => ?_⟩
    rw [SortedFormula.realize_relabel]
    let b : fieldAssignment 1 (CanonicalSort d.ring) := fun s j => w s ⟨j⟩
    have eq : (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment d.ring c t s) (w s)) ∘ put s) =
        fun s => Sum.elim Subtype.val (Sum.elim (discAssignment d.ring c t s) (b s)) := by
      funext s j
      rcases j with j | (j | j) <;> rfl
    rw [eq, ← truth c t rep b]
    refine ⟨fun mem => ?_,fun h => mem_singleton_iff.mpr (by
      funext s i
      cases s with
      | vf => obtain ⟨i⟩ := i; fin_cases i; exact h
      | rv => exact i.down.elim)⟩
    exact congrArg (fun w => w .vf ⟨0⟩) (mem_singleton_iff.mp mem)
  exact closure P hP closed D c t proper rep z defz (mem_range_self (⟨0⟩ : V .vf))

/-- Lemma 3.34 over a two-sorted base whose nontrivial value may be
named solely in RV. The term argument removes the proper disc parameters
from the maps, and homogeneity preserves their representative class. -/
theorem named_disc_bijection_preserves_form_for_two_sorted_base
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (closure : HasDiscParameterFieldClosure d μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    (∀ U, (univ : Set K).Definable₁ (convexLanguage L) U → UnaryValuativeSet d.ring U) →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
    (∃ b : S.carrier .rv, b.val ≠ 0 ∧ unsignedValue d.ring b.val ≠ 1) →
    PositioningChartHypotheses S →
    (∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) →
      PureSmoothPartition S g) →
    ∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
    (c : Fin n → K) (t : Fin n → RV0 d.ring), (∀ i, unsignedValue d.ring (t i) ≠ 0) →
    representsDiscTuple d.ring closed D c t →
    ∀ {A A' : Set K} {f g : K → K},
    GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier closed D {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 2 (CanonicalSort d.ring) | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1} →
    BijOn f A A' → InvOn g f A A' →
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    IsOMinimal (K := Residue d.ring) L → IsPowerBounded (K := Residue d.ring) L →
    InterpretsOrderedFieldTerms (A := Residue d.ring) F →
    ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring A' k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density noMax sat hom induced holly cells S small step charts calculus n closed D c t proper rep A A' f g
    atom graphDef bij inv
  letI := density
  let O := d.ring
  let J := convexLanguage L
  obtain ⟨b,bne,bval⟩ := step
  let G := {z : Fin 2 → K | (z 0,z 1) ∈ fieldGraph A f}
  have graph : definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier closed D
      {z : fieldAssignment 2 (CanonicalSort O) | z .vf ∈ G} := by
    convert graphDef using 1
    ext z
    change (z .vf 0 ∈ A ∧ z .vf 1 = f (z .vf 0)) ↔ _
    exact and_congr_right (fun _ => eq_comm)
  obtain ⟨Q,_,name,j,hj,represented⟩ := named_disc_definition_with_RV_representatives d hd presentation S b closed D G graph
  let C := DiscRVRepresentativeClass O closed D (Subtype.val ∘ name)
  have nonempty : C.Nonempty := discRVRepresentativeClass_nonempty O rep _
  obtain ⟨eqn,eqn_spec⟩ := discRVRepresentativeClass_formula O (d.orderedTerms.valued O).toInterpretsFieldTerms
    closed D (Subtype.val ∘ name)
  have val : ∃ γ : O.ValueGroup, 1 < γ ∧
      ∀ e : UnaryMapSymmetry (L := L) O A f, (∀ b : S.carrier .vf, e.fieldMap b.val = b.val) →
        (fun z : (Fin n ⊕ (Fin n ⊕ Q)) → K => e.fieldMap ∘ z) '' C = C →
        valuationRingEquiv O e.fieldMap e.ring γ = γ := by
    obtain ⟨γ,gt,fix⟩ := fixed_value_step_of_discRVRepresentativeClass (L := L) O (Subtype.val ∘ name) j
      (by simpa only [Function.comp_apply,hj] using bne)
      (by simpa only [Function.comp_apply,hj] using bval) nonempty
    exact ⟨γ,gt,fun e _ => fix e.fieldMap e.ring⟩
  have repAtom : GeneratesType {U | OverRepresentativeClass (L := J) (S.carrier .vf) C U}
      {z : Unit → K | z () ∈ A} := by
    refine ⟨?_,?_⟩
    · obtain ⟨x,hx⟩ := atom.nonempty
      exact ⟨fun _ => x,hx⟩
    · intro U hU x hx y hy
      let B := {x : K | (fun _ : Unit => x) ∈ U}
      have tests := OverRepresentativeClass.pullback hU (fun _ : Unit => (0 : Fin 1))
      have defB := named_disc_definition_of_RV_representatives d S name closed D {z : Fin 1 → K | z 0 ∈ B} tests
      have eq (z : Unit → K) : (fun _ : Unit => z ()) = z := funext (fun ⟨⟩ => rfl)
      simpa only [B,mem_ofPred_eq,eq] using atom.uniform B defB (x ()) hx (y ()) hy
  obtain ⟨disc,mon⟩ := unary_comparison_over_disc_codes_of_terms S charts F.minusOne calculus closed D
    (field_term_on_atom_of_canonical_disc_parameter_closure d hμ closure S small closed D c t proper rep)
    atom graphDef bij inv
  exact atomic_injection_same_form_with_fixed_value d hd hμ hκ density noMax sat hom induced holly cells
    (S.carrier .vf) A A' C f g small val eqn nonempty eqn_spec repAtom represented disc mon

set_option linter.style.haveILetI false in
/-- The four shapes for a unary atom whose nontrivial value is named
in RV. The value is preserved through the representative class. -/
theorem atomic_shape_of_named_RV_and_discs
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ U, (univ : Set K).Definable₁ (convexLanguage L) U → UnaryValuativeSet d.ring U) →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    ∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
    {Q : Type} [Fintype Q] (names : Q → RV0 d.ring) (j : Q), names j ≠ 0 →
    unsignedValue d.ring (names j) ≠ 1 →
    (DiscRVRepresentativeClass d.ring closed D names).Nonempty →
    ∀ (B : Set K), #B ≤ μ → ∀ (A : Set K),
    AtomicOver (UnaryOverClass (L := convexLanguage L) B (DiscRVRepresentativeClass d.ring closed D names)) A →
    IsAtomicShape d.ring A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density noMax sat hom holly cells n closed D Q finite name j ne value rep B small A atom
  letI := density
  letI := noMax
  let O := d.ring
  let J := convexLanguage L
  let I := Fin n ⊕ (Fin n ⊕ Q)
  let C := DiscRVRepresentativeClass O closed D name
  obtain ⟨eqn,eqn_spec⟩ := discRVRepresentativeClass_formula O (d.orderedTerms.valued O).toInterpretsFieldTerms
    closed D name
  obtain ⟨γ,lt,fixed⟩ := fixed_value_step_of_discRVRepresentativeClass (L := L) O name j ne value rep
  obtain ⟨c,hc⟩ := rep
  have defA := definable_of_overRepresentativeClass atom.1 c hc
  have dA : (univ : Set K).Definable₁ J A := by
    change (univ : Set K).Definable J {v : Fin 1 → K | v 0 ∈ A}
    exact defA.preimage_comp (fun _ : Unit => (0 : Fin 1))
  have graph : OverRepresentativeClass (L := J) B C {z : Fin 2 → K | (z 0,z 1) ∈ fieldGraph A id} := by
    have dom := OverRepresentativeClass.pullback atom.1 (fun _ : Unit => (0 : Fin 2))
    have eq : OverRepresentativeClass (L := J) B C {z : Fin 2 → K | z 1 = z 0} :=
      ⟨(Term.var (.inr (.inl 1))).equal (.var (.inr (.inl 0))),fun _ _ _ => by
        simp only [mem_ofPred_eq,Formula.realize_equal,Term.realize_var,Sum.elim_inr,Sum.elim_inl]⟩
    exact dom.inter eq
  have gen : GeneratesType {D | OverRepresentativeClass (L := J) B C D} {z : Unit → K | z () ∈ A} := by
    refine ⟨?_,?_⟩
    · obtain ⟨x,hx⟩ := atom.2.nonempty
      exact ⟨fun _ => x,hx⟩
    · intro U hU x hx y hy
      let V := {x : K | (fun _ : Unit => x) ∈ U}
      have dV : UnaryOverClass (L := J) B C V := by
        unfold UnaryOverClass
        change OverRepresentativeClass (L := J) B C U at hU
        convert hU using 1
        ext z
        have eq : (fun _ : Unit => z ()) = z := funext (fun ⟨⟩ => rfl)
        simp only [V,mem_ofPred_eq,eq]
      have eval (z : Unit → K) : z () ∈ V ↔ z ∈ U := by
        have eq : (fun _ : Unit => z ()) = z := funext (fun ⟨⟩ => rfl)
        simp only [V,mem_ofPred_eq,eq]
      exact (eval x).symm.trans ((atom.2.uniform V dV (x ()) hx (y ()) hy).trans (eval y))
  let G := {e : UnaryMapSymmetry (L := L) O A id // (fun z : I → K => e.fieldMap ∘ z) '' C = C}
  let e (i : G) := i.val.fieldMap
  have transitive : ∀ x ∈ A, ∀ y ∈ A, ∃ i, e i x = y := by
    intro x hx y hy
    obtain ⟨g,hit,_,preserve⟩ := unaryMapSymmetry_preserving_representative_class_of_homogeneous_base
      d hd hμ hκ sat hom B A C id small eqn ⟨c,hc⟩ eqn_spec gen graph x hx y hy
    exact ⟨⟨g,preserve⟩,hit⟩
  have preserves (i : G) (x : K) : e i x ∈ A ↔ x ∈ A := by
    have eq := (e i).injective.mem_set_image (s := A) (a := x)
    rwa [i.val.source] at eq
  exact atomic_shape_of_valuation_symmetries O d.convex (d.orderedTerms.valued O) e
    (fun i => i.val.ordered) (fun i => i.val.ring) preserves transitive γ lt
    (fun i => fixed (e i) i.val.ring i.property) (d.powers.value_has_square_root O)
    cells dA atom.2.nonempty (holly A dA)

end GeneralizedEuler.Section5
