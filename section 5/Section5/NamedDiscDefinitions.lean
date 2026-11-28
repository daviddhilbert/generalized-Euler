module

public import Section5.ElementaryDiscParameters
public import Section3.NamedDiscFormComparison
public import Section2.SortedQuantifierBlock
public import Section2.AdjunctionPowers
import all Section3.DiscParameters
import all Section3.DiscAtomicSlices
import all Section2.PowerBounded
import all Section2.QuotientInterpretation
import all Section2.RecoveredValuedField
import all Section2.SortedDefinability

/-! The field quotient and the canonical two-sorted language define the
same tests over named disc codes. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {G : ℕ → Type u}

set_option linter.style.haveILetI false in
/-- The sorted and valued-field definitions over the same disc codes
agree for all finite tuples of field variables. -/
theorem named_disc_definability_iff
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (S : SortedSubstructure d.structureOn), S.structureOn.IsVFGenerated →
    ∀ {n m : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring) (U : Set (Fin m → K)),
      definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
        {w : fieldAssignment m (CanonicalSort d.ring) | w .vf ∈ U} ↔
      OverRepresentativeClass (L := convexLanguage L) (S.carrier .vf)
        {a : (Fin n ⊕ Fin n) → K | ∀ i, (D i).points d.ring =
          (if closed i then closedDisc else openDisc) d.ring (a (.inl i)) (d.ring.valuation (a (.inr i)))} U := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S gen n m closed D U
  classical
  let O := d.ring
  let N := d.structureOn
  let V : TCsort → Type u := fun s => (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables m Empty s)
  let B := S.carrier .vf
  let W := (B : Type u) ⊕ (Fin m ⊕ (Fin n ⊕ Fin n))
  have tag (x : K) : unsignedValue O (rv O x) = O.valuation x := unsignedValue_rv O x
  constructor
  · rintro ⟨φ,truth⟩
    obtain ⟨R,field,rvRep,_⟩ := d.realizes_interpretedTheory hd presentation
    have baseRV (t : S.carrier .rv) : ∃ b : B, R.rep .rv b.val = t.val := by
      obtain ⟨b,hb⟩ := gen t
      exact ⟨b,(rvRep _).trans ((canonicalSubstructure_rvMap O d.convex d.rvPowers.pow S b).symm.trans
        (congrArg Subtype.val hb))⟩
    choose lift hLift using baseRV
    let ren : TaggedVar V → W := fun
      | ⟨.vf, .inl b⟩ => .inl b
      | ⟨.vf, .inr (.inl i)⟩ => .inr (.inr (.inl i))
      | ⟨.vf, .inr (.inr i)⟩ => .inr (.inl i)
      | ⟨.rv, .inl b⟩ => .inl (lift b)
      | ⟨.rv, .inr (.inl i)⟩ => .inr (.inr (.inr i))
      | ⟨.rv, .inr (.inr i)⟩ => i.elim
    refine ⟨((presentation.interpretation graph).translate φ).relabel ren,fun x a ha => ?_⟩
    let c (i : Fin n) := a (.inl i)
    let t (i : Fin n) := rv O (a (.inr i))
    have rep : representsDiscTuple O closed D c t := fun i => by
      simpa only [c,t,tag] using ha i
    let w := fieldTupleAssignment (X := CanonicalSort O) x
    refine (truth c t rep w).trans ?_
    rw [Formula.realize_relabel,R.realize_translate]
    apply Iff.of_eq
    apply congrArg (φ.realize N)
    funext s j
    cases s <;> rcases j with b | (i | i)
    · exact (field b.val).symm
    · exact (field _).symm
    · exact (field _).symm
    · exact (hLift b).symm
    · exact (rvRep _).symm
    · exact i.elim
  · rintro ⟨φ,truth⟩
    let ext := AddSortedBlock V .vf n
    let extra (i : Fin n) : SortedTerm L E ext .vf := .var (.inr ⟨i,⟨rfl⟩⟩)
    let vars : W ⊕ Fin 0 → SortedTerm L E ext .vf := Sum.elim (fun
      | .inl b => .var (.inl (.inl b))
      | .inr (.inl j) => .var (.inl (.inr (.inr j)))
      | .inr (.inr (.inl i)) => .var (.inl (.inr (.inl i)))
      | .inr (.inr (.inr i)) => extra i) Fin.elim0
    let tagEq (i : Fin n) : SortedFormula L E ext := .equal
      (.app .rv (Fin.cases (extra i) (fun j => j.elim0))) (.var (.inl (.inr (.inl i))))
    let tagged := SortedFormula.allOf (List.ofFn tagEq)
    let test := liftValuedFormula F.minusOne φ vars
    refine ⟨(tagged.conjunction test).exBlock .vf n,fun c t rep x => ?_⟩
    let v : ∀ s, V s → CanonicalSort O s := fun s =>
      Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (x s))
    have tags (a : Fin n → K) : tagged.realize N (appendSortedBlock v a) ↔ ∀ i, rv O (a i) = t i := by
      simp only [tagged,SortedFormula.realize_allOf,List.mem_ofFn,forall_exists_index]
      have eval (i : Fin n) : (tagEq i).realize N (appendSortedBlock v a) ↔ rv O (a i) = t i := by
        simp only [tagEq,SortedFormula.realize,SortedTerm.realize,SortedStructure.funMap_rv]
        change N.rvMap (a i) = t i ↔ rv O (a i) = t i
        exact Iff.of_eq (congrArg (fun b => b = t i)
          (canonicalStructure_rvMap O d.convex d.rvPowers.pow (L := L) (a i)))
      exact ⟨fun h i => (eval i).mp (h _ i rfl),fun h _ i hi => hi ▸ (eval i).mpr (h i)⟩
    have ev (a : Fin n → K) : test.realize N (appendSortedBlock v a) ↔
        φ.Realize (Sum.elim Subtype.val (Sum.elim (x .vf) (Sum.elim c a))) := by
      rw [realize_liftValuedFormula,
        show valuedStructureOfSorted N (recoveredRing N F.minusOne) = convexStructure O L from
          recoveredValuedStructure_canonical_eq O d.convex d.rvPowers.pow F.minusOne
            d.orderedTerms.realize_minusOne, Formula.boundedFormula_realize_eq_realize]
      apply Iff.of_eq
      apply congrArg φ.Realize
      funext i
      rcases i with b | (j | (j | j)) <;> rfl
    change x .vf ∈ U ↔ ((tagged.conjunction test).exBlock .vf n).realize N v
    rw [SortedFormula.realize_exBlock]
    simp only [SortedFormula.realize_conjunction,tags,ev]
    have reps (a : Fin n → K) (ha : ∀ i, rv O (a i) = t i) :
        ∀ i, (D i).points O = (if closed i then closedDisc else openDisc) O (c i) (O.valuation (a i)) := by
      intro i
      have h := (tag (a i)).symm.trans (congrArg (unsignedValue O) (ha i))
      rw [h]
      exact rep i
    constructor
    · intro h
      choose a ha using fun i => rv_surjective O (t i)
      exact ⟨a,ha,(truth _ (Sum.elim c a) (reps a ha)).mp h⟩
    · rintro ⟨a,ha,yes⟩
      exact (truth _ (Sum.elim c a) (reps a ha)).mpr yes

set_option linter.style.haveILetI false in
/-- Nontrivial valuation of the field-generated base gives a value
strictly above one with a representative in that same base. -/
private theorem named_disc_base_step (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ S : SortedSubstructure d.structureOn, S.structureOn.IsVFGenerated →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ b : S.carrier .vf, 1 < d.ring.valuation b.val := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S generated nontrivial
  obtain ⟨t,ht,hv⟩ := nontrivial
  obtain ⟨x,hx⟩ := generated t
  have eq := (canonicalSubstructure_rvMap d.ring d.convex d.rvPowers.pow S x).symm.trans (congrArg Subtype.val hx)
  have nz : x.val ≠ 0 := fun h => ht ((eq.symm.trans (congrArg (rv d.ring) h)).trans (map_zero _))
  have hval : d.ring.valuation x.val ≠ 1 := by
    rw [← unsignedValue_rv,eq]
    exact hv
  rcases lt_or_gt_of_ne hval with small | large
  · let B := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    have mem := (mem_subfieldOfFieldSubstructure F d.orderedTerms B x.val).mpr x.property
    have inv := (mem_subfieldOfFieldSubstructure F d.orderedTerms B x.val⁻¹).mp (inv_mem mem)
    refine ⟨⟨x.val⁻¹,inv⟩,?_⟩
    change 1 < d.ring.valuation x.val⁻¹
    rw [map_inv₀,one_lt_inv₀ ((pos_iff_ne_zero).mpr ((map_ne_zero d.ring.valuation).mpr nz))]
    exact small
  · exact ⟨x,large⟩

set_option linter.style.haveILetI false in
/-- Lemma 3.34 over the original parameters and the named disc codes.
The four forms, strict monotonicity, and disc preservation are all
conclusions of the earlier fixed-base results. -/
theorem named_disc_bijection_preserves_form
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (hL : #(Σ i, L.Functions i) ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    (∀ U, (univ : Set K).Definable₁ (convexLanguage L) U → UnaryValuativeSet d.ring U) →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    (∀ (B : Set K) (a c : K), a ∈ Substructure.closure L (insert c B) →
      a ∉ Substructure.closure L B → c ∈ Substructure.closure L (insert a B)) →
    ∀ (S : SortedSubstructure d.structureOn), S.structureOn.IsVFGenerated → #(S.carrier .vf) ≤ μ →
    (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
    PositioningChartHypotheses S →
    (∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition S g) →
    (∀ k (p : fieldAssignment k (CanonicalSort d.ring)),
      let B := d.structureOn.termGenerated (namedFieldAssignment S p)
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → B.carrier s),
        φ.realize B.structureOn v ↔ φ.realize d.structureOn (fun s i => (v s i).val)) →
    ∀ {n : ℕ} (closed : Fin n → Bool) (D : Fin n → DiscCode d.ring)
    (c : Fin n → K) (t : Fin n → RV0 d.ring), (∀ i, unsignedValue d.ring (t i) ≠ 0) →
    representsDiscTuple d.ring closed D c t →
    ∀ {A B : Set K} {f g : K → K},
    GeneratesType {U : Set K | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 1 (CanonicalSort d.ring) | w .vf 0 ∈ U}} A →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed D
      {w : fieldAssignment 2 (CanonicalSort d.ring) | w .vf 0 ∈ A ∧ f (w .vf 0) = w .vf 1} →
    BijOn f A B → InvOn g f A B →
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    IsOMinimal (K := Residue d.ring) L → IsPowerBounded (K := Residue d.ring) L →
    InterpretsOrderedFieldTerms (A := Residue d.ring) F →
    ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring B k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat hom induced holly cells exchange S generated small nontrivial chart calculus elementary
    n closed D c t proper rep A B f g atom forward bij inv
  have hK : μ < #K := cardinal_lt_of_realizesFieldTypes (fun _ h => sat.realizesFieldTypes (h.trans_lt hκ))
  have step := named_disc_base_step d S generated nontrivial
  have nontrivialValue : d.ring.valuation.IsNontrivial := by
    letI := Preorder.topology K
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  have density := d.powers.value_denselyOrdered d.ring nontrivialValue
  have noMax : NoMaxOrder d.ring.ValueGroup := by
    obtain ⟨b,hb⟩ := step
    refine ⟨fun r => ?_⟩
    by_cases h : r = 0
    · exact ⟨1,h ▸ zero_lt_one⟩
    · exact ⟨r * d.ring.valuation b.val,by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hb ((pos_iff_ne_zero).mpr h)⟩
  letI := density
  let O := d.ring
  let C : Set ((Fin n ⊕ Fin n) → K) := {a | ∀ i, (D i).points O =
    (if closed i then closedDisc else openDisc) O (a (.inl i)) (O.valuation (a (.inr i)))}
  choose a ha using fun i => rv_surjective O (t i)
  have ne : C.Nonempty := by
    refine ⟨Sum.elim c a,fun i => ?_⟩
    change (D i).points O = (if closed i then closedDisc else openDisc) O (c i) (O.valuation (a i))
    rw [← unsignedValue_rv O (a i),ha]
    exact rep i
  obtain ⟨eqn,same⟩ := disc_representative_class_formula O (d.orderedTerms.valued O).toInterpretsFieldTerms
    closed (fun i => (D i).points O)
  have repAtom : GeneratesType {U | OverRepresentativeClass (L := convexLanguage L) (S.carrier .vf) C U}
      {w : Unit → K | w () ∈ A} := by
    refine ⟨?_,?_⟩
    · obtain ⟨x,hx⟩ := atom.nonempty
      exact ⟨fun _ => x,hx⟩
    · intro U hU x hx y hy
      have h' := OverRepresentativeClass.pullback hU (fun _ : Unit => (0 : Fin 1))
      let V := {b : K | (fun _ : Unit => b) ∈ U}
      have test : definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier closed D
          {w : fieldAssignment 1 (CanonicalSort O) | w .vf 0 ∈ V} :=
        (named_disc_definability_iff d hd presentation S generated closed D
          {w : Fin 1 → K | w 0 ∈ V}).mpr h'
      have cst (z : Unit → K) : (fun _ : Unit => z ()) = z := by funext i; cases i; rfl
      simpa only [V,mem_ofPred_eq,cst] using atom.uniform V test (x ()) hx (y ()) hy
  have repGraph : OverRepresentativeClass (L := convexLanguage L) (S.carrier .vf) C
      {z : Fin 2 → K | (z 0,z 1) ∈ fieldGraph A f} := by
    have sorted : definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier closed D
        {w : fieldAssignment 2 (CanonicalSort O) | w .vf ∈ {z : Fin 2 → K | (z 0,z 1) ∈ fieldGraph A f}} := by
      convert forward using 1
      ext w
      change (w .vf 0 ∈ A ∧ w .vf 1 = f (w .vf 0)) ↔ _
      exact and_congr_right (fun _ => eq_comm)
    exact (named_disc_definability_iff d hd presentation S generated closed D _).mp sorted
  obtain ⟨disc,mon⟩ := unary_comparison_over_disc_codes S chart F.minusOne calculus hμ hK hL small
    exchange elementary closed D c t proper rep atom forward bij inv
  exact atomic_injection_same_form_with_representatives d hd hμ hκ density noMax sat hom induced
    holly cells (S.carrier .vf) A B C f g small step eqn ne same repAtom repGraph disc mon

end GeneralizedEuler.Section5
