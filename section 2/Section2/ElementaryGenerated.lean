module

public import Section2.InterpretedValuedTheory
public import Section2.RVMonomials
public import Section2.SortedQE
public import Section2.FieldReduct
public import Section2.FieldOperations

/-! Nontrivial valuation in the elementarity criterion after Theorem 2.16. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w a

variable {L : Language.{u, v}} {E : Type w}
  {K : Type (max u v w a)} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (P : E → RV0 O → RV0 O)

private abbrev NoVariables : TCsort → Type a := fun _ => PEmpty

private def noAssignment {M : TCsort → Type*} : ∀ s, NoVariables.{a} s → M s :=
  fun _ i => PEmpty.elim i

private def nontrivialValueWitness : SortedFormula L E (AddSortedVar (NoVariables.{a}) .rv) :=
  let t : SortedTerm L E (AddSortedVar (NoVariables.{a}) .rv) .rv := .var (.inr ⟨rfl⟩)
  (.equal t rvZeroTerm : SortedFormula L E _).neg.conjunction
    (rvSameUnsignedValueFormula t rvOneTerm).neg

private theorem nontrivialValueWitness_isQF :
    (nontrivialValueWitness.{u, v, w, a} (L := L) (E := E)).IsQF := by
  apply SortedFormula.conjunction_isQF
  · exact SortedFormula.neg_isQF (.equal _ _)
  · exact SortedFormula.neg_isQF (rvSameUnsignedValueFormula_isQF _ _)

private theorem realize_nontrivialValueWitness (t : RV0 O) :
    (nontrivialValueWitness.{u, v, w, a} (L := L) (E := E)).realize
      (canonicalStructure O hO P)
      (extendSortedAssignment noAssignment t) ↔ t ≠ 0 ∧ unsignedValue O t ≠ 1 := by
  simp only [nontrivialValueWitness, SortedFormula.realize_conjunction, SortedFormula.realize_neg,
    SortedFormula.realize, realize_rvZeroTerm, realize_rvSameUnsignedValueFormula O hO P,
    SortedTerm.realize, extendSortedAssignment, rvOneTerm]
  change (t ≠ 0 ∧ unsignedValue O t ≠ unsignedValue O (1 : RV0 O)) ↔ _
  rw [map_one]

/-- Corollary 2.17. A VF-generated substructure is elementary exactly
when its valuation is nontrivial. The proper-pair input takes a
VF-generated substructure with nontrivial valuation to a model of the
sorted theory. -/
theorem elementary_iff_nontrivial_of_vfGenerated
    (T : SortedTheory L E)
    (hQE : ∀ {Var : TCsort → Type a} (φ : SortedFormula L E Var), ∃ ψ, ψ.IsQF ∧
      ∀ M : T.PointedModel Var, M.realizes φ ↔ M.realizes ψ)
    (hM : ∀ ψ ∈ T, ψ.realize (canonicalStructure O hO P))
    (hVal : O.valuation.IsNontrivial)
    (S : SortedSubstructure (canonicalStructure (L := L) O hO P))
    (hS : ∀ s, Nonempty (S.carrier s))
    (hGen : S.structureOn.IsVFGenerated)
    (hProper : S.structureOn.IsVFGenerated →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue O t.val ≠ 1) →
      ∀ ψ ∈ T, ψ.realize S.structureOn) :
    (∀ {Var : TCsort → Type a} (φ : SortedFormula L E Var) (x : ∀ s, Var s → S.carrier s),
      φ.realize S.structureOn x ↔
        φ.realize (canonicalStructure O hO P) (fun s i => (x s i).val)) ↔
      ∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue O t.val ≠ 1 := by
  classical
  let M := canonicalStructure (L := L) O hO P
  constructor
  · intro hElem
    let φ : SortedFormula L E (NoVariables.{a}) :=
      (SortedFormula.all .rv (nontrivialValueWitness.{u, v, w, a} (L := L) (E := E)).neg).neg
    let e : ∀ s, NoVariables.{a} s → S.carrier s := noAssignment
    obtain ⟨x, hx₀, hx₁⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hVal
    have hSat : φ.realize M (fun s i => (e s i).val) := by
      simp only [φ, SortedFormula.realize_neg, SortedFormula.realize, not_forall, not_not]
      refine ⟨rv O x, ?_⟩
      have he : (fun s (i : NoVariables.{a} s) => (e s i).val) =
          (noAssignment : ∀ s, NoVariables.{a} s → CanonicalSort O s) := funext fun _ => funext fun i => i.elim
      rw [he, realize_nontrivialValueWitness.{u, v, w, a} (L := L) O hO P]
      exact ⟨(rv_eq_zero_iff O).not.mpr hx₀, by rw [unsignedValue_rv]; exact hx₁.ne⟩
    have h := (hElem φ e).mpr hSat
    simp only [φ, SortedFormula.realize_neg, SortedFormula.realize, not_forall, not_not] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨t, (realize_nontrivialValueWitness.{u, v, w, a} (L := L) O hO P t.val).mp ?_⟩
    have hi := S.inclusion.realize_qf (nontrivialValueWitness_isQF.{u, v, w, a} (L := L) (E := E))
      (extendSortedAssignment e t)
    have hArgs : S.inclusion.mapAssignment (extendSortedAssignment e t) =
        extendSortedAssignment noAssignment t.val := by
      funext s i
      rw [SortedEmbedding.mapAssignment_apply, SortedSubstructure.inclusion_apply]
      cases i with
      | inl i => exact i.elim
      | inr i =>
        obtain rfl := i.down
        rfl
    rw [hArgs] at hi
    exact hi.mpr ht
  · intro hProperS Var φ x
    obtain ⟨ψ, hqf, hEq⟩ := hQE φ
    let m : T.PointedModel Var :=
      ⟨CanonicalSort O, M, fun s i => (x s i).val,
        fun s => by cases s <;> exact ⟨0⟩, hM⟩
    have hs : ∀ θ ∈ T, θ.realize S.structureOn := hProper hGen hProperS
    let n : T.PointedModel Var := ⟨(fun s => S.carrier s), S.structureOn, x, hS, hs⟩
    have h := S.inclusion.realize_qf hqf x
    have he : S.inclusion.mapAssignment x = fun s i => (x s i).val := by
      funext s i
      rw [SortedEmbedding.mapAssignment_apply, SortedSubstructure.inclusion_apply]
    rw [he] at h
    exact (hEq n).trans (h.symm.trans (hEq m).symm)

set_option linter.style.haveILetI false in
/-- For the interpreted theory in Corollary 2.17, a proper
VF-generated substructure needs only the proper valued-field model
condition. Its quotient interpretation is inherited by valued-field QE. -/
theorem elementary_iff_nontrivial_of_interpreted_vfGenerated
    (I : QuotientInterpretation (convexLanguage L) L E)
    (minusOne : L.Term Empty) (T : (convexLanguage L).Theory)
    (hQE : ∀ {Var : TCsort → Type a} (φ : SortedFormula L E Var), ∃ ψ, ψ.IsQF ∧
      ∀ M : (interpretedValuedTheory I minusOne T).PointedModel Var, M.realizes φ ↔ M.realizes ψ)
    (hQEv : EliminatesQuantifiers T)
    (hM : ∀ ψ ∈ interpretedValuedTheory I minusOne T, ψ.realize (canonicalStructure O hO P))
    (hVal : O.valuation.IsNontrivial)
    (S : SortedSubstructure (canonicalStructure (L := L) O hO P))
    (hS : ∀ s, Nonempty (S.carrier s))
    (hGen : S.structureOn.IsVFGenerated)
    (hProper : (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue O t.val ≠ 1) →
      letI := valuedStructureOfSorted S.structureOn (recoveredRing S.structureOn minusOne)
      S.carrier .vf ⊨ T) :
    (∀ {Var : TCsort → Type a} (φ : SortedFormula L E Var) (x : ∀ s, Var s → S.carrier s),
      φ.realize S.structureOn x ↔
        φ.realize (canonicalStructure O hO P) (fun s i => (x s i).val)) ↔
      ∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue O t.val ≠ 1 := by
  apply elementary_iff_nontrivial_of_vfGenerated.{u, v, w, a} O hO P
    (interpretedValuedTheory I minusOne T) hQE hM hVal S hS hGen
  intro hG hV
  letI : Nonempty (S.carrier .vf) := hS .vf
  exact models_interpretedValuedTheory_of_vfGenerated _ I minusOne
    S.structureOn S.inclusion hQEv hM hG (hProper hV)

/-- The sentence asserting that the valuation-ring predicate is proper. -/
def properValuationSentence (L : Language) : (convexLanguage L).Sentence :=
  ((.rel (.inr RingPredicate.mem) (fun _ => .var (.inr 0)) :
    (convexLanguage L).BoundedFormula Empty 1).not).ex

theorem realize_properValuationSentence {J : Type*} [V : (convexLanguage L).Structure J] :
    J ⊨ properValuationSentence L ↔
      ∃ a : J, ¬ Language.Structure.RelMap (L := convexLanguage L) (.inr RingPredicate.mem) (fun _ => a) := by
  unfold properValuationSentence Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro a
  simp only [BoundedFormula.realize_not]
  rfl

set_option linter.style.haveILetI false in
/-- A proper VF-generated base inherits the interpreted theory. The
universal axioms of the valued theory descend along its recovered
valued-field embedding, and a nontrivial value supplies an outside point. -/
theorem models_interpretedValuedTheory_of_universal_and_proper
    (terms : OrderedFieldTerms L) (hTerms : InterpretsOrderedFieldTerms (A := K) terms)
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (I : QuotientInterpretation (convexLanguage L) L E)
    (T U : (convexLanguage L).Theory) [U.IsUniversal] (hQE : EliminatesQuantifiers T)
    (axioms : ∀ (F : Type (max u v w a)) [(convexLanguage L).Structure F],
      F ⊨ T ↔ F ⊨ insert (properValuationSentence L) U)
    (hM : ∀ ψ ∈ interpretedValuedTheory I minusOne T, ψ.realize (canonicalStructure O hO P))
    (S : SortedSubstructure (canonicalStructure (L := L) O hO P))
    (gen : S.structureOn.IsVFGenerated)
    (val : ∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue O t.val ≠ 1) :
    ∀ ψ ∈ interpretedValuedTheory I minusOne T, ψ.realize S.structureOn := by
  let M := canonicalStructure (L := L) O hO P
  let V := valuedStructureOfSorted M (recoveredRing M minusOne)
  let W := valuedStructureOfSorted S.structureOn (recoveredRing S.structureOn minusOne)
  letI := V
  letI := W
  let i := valuedEmbeddingOfSorted S.inclusion minusOne
  have eq : V = convexStructure O L := recoveredValuedStructure_canonical_eq O hO P
    minusOne hm
  have hT := ((models_interpretedValuedTheory_iff M I minusOne T).mp hM).1
  have universal : K ⊨ U := by
    letI := (axioms K).mp hT
    exact ⟨fun φ hφ => Theory.realize_sentence_of_mem (insert (properValuationSentence L) U)
      (Set.mem_insert_of_mem _ hφ)⟩
  letI := universal
  have old : S.carrier .vf ⊨ U := Theory.IsUniversal.models_of_embedding i
  obtain ⟨t, ht, hv⟩ := val
  obtain ⟨a, ha⟩ := gen t
  have ea : rv O a.val = t.val :=
    (canonicalSubstructure_rvMap O hO P S a).symm.trans (congrArg Subtype.val ha)
  have ha0 : a.val ≠ 0 := by
    intro h
    exact ht (ea.symm.trans (h ▸ map_zero (rv O)))
  have ha1 : O.valuation a.val ≠ 1 := by
    rw [← unsignedValue_rv, ea]
    exact hv
  have outside : ∃ b : S.carrier .vf, b.val ∉ O := by
    by_cases h : a.val ∈ O
    · have lt := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr h) ha1
      let D := vfReductOfSortedSubstructure O hO P S
      have hin : a.val⁻¹ ∈ S.carrier .vf :=
        (mem_subfieldOfFieldSubstructure terms hTerms D _).mp
          ((subfieldOfFieldSubstructure terms hTerms D).inv_mem
            ((mem_subfieldOfFieldSubstructure terms hTerms D _).mpr a.property))
      refine ⟨⟨a.val⁻¹, hin⟩, fun hb => ?_⟩
      have le := (O.valuation_le_one_iff _).mpr hb
      rw [map_inv₀] at le
      exact (not_le_of_gt lt) ((inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr ha0))).mp le)
    · exact ⟨a, h⟩
  have hp : S.carrier .vf ⊨ properValuationSentence L := by
    obtain ⟨b, hb⟩ := outside
    apply (realize_properValuationSentence (L := L)).mpr
    refine ⟨b, fun h => hb ?_⟩
    have rel := (i.map_rel (.inr RingPredicate.mem) (fun _ => b)).mpr h
    have harg : (i : S.carrier .vf → K) ∘ (fun _ : Fin 1 => b) = (fun _ => b.val) := by
      funext j
      simp only [i, Function.comp_apply, valuedEmbeddingOfSorted_apply, SortedSubstructure.inclusion_apply]
    have claim : @Language.Structure.RelMap (convexLanguage L) K V 1 (.inr RingPredicate.mem)
        (fun _ => b.val) := harg ▸ rel
    exact (convexStructure_mem O (fun _ => b.val)).mp (eq ▸ claim)
  have hS : S.carrier .vf ⊨ T := (axioms _).mpr ⟨fun φ hφ => by
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ
    · exact hp
    · letI := old
      exact Theory.realize_sentence_of_mem U hφ⟩
  let : Nonempty (S.carrier .vf) := ⟨a⟩
  exact models_interpretedValuedTheory_of_vfGenerated M I minusOne S.structureOn
    S.inclusion hQE hM gen hS

end GeneralizedEuler.Section2
