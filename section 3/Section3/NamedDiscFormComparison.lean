module

public import Section3.AtomicValuationSymmetry
public import Section3.AtomicUnaryComparison
public import Section2.AdjunctionPowers
import all Section3.AtomicUnaryComparison
import all Section3.DiscAtomicSlices
import all Section3.SplittingValues

/-! The four unary forms over the original field parameters and a
finite tuple of named disc codes. -/

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- In Lemma 3.34 the four forms follow from the ordinary unary Holly
and value cell decompositions, applied using the named-code symmetries. -/
theorem atomic_injection_same_form_with_fixed_value
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    (∀ D, (univ : Set K).Definable₁ (convexLanguage L) D → UnaryValuativeSet d.ring D) →
    (∀ D, ValueDefinable (L := L) d.ring univ D → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ U ∈ Q, IsUnaryCell U) ∧ D = ⋃ U ∈ Q, U) →
    ∀ {I : Type} [Fintype I] (B A A' : Set K) (C : Set (I → K)) (f g : K → K), #B ≤ μ →
    (∃ γ : d.ring.ValueGroup, 1 < γ ∧
      ∀ e : UnaryMapSymmetry (L := L) d.ring A f, (∀ b : B, e.fieldMap b.val = b.val) →
        (fun z : I → K => e.fieldMap ∘ z) '' C = C →
        valuationRingEquiv d.ring e.fieldMap e.ring γ = γ) →
    ∀ (eqn : (convexLanguage L).Formula (I ⊕ I)), C.Nonempty →
    (∀ c ∈ C, ∀ e, eqn.Realize (Sum.elim c e) ↔ e ∈ C) →
    GeneratesType {D | OverRepresentativeClass (L := convexLanguage L) B C D}
      {z : Unit → K | z () ∈ A} →
    OverRepresentativeClass (L := convexLanguage L) B C {z : Fin 2 → K | (z 0, z 1) ∈ fieldGraph A f} →
    DiscToDiscOn d.ring A A' f g → (StrictMonoOn f A ∨ StrictAntiOn f A) →
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    IsOMinimal (K := Residue d.ring) L → IsPowerBounded (K := Residue d.ring) L →
    InterpretsOrderedFieldTerms (A := Residue d.ring) terms →
    ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring A' k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density noMax sat hom induced holly cells I finite B A A' C f g small step eqn
    nonempty sameClass atom graphDef disc mon
  letI := density
  letI := noMax
  let J := convexLanguage L
  let O := d.ring
  obtain ⟨γ,hγ,fixed⟩ := step
  let Moves := {e : UnaryMapSymmetry (L := L) O A f //
    (∀ x : B, e.fieldMap x.val = x.val) ∧ (fun z : I → K => e.fieldMap ∘ z) '' C = C}
  let e (i : Moves) := i.val.fieldMap
  have transA : ∀ x ∈ A, ∀ y ∈ A, ∃ i, e i x = y := by
    intro x hx y hy
    obtain ⟨s,hit,fix,cls⟩ := unaryMapSymmetry_preserving_representative_class_of_homogeneous_base d hd hμ hκ sat hom
      B A C f small eqn nonempty sameClass atom graphDef x hx y hy
    exact ⟨⟨s,fix,cls⟩,hit⟩
  have memA : A.Nonempty := by
    obtain ⟨x,hx⟩ := atom.nonempty
    exact ⟨x (),hx⟩
  have stable {U : Set K} (pres : ∀ i : Moves, e i '' U = U) (i : Moves) (x : K) : e i x ∈ U ↔ x ∈ U := by
    calc
      e i x ∈ U ↔ e i x ∈ e i '' U := by simp only [pres i]
      _ ↔ x ∈ U := (e i).injective.mem_set_image
  have shape {U : Set K} (defU : (univ : Set K).Definable₁ J U) (ne : U.Nonempty)
      (pres : ∀ i : Moves, e i '' U = U) (transU : ∀ x ∈ U, ∀ y ∈ U, ∃ i, e i x = y) :
      IsAtomicShape O U :=
    atomic_shape_of_valuation_symmetries O d.convex (d.orderedTerms.valued O) e (fun i => i.val.ordered)
      (fun i => i.val.ring) (stable pres) transU γ hγ
      (fun i => fixed i.val i.property.1 i.property.2)
      (d.powers.value_has_square_root O) cells defU ne (holly _ defU)
  obtain ⟨c,hc⟩ := nonempty
  have graphU : (univ : Set K).Definable₂ J (fieldGraph A f) := definable_of_overRepresentativeClass graphDef c hc
  have dom : (univ : Set K).Definable₁ J A := by
    have proj := definable_section_exists graphU (show (univ : Set K).Definable₁ J (univ : Set K) from
      by simp [Set.Definable₁]) false
    convert proj using 1
    ext x
    simp [fieldGraph]
  have img : (univ : Set K).Definable₁ J A' := by
    rw [← disc.1.image_eq]
    simpa only [inter_univ] using graphImage_definable graphU
      (show (univ : Set K).Definable₁ J (univ : Set K) from by simp [Set.Definable₁])
  have ne' : A'.Nonempty := disc.1.image_eq ▸ memA.image f
  have pres' (i : Moves) : e i '' A' = A' := by
    rw [← disc.1.image_eq]
    exact i.val.image_fixed O
  have trans' : ∀ x ∈ A', ∀ y ∈ A', ∃ i, e i x = y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := disc.1.surjOn hx
    obtain ⟨b,hb,rfl⟩ := disc.1.surjOn hy
    obtain ⟨i,hi⟩ := transA a ha b hb
    exact ⟨i,(i.val.commutes a ha).trans (congrArg f hi)⟩
  letI := residueLinearOrder O d.convex
  letI := residue_isOrderedRing O d.convex
  intro omin bounded residueTerms
  exact atomic_injection_preserves_form O d.convex d.rvPowers.pow
    (d.orderedTerms.valued O).toInterpretsFieldTerms terms.minusOne d.orderedTerms.realize_minusOne
    induced (shape dom memA (fun i => i.val.source) transA) (shape img ne' pres' trans') disc mon graphU
    (fun i : Moves => i.val) transA omin bounded residueTerms

set_option linter.style.haveILetI false in
/-- A field name of value above one supplies the fixed step. -/
theorem atomic_injection_same_form_with_representatives
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    (∀ D, (univ : Set K).Definable₁ (convexLanguage L) D → UnaryValuativeSet d.ring D) →
    (∀ D, ValueDefinable (L := L) d.ring univ D → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ U ∈ Q, IsUnaryCell U) ∧ D = ⋃ U ∈ Q, U) →
    ∀ {I : Type} [Fintype I] (B A A' : Set K) (C : Set (I → K)) (f g : K → K), #B ≤ μ →
    (∃ b : B, 1 < d.ring.valuation b.val) →
    ∀ (eqn : (convexLanguage L).Formula (I ⊕ I)), C.Nonempty →
    (∀ c ∈ C, ∀ e, eqn.Realize (Sum.elim c e) ↔ e ∈ C) →
    GeneratesType {D | OverRepresentativeClass (L := convexLanguage L) B C D}
      {z : Unit → K | z () ∈ A} →
    OverRepresentativeClass (L := convexLanguage L) B C {z : Fin 2 → K | (z 0, z 1) ∈ fieldGraph A f} →
    DiscToDiscOn d.ring A A' f g → (StrictMonoOn f A ∨ StrictAntiOn f A) →
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    IsOMinimal (K := Residue d.ring) L → IsPowerBounded (K := Residue d.ring) L →
    InterpretsOrderedFieldTerms (A := Residue d.ring) terms →
    ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring A' k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density noMax sat hom induced holly cells I finite B A A' C f g small step
  obtain ⟨b,hb⟩ := step
  apply atomic_injection_same_form_with_fixed_value d hd hμ hκ density noMax sat hom induced holly cells
    B A A' C f g small
  exact ⟨d.ring.valuation b.val,hb,fun e fix _ =>
    (valuationRingEquiv_valuation d.ring e.fieldMap e.ring b.val).trans (congrArg d.ring.valuation (fix b))⟩

end GeneralizedEuler.Section3
