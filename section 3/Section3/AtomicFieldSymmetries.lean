module

public import Section3.AtomicFormTheorem
public import Section2.CanonicalHomogeneity
public import Section2.ResidueMap
public import Section3.RepresentativeHomogeneity
import all Section2.PowerBounded
import all Section2.ConvexLanguage
import all Section2.FieldOperations
import all Section3.DiscAtomicSlices

/-! The transitive symmetries of an atom over field parameters are
obtained from homogeneous elementary extensions and the natural maps
on the residue fields. -/

public section

noncomputable section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
private theorem unaryMapSymmetry_of_field_automorphism
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (A : Set K) (f : K → K) (g : K ≃[convexLanguage L] K),
      (∀ a b : K, (a ∈ A ∧ b = f a) ↔ (g a ∈ A ∧ g b = f (g a))) →
      ∃ e : UnaryMapSymmetry (L := L) d.ring A f, ∀ x, e.fieldMap x = g x := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro A f g invariant
  let plain : K ↪[L] K :=
    { toFun := g
      inj' := g.injective
      map_fun' := fun s a => g.map_fun (.inl s) a
      map_rel' := fun s a => g.map_rel (.inl s) a }
  let ringMap := ringHomOfFieldEmbedding terms d.orderedTerms d.orderedTerms plain
  let e : K ≃+* K := RingEquiv.ofBijective ringMap ⟨g.injective, g.surjective⟩
  have eVal (a : K) : e a = g a := rfl
  have respects : RespectsValuationRing d.ring d.ring e.toRingHom := by
    intro a
    exact g.map_rel (.inr .mem) (fun _ => a)
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  obtain ⟨r, hr⟩ := exists_residueEmbedding_of_sections d.ring d.ring e.toRingHom respects
    plain (fun _ => rfl) hd.2.2 hd.2.2
  have rSurj : Function.Surjective r := by
    intro z
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := d.ring) z
    let a := e.symm b.val
    have hae : e a = b.val := e.apply_symm_apply b.val
    have ha : a ∈ d.ring := (respects a).mp (hae.symm ▸ b.property)
    refine ⟨IsLocalRing.residue d.ring ⟨a,ha⟩, ?_⟩
    rw [hr, mapResidue_residue]
    exact congrArg (IsLocalRing.residue d.ring) (Subtype.ext hae)
  let residueMap : Residue d.ring ≃[L] Residue d.ring :=
    { toEquiv := Equiv.ofBijective r ⟨r.injective,rSurj⟩
      map_fun' := fun s a => r.map_fun s a
      map_rel' := fun s a => r.map_rel s a }
  have preserves (a b : K) :
      (a ∈ A ∧ b = f a) ↔ (e a ∈ A ∧ e b = f (e a)) := by
    simpa only [eVal] using invariant a b
  have mapDomain : e '' A = A := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ((preserves b (f b)).mp ⟨hb,rfl⟩).1
    · intro ha
      have pair := (preserves (e.symm a) (e.symm (f a))).mpr (by simpa using ha)
      exact ⟨e.symm a, pair.1, e.apply_symm_apply a⟩
  exact ⟨⟨e, strictMono_ringHomOfFieldEmbedding terms d.orderedTerms d.orderedTerms plain,
      respects, mapDomain, fun a ha => ((preserves a (f a)).mp ⟨ha,rfl⟩).2, residueMap, hr⟩, eVal⟩

set_option linter.style.haveILetI false in
/-- A pair of points in an atom over a small field base has a
base-fixing symmetry of any unary graph defined over that base. -/
theorem unaryMapSymmetry_of_homogeneous_field_base
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    ∀ (B A : Set K) (f : K → K), #B < κ →
      GeneratesType {C | B.Definable₁ (convexLanguage L) C} A →
      B.Definable₂ (convexLanguage L) (fieldGraph A f) →
      ∀ x ∈ A, ∀ y ∈ A, ∃ e : UnaryMapSymmetry (L := L) d.ring A f, e.fieldMap x = y := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  let J := convexLanguage L
  intro hom B A f small atom graphDef x hx y hy
  let Names := B ⊕ Unit
  let names (a : K) : Names → K := Sum.elim Subtype.val (fun _ => a)
  have namesSmall : #Names < κ := by
    rw [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
    exact Cardinal.add_lt_of_lt hκ small (one_lt_aleph0.trans_le hκ)
  have agreement : SaturatedExtension.PartElem (L := J) (names x) (names y) := by
    intro n φ z
    let ψ : J.Formula Names := φ.toFormula.relabel (Sum.elim id z)
    let D : Set K := {a | ψ.Realize (names a)}
    have defD : B.Definable₁ J D := by
      apply Set.definable_iff_exists_formula_sum.mpr
      let r : Names → B ⊕ Fin 1 := Sum.map id (fun _ => 0)
      refine ⟨ψ.relabel r, ?_⟩
      ext a
      change ψ.Realize (names (a 0)) ↔ (ψ.relabel r).Realize (Sum.elim Subtype.val a)
      have values : names (a 0) = Sum.elim Subtype.val a ∘ r := funext fun i => by cases i <;> rfl
      rw [values]
      exact Formula.realize_relabel.symm
    have eval (a : K) : a ∈ D ↔ φ.Realize (names a) (names a ∘ z) := by
      change ψ.Realize (names a) ↔ _
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      rfl
    exact (eval x).symm.trans ((atom.uniform D defD x hx y hy).trans (eval y))
  obtain ⟨g, moved, fixed⟩ : ∃ g : K ≃[J] K, g x = y ∧ ∀ b : B, g b.val = b.val := by
    obtain ⟨g, hg⟩ := hom Names (names x) (names y) namesSmall agreement
    exact ⟨g, hg (.inr ()), fun b => hg (.inl b)⟩
  have invariant (a b : K) : (a ∈ A ∧ b = f a) ↔ (g a ∈ A ∧ g b = f (g a)) := by
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp graphDef
    let z : Fin 2 → K := ![a,b]
    have h := g.toElementaryEmbedding.map_formula φ (Sum.elim Subtype.val z)
    change φ.Realize (g ∘ Sum.elim (Subtype.val : B → K) z) ↔
      φ.Realize (Sum.elim (Subtype.val : B → K) z) at h
    have mapped : g ∘ Sum.elim (Subtype.val : B → K) z =
        Sum.elim (Subtype.val : B → K) (g ∘ z) := by
      funext i
      cases i with
      | inl i => exact fixed i
      | inr i => rfl
    rw [mapped] at h
    exact (Set.ext_iff.mp hφ z).trans (h.symm.trans (Set.ext_iff.mp hφ (g ∘ z)).symm)
  obtain ⟨e, he⟩ := unaryMapSymmetry_of_field_automorphism d hd A f g invariant
  exact ⟨e, (he x).trans moved⟩

set_option linter.style.haveILetI false in
/-- Definable unary graphs over finite representative classes have
transitive symmetries on each source atom over those parameters. -/
theorem unaryMapSymmetry_preserving_representative_class_of_homogeneous_base
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    ∀ {I : Type} [Fintype I] (B A : Set K) (C : Set (I → K)) (f : K → K), #B ≤ μ →
      ∀ (eqn : (convexLanguage L).Formula (I ⊕ I)), C.Nonempty →
      (∀ c ∈ C, ∀ e, eqn.Realize (Sum.elim c e) ↔ e ∈ C) →
      GeneratesType {D | OverRepresentativeClass (L := convexLanguage L) B C D}
        {z : Unit → K | z () ∈ A} →
      OverRepresentativeClass (L := convexLanguage L) B C
        {z : Fin 2 → K | (z 0, z 1) ∈ fieldGraph A f} →
      ∀ x ∈ A, ∀ y ∈ A, ∃ e : UnaryMapSymmetry (L := L) d.ring A f,
        e.fieldMap x = y ∧ (∀ b : B, e.fieldMap b.val = b.val) ∧
        (fun z : I → K => e.fieldMap ∘ z) '' C = C := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat hom I finite B A C f small eqn nonempty sameClass atom graphDef x hx y hy
  obtain ⟨c, hc⟩ := nonempty
  obtain ⟨g, fixed, move, classMap⟩ := exists_automorphism_of_same_finite_represented_type
    hμ hκ sat hom B small C eqn c hc sameClass atom
    (x := fun _ => x) (y := fun _ => y) hx hy
  have gc : g ∘ c ∈ C := classMap ▸ Set.mem_image_of_mem (fun z : I → K => g ∘ z) hc
  have invariant (a b : K) : (a ∈ A ∧ b = f a) ↔ (g a ∈ A ∧ g b = f (g a)) := by
    obtain ⟨φ, hφ⟩ := graphDef
    let z : Fin 2 → K := ![a,b]
    have h := g.toElementaryEmbedding.map_formula φ (Sum.elim Subtype.val (Sum.elim z c))
    change φ.Realize (g ∘ Sum.elim (Subtype.val : B → K) (Sum.elim z c)) ↔
      φ.Realize (Sum.elim (Subtype.val : B → K) (Sum.elim z c)) at h
    have mapped : g ∘ Sum.elim (Subtype.val : B → K) (Sum.elim z c) =
        Sum.elim Subtype.val (Sum.elim (g ∘ z) (g ∘ c)) := by
      funext i
      cases i with
      | inl i => exact fixed i
      | inr i => cases i <;> rfl
    rw [mapped] at h
    exact (hφ z c hc).trans (h.symm.trans (hφ (g ∘ z) (g ∘ c) gc).symm)
  obtain ⟨e, he⟩ := unaryMapSymmetry_of_field_automorphism d hd A f g invariant
  have preserves : (fun z : I → K => e.fieldMap ∘ z) = (fun z : I → K => g ∘ z) := by
    funext z i
    exact he (z i)
  exact ⟨e, (he x).trans (congrFun move ()), fun b => (he b.val).trans (fixed b),preserves.symm ▸ classMap⟩

set_option linter.style.haveILetI false in
/-- The base-fixing symmetry of a represented unary graph. -/
theorem unaryMapSymmetry_of_homogeneous_represented_base
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    ∀ {I : Type} [Fintype I] (B A : Set K) (C : Set (I → K)) (f : K → K), #B ≤ μ →
      ∀ (eqn : (convexLanguage L).Formula (I ⊕ I)), C.Nonempty →
      (∀ c ∈ C, ∀ e, eqn.Realize (Sum.elim c e) ↔ e ∈ C) →
      GeneratesType {D | OverRepresentativeClass (L := convexLanguage L) B C D}
        {z : Unit → K | z () ∈ A} →
      OverRepresentativeClass (L := convexLanguage L) B C
        {z : Fin 2 → K | (z 0, z 1) ∈ fieldGraph A f} →
      ∀ x ∈ A, ∀ y ∈ A, ∃ e : UnaryMapSymmetry (L := L) d.ring A f,
        e.fieldMap x = y ∧ ∀ b : B, e.fieldMap b.val = b.val := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat hom I finite B A C f small eqn nonempty sameClass atom graphDef x hx y hy
  obtain ⟨e,hit,fix,_⟩ := unaryMapSymmetry_preserving_representative_class_of_homogeneous_base
    d hd hμ hκ sat hom B A C f small eqn nonempty sameClass atom graphDef x hx y hy
  exact ⟨e,hit,fix⟩

set_option linter.style.haveILetI false in
/-- The form comparison for an atom over small field parameters uses
base-fixing symmetries from the homogeneous ambient. -/
theorem atomic_injection_preserves_form_over_field_base
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    ∀ (B A C : Set K) (f g : K → K), #B < κ →
    GeneratesType {D | B.Definable₁ (convexLanguage L) D} A →
    B.Definable₂ (convexLanguage L) (fieldGraph A f) →
    IsAtomicShape d.ring A → IsAtomicShape d.ring C → DiscToDiscOn d.ring A C f g →
    (StrictMonoOn f A ∨ StrictAntiOn f A) →
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    IsOMinimal (K := Residue d.ring) L → IsPowerBounded (K := Residue d.ring) L →
    InterpretsOrderedFieldTerms (A := Residue d.ring) terms →
    ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring C k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density hom induced B A C f g small atom graphDef taxA taxC disc mon
  letI := density
  let family : UnaryMapSymmetry (L := L) d.ring A f → UnaryMapSymmetry (L := L) d.ring A f := id
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  intro omin bounded resTerms
  exact atomic_injection_preserves_form d.ring d.convex d.rvPowers.pow
    (F := terms.valued.toFieldTerms) (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    terms.minusOne d.orderedTerms.realize_minusOne induced taxA taxC disc mon
    (Set.Definable.mono graphDef (Set.subset_univ _)) family
    (unaryMapSymmetry_of_homogeneous_field_base d hd hκ hom B A f small atom graphDef)
    omin bounded resTerms

set_option linter.style.haveILetI false in
/-- The atomic form comparison also applies over named finite disc codes.
The symmetry family comes from the saturated homogeneous ambient. -/
theorem atomic_injection_preserves_form_over_represented_base
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    ∀ {I : Type} [Fintype I] (B A A' : Set K) (C : Set (I → K)) (f g : K → K), #B ≤ μ →
    ∀ (eqn : (convexLanguage L).Formula (I ⊕ I)), C.Nonempty →
    (∀ c ∈ C, ∀ e, eqn.Realize (Sum.elim c e) ↔ e ∈ C) →
    GeneratesType {D | OverRepresentativeClass (L := convexLanguage L) B C D}
      {z : Unit → K | z () ∈ A} →
    OverRepresentativeClass (L := convexLanguage L) B C
      {z : Fin 2 → K | (z 0, z 1) ∈ fieldGraph A f} →
    IsAtomicShape d.ring A → IsAtomicShape d.ring A' → DiscToDiscOn d.ring A A' f g →
    (StrictMonoOn f A ∨ StrictAntiOn f A) →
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
  intro density sat hom induced I finite B A A' C f g small eqn nonempty sameClass atom graphDef taxA taxA' disc mon
  letI := density
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  intro omin bounded resTerms
  let family : UnaryMapSymmetry (L := L) d.ring A f → UnaryMapSymmetry (L := L) d.ring A f := id
  obtain ⟨c, hc⟩ := nonempty
  exact atomic_injection_preserves_form d.ring d.convex d.rvPowers.pow
    (F := terms.valued.toFieldTerms) (d.orderedTerms.valued d.ring).toInterpretsFieldTerms
    terms.minusOne d.orderedTerms.realize_minusOne induced taxA taxA' disc mon
    (definable_of_overRepresentativeClass graphDef c hc) family
    (fun x hx y hy => by
      obtain ⟨e,he,_⟩ := unaryMapSymmetry_of_homogeneous_represented_base d hd hμ hκ sat hom
        B A C f small eqn ⟨c,hc⟩ sameClass atom graphDef x hx y hy
      exact ⟨e,he⟩) omin bounded resTerms

end GeneralizedEuler.Section3
