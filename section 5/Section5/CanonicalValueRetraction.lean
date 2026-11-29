module

public import Section5.CanonicalSmallBase
public import Section5.CanonicalValueModuleOrder
public import Section4.GroupifiedRectangle
public import Section4.NoAdditiveValueRetraction
public import Section4.AnnulusRingExample
import all Section4.RectangleMap
import all Section4.HomogeneousValueLift
import all Section4.ValueEmbedding
import all Section4.SignedTensorFactors
import all Section4.BoundedIntervalScissors

/-! The consequences of the answer to Question 4.16 over the original small
base of a canonical model: the split injection after groupification with its
explicit left inverse, the absence of additive left inverses, and the
classification of products of bounded open RV-annuli. The Section 4 inputs
are supplied as in `canonical_value_injectivity_of_rv_inputs`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open Cardinal FirstOrder FirstOrder.Language GeneralizedEuler.Section2 GeneralizedEuler.Section3
open GeneralizedEuler.Section4 GeneralizedEuler.Section4.ValueObject

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

local instance canonicalValueRetractionAdditiveStructure {O' : Type u} [CommGroup O'] {JG : Language}
    [JG.Structure O'] :
    JG.Structure (Additive O') := inferInstanceAs (JG.Structure O')

set_option linter.style.haveILetI false in
private theorem canonical_powers_continuous (d : CanonicalQEModel T Tv terms graph K)
    (continuousPowers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := Preorder.topology K
    ∀ e, Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := Preorder.topology K
  obtain ⟨g,continuous⟩ := continuousPowers K d.orderedTerms d.models
  intro e
  have eq (x : PositiveField K) : (d.powers.pow e x : K) = g.pow e x := by
    let a : Fin 2 → K := ![x.val, (g.pow e x : K)]
    have h := (d.powers.defines e a).mp ((g.defines e a).mpr (totalFieldPower_positive _ x))
    exact (totalFieldPower_positive _ x).symm.trans h
  rw [funext eq]
  exact continuous e

section Statements

variable [LinearOrder E] [IsStrictOrderedRing E]

set_option linter.style.haveILetI false in
/-- The theorem answering Question 4.16 over `base`, with the value
parameters of `HasCanonicalValueInjectivity`. For every `k` the map
`K₊Γ[k] → K₊RV[k]` is injective. After groupification the map
`K(Γ[*]) → K(RV[*])` has a left inverse `ρ`, a ring homomorphism with
`ρ([U]·[I^♯]) = (-1)^i χ_K(U) [e]^i [I]` for a residue object `U` of degree
`i`, where `χ_K` is the residue Euler map normalized by `1` on the residue
point and `-1` on the unit line and `[e]` is the class of the value point.
The groupified map is moreover bijective, since the graded residue Euler map
is an isomorphism (Remark 4.23). -/
@[expose] def HasCanonicalValueRetraction (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let A := fixedBaseSignedParameters (S := base) v powers
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ values (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  exact ∃ (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable Jsign D →
        isRVSet N base (sharp N lab D))
      (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable Jsign D →
        A.Definable Jsign C → ∀ e : D ≃ C, A.Definable Jsign {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N base.carrier (sharp N lab D) (sharp N lab C))
      (he : A.Definable Jsign ({1} : Set (Fin 1 → SignedValueGroup O)))
      (ordinary : ResidueSemiring N base lab →+* ℤ),
      ordinary (residueClass (residuePointObject O c.convex P.pow base)
        (residuePoint_finite O c.convex P.pow base lab)) = 1 ∧
      ordinary (residueClass (sharpObject N base lab {1} (defSharp he))
        (sharp_residue N base lab A defSharp {1} (Set.finite_singleton _) he)) = -1 ∧
      Function.Bijective (GradedEuler.residue N base lab ordinary) ∧
      (∀ k, Function.Injective (homogeneousValueLift A N base lab defSharp liftIso k)) ∧
      ∃ ρ : SemiringGroupification.Ring (RVSemiring N base) →+*
          SemiringGroupification.Ring (SemiringOfSets (J := Jsign) A),
        ρ.comp (SemiringGroupification.map (valueFactorHom N base lab A defSharp liftIso)) =
          RingHom.id _ ∧
        (∀ {i} (R : RVObject N base i) (finite : R.IsResidue N base lab) (y : SemiringOfSets (J := Jsign) A),
          ρ (SemiringGroupification.of _
              (objectClass N base ⟨i,R⟩ * valueFactorHom N base lab A defSharp liftIso y)) =
            (-1) ^ i * (ordinary (residueClass R finite) : SemiringGroupification.Ring (SemiringOfSets (J := Jsign) A)) *
              SemiringGroupification.of _ (pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he) ^ i *
              SemiringGroupification.of _ y) ∧
        Function.Injective (SemiringGroupification.map (valueFactorHom N base lab A defSharp liftIso)) ∧
        Function.Bijective (SemiringGroupification.map (valueFactorHom N base lab A defSharp liftIso))

set_option linter.style.haveILetI false in
/-- The statement on additive retractions after the answer to Question 4.16,
over `base` with the value parameters of `HasCanonicalValueInjectivity`: the
degree-one value map `K₊Γ[1] → K₊RV[1]` has no additive left inverse, and
neither has the semiring map `K₊Γ[*] → K₊RV[*]`. -/
@[expose] def HasCanonicalNoAdditiveValueRetraction (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let A := fixedBaseSignedParameters (S := base) v powers
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ values (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  exact ∃ (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable Jsign D →
        isRVSet N base (sharp N lab D))
      (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable Jsign D →
        A.Definable Jsign C → ∀ e : D ≃ C, A.Definable Jsign {w : Fin k ⊕ Fin k → SignedValueGroup O |
          ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
        RVDefinablyEquivalent N base.carrier (sharp N lab D) (sharp N lab C)),
      (¬ ∃ r : homogeneousRV N base 1 →+ homogeneousValue (J := Jsign) A 1,
        Function.LeftInverse r (homogeneousValueLift A N base lab defSharp liftIso 1)) ∧
      ¬ ∃ r : RVSemiring N base →+ SemiringOfSets (J := Jsign) A,
        Function.LeftInverse r (valueFactorHom N base lab A defSharp liftIso)

set_option linter.style.haveILetI false in
/-- The classification of products of bounded open RV-annuli after the
answer to Question 4.16, over `base`. In additive coordinates on the
unsigned value group, `positiveSharp O v (boundedBox a)` is the product of
the annuli `A_{a_p} = {t ∈ RV⁺ : 0 < |vrv t| < a_p}`. For widths `a_p, b_q`
in the value group `G` of the base, two such products are definably
bijective over the base exactly when there is a bijection of the factors
pairing widths of the same scale (`scaleSpace`). If `c • a < b` for every
positive exponent `c`, then `A_a × A_b` and `A_b × A_b` have distinct classes
in `K₊RV[2]` and the same image in `K(RV[2])`. -/
@[expose] def HasCanonicalBoundedAnnuli (c : CanonicalQEModel T Tv terms graph K) :
    letI := c.field
    SortedSubstructure c.structureOn → Prop := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let values : Set (Additive O.ValueGroupˣ) := fixedBaseValueSubmodule O base v powers
  let embed {n : ℕ} (D : Set (Fin n → Additive O.ValueGroupˣ)) : Set (Fin n → SignedValueGroup O) :=
    mapTuples (positiveValueEmb O) '' D
  exact ∃ ordered : IsStrictOrderedModule E (Additive O.ValueGroupˣ), letI := ordered
    (∀ {m n : ℕ} (a : Fin m → Additive O.ValueGroupˣ) (b : Fin n → Additive O.ValueGroupˣ),
      (∀ i, 0 < a i) → (∀ j, 0 < b j) → (∀ i, a i ∈ values) → (∀ j, b j ∈ values) →
      (RVDefinablyEquivalent N base.carrier (positiveSharp O v (boundedBox a))
          (positiveSharp O v (boundedBox b)) ↔
        ∃ e : Fin m ≃ Fin n, ∀ i, scaleSpace E (a i) = scaleSpace E (b (e i)))) ∧
    ∀ a b : Additive O.ValueGroupˣ, 0 < a → 0 < b → a ∈ values → b ∈ values →
      (∀ r : E, 0 < r → r • a < b) →
      sharp N lab (embed (boundedBox ![a,b])) = positiveSharp O v (boundedBox ![a,b]) ∧
      sharp N lab (embed (boundedBox ![b,b])) = positiveSharp O v (boundedBox ![b,b]) ∧
      ∃ (dab : isRVSet N base (sharp N lab (embed (boundedBox ![a,b]))))
        (dbb : isRVSet N base (sharp N lab (embed (boundedBox ![b,b])))),
        objectClass N base ⟨2, sharpObject N base lab _ dab⟩ ≠
          objectClass N base ⟨2, sharpObject N base lab _ dbb⟩ ∧
        SemiringGroupification.of _ (objectClass N base ⟨2, sharpObject N base lab _ dab⟩) =
          SemiringGroupification.of _ (objectClass N base ⟨2, sharpObject N base lab _ dbb⟩)

set_option linter.style.haveILetI false in
/-- The answer to Question 4.16 (`HasCanonicalValueRetraction`) over every
base of a canonical model carrying the Section 4 RV data and a nontrivial
value, with RV saturation over its finite RV enlargements and the ordinary
Euler geometry of the induced structures. -/
theorem canonical_value_retraction_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF) (qe : EliminatesQuantifiers T)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg →
      (∃ t : base.carrier .rv, t.val ≠ 0 ∧ unsignedValue c.ring t.val ≠ 1) →
      (∀ m (y : Fin m → RV0 c.ring) k,
        RealizesFinitelySatisfiableTypes c.structureOn
          (WithBase (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))
          (BaseAssignments (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))) →
      (∀ b : SortedSubstructure c.structureOn, CanonicalEulerGeometry c b) →
      HasCanonicalValueRetraction c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base neg H val satGen geometry
  obtain ⟨defSharp, liftIso, he, bij, -⟩ :=
    canonical_tensor_presentation_of_rv_inputs c hc powers base neg H (geometry base)
  obtain ⟨defSharp', liftIso', he', ordinary, hpoint, hline, coordinates, inj, cancel⟩ :=
    canonical_value_injectivity_of_rv_inputs c hc qe only powers base neg H val satGen geometry
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let N := c.structureOn
  let lab := signedLabel O c.convex
  let A := fixedBaseSignedParameters (S := base) v pw
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ
    (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  let res := includeResidue N base lab
  let valH := valueFactorHom N base lab A defSharp liftIso
  let torus := residueClass (sharpObject N base lab {1} (defSharp he))
    (sharp_residue N base lab A defSharp {1} (Set.finite_singleton _) he)
  let pt := pieceClass ({1} : Set (Fin 1 → SignedValueGroup O)) he
  have balanced : res torus = valH pt :=
    balance_finite_value N base lab A defSharp liftIso {1} (Set.finite_singleton _) he
  let χ := (GradedEuler.residue N base lab ordinary).comp (SemiringGroupification.of _)
  have line : χ torus = -Polynomial.X := by
    change GradedEuler.residue N base lab ordinary (SemiringGroupification.of _ torus) = _
    rw [GradedEuler.residue_class, hline]
    simp
  have bij' : Function.Bijective (rectangleHom res valH torus pt balanced) := bij
  have liftχ : SemiringGroupification.lift χ = GradedEuler.residue N base lab ordinary :=
    SemiringGroupification.hom_ext (fun a => SemiringGroupification.lift_of _ _)
  refine ⟨defSharp, liftIso, he, ordinary, hpoint, hline, coordinates,
    fun k x y eq => Subtype.ext (inj (congrArg Subtype.val eq)),
    SemiringGroupification.rectangleRetraction res valH torus pt balanced χ line bij',
    SemiringGroupification.groupified_value_retracts res valH torus pt balanced χ line bij', ?_,
    SemiringGroupification.groupified_value_map_injective res valH torus pt balanced χ line bij',
    SemiringGroupification.groupified_value_map_bijective res valH torus pt balanced χ line bij'
      (liftχ ▸ coordinates)⟩
  intro i R finite y
  have h := SemiringGroupification.rectangleRetraction_homogeneous res valH torus pt balanced χ line bij'
    (residueClass R finite) y i (ordinary (residueClass R finite))
    (GradedEuler.residue_class N base lab ordinary R finite)
  rw [show res (residueClass R finite) = objectClass N base ⟨i,R⟩ from includeResidue_class R finite] at h
  exact h

set_option linter.style.haveILetI false in
/-- Additive retractions (after the answer to Question 4.16) over every base
of a canonical model carrying the Section 4 RV data and the semilinear value
geometry: neither the degree-one value map nor the full value map has an
additive left inverse. -/
theorem canonical_no_additive_value_retraction_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg → CanonicalEulerGeometry c base →
        HasCanonicalNoAdditiveValueRetraction c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  intro base neg H geometry
  obtain ⟨defSharp, liftIso, he, bij, hom⟩ :=
    canonical_tensor_presentation_of_rv_inputs c hc powers base neg H geometry
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  let A := fixedBaseSignedParameters (S := base) v pw
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ
    (fixedBaseValueSubmodule O base v pw : Set (Additive O.ValueGroupˣ)) (orderedValueLanguage E)
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  letI := residueLinearOrder O c.convex
  have residueTerms := c.residueOrderedTerms hc
  exact ⟨defSharp, liftIso,
    no_additive_value_retraction O c.convex P.pow base A defSharp liftIso terms
      residueTerms.toInterpretsFieldTerms residueTerms.one he,
    no_full_additive_value_retraction O c.convex P.pow base A defSharp liftIso terms
      residueTerms.toInterpretsFieldTerms residueTerms.one he⟩

set_option linter.style.haveILetI false in
/-- Products of bounded open RV-annuli (after the answer to Question 4.16)
over every base of a canonical model carrying the Section 4 RV data, with
RV saturation over its finite RV enlargements and the ordinary Euler
geometry of the induced structures. -/
theorem canonical_bounded_annuli_of_rv_inputs (c : CanonicalQEModel T Tv terms graph K)
    (hc : c.satisfiesTCVF)
    (powers : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := c.field
    letI := c.order
    letI := c.orderedRing
    letI := c.languageStructure
    letI := c.residueStructure
    ∀ (base : SortedSubstructure c.structureOn) (neg : rv c.ring (-1) ∈ base.carrier .rv),
      FixedBaseRVInputs base neg →
      (∀ m (y : Fin m → RV0 c.ring) k,
        RealizesFinitelySatisfiableTypes c.structureOn
          (WithBase (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))
          (BaseAssignments (c.structureOn.termGenerated
            (namedTuple base (rvTermAssignment (Z := CanonicalSort c.ring) y))).carrier (RVVariables (Fin k)))) →
      (∀ b : SortedSubstructure c.structureOn, CanonicalEulerGeometry c b) →
      HasCanonicalBoundedAnnuli c base := by
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  intro base neg H satGen geometry
  have satUnary := canonical_unary_value_saturation c base neg satGen geometry
  obtain ⟨defSharp, liftIso, he, bij, hom⟩ :=
    canonical_tensor_presentation_of_rv_inputs c hc powers base neg H (geometry base)
  let O := c.ring
  let g := c.powers
  let P := c.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O c.convex
  letI := residue_isOrderedRing O c.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hc.1.residueModel
  obtain ⟨ordered, semi, -, -⟩ := geometry base
  letI := ordered
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have residueTerms := c.residueOrderedTerms hc
  obtain ⟨q,_⟩ := powers (Residue O) residueTerms hc.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v pw c.orderedTerms g P rfl
    (canonical_powers_continuous c powers) hc.1.matching q residueTerms
  obtain ⟨x,hx,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp hc.1.nontrivial
  let t := Units.mk0 (O.valuation x) ((map_ne_zero O.valuation).mpr hx)
  have ne : t ≠ 1 := fun h => small.ne (congrArg Units.val h)
  have step : 0 < |Additive.ofMul t| := abs_pos.mpr (fun h => ne h)
  let Gb := fixedBaseValueSubmodule O base v pw
  let A := fixedBaseSignedParameters (S := base) v pw
  let J := orderedValueLanguage E
  let Jsign : Language.{u,u} := signedDisjointLanguage SignTypeˣ (Gb : Set (Additive O.ValueGroupˣ)) J
  letI : Jsign.Structure (SignedValueGroup O) :=
    inferInstanceAs (Jsign.Structure (SignTypeˣ × Additive O.ValueGroupˣ))
  have interpret : SignedInterpretation (J := J) (H := Jsign) (Gb : Set (Additive O.ValueGroupˣ)) A :=
    fixedBaseSignedInterpretation v pw
  obtain ⟨s, hs, reps, coords⟩ := exists_fixedBase_linearValueSection O base v hv pw neg
  let box := fixedBaseValueBoxes v pw p
  have order := PaddedBox.definable_le_of_definable_lt Gb p.value_lt
  have signedDef {n} {D : Set (Fin n → Additive O.ValueGroupˣ)}
      (hd : (Gb : Set (Additive O.ValueGroupˣ)).Definable J D) :
      A.Definable Jsign (mapTuples (positiveValueEmb O) '' D) :=
    positiveStratum_definable v pw A interpret hd
  have interval {a : Additive O.ValueGroupˣ} (ha : a ∈ Gb) :
      (Gb : Set (Additive O.ValueGroupˣ)).Definable J {x : Unit → Additive O.ValueGroupˣ | x () ∈ Set.Ioo 0 a} :=
    (box.intervals a ha).preimage_comp (fun _ : Fin 1 => ())
  refine ⟨ordered, ?_, ?_⟩
  · intro m n a b ha hb ba bb
    exact bounded_rv_annuli_iff_same_scales O v hv s hs Gb c.convex P.pow g.pow P.agrees P.units
      P.offPositive pw base A defSharp liftIso (fun t => (coords t).1) (fun φ => H.rvQE φ) @signedDef
      box.arithmetic order box.leDef _ step satUnary a b ha hb ba bb (fun i => interval (ba i))
      (fun j => interval (bb j))
  · intro a b ha hb oa ob smaller
    refine ⟨signed_sharp_positive O c.convex v hv P.pow _, signed_sharp_positive O c.convex v hv P.pow _, ?_⟩
    exact two_annuli_distinct_before_groupification O v hv s hs Gb c.convex P.pow g.pow P.agrees P.units
      P.offPositive pw base A defSharp liftIso (fun t => (coords t).1) (fun φ => H.rvQE φ) @signedDef
      box.arithmetic order box.leDef _ step satUnary a b ha hb oa ob smaller (interval oa) (interval ob)
      box.ray box.point

set_option linter.style.haveILetI false in
/-- The answer to Question 4.16 and its consequences over a small base of a
saturated canonical model, from the literature inputs of the headline
theorem. If the canonical model realizes all finitely satisfiable field
types over at most `μ` names, then every base of size at most `μ` with a
nontrivial value carries the Section 4 RV data, and over it hold: injectivity
of the value map with cancellation by residue objects (Question 4.16,
Corollary 4.22a), the split injection with its explicit left inverse `ρ`
(`HasCanonicalValueRetraction`), the absence of additive left inverses
(`HasCanonicalNoAdditiveValueRetraction`), and the classification of
products of bounded open RV-annuli (`HasCanonicalBoundedAnnuli`). -/
theorem canonical_small_base_value_retraction_of_saturation [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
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
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (euler' : ∀ {A : Type u} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (hmono : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
      ∀ (g : NamedFieldPowers A graph) (e : E), 0 < e → StrictMono (g.pow e))
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    (∀ Names : Type u, #Names ≤ μ → RealizesFinitelySatisfiableFieldTypes (convexLanguage L) K Names) →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ neg : rv d.ring (-1) ∈ S.carrier .rv,
        FixedBaseRVInputs S neg ∧
        HasCanonicalValueInjectivity d S ∧
        HasCanonicalValueRetraction d S ∧
        HasCanonicalNoAdditiveValueRetraction d S ∧
        HasCanonicalBoundedAnnuli d S := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat S hS val
  have euler {A : Type u} (c : CanonicalQEModel T Tv terms graph A) (hc : c.satisfiesTCVF) :
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base :=
    fun base => (euler' c hc base).canonicalEulerGeometry hmono
  obtain ⟨neg, H, gen⟩ := canonical_small_base_rv_inputs_of_saturation d hd hQE hQEv U axioms hOM
    presentation pair residueModel powers pullback wilkie exchange hμ sat S hS val
  exact ⟨neg, H,
    canonical_value_injectivity_of_rv_inputs d hd hQE only powers S neg H val gen (euler d hd),
    canonical_value_retraction_of_rv_inputs d hd hQE only powers S neg H val gen (euler d hd),
    canonical_no_additive_value_retraction_of_rv_inputs d hd powers S neg H (euler d hd S),
    canonical_bounded_annuli_of_rv_inputs d hd powers S neg H gen (euler d hd)⟩

set_option linter.style.haveILetI false in
/-- The answer to Question 4.16 and its consequences over the original small
base, from the literature inputs of the headline theorem and with no
VF-generation assumption. For an arbitrary base with a nontrivial value in a
canonical model, a saturated canonical elementary extension is constructed
in which the image `B` of the base carries the Section 4 RV data, and over
`B` hold: injectivity of the value map with cancellation by residue objects
(Question 4.16, Corollary 4.22a), the split injection with its explicit left
inverse `ρ` (`HasCanonicalValueRetraction`), the absence of additive left
inverses (`HasCanonicalNoAdditiveValueRetraction`), and the classification
of products of bounded open RV-annuli (`HasCanonicalBoundedAnnuli`). -/
theorem canonical_small_base_value_retraction [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (U : (convexLanguage L).Theory) [U.IsUniversal]
    (axioms : ∀ (F : Type u) [(convexLanguage L).Structure F],
      F ⊨ Tv ↔ F ⊨ insert (properValuationSentence L) U)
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
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = terms.le)
    (euler' : ∀ {A : Type u} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometryLiterature c base)
    (hmono : ∀ (A : Type u) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
      ∀ (g : NamedFieldPowers A graph) (e : E), 0 < e → StrictMono (g.pow e)) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn),
      (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
      ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N), c.satisfiesTCVF ∧
        letI := c.field
        letI := c.order
        letI := c.orderedRing
        letI := c.languageStructure
        letI := c.residueStructure
        ∃ e : SortedEmbedding d.structureOn c.structureOn,
          (∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
            φ.realize d.structureOn v ↔ φ.realize c.structureOn (e.mapAssignment v)) ∧
          let B := (e.comp S.inclusion).rangeSubstructure
          ∃ neg : rv c.ring (-1) ∈ B.carrier .rv,
            FixedBaseRVInputs B neg ∧
            HasCanonicalValueInjectivity c B ∧
            HasCanonicalValueRetraction c B ∧
            HasCanonicalNoAdditiveValueRetraction c B ∧
            HasCanonicalBoundedAnnuli c B := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S nontrivial
  have euler {A : Type u} (c : CanonicalQEModel T Tv terms graph A) (hc : c.satisfiesTCVF) :
      letI := c.field
      ∀ base : SortedSubstructure c.structureOn, CanonicalEulerGeometry c base :=
    fun base => (euler' c hc base).canonicalEulerGeometry hmono
  obtain ⟨N, c, hc, e, elem, val, neg, H, gen⟩ := canonical_small_base_rv_inputs d hd hQE hQEv U axioms hOM
    presentation pair residueModel powers pullback wilkie exchange S nontrivial
  letI := c.field
  exact ⟨N, c, hc, e, elem, neg, H,
    canonical_value_injectivity_of_rv_inputs c hc hQE only powers _ neg H val gen (euler c hc),
    canonical_value_retraction_of_rv_inputs c hc hQE only powers _ neg H val gen (euler c hc),
    canonical_no_additive_value_retraction_of_rv_inputs c hc powers _ neg H (euler c hc _),
    canonical_bounded_annuli_of_rv_inputs c hc powers _ neg H gen (euler c hc)⟩

end Statements

end GeneralizedEuler.Section5
