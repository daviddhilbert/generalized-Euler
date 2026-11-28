module

public import Section4.ResidueStableEquality
public import Section4.ResidueClasses
public import Section4.ResidueGrading
public import Section4.TaggedMeasureComparison

/-! The positive residue classification. Ordinary o-minimal invariants
are computed on representatives normalized over the original RV base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder
open scoped BigOperators

set_option maxHeartbeats 1000000

universe u

/-- Ordinary dimension and Euler characteristic over the residue
parameters, including the tagged version of the classification. -/
structure OrdinaryResidueClassGeometry {R : Type*} (J : Language) [J.Structure R] (B : Set R) where
  measure : OrdinaryResidueMeasure.{u} ResidueClass J B
  classify : ∀ U V : OrdinaryResidueFamily J B, U.weight measure = V.weight measure → U.Iso V
  finite_projection : ∀ {I : Type} [Finite I] {k : ℕ} (D : Set (I ⊕ Fin k → R)) (d : B.Definable J D),
    (∀ y : Fin k → R, {x : I → R | Sum.elim x y ∈ D}.Finite) → (measure.weight D d).degreeLE k

variable {K : Type u} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "B" => (residueRV O ⁻¹' S.carrier TCsort.rv)
local notation "lab" => signedLabel O hO
local notation "Res" => ResidueSemiring N S lab

variable {F : OrderedFieldTerms L} {T : L.Theory} [Residue O ⊨ T]
  (qe : EliminatesQuantifiers T)
  (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)
  (valueSection : RVValueSection O)
  (defSlice : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO power) S D →
    ∀ γ, (residueRV O ⁻¹' S.carrier .rv).Definable L (residueCoordinateSlice O valueSection γ D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO power) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (ordinary : OrdinaryResidueClassGeometry.{u} L (residueRV O ⁻¹' S.carrier .rv))

/-- Dimension and Euler characteristic of a residue class, before
groupification. The dimension of the empty class is kept separately. -/
def positiveResidueMeasure : Res →+* ResidueClass :=
  residueFamilyEuler O hO power S valueSection ordinary.measure @defSlice

local notation "μ" => positiveResidueMeasure O hO power S valueSection @defSlice ordinary

include qe only witness in
/-- Two finite sums in one ambient degree are equal precisely when the
dimension and Euler characteristic of their ordinary residue forms agree. -/
theorem residue_sums_eq_iff_positive_measure {I H : Type} [Fintype I] [Fintype H] {k : ℕ}
    (U : I → RVObject N S k) (V : H → RVObject N S k)
    (hu : ∀ i, (U i).IsResidue N S lab) (hv : ∀ j, (V j).IsResidue N S lab)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F) :
    (∑ i, residueClass (U i) (hu i)) = (∑ j, residueClass (V j) (hv j)) ↔
      μ (∑ i, residueClass (U i) (hu i)) = μ (∑ j, residueClass (V j) (hv j)) := by
  constructor
  · exact congrArg μ
  · intro hw
    let d {I : Type} [Finite I] (D : Set (I → Residue O)) (h : (B).Definable L D) :
        isRVSet N S (embeddedResidueSet O D) :=
      fixedBase_embedded_residue_definable O hO power qe S only B (fun _ h => h) D h terms
    obtain ⟨A,hA,wA⟩ := normalized_residue_objects O hO power S qe only valueSection @defSlice
      @witness ordinary.measure U hu terms
    obtain ⟨C,hC,wC⟩ := normalized_residue_objects O hO power S qe only valueSection @defSlice
      @witness ordinary.measure V hv terms
    simp only [map_sum, positiveResidueMeasure] at hw
    have comp := OrdinaryResidueFamily.iso_embedded O hO power S A C @d
      (ordinary.classify A C (wA.trans (hw.trans wC.symm)))
    exact RVFamily.residue_sum_eq_of_iso lab U V hu hv
      (RVFamily.iso_trans _ _ _ hA (RVFamily.iso_trans _ _ _ comp (RVFamily.iso_symm _ _ hC)))

/-- Restrict ordinary dimension and Euler characteristic to an actual
homogeneous positive residue class. -/
def classifyPositiveResidue (k : ℕ) : residueDegree (M := N) (S := S) lab k →+ ResidueClass :=
  (μ).toAddMonoidHom.comp (residueDegree (M := N) (S := S) lab k).subtype

include qe only witness in
theorem classifyPositiveResidue_injective (k : ℕ)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F) :
    Function.Injective (classifyPositiveResidue O hO power S valueSection @defSlice ordinary k) := by
  intro x y h
  change μ x.val = μ y.val at h
  apply Subtype.ext
  obtain ⟨I,_,U,hU,eqU⟩ := residueDegree_sum_generators O hO power S x
  obtain ⟨H,_,V,hV,eqV⟩ := residueDegree_sum_generators O hO power S y
  rw [eqU,eqV] at h ⊢
  exact (residue_sums_eq_iff_positive_measure O hO power S qe only valueSection
    @defSlice @witness ordinary U V hU hV terms).mpr h

end GeneralizedEuler.Section4
