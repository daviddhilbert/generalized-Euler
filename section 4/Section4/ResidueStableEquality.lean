module

public import Section4.FixedBaseResidueNormalForm
public import Section4.TaggedMeasureComparison
public import Section4.ResidueEulerIsomorphism
public import Section2.FixedBaseResidueFormulas
public import Section4.RVFamilyOperations
import all Section4.TaggedMeasureComparison
import all Section4.RVTaggedEquivalence
import all Section4.ResidueFamilyEuler
import all Section2.ResidueClassification
import all Section4.Objects
import all Section4.RVFamilyOperations
import all Section4.ResidueCoordinateFamilies
import all Section4.ValuePullback

/-! Transport ordinary dimension--Euler classification through the
same-base residue normal forms. Adding the two families to both sides
eliminates the dimension comparison after groupification. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder GeneralizedEuler.Section2
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

structure OrdinaryResidueFamily {R : Type*} (J : Language) [J.Structure R] (B : Set R) where
  Tag : Type
  [finite : Fintype Tag]
  Coord : Tag → Type
  [finiteCoord : ∀ i, Finite (Coord i)]
  piece : ∀ i, Set (Coord i → R)
  definable : ∀ i, B.Definable J (piece i)

namespace OrdinaryResidueFamily

attribute [instance] finite finiteCoord

variable {R : Type*} {J : Language} [J.Structure R] {B : Set R}
  (U V : OrdinaryResidueFamily J B)

abbrev Points := Σ i, U.piece i

def Iso : Prop := ∃ f : U.Points ≃ V.Points, ∀ i j,
  B.Definable J {w : U.Coord i ⊕ V.Coord j → R | ∃ x : U.piece i, ∃ y : V.piece j,
    x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ f ⟨i,x⟩ = ⟨j,y⟩}

def append : OrdinaryResidueFamily J B where
  Tag := U.Tag ⊕ V.Tag
  Coord := Sum.elim U.Coord V.Coord
  finiteCoord := fun | .inl i => U.finiteCoord i | .inr j => V.finiteCoord j
  piece := fun | .inl i => U.piece i | .inr j => V.piece j
  definable := fun | .inl i => U.definable i | .inr j => V.definable j

def weight {W : Type*} [CommSemiring W] (χ : OrdinaryResidueMeasure W J B) : W := ∑ i, χ.weight _ (U.definable i)

theorem weight_append {W : Type*} [CommSemiring W] (χ : OrdinaryResidueMeasure W J B) :
    (U.append V).weight χ = U.weight χ + V.weight χ :=
  Fintype.sum_sum_type _

end OrdinaryResidueFamily

/-- The ordinary dimension and Euler classification of definable sets
and finite disjoint unions, van den Dries, *Tame Topology*, (8.2.11). -/
structure OrdinaryResidueClassification {R : Type*} (J : Language) [J.Structure R] (B : Set R)
    (χ : OrdinaryResidueEuler J B) where
  dimension : OrdinaryResidueFamily J B → WithBot ℕ
  dimension_append : ∀ U V, dimension (U.append V) = max (dimension U) (dimension V)
  classify : ∀ U V, dimension U = dimension V → U.weight χ = V.weight χ → U.Iso V

variable {K : Type u} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "B" => (residueRV O ⁻¹' S.carrier TCsort.rv)
local notation "lab" => signedLabel O hO
local notation "Res" => ResidueSemiring N S lab

namespace OrdinaryResidueFamily

def embedded (U : OrdinaryResidueFamily L B)
    (definable : ∀ {I : Type} [Finite I] (D : Set (I → Residue O)), (B).Definable L D → isRVSet N S (embeddedResidueSet O D)) :
    RVFamily N S where
  Tag := U.Tag
  Coord := U.Coord
  piece i := embeddedResidueSet O (U.piece i)
  definable i := definable _ (U.definable i)

theorem iso_embedded (U V : OrdinaryResidueFamily L B)
    (definable : ∀ {I : Type} [Finite I] (D : Set (I → Residue O)), (B).Definable L D → isRVSet N S (embeddedResidueSet O D))
    (iso : U.Iso V) : (U.embedded O hO power S @definable).Iso (V.embedded O hO power S @definable) := by
  obtain ⟨f,g⟩ := iso
  let eU := Equiv.sigmaCongrRight (fun i => equivEmbeddedResidueSet O (U.piece i))
  let eV := Equiv.sigmaCongrRight (fun i => equivEmbeddedResidueSet O (V.piece i))
  let F := eU.symm.trans (f.trans eV)
  refine ⟨F,fun i j => ?_⟩
  let D := {w : U.Coord i ⊕ V.Coord j → Residue O | ∃ x : U.piece i, ∃ y : V.piece j,
    x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ f ⟨i,x⟩ = ⟨j,y⟩}
  have law : RVFamily.graphPiece (U.embedded O hO power S @definable) (V.embedded O hO power S @definable) F i j =
      embeddedResidueSet O D := by
    ext w
    rw [embeddedResidueSet_eq_image]
    constructor
    · rintro ⟨x,y,hx,hy,hf⟩
      let a := (equivEmbeddedResidueSet O (U.piece i)).symm x
      let b := (equivEmbeddedResidueSet O (V.piece j)).symm y
      have left : eU ⟨i,a⟩ = ⟨i,x⟩ := Sigma.ext rfl
        (heq_of_eq ((equivEmbeddedResidueSet O (U.piece i)).apply_symm_apply x))
      have right : eV ⟨j,b⟩ = ⟨j,y⟩ := Sigma.ext rfl
        (heq_of_eq ((equivEmbeddedResidueSet O (V.piece j)).apply_symm_apply y))
      have com : f ⟨i,a⟩ = ⟨j,b⟩ := by
        apply eV.injective
        calc
          eV (f ⟨i,a⟩) = F (eU ⟨i,a⟩) := by simp [F]
          _ = eV ⟨j,b⟩ := by simpa only [left,right] using hf
      refine ⟨Sum.elim a.val b.val,⟨a,b,rfl,rfl,com⟩,?_⟩
      funext t
      cases t with
      | inl t => exact congrFun ((congrArg Subtype.val ((equivEmbeddedResidueSet O (U.piece i)).apply_symm_apply x)).trans hx) t
      | inr t => exact congrFun ((congrArg Subtype.val ((equivEmbeddedResidueSet O (V.piece j)).apply_symm_apply y)).trans hy) t
    · rintro ⟨z,⟨x,y,hx,hy,hf⟩,rfl⟩
      refine ⟨equivEmbeddedResidueSet O (U.piece i) x,equivEmbeddedResidueSet O (V.piece j) y,
        congrArg (residueRV O ∘ ·) hx,congrArg (residueRV O ∘ ·) hy,?_⟩
      change F (eU ⟨i,x⟩) = eV ⟨j,y⟩
      simp [F,hf]
  exact law.symm ▸ definable D (g i j)

theorem embedded_append_iso (U V : OrdinaryResidueFamily L B)
    (d : ∀ {I : Type} [Finite I] (D : Set (I → Residue O)), (B).Definable L D → isRVSet N S (embeddedResidueSet O D)) :
    ((U.embedded O hO power S @d).append (V.embedded O hO power S @d)).Iso
      ((U.append V).embedded O hO power S @d) := by
  apply RVFamily.iso_retag _ _ (Equiv.refl (U.Tag ⊕ V.Tag))
  rintro (i|j)
  · change RVDefinablyEquivalent N S.carrier (embeddedResidueSet O (U.piece i)) (embeddedResidueSet O (U.piece i))
    simpa using rv_reindex_equivalent N S (Equiv.refl (U.Coord i)) _ (d _ (U.definable i))
  · change RVDefinablyEquivalent N S.carrier (embeddedResidueSet O (V.piece j)) (embeddedResidueSet O (V.piece j))
    simpa using rv_reindex_equivalent N S (Equiv.refl (V.Coord j)) _ (d _ (V.definable j))

end OrdinaryResidueFamily

private theorem objectFamily_append_iso {I H : Type} [Finite I] [Finite H] {k : ℕ}
    (U : I → RVObject N S k) (V : H → RVObject N S k) :
    (RVFamily.residueObjectsFamily (Sum.elim U V)).Iso
      ((RVFamily.residueObjectsFamily U).append (RVFamily.residueObjectsFamily V)) := by
  apply RVFamily.iso_retag _ _ (Equiv.refl (I ⊕ H))
  rintro (i|j)
  · exact ⟨Equiv.refl _, definable_identity_label N S (U i).definable⟩
  · exact ⟨Equiv.refl _, definable_identity_label N S (V j).definable⟩

section Stable

variable {F : OrderedFieldTerms L} {T : L.Theory} [Residue O ⊨ T]
  (qe : EliminatesQuantifiers T)
  (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)
  (valueSection : RVValueSection O) (χ : OrdinaryResidueEuler.{u} L (residueRV O ⁻¹' S.carrier .rv))
  (defSlice : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO power) S D → ∀ γ,
    (residueRV O ⁻¹' S.carrier .rv).Definable L (residueCoordinateSlice O valueSection γ D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet (canonicalStructure (L := L) O hO power) S D →
    D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

local notation "measure" => residueFamilyEuler O hO power S valueSection χ @defSlice

include defSlice in
private theorem trace_of_slice {I : Type} [Finite I] (D : Set (I → RV0 O)) (d : isRVSet N S D) :
    (B).Definable L (residueTrace O D) := by
  have h := defSlice D d 1
  convert h using 1
  ext r
  simp [residueCoordinateSlice,residueTrace,RVValueSection.join_one,Function.comp_def]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem labels_embedded_finite {I : Type} (R : Set (I → Residue O)) :
    (ResidueCoordinateFamily.Labels O (embeddedResidueSet O R)).Finite := by
  apply (Set.finite_singleton (1 : I → O.ValueGroupˣ)).subset
  rintro _ ⟨x,hx,rfl⟩
  rw [embeddedResidueSet_eq_image] at hx
  obtain ⟨y,_,rfl⟩ := hx
  exact funext fun i => RVValueSection.valueCoordinate_residueRV _

set_option linter.style.haveILetI false in
include qe only witness in
theorem normalized_residue_objects {W : Type*} [CommSemiring W]
    (invariant : OrdinaryResidueMeasure.{u} W L B) {I : Type} [Fintype I] {k : ℕ} (U : I → RVObject N S k)
    (fin : ∀ i, (U i).IsResidue N S lab)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F) :
    ∃ V : OrdinaryResidueFamily L B,
      (RVFamily.residueObjectsFamily U).Iso
        (V.embedded O hO power S (fun D d => fixedBase_embedded_residue_definable O hO power qe S only B
          (fun _ h => h) D d terms)) ∧ V.weight invariant = ∑ i,
            residueFamilyEuler O hO power S valueSection invariant @defSlice (residueClass (U i) (fin i)) := by
  classical
  have normal (i : I) := exists_fixedBase_residue_normal_form O hO power S @witness
    (trace_of_slice O hO power S valueSection @defSlice) (U i).carrier (U i).definable (fin i) terms
  choose R dR isRV iso using normal
  let V : OrdinaryResidueFamily L B := ⟨I,fun i => Fin (U i).arity ⊕ Unit, R, dR⟩
  refine ⟨V,RVFamily.iso_retag _ _ (Equiv.refl _) iso,?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [residueFamilyEuler_class, residueWeight]
  apply Eq.symm
  exact (residueFamilyWeight_iso O hO power S valueSection invariant @defSlice (U i).definable (isRV i) _
    (labels_embedded_finite O (R i)) (iso i)).trans
    (residueFamilyWeight_embedded O hO power S valueSection invariant @defSlice (R i) (dR i) (isRV i) _)

include qe only witness in
/-- Two finite families of residue objects of the same degree and the
same Euler characteristic have the same groupified class. -/
theorem residue_sums_stably_equal {I H : Type} [Fintype I] [Fintype H] {k : ℕ}
    (U : I → RVObject N S k) (V : H → RVObject N S k)
    (hu : ∀ i, (U i).IsResidue N S lab) (hv : ∀ j, (V j).IsResidue N S lab)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (classify : OrdinaryResidueClassification L B χ)
    (eq : (∑ i, measure (residueClass (U i) (hu i))) = ∑ j, measure (residueClass (V j) (hv j))) :
    SemiringGroupification.of Res (∑ i, residueClass (U i) (hu i)) =
      SemiringGroupification.of Res (∑ j, residueClass (V j) (hv j)) := by
  let d {I : Type} [Finite I] (D : Set (I → Residue O)) (h : (B).Definable L D) :
      isRVSet N S (embeddedResidueSet O D) :=
    fixedBase_embedded_residue_definable O hO power qe S only B (fun _ h => h) D h terms
  obtain ⟨A,hA,wA⟩ := normalized_residue_objects O hO power S qe only valueSection @defSlice @witness χ U hu terms
  obtain ⟨C,hC,wC⟩ := normalized_residue_objects O hO power S qe only valueSection @defSlice @witness χ V hv terms
  let extra := A.append C
  have dim : classify.dimension (A.append extra) = classify.dimension (C.append extra) := by
    simp only [extra,classify.dimension_append]
    exact (max_eq_right (le_max_left _ _)).trans (max_eq_right (le_max_right _ _)).symm
  have weig : (A.append extra).weight χ = (C.append extra).weight χ := by
    calc
      _ = A.weight χ + extra.weight χ := OrdinaryResidueFamily.weight_append A extra χ
      _ = C.weight χ + extra.weight χ := congrArg (· + extra.weight χ) (wA.trans (eq.trans wC.symm))
      _ = _ := (OrdinaryResidueFamily.weight_append C extra χ).symm
  have mid := OrdinaryResidueFamily.iso_embedded O hO power S (A.append extra) (C.append extra) @d
    (classify.classify _ _ dim weig)
  have extraIso := RVFamily.iso_trans _ _ _ (RVFamily.append_congr _ _ _ _ hA hC)
    (A.embedded_append_iso O hO power S C @d)
  have lhs := RVFamily.iso_trans _ _ _ (RVFamily.append_congr _ _ _ _ hA extraIso)
    (A.embedded_append_iso O hO power S extra @d)
  have rhs := RVFamily.iso_trans _ _ _ (RVFamily.append_congr _ _ _ _ hC extraIso)
    (C.embedded_append_iso O hO power S extra @d)
  let f : I ⊕ (I ⊕ H) → RVObject N S k := Sum.elim U (Sum.elim U V)
  let g : H ⊕ (I ⊕ H) → RVObject N S k := Sum.elim V (Sum.elim U V)
  let ff : ∀ i, (f i).IsResidue N S lab := fun | .inl i => hu i | .inr (.inl i) => hu i | .inr (.inr j) => hv j
  let fg : ∀ j, (g j).IsResidue N S lab := fun | .inl j => hv j | .inr (.inl i) => hu i | .inr (.inr j) => hv j
  have partition := objectFamily_append_iso O hO power S U V
  have leftIso := RVFamily.iso_trans _ _ _ (objectFamily_append_iso O hO power S U (Sum.elim U V))
    (RVFamily.append_congr _ _ _ _ (RVFamily.iso_refl _) partition)
  have rightIso := RVFamily.iso_trans _ _ _ (objectFamily_append_iso O hO power S V (Sum.elim U V))
    (RVFamily.append_congr _ _ _ _ (RVFamily.iso_refl _) partition)
  have both := RVFamily.iso_trans _ _ _ leftIso (RVFamily.iso_trans _ _ _ lhs
    (RVFamily.iso_trans _ _ _ mid (RVFamily.iso_symm _ _ (RVFamily.iso_trans _ _ _ rightIso rhs))))
  have sum := RVFamily.residue_sum_eq_of_iso lab f g ff fg both
  simp only [Fintype.sum_sum_type, f, g, Sum.elim_inl, Sum.elim_inr] at sum
  apply add_right_cancel (b := SemiringGroupification.of Res
    ((∑ i, residueClass (U i) (hu i)) + ∑ j, residueClass (V j) (hv j)))
  rw [← map_add, ← map_add]
  exact congrArg (SemiringGroupification.of Res) sum

include qe only witness in
/-- A homogeneous residue object with Euler characteristic zero
absorbs a second copy in the positive semiring. -/
theorem residue_zero_double_of_ordinary_classification {k : ℕ} (U : RVObject N S k)
    (hu : U.IsResidue N S lab)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (classify : OrdinaryResidueClassification L B χ)
    (zero : measure (residueClass U hu) = 0) :
    residueClass U hu + residueClass U hu = residueClass U hu := by
  let d {I : Type} [Finite I] (D : Set (I → Residue O)) (h : (B).Definable L D) :
      isRVSet N S (embeddedResidueSet O D) :=
    fixedBase_embedded_residue_definable O hO power qe S only B (fun _ h => h) D h terms
  let f : Unit → RVObject N S k := fun _ => U
  let hf : ∀ i, (f i).IsResidue N S lab := fun _ => hu
  obtain ⟨A,hA,wA⟩ := normalized_residue_objects O hO power S qe only valueSection @defSlice
    @witness χ f hf terms
  have weight : A.weight χ = 0 := wA.trans (by simpa [f] using zero)
  have same := classify.classify (A.append A) A
    (by rw [classify.dimension_append, max_self]) (by rw [OrdinaryResidueFamily.weight_append, weight, add_zero])
  have compare := OrdinaryResidueFamily.iso_embedded O hO power S _ _ @d same
  let g : Unit ⊕ Unit → RVObject N S k := Sum.elim f f
  let hg : ∀ i, (g i).IsResidue N S lab := fun | .inl i => hf i | .inr i => hf i
  have doubled := RVFamily.iso_trans _ _ _ (objectFamily_append_iso O hO power S f f)
    (RVFamily.iso_trans _ _ _ (RVFamily.append_congr _ _ _ _ hA hA)
      (A.embedded_append_iso O hO power S A @d))
  have iso := RVFamily.iso_trans _ _ _ doubled
    (RVFamily.iso_trans _ _ _ compare (RVFamily.iso_symm _ _ hA))
  simpa [Fintype.sum_sum_type, f, g, hf, hg] using RVFamily.residue_sum_eq_of_iso lab g f hg hf iso

include qe only witness in
theorem residue_generator_of_ordinary_classification {k : ℕ} (U : RVObject N S k) (hu : U.IsResidue N S lab)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (classify : OrdinaryResidueClassification L B χ) :
    SemiringGroupification.of Res (residueClass U hu) =
      (measure (residueClass U hu) : SemiringGroupification.Ring Res) *
        (SemiringGroupification.of Res (residueClass (residuePointObject O hO power S)
          (residuePoint_finite O hO power S lab)))^k := by
  let Q := residueTuplePointObject O hO power S k
  let hQ := residueTuplePoint_finite O hO power S lab k
  let x := residueClass U hu
  let q := residueClass Q hQ
  let α := measure x
  let p := α.toNat
  let m := (-α).toNat
  let left : Unit ⊕ Fin m → RVObject N S k := Sum.elim (fun _ => U) (fun _ => Q)
  let right : Fin p → RVObject N S k := fun _ => Q
  let hl : ∀ i, (left i).IsResidue N S lab := fun | .inl _ => hu | .inr _ => hQ
  have wq : measure q = 1 := by
    change measure (residueClass (residueTuplePointObject O hO power S k) hQ) = 1
    rw [residueTuplePoint_power, map_pow, residueFamilyEuler_point, one_pow]
  have eq : (∑ i, measure (residueClass (left i) (hl i))) = ∑ j, measure (residueClass (right j) hQ) := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : Unit, α) + (∑ _ : Fin m, measure q) = ∑ _ : Fin p, measure q
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
    change α + (m : ℤ) * measure q = (p : ℤ) * measure q
    rw [wq,mul_one,mul_one]
    change α + ((-α).toNat : ℤ) = (α.toNat : ℤ)
    omega
  have stable := residue_sums_stably_equal O hO power S qe only valueSection χ @defSlice @witness
    left right hl (fun _ => hQ) terms classify eq
  rw [Fintype.sum_sum_type] at stable
  change SemiringGroupification.of Res ((∑ _ : Unit, x) + ∑ _ : Fin m, q) =
    SemiringGroupification.of Res (∑ _ : Fin p, q) at stable
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul,
    map_add, map_mul, map_natCast, Nat.cast_one, one_mul] at stable
  change SemiringGroupification.of Res x + m * SemiringGroupification.of Res q = p * SemiringGroupification.of Res q at stable
  have coef : α = (p : ℤ) - (m : ℤ) := by
    change α = (α.toNat : ℤ) - ((-α).toNat : ℤ)
    omega
  have powerQ : SemiringGroupification.of Res q =
      (SemiringGroupification.of Res (residueClass (residuePointObject O hO power S)
        (residuePoint_finite O hO power S lab)))^k := by
    change SemiringGroupification.of Res (residueClass (residueTuplePointObject O hO power S k) hQ) = _
    rw [residueTuplePoint_power,map_pow]
  rw [← powerQ]
  change SemiringGroupification.of Res x = (α : SemiringGroupification.Ring Res) * SemiringGroupification.of Res q
  rw [coef,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  linear_combination stable

end Stable

end GeneralizedEuler.Section4
