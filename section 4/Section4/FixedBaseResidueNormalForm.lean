module

public import Section4.ResidueFamilyEuler
public import Section2.DefinableResidueCharts
public import Section2.RVResidueClosure
public import Section2.ResidueClassification
import all Section2.ResidueClassification
import all Section4.ResidueEulerMeasure
import all Section4.ValuePullback

/-! Normalize a residue object without enlarging its parameter base.
Finite value fibers have old representatives, and distinct natural
numbers in the ordinary residue field serve as the tags. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder GeneralizedEuler.Section2 Set

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  {F : OrderedFieldTerms L}

local notation "N" => canonicalStructure (L := L) O hO power

set_option linter.style.haveILetI false in
private theorem old_nat_residue (n : ℕ) :
    letI := residueLinearOrder O hO
    InterpretsOrderedFieldTerms (A := Residue O) F → residueRV O (n : Residue O) ∈ S.carrier .rv := by
  letI := residueLinearOrder O hO
  intro fieldTerms
  let R := rvResidueSubstructure O hO power S
  have zero : (0 : Residue O) ∈ R := by
    rw [← fieldTerms.zero]
    exact F.zero.realize_mem Empty.elim (fun i => i.elim)
  have one : (1 : Residue O) ∈ R := by
    rw [← fieldTerms.one]
    exact F.one.realize_mem Empty.elim (fun i => i.elim)
  have sub (a b : Residue O) (ha : a ∈ R) (hb : b ∈ R) : a - b ∈ R := by
    have mem := F.sub.realize_mem (S := R) ![a,b] (fun i => by fin_cases i <;> assumption)
    simpa only [fieldTerms.sub, Matrix.cons_val_zero, Matrix.cons_val_one] using mem
  change (n : Residue O) ∈ R
  induction n with
  | zero => simpa only [Nat.cast_zero] using zero
  | succ m ih =>
    have hm := sub _ _ ih (sub _ _ zero one)
    simpa only [zero_sub, sub_neg_eq_add, Nat.cast_succ] using hm

set_option linter.style.haveILetI false in
/-- The ordinary normal form lives over precisely the residue part of
the original RV base. Both directions of the normalization are definable. -/
theorem exists_fixedBase_residue_normal_form
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet N S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet N S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable L (residueTrace O D))
    {n} (D : Set (Fin n → RV0 O)) (d : isRVSet N S D)
    (finite : (range fun x : D => signedLabel O hO ∘ x.val).Finite) :
    letI := residueLinearOrder O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    ∃ R : Set ((Fin n ⊕ Unit) → Residue O), (residueRV O ⁻¹' S.carrier .rv).Definable L R ∧
      isRVSet N S (embeddedResidueSet O R) ∧ RVDefinablyEquivalent N S.carrier D (embeddedResidueSet O R) := by
  classical
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro fieldTerms
  let labels := range (fun x : D => unsignedValue O ∘ x.val)
  have hLabels : labels.Finite := by
    have eq : labels = (fun x => unsignedValue O ∘ x) '' D := by ext t; exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩, fun ⟨x,h,he⟩ => ⟨⟨x,h⟩,he⟩⟩
    rw [eq]
    exact residue_unsigned_finite O hO D finite
  letI := hLabels.fintype
  let idx := (Fintype.equivFin labels).symm
  have representatives (i : Fin (Fintype.card labels)) : ∃ x ∈ D, (∀ j, x j ∈ S.carrier .rv) ∧
      unsignedValue O ∘ x = (idx i).val := by
    obtain ⟨x,hx⟩ := (idx i).property
    obtain ⟨y,hy,old,eq⟩ := residue_unsigned_representatives O hO power S @witness D d finite x
    exact ⟨y,hy,old,eq.trans hx⟩
  choose x hx old label using representatives
  let rep (i : Fin (Fintype.card labels)) (j : Fin n) : S.carrier .rv := ⟨x i j,old i j⟩
  have cover (x : Fin n → RV0 O) (hx : x ∈ D) : ∃ i, ∀ j, unsignedValue O (x j) = unsignedValue O (rep i j).val := by
    let l : labels := ⟨unsignedValue O ∘ x,⟨⟨x,hx⟩,rfl⟩⟩
    exact ⟨idx.symm l,fun j => (congrFun ((label _).trans (congrArg Subtype.val (idx.apply_symm_apply l))) j).symm⟩
  have distinct : Function.Injective (fun i j => unsignedValue O (rep i j).val) := by
    intro i j same
    exact idx.injective (Subtype.ext ((label i).symm.trans (same.trans (label j))))
  let tag : Fin (Fintype.card labels) ↪ Residue O :=
    ⟨fun i => (i.val : Residue O),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  obtain ⟨C,e,graph,dC,ranges⟩ := exists_fixedBase_equiv_to_residue_tuples O hO power S.carrier D d rep tag
    (fun i => old_nat_residue O hO power S i.val fieldTerms) cover distinct
  let R := residueTrace O C
  have eq : embeddedResidueSet O R = C := by
    ext y
    constructor
    · rintro ⟨r,rfl⟩
      exact r.property
    · intro hy
      have h : residueRV O ∘ (rvResidue O ∘ y) = y := funext fun j =>
        residueRV_rvResidue_of_mem_range O (ranges ⟨y,hy⟩ j)
      have hmem : rvResidue O ∘ y ∈ R := by
        change residueRV O ∘ (rvResidue O ∘ y) ∈ C
        rwa [h]
      exact ⟨⟨rvResidue O ∘ y,hmem⟩,h⟩
  refine ⟨R,trace C dC,?_⟩
  rw [eq]
  exact ⟨dC,e,graph⟩

end GeneralizedEuler.Section4
