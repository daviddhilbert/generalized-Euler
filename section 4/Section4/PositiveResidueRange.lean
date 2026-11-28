module

public import Section4.PositiveResidueDimension
import all Section4.PositiveResidueClassification
import all Section4.DistinguishedResiduePoint
import all Section4.Objects
import all Section4.ResidueFamilyEuler
import all Section4.ResidueStableEquality
import all Section4.ResidueClasses
import all Section4.PositivePresentations
import all Section4.ResidueScissors
import all Section4.RVParameterSlices
import all Section4.ResidueEulerMeasure
import all Section2.ContinuousDefinitions
import all Section2.FixedBaseResidueFormulas
import all Section2.ResidueClassification

/-! Every admissible dimension--Euler pair is represented in its degree
by products and finite sums of an ordinary point and a positive ray. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder Set
open scoped BigOperators

namespace ResidueClass

local notation "openRay" => inhabited 1 (-1) (by omega)

private theorem ray_pow (d : ℕ) : openRay ^ d = inhabited d ((-1 : ℤ)^d) (by
    intro h; subst d; decide) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ,ih,mul_inhabited]
    simp only [pow_succ]

private theorem add_nsmul_inhabited {d e : ℕ} {a b : ℤ} {ha hb} (bound : e ≤ d) (n : ℕ) :
    inhabited d a ha + n • inhabited e b hb = inhabited d (a + (n : ℤ)*b) (by
      intro hd
      have hp := ha hd
      have hq := hb (by omega)
      exact add_pos_of_pos_of_nonneg hp (mul_nonneg (Int.natCast_nonneg n) hq.le)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,ih]
    simp [max_eq_left bound,add_mul,add_assoc]

end ResidueClass

section Algebra

variable {J : Language} {F Γ : Type*} {Z : TCsort → Type*} {M : SortedStructure J F Z}
  {S : SortedSubstructure M} (v : Z .rv → Γ)

local notation "R" => ResidueSemiring M S v
local notation "ray" => ResidueClass.inhabited 1 (-1) (by omega)

/-- Construct the inverse range of the homogeneous dimension--Euler
classification from a degree-one point and a degree-one open ray. -/
theorem residueDegree_realizes_class (χ : R →+* ResidueClass)
    (p a : R) (hp : p ∈ residueDegree v 1) (ha : a ∈ residueDegree v 1)
    (pWeight : χ p = 1) (aWeight : χ a = ray) {k : ℕ} {c : ResidueClass} (hc : c.degreeLE k) :
    ∃ x : residueDegree v k, χ x.val = c := by
  cases c with
  | empty => exact ⟨0,map_zero χ⟩
  | inhabited d b hb =>
    change d ≤ k at hc
    let pt : residueDegree v k := ⟨p^k,residueDegree_power v p hp k⟩
    have wtPt : χ pt.val = ResidueClass.inhabited 0 1 (by decide) := by
      change χ (p^k) = _
      rw [map_pow,pWeight,one_pow]
      rfl
    cases d with
    | zero =>
      let n := (b - 1).toNat
      refine ⟨pt+n • pt,?_⟩
      change χ (pt.val+n • pt.val) = _
      rw [map_add,map_nsmul,wtPt,ResidueClass.add_nsmul_inhabited le_rfl]
      have h : 1 + (n : ℤ) * 1 = b := by
        have := hb rfl
        dsimp [n]
        omega
      simp only [h]
    | succ d =>
      let d' := d+1
      let q : residueDegree v k := ⟨a^d' * p^(k-d'),by
        have mem := residueDegree_mul v (residueDegree_power v a ha d') (residueDegree_power v p hp (k-d'))
        rwa [Nat.add_sub_of_le hc] at mem⟩
      let s : ℤ := (-1 : ℤ)^d'
      have wtQ : χ q.val = ResidueClass.inhabited d' s (by dsimp [d']; omega) := by
        change χ (a^d' * p^(k-d')) = _
        rw [map_mul,map_pow,map_pow,aWeight,pWeight,one_pow,mul_one,ResidueClass.ray_pow]
      by_cases h : s ≤ b
      · let n := (b-s).toNat
        refine ⟨q+n • pt,?_⟩
        change χ (q.val+n • pt.val) = _
        rw [map_add,map_nsmul,wtQ,wtPt,ResidueClass.add_nsmul_inhabited (Nat.zero_le d')]
        have eq : s + (n : ℤ) * 1 = b := by dsimp [n]; omega
        simp only [eq,d']
      · let r : residueDegree v k := ⟨a * p^(k-1),by
          have mem := residueDegree_mul v ha (residueDegree_power v p hp (k-1))
          rwa [Nat.add_sub_of_le (by omega : 1 ≤ k)] at mem⟩
        have wtR : χ r.val = ray := by
          change χ (a * p^(k-1)) = _
          rw [map_mul,map_pow,pWeight,aWeight,one_pow,mul_one]
        let n := (s-b).toNat
        refine ⟨q+n • r,?_⟩
        change χ (q.val+n • r.val) = _
        rw [map_add,map_nsmul,wtQ,wtR,ResidueClass.add_nsmul_inhabited (by omega : 1 ≤ d')]
        have eq : s + (n : ℤ) * (-1) = b := by dsimp [n]; omega
        simp only [eq,d']

end Algebra

section Canonical

universe u

variable {K : Type u} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (valueSection : RVValueSection O)

local notation "N" => canonicalStructure (L := L) O hO power
local notation "B" => (residueRV O ⁻¹' S.carrier TCsort.rv)
local notation "lab" => signedLabel O hO

variable (defSlice : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
  isRVSet (canonicalStructure (L := L) O hO power) S D →
  ∀ γ, (residueRV O ⁻¹' S.carrier .rv).Definable L (residueCoordinateSlice O valueSection γ D))
  (ordinary : OrdinaryResidueClassGeometry.{u} L (residueRV O ⁻¹' S.carrier .rv))
  {F : OrderedFieldTerms L} {T : L.Theory} [Residue O ⊨ T]
  (qe : EliminatesQuantifiers T)
  (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)

local notation "μ" => positiveResidueMeasure O hO power S valueSection @defSlice ordinary

include qe only in
set_option linter.style.haveILetI false in
private theorem positiveResidueMeasure_open_ray
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (rayWeight : ∀ d : (B).Definable L (residuePositiveRay O hO),
      ordinary.measure.weight _ d = ResidueClass.inhabited 1 (-1) (by omega)) :
    ∃ a ∈ residueDegree (M := N) (S := S) lab 1,
      μ a = ResidueClass.inhabited 1 (-1) (by omega) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := rvLinearOrder O hO
  let A := residuePositiveRay O hO
  have dA : (B).Definable L A := by
    have dz : (B).DefinableFun L (fun _ : Fin 1 → Residue O => 0) :=
      definable_const_of_closed_term F.zero 0 terms.zero
    exact definable_lt_of_definableFunctions F terms dz (Set.DefinableFun.proj L)
  let D := embeddedResidueSet O A
  have dD : isRVSet N S D := fixedBase_embedded_residue_definable O hO power qe S only B
    (fun _ h => h) A dA terms
  have pos (x : Fin 1 → RV0 O) (hx : x ∈ D) (i : Fin 1) : IsPositiveRV O (x i) := by
    change x ∈ embeddedResidueSet O A at hx
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hz' : 0 < z i := by
      change 0 < z 0 at hz
      simpa only [Subsingleton.elim i (0 : Fin 1)] using hz
    change IsPositiveRV O (residueRV O (z i))
    rw [isPositiveRV_iff_pos O hO,← residueRV_zero O]
    exact (residueRV_strictMono O hO) hz'
  let a := positiveObject O hO power S D dD pos
  have fin : a.IsResidue N S lab := by
    change (Set.range (fun x : D => lab ∘ x.val)).Finite
    apply (Set.finite_singleton (1 : Fin 1 → SignedValueGroup O)).subset
    rintro _ ⟨x,rfl⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    have hp := pos x.val x.property i
    apply Prod.ext ((signedLabel_pos O hO (hp.ne_zero O)).mpr hp)
    apply Units.ext
    change ((lab (x.val i)).2 : O.ValueGroup) = 1
    rw [← unsignedValue_of_signedLabel O hO _ (hp.ne_zero O)]
    have hx := x.property
    change x.val ∈ embeddedResidueSet O A at hx
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨z,_,hz⟩ := hx
    have eq : residueRV O (z i) = x.val i := congrFun hz i
    have nz : z i ≠ 0 := by
      intro h
      rw [h,residueRV_zero] at eq
      exact hp.ne_zero O eq.symm
    rw [← eq]
    exact unsignedValue_residueRV_of_ne_zero O nz
  refine ⟨residueClass a fin,residueDegree_class lab a fin,?_⟩
  rw [positiveResidueMeasure,residueFamilyEuler_class,residueWeight]
  exact (residueFamilyWeight_embedded O hO power S valueSection ordinary.measure @defSlice A dA dD
    (labels_embedded_finite O A)).trans (rayWeight dA)

variable (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
  isRVSet (canonicalStructure (L := L) O hO power) S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include witness in
set_option linter.style.haveILetI false in
/-- The class of a degree-zero object is the number of its points.
The finite-to-one map to the empty tuple makes the carrier finite. -/
theorem residue_degree_zero_cardinality (U : RVObject N S 0) (hu : U.IsResidue N S lab) :
    residueClass U hu = (U.carrier.ncard : ResidueSemiring N S lab) := by
  classical
  have fn : U.carrier.Finite := by
    have f := U.finiteFibers (Fin.elim0 : Fin 0 → RV0 O)
    have H : U.label ⁻¹' {Fin.elim0} = Set.univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    rw [H] at f
    letI := Set.finite_univ_iff.mp f
    exact Set.toFinite U.carrier
  let named := {x ∈ U.carrier | ∀ i, x i ∈ S.carrier .rv}
  letI := (fn.subset (by intro _ h; exact h.1 : named ⊆ U.carrier)).to_subtype
  have dNamed : isRVSet N S named := by
    obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin named
    have eq : (⋃ j : Fin m, {(e.symm j).val}) = named := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_singleton_iff]
      refine ⟨fun ⟨j,hj⟩ => hj ▸ (e.symm j).property,fun h => ⟨e ⟨x,h⟩,?_⟩⟩
      rw [Equiv.symm_apply_apply]
    rw [← eq]
    exact isRVSet_iUnion (fun j : Fin m => oldTuple_definable (e.symm j).val (e.symm j).property.2)
  have all (x : U.carrier) : ∀ i, x.val i ∈ S.carrier .rv := by
    by_contra h
    have d : isRVSet N S (U.carrier ∩ namedᶜ) := U.definable.inter dNamed.compl
    obtain ⟨y,hy,old⟩ := witness _ d ⟨x.val,x.property,fun hx => h hx.2⟩
    exact hy.2 ⟨hy.1,old⟩
  letI := fn.to_subtype
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin U.carrier
  let sets (i : Fin m) := ({(e.symm i).val} : Set (Fin U.arity → RV0 O))
  have ds (i : Fin m) : isRVSet N S (sets i) := oldTuple_definable (e.symm i).val (all _)
  have disj : Pairwise (fun x y => Disjoint (sets x) (sets y)) :=
    fun x y neq => Set.disjoint_singleton.mpr (fun h => neq (e.symm.injective (Subtype.ext h)))
  have cover : (⋃ x, sets x) = U.carrier := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_singleton_iff,sets]
    refine ⟨fun ⟨j,hj⟩ => hj ▸ (e.symm j).property,fun h => ⟨e ⟨x,h⟩,?_⟩⟩
    rw [Equiv.symm_apply_apply]
  rw [residue_class_partition U hu sets ds disj cover]
  have one (j : Fin m) : residueClass (U.restrict (cover ▸ Set.subset_iUnion sets j) (ds j))
      (U.restrict_residue lab hu _ _) = 1 := residue_class_one _ _ ⟨(e.symm j).val,rfl⟩
  have card : U.carrier.ncard = m := by simpa using Nat.card_congr e
  simp [one,card]

include qe only witness in
/-- Remark 4.8 for the actual positive residue semigroup in each degree.
The ordinary residue theory supplies dimension, Euler characteristic,
and ordinary definable-bijection classification. -/
def classify_positive_residue_classes
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (rayWeight : ∀ d : (B).Definable L (residuePositiveRay O hO),
      ordinary.measure.weight _ d = ResidueClass.inhabited 1 (-1) (by omega))
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet N S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : ((I → O.ValueGroupˣ) × (I → Residue O)) | (fun i => valueSection.join (w.1 i) (w.2 i)) ∈ D}) :
    ResidueEulerClassification (M := N) (S := S) lab (ResidueClass.eulerHom.comp μ) := by
  classical
  refine ⟨classifyPositiveResidue O hO power S valueSection @defSlice ordinary,
    fun k => classifyPositiveResidue_injective O hO power S qe only valueSection @defSlice @witness ordinary k terms,
    ?_,fun _ _ => rfl⟩
  intro k
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    change (μ x.val).degreeLE k
    obtain ⟨I,_,U,hU,h⟩ := residueDegree_sum_generators O hO power S x
    rw [h,map_sum]
    have bounds (a : Finset I) : ResidueClass.degreeLE k (∑ i ∈ a, μ (residueClass (U i) (hU i))) := by
      induction a using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact trivial
      | @insert i a hi ih =>
        rw [Finset.sum_insert hi]
        exact ResidueClass.degree_add
          (positiveResidueMeasure_degree_class O hO power S valueSection (U i) @defSlice ordinary (hU i)
            (separate _ (residueLabelGraph_definable O hO power S (U i)))) ih
    exact bounds Finset.univ
  · intro hc
    obtain ⟨a,ha,aw⟩ := positiveResidueMeasure_open_ray O hO power S valueSection @defSlice ordinary qe only terms rayWeight
    let P := residuePointObject O hO power S
    have hP := residuePoint_finite O hO power S lab
    exact residueDegree_realizes_class lab μ (residueClass P hP) a (residueDegree_class lab P hP) ha
      (residueFamilyEuler_point O hO power S valueSection ordinary.measure @defSlice) aw hc

end Canonical

end GeneralizedEuler.Section4
