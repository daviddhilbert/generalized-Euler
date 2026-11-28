module

public import Section2.ProjectionTopology
public import Section2.ResidueClassification
public import Section2.ValueFiberTopology
public import Section2.SortedFormulaSubstitution
public import Section2.RVMonomials
import all Section2.ResidueClassification

/-! The coordinate projections of an embedded residue set and of the
original set have interior in exactly the same dimensions. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open Topology FirstOrder FirstOrder.Language

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)

/-- The order topology of the residue field. -/
@[instance_reducible]
def residueOrderTopology : TopologicalSpace (Residue O) :=
  letI := residueLinearOrder O hO
  Preorder.topology _

-- Use local instances at the given convex ring, since convexity determines these orders.
variable [Fact (IsOrderConvex O)]

private instance : LinearOrder (Residue O) := residueLinearOrder O Fact.out
private instance : LinearOrder (RV0 O) := rvLinearOrder O Fact.out
private instance : TopologicalSpace (Residue O) := residueOrderTopology O Fact.out
private instance : TopologicalSpace (RV0 O) := rvOrderTopology O Fact.out
private instance : OrderTopology (Residue O) := ⟨rfl⟩
private instance : OrderTopology (RV0 O) := ⟨rfl⟩

private def nonzeroSignRegion {X : Type*} [LinearOrder X] [Zero X] (positive : Bool) : Set X :=
  if positive then Set.Ioi 0 else Set.Iio 0

private theorem nonzeroSignRegion_open {X : Type*} [LinearOrder X] [Zero X]
    [TopologicalSpace X] [OrderTopology X] (b : Bool) : IsOpen (nonzeroSignRegion (X := X) b) := by
  cases b
  · exact isOpen_Iio
  · exact isOpen_Ioi

private theorem nonzeroSignRegion_ordConnected {X : Type*} [LinearOrder X] [Zero X]
    (b : Bool) : Set.OrdConnected (nonzeroSignRegion (X := X) b) := by
  cases b
  · exact Set.ordConnected_Iio
  · exact Set.ordConnected_Ioi

private theorem mem_nonzeroSignRegion_iff (b : Bool) (r : Residue O) :
    residueRV O r ∈ nonzeroSignRegion b ↔ r ∈ nonzeroSignRegion b := by
  have hm := residueRV_strictMono O Fact.out
  cases b
  · change residueRV O r < 0 ↔ r < 0
    rw [← residueRV_zero O]
    exact hm.lt_iff_lt
  · change 0 < residueRV O r ↔ 0 < r
    rw [← residueRV_zero O]
    exact hm.lt_iff_lt

private theorem mem_nonzeroSignRegion_rv_iff (b : Bool) (x : K) :
    rv O x ∈ nonzeroSignRegion b ↔ x ∈ nonzeroSignRegion b := by
  cases b
  · exact rv_lt_zero_iff O Fact.out
  · exact zero_lt_rv_iff O Fact.out

private theorem ne_zero_of_mem_nonzeroSignRegion {X : Type*} [LinearOrder X] [Zero X]
    {b : Bool} {x : X} (hx : x ∈ nonzeroSignRegion b) : x ≠ 0 := by
  cases b
  · exact (show x < 0 from hx).ne
  · exact (show 0 < x from hx).ne'

private theorem exists_nonzeroSignRegion_of_ne_zero {X : Type*} [LinearOrder X] [Zero X]
    {x : X} (hx : x ≠ 0) : ∃ b, x ∈ nonzeroSignRegion b := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem range_residueRV_nonzeroSignRegion (b : Bool) :
    Set.range (fun x : nonzeroSignRegion (X := Residue O) b => residueRV O x.val) =
      nonzeroSignRegion b ∩ unsignedValue O ⁻¹' {1} := by
  ext t
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨(mem_nonzeroSignRegion_iff O b r).mpr r.property,
      unsignedValue_residueRV_of_ne_zero O (ne_zero_of_mem_nonzeroSignRegion r.property)⟩
  · rintro ⟨ht, hv⟩
    have hrange : t ∈ Set.range (residueRV O) := by
      rw [range_residueRV]
      exact Or.inr hv
    obtain ⟨r, rfl⟩ := hrange
    exact ⟨⟨r, (mem_nonzeroSignRegion_iff O b r).mp ht⟩, rfl⟩

private theorem unitValue_signRegion_ordConnected (b : Bool) :
    Set.OrdConnected (nonzeroSignRegion b ∩ unsignedValue O ⁻¹' {1}) := by
  constructor
  intro x hx y hy t ht
  refine ⟨(nonzeroSignRegion_ordConnected b).out hx.1 hy.1 ht, ?_⟩
  obtain ⟨a, rfl⟩ := rv_surjective O x
  obtain ⟨c, rfl⟩ := rv_surjective O y
  obtain ⟨d, rfl⟩ := rv_surjective O t
  have ha := (mem_nonzeroSignRegion_rv_iff O b a).mp hx.1
  have hc := (mem_nonzeroSignRegion_rv_iff O b c).mp hy.1
  have hd := (mem_nonzeroSignRegion_rv_iff O b d).mp
    ((nonzeroSignRegion_ordConnected b).out hx.1 hy.1 ht)
  have hav : O.valuation a = 1 := (unsignedValue_rv O a).symm.trans hx.2
  have hcv : O.valuation c = 1 := (unsignedValue_rv O c).symm.trans hy.2
  change unsignedValue O (rv O d) = 1
  rw [unsignedValue_rv]
  rcases (rv_le_rv_iff O Fact.out).mp ht.1 with had | he
  · rcases (rv_le_rv_iff O Fact.out).mp ht.2 with hdc | he
    · cases b
      · have hca : O.valuation c ≤ O.valuation d := by
          simpa only [O.valuation.map_neg] using
            valuation_le_of_nonneg_le O Fact.out (neg_nonneg.mpr (show c < 0 from hc).le)
              (neg_le_neg hdc)
        have hda : O.valuation d ≤ O.valuation a := by
          simpa only [O.valuation.map_neg] using
            valuation_le_of_nonneg_le O Fact.out (neg_nonneg.mpr (show d < 0 from hd).le)
              (neg_le_neg had)
        exact (hda.trans_eq hav).antisymm (hcv ▸ hca)
      · have hda := valuation_le_of_nonneg_le O Fact.out (show 0 < a from ha).le had
        have hdc' := valuation_le_of_nonneg_le O Fact.out (show 0 < d from hd).le hdc
        exact (hdc'.trans_eq hcv).antisymm (hav ▸ hda)
    · exact (unsignedValue_rv O d).symm.trans
        ((congrArg (unsignedValue O) he).trans hy.2)
  · exact (unsignedValue_rv O d).symm.trans
      ((congrArg (unsignedValue O) he.symm).trans hx.2)

private theorem residueRV_signed_isOpenEmbedding (b : Bool) :
    IsOpenEmbedding (fun x : nonzeroSignRegion (X := Residue O) b => residueRV O x.val) := by
  let := nonzeroSignRegion_ordConnected (X := Residue O) b
  have hm : StrictMono (fun x : nonzeroSignRegion (X := Residue O) b => residueRV O x.val) :=
    fun _ _ h => residueRV_strictMono O Fact.out h
  refine ⟨hm.isEmbedding_of_ordConnected ?_, ?_⟩
  · rw [range_residueRV_nonzeroSignRegion O]
    exact unitValue_signRegion_ordConnected O b
  · rw [range_residueRV_nonzeroSignRegion O]
    exact (nonzeroSignRegion_open b).inter (unsignedValue_fiber_isOpen O Fact.out one_ne_zero)

private theorem dense_compl_point_of_between {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] {p : X} (hl : ∃ l, l < p) (hu : ∃ u, p < u)
    (hBetween : ∀ u, p < u → ∃ x, p < x ∧ x < u) : Dense ({p}ᶜ : Set X) := by
  rw [dense_compl_singleton_iff_not_open]
  intro ho
  obtain ⟨l, u, hp, hI⟩ := (mem_nhds_iff_exists_Ioo_subset' hl hu).mp
    (ho.mem_nhds (Set.mem_singleton p))
  obtain ⟨x, hpx, hxu⟩ := hBetween u hp.2
  exact hpx.ne' (Set.mem_singleton_iff.mp (hI ⟨hp.1.trans hpx, hxu⟩))

private theorem dense_residue_nonzero : Dense ({0}ᶜ : Set (Residue O)) := by
  let := residue_isOrderedRing O Fact.out
  exact dense_compl_point_of_between ⟨-1, neg_one_lt_zero⟩ ⟨1, zero_lt_one⟩
    (fun u hu => exists_between hu)

private theorem dense_rv_nonzero : Dense ({0}ᶜ : Set (RV0 O)) := by
  refine dense_compl_point_of_between
    ⟨rv O (-1), (rv_lt_zero_iff O Fact.out).mpr neg_one_lt_zero⟩
    ⟨rv O 1, (zero_lt_rv_iff O Fact.out).mpr zero_lt_one⟩ ?_
  intro t ht
  obtain ⟨x, rfl⟩ := rv_surjective O t
  have hx := (zero_lt_rv_iff O Fact.out).mp ht
  refine ⟨rv O (x / 2), (zero_lt_rv_iff O Fact.out).mpr (div_pos hx zero_lt_two),
    (rv_lt_rv_iff O Fact.out).mpr ⟨div_lt_self hx one_lt_two, ?_⟩⟩
  intro he
  have h := (rv_eq_rv_iff_valuation O (div_pos hx zero_lt_two).ne').mp he.symm
  rw [sub_half] at h
  exact (lt_irrefl _) h

set_option linter.style.haveILetI false in
omit [Fact (IsOrderConvex O)] in
/-- Embedding residue tuples into RV preserves projection dimension in
the canonical orders. The positive and negative residue branches are
open in RV, and a full-dimensional open projection meets the product
of the complements of zero. -/
theorem embeddedResidueSet_projectionDimension {I : Type} [Finite I] (R : Set (I → Residue O)) :
    letI := residueOrderTopology O hO
    letI := rvOrderTopology O hO
    finiteTupleProjectionDimension (embeddedResidueSet O R) = finiteTupleProjectionDimension R := by
  letI : Fact (IsOrderConvex O) := ⟨hO⟩
  letI := residueOrderTopology O hO
  letI := rvOrderTopology O hO
  rw [embeddedResidueSet_eq_image]
  have hu : (⋃ b, nonzeroSignRegion (X := Residue O) b) = {0}ᶜ := by
    ext r
    constructor
    · intro hr
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hr
      exact ne_zero_of_mem_nonzeroSignRegion hb
    · intro hr
      exact Set.mem_iUnion.mpr (exists_nonzeroSignRegion_of_ne_zero hr)
  have hd : Dense (⋃ b, nonzeroSignRegion (X := Residue O) b) :=
    hu.symm ▸ dense_residue_nonzero O
  refine finiteTupleProjectionDimension_image_of_dense_regions (residueRV O)
    (residueRV_injective O) (nonzeroSignRegion (X := Residue O)) R
    nonzeroSignRegion_open (residueRV_signed_isOpenEmbedding O) hd (dense_rv_nonzero O) ?_
  intro r hr
  apply exists_nonzeroSignRegion_of_ne_zero
  intro he
  apply hr
  rw [he, residueRV_zero]
  exact Set.mem_singleton _

omit [Fact (IsOrderConvex O)] in
private theorem definable_residue_preimage_of_scaled_rv_set
    {L : Language} {E : Type*} [L.Structure K] [L.Structure (Residue O)]
    (P : E → RV0 O → RV0 O) (hA : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO P))
    {n : ℕ} (U : Set (Fin n → RV0 O))
    (defU : SortedDefinableOver (canonicalStructure (L := L) O hO P) (fun _ => Set.univ)
      {v : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | v .rv ∈ U})
    (scale : Fin n → RV0 O) :
    (Set.univ : Set (Residue O)).Definable L
      {x : Fin n → Residue O | (fun i => scale i * residueRV O (x i)) ∈ U} := by
  let M := canonicalStructure (L := L) O hO P
  let Vars (s : TCsort) := (Set.univ : Set (CanonicalSort O s)) ⊕ RVVariables (Fin n) s
  let normalize (s : TCsort) : Vars s → SortedTerm L E Vars s
    | .inl c => .var (.inl c)
    | .inr i => match s, i with
      | .vf, i => i.elim
      | .rv, j => rvMulTerm (.var (.inl ⟨scale j, Set.mem_univ _⟩)) (.var (.inr j))
  have scaled : SortedDefinableOver M (fun _ => Set.univ)
      {v : ∀ s, RVVariables (Fin n) s → CanonicalSort O s |
        (fun i => scale i * v .rv i) ∈ U} := by
    obtain ⟨φ, hφ⟩ := defU
    refine ⟨substituteSortedTerms normalize φ, fun x => ?_⟩
    let y : ∀ s, RVVariables (Fin n) s → CanonicalSort O s
      | .vf => PEmpty.elim
      | .rv => fun i => scale i * x .rv i
    rw [realize_substituteSortedTerms]
    have h := hφ y
    change y .rv ∈ U ↔ _ at h ⊢
    rw [h]
    apply iff_of_eq
    congr 1
    funext s i
    rcases i with i | i
    · rfl
    · cases s with
      | vf => exact i.elim
      | rv =>
        change scale i * x .rv i =
          (rvMulTerm (L := L) (E := E) (Var := Vars)
            (.var (.inl ⟨scale i, Set.mem_univ _⟩)) (.var (.inr i))).realize M _
        rw [realize_rvMulTerm]
        rfl
  have residues : SortedDefinableOver M (fun _ => Set.univ)
      {v : ∀ s, RVVariables (Fin n) s → CanonicalSort O s |
        v .rv ∈ embeddedResidueSet O (Set.univ : Set (Fin n → Residue O))} :=
    (hA _).mp Set.definable_univ
  apply (hA _).mpr
  convert scaled.inter residues using 1
  ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, embeddedResidueSet_eq_image,
    Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨by rw [← he]; exact hx, x, he⟩
  · rintro ⟨hx, x, he⟩
    exact ⟨x, by rw [← he] at hx; exact hx, he⟩

private theorem positive_scale_isOpenEmbedding (c : RV0 O) (hc : 0 < c) :
    IsOpenEmbedding (fun x : RV0 O => c * x) := by
  have range_eq : Set.range (fun x : RV0 O => c * x) = Set.univ :=
    (Equiv.mulLeft₀ c hc.ne').surjective.range_eq
  refine ⟨(rv_mul_left_strictMono O Fact.out hc).isEmbedding_of_ordConnected ?_, ?_⟩
  · rw [range_eq]
    exact Set.ordConnected_univ
  · rw [range_eq]
    exact isOpen_univ

set_option linter.style.haveILetI false in
omit [Fact (IsOrderConvex O)] in
/-- RV closure preserves the empty-interior condition. On each nonzero
value fiber, the set pulls back to an ordinary residue-field definable
set. Use van den Dries's induced-residue theorem and the o-minimal
closure dimension law on that set. -/
theorem rv_nowhereDense_of_empty_interior
    {L : Language} {E : Type*} [L.Structure K] [L.Structure (Residue O)]
    (P : E → RV0 O → RV0 O) (hA : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO P))
    (residueTame : letI := residueOrderTopology O hO
      ∀ n (R : Set (Fin n → Residue O)), (Set.univ : Set (Residue O)).Definable L R →
        interior R = ∅ → IsNowhereDense R)
    {n : ℕ} (U : Set (Fin n → RV0 O))
    (defU : SortedDefinableOver (canonicalStructure (L := L) O hO P) (fun _ => Set.univ)
      {v : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | v .rv ∈ U}) :
    letI := rvOrderTopology O hO
    interior U = ∅ → IsNowhereDense U := by
  classical
  let : Fact (IsOrderConvex O) := ⟨hO⟩
  letI := rvOrderTopology O hO
  letI := residueOrderTopology O hO
  intro hEmpty
  change interior (closure U) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨t, htne, ht⟩ := (dense_pi Set.univ (fun _ _ => dense_rv_nonzero O)).inter_nhds_nonempty
    (isOpen_interior.mem_nhds hy)
  have nonzero (i : Fin n) : t i ≠ 0 := fun h => htne i (Set.mem_univ _) (by simp [h])
  choose x hx using fun i => rv_surjective O (t i)
  let scale (i : Fin n) := rv O |x i|
  have positive (i : Fin n) : 0 < scale i :=
    (zero_lt_rv_iff O hO).mpr (abs_pos.mpr fun h => nonzero i (hx i ▸ (h ▸ map_zero (rv O))))
  have sameValue (i : Fin n) : unsignedValue O (t i) = unsignedValue O (scale i) := by
    rw [← hx i, unsignedValue_rv, show scale i = rv O |x i| from rfl, unsignedValue_rv, valuation_abs]
  choose r hr using fun i => div_mem_residueRV_of_equal_unsignedValue O (sameValue i)
  have rNonzero (i : Fin n) : r i ≠ 0 := by
    intro h
    have hh := hr i
    rw [h, residueRV_zero] at hh
    exact (div_ne_zero (a := t i) (b := scale i) (nonzero i) (positive i).ne') hh.symm
  let f (z : Fin n → Residue O) : Fin n → RV0 O := fun i => scale i * residueRV O (z i)
  have hfr : f r = t := by
    funext i
    change scale i * residueRV O (r i) = t i
    rw [hr i]
    exact mul_div_cancel₀ (t i) (positive i).ne'
  let R := f ⁻¹' U
  have defR : (Set.univ : Set (Residue O)).Definable L R :=
    definable_residue_preimage_of_scaled_rv_set O hO P hA U defU scale
  let C (b : Fin n → Bool) := ∀ i, nonzeroSignRegion (X := Residue O) (b i)
  let incl (b : Fin n → Bool) (z : C b) : Fin n → Residue O := fun i => (z i).val
  have inclOpen (b) : IsOpenEmbedding (incl b) :=
    IsOpenEmbedding.piMap (fun i => (nonzeroSignRegion_open (X := Residue O) (b i)).isOpenEmbedding_subtypeVal)
  have chartOpen (b) : IsOpenEmbedding (f ∘ incl b) :=
    IsOpenEmbedding.piMap (fun i => (positive_scale_isOpenEmbedding O (scale i) (positive i)).comp
      (residueRV_signed_isOpenEmbedding O (b i)))
  have chart (z : Fin n → Residue O) (hz : ∀ i, z i ≠ 0) :
      ∃ (b : Fin n → Bool) (w : C b), incl b w = z := by
    choose b hb using fun i => exists_nonzeroSignRegion_of_ne_zero (hz i)
    exact ⟨b, fun i => ⟨z i, hb i⟩, rfl⟩
  have emptyR : interior R = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨q, hqne, hq⟩ := (dense_pi Set.univ (fun _ _ => dense_residue_nonzero O)).inter_nhds_nonempty
      (isOpen_interior.mem_nhds hz)
    obtain ⟨b,w,rfl⟩ := chart q (fun i h => hqne i (Set.mem_univ _) (by simp [h]))
    let W := incl b ⁻¹' interior R
    have openW : IsOpen W := isOpen_interior.preimage (inclOpen b).continuous
    have sub : (f ∘ incl b) '' W ⊆ U := by
      rintro _ ⟨w', hw', rfl⟩
      have h : incl b w' ∈ interior R := hw'
      exact (interior_subset (s := R) h : incl b w' ∈ R)
    have hc := ((chartOpen b).isOpenMap W openW).subset_interior_iff.mpr sub
    have hin := hc ⟨w, hq, rfl⟩
    rw [hEmpty] at hin
    exact hin.elim
  obtain ⟨b,w,rfl⟩ := chart r rNonzero
  let W := (f ∘ incl b) ⁻¹' interior (closure U)
  have openW : IsOpen W := isOpen_interior.preimage (chartOpen b).continuous
  have sub : incl b '' W ⊆ closure R := by
    rintro _ ⟨w', hw', rfl⟩
    have hw'' : (f ∘ incl b) w' ∈ interior (closure U) := hw'
    have h : w' ∈ (f ∘ incl b) ⁻¹' closure U :=
      (interior_subset (s := closure U) hw'' : (f ∘ incl b) w' ∈ closure U)
    rw [(chartOpen b).isOpenMap.preimage_closure_eq_closure_preimage (chartOpen b).continuous] at h
    exact (inclOpen b).continuous.closure_preimage_subset R h
  have hc := ((inclOpen b).isOpenMap W openW).subset_interior_iff.mpr sub
  have hw : w ∈ W := by
    change f (incl b w) ∈ interior (closure U)
    rw [hfr]
    exact ht
  have hin := hc ⟨w, hw, rfl⟩
  have h := residueTame n R defR emptyR
  change interior (closure R) = ∅ at h
  rw [h] at hin
  exact hin.elim

end GeneralizedEuler.Section2
