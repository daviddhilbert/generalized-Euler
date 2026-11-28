module

public import Section3.GoodLabels
public import Section3.ResidueInterval
public import Section3.DefinableContraction
public import Section2.WeakOminimal
public import Section2.ResidueTopology
import all Section2.Residue
import all Section2.ResidueOrder
import all Section2.ResidueTopology
import all Section2.ProjectionTopology
import all Section3.Contraction

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set FirstOrder

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)

omit [IsStrictOrderedRing K] in
/-- If an infinitesimal-valued function has a noninfinitesimal slope on
a finite union of convex pieces, each such piece lies in one residue
fiber. Two distinct residues in a piece would give an infinitesimal
secant, in contradiction with the mean value theorem on that piece. -/
theorem finite_residue_image_of_infinitesimal_secants
    (B : Set O) (g d : O → K) (cover : FiniteConvexUnion B)
    (values : ∀ x ∈ B, O.valuation (g x) < 1)
    (slopes : ∀ x ∈ B, 1 ≤ O.valuation (d x))
    (mvt : ∀ x y : O, uIcc x y ⊆ B → IsLocalRing.residue O x ≠ IsLocalRing.residue O y →
      ∃ z ∈ uIcc x y, g y - g x = ((y : K) - x) * d z) :
    (IsLocalRing.residue O '' B).Finite := by
  obtain ⟨n,C,conv,hC⟩ := cover
  rw [hC,image_iUnion]
  apply finite_iUnion
  intro i
  apply Set.Subsingleton.finite
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  by_contra hxy
  have sub : C i ⊆ B := hC.symm ▸ subset_iUnion C i
  have seg : uIcc x y ⊆ B := ((conv i).uIcc_subset hx hy).trans sub
  obtain ⟨z,hz,eq⟩ := mvt x y seg hxy
  let p (a : O) (ha : a ∈ B) : O := ⟨g a,(O.valuation_le_one_iff _).mp (values a ha).le⟩
  have red (a : O) (ha : a ∈ B) : IsLocalRing.residue O (p a ha) = 0 := by
    apply (residue_eq_iff_valuation_sub_lt_one O (p a ha) 0).mpr
    simpa [p] using values a ha
  have eqG : (p y (sub hy) : K) - p x (sub hx) = ((y : K) - x) * d z := eq
  have integ := integral_of_mean_value O hxy eqG
  let m : O := ⟨d z,integ⟩
  have residueEq := residue_secant_eq O hxy (d := m) eqG
  rw [red y (sub hy),red x (sub hx),sub_self,zero_div] at residueEq
  have small := (residue_eq_iff_valuation_sub_lt_one O m 0).mp
    (by simpa only [map_zero] using residueEq.symm)
  exact (not_lt_of_ge (slopes z (seg hz))) (by simpa [m] using small)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem subtraction_small_iff_same_residue (a : K) (b : O) :
    O.valuation (a - b) < 1 ↔
      ∃ a' : O, (a' : K) = a ∧ IsLocalRing.residue O a' = IsLocalRing.residue O b := by
  refine ⟨fun small => ?_,?_⟩
  · have integral := O.add_mem (a - b) (b : K) ((O.valuation_le_one_iff _).mp small.le) b.property
    have ha : a ∈ O := sub_add_cancel a (b : K) ▸ integral
    exact ⟨⟨a,ha⟩,rfl,(residue_eq_iff_valuation_sub_lt_one O _ b).mpr small⟩
  · rintro ⟨a',rfl,red⟩
    exact (residue_eq_iff_valuation_sub_lt_one O a' b).mp red

section SectionProximity

variable [hO : Fact (IsOrderConvex O)]
  (sectionLift : Residue O → O) (rightInverse : ∀ r, IsLocalRing.residue O (sectionLift r) = r)

noncomputable local instance residueErrorOrder : LinearOrder (Residue O) := residueLinearOrder O hO.out
local instance residueErrorRing : IsOrderedRing (Residue O) := residue_isOrderedRing O hO.out

private theorem representative_close {x b δ : O}
    (heq : IsLocalRing.residue O x = IsLocalRing.residue O b)
    (pos : 0 < IsLocalRing.residue O δ) :
    |(x : K) - b| < (δ : K) := by
  have lower : IsLocalRing.residue O (b - δ) < IsLocalRing.residue O x := by
    rw [map_sub,heq]
    exact sub_lt_self _ pos
  have upper : IsLocalRing.residue O x < IsLocalRing.residue O (b + δ) := by
    rw [map_add,heq]
    exact lt_add_of_pos_right _ pos
  have hl := ((residue_lt_residue_iff O hO.out).mp lower).1
  have hu := ((residue_lt_residue_iff O hO.out).mp upper).1
  change (b : K) - δ < x at hl
  change (x : K) < b + δ at hu
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

include rightInverse in
/-- An ordered-field function that satisfies the residue-section
neighborhood tests at a section point takes the expected residue on
every lift of that point. The radius can be chosen separately for
each positive residue accuracy. -/
theorem residue_value_of_section_neighborhoods {I : Type*} (f : (I → K) → K)
    (t : I → Residue O) (value : Residue O) (x : I → O)
    (hx : IsLocalRing.residue O ∘ x = t)
    (near : ∀ ε : Residue O, 0 < ε → ∃ δ : Residue O, 0 < δ ∧ ∀ a : I → K,
      (∀ i, |a i - (sectionLift (t i) : K)| < (sectionLift δ : K)) →
      |f a - (sectionLift value : K)| < (sectionLift ε : K)) :
    ∃ u : O, (u : K) = f (Subtype.val ∘ x) ∧ IsLocalRing.residue O u = value := by
  let y := f (Subtype.val ∘ x)
  let v := sectionLift value
  have bounds (ε : Residue O) (hε : 0 < ε) : |y - (v : K)| < (sectionLift ε : K) := by
    obtain ⟨δ,pos,hδ⟩ := near ε hε
    exact hδ (Subtype.val ∘ x) (fun i => representative_close O
      ((congrFun hx i).trans (rightInverse _).symm)
      (show 0 < IsLocalRing.residue O (sectionLift δ) from (rightInverse δ).symm ▸ pos))
  have integral : y ∈ O := by
    have h := abs_lt.mp (bounds 1 zero_lt_one)
    exact hO.out.out (v - sectionLift 1).property (v + sectionLift 1).property
      ⟨by change (v : K) - sectionLift 1 ≤ y; linarith [h.1],
        by change y ≤ (v : K) + sectionLift 1; linarith [h.2]⟩
  let u : O := ⟨y,integral⟩
  refine ⟨u,rfl,?_⟩
  have band (ε : Residue O) (hε : 0 < ε) :
      value - ε ≤ IsLocalRing.residue O u ∧ IsLocalRing.residue O u ≤ value + ε := by
    have h := abs_lt.mp (bounds ε hε)
    have lower : v - sectionLift ε ≤ u := by
      change (v : K) - sectionLift ε ≤ y
      linarith [h.1]
    have upper : u ≤ v + sectionLift ε := by
      change y ≤ (v : K) + sectionLift ε
      linarith [h.2]
    exact ⟨by simpa only [map_sub,rightInverse,v] using residue_monotone O hO.out lower,
      by simpa only [map_add,rightInverse,v] using residue_monotone O hO.out upper⟩
  rcases lt_trichotomy (IsLocalRing.residue O u) value with h | h | h
  · have hh := (band ((value - IsLocalRing.residue O u) / 2) (div_pos (sub_pos.mpr h) zero_lt_two)).1
    linarith
  · exact h
  · have hh := (band ((IsLocalRing.residue O u - value) / 2) (div_pos (sub_pos.mpr h) zero_lt_two)).2
    linarith

end SectionProximity

/-- A field set whose unary slices have finite label images has
nowhere dense label image if its boundary is nowhere dense and its label
interior satisfies the closure dimension bound. -/
theorem nowhereDense_image_of_finite_coordinate_slices {X R : Type*}
    [LinearOrder R] [DenselyOrdered R] [NoMaxOrder R] [NoMinOrder R]
    [TopologicalSpace R] [OrderTopology R] {n : ℕ}
    (p : X → R) (hp : Function.Surjective p) (i : Fin n) (A : Set (Fin n → X))
    (finiteSlices : ∀ x : Fin n → X, (p '' {y | Function.update x i y ∈ A}).Finite)
    (boundary : IsNowhereDense (rvBoundary (fun x => p ∘ x) A))
    (tame : interior (rvInterior (fun x => p ∘ x) A) = ∅ →
      IsNowhereDense (rvInterior (fun x => p ∘ x) A)) :
    IsNowhereDense ((fun x => p ∘ x) '' A) := by
  classical
  rw [image_eq_interior_union_boundary]
  refine (tame ?_).union boundary
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  let U := interior (rvInterior (fun x : Fin n → X => p ∘ x) A)
  choose x hx using fun j => hp (t j)
  have cont : Continuous (Function.update t i) := continuous_pi (fun j => by
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
      change Continuous (id : R → R)
      exact continuous_id
    · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : R => t j)))
  have openSlice : IsOpen (Function.update t i ⁻¹' U) := isOpen_interior.preimage cont
  have center : t i ∈ Function.update t i ⁻¹' U := by
    simpa only [mem_preimage, Function.update_eq_self] using ht
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openSlice.mem_nhds center)
  apply Ioo_infinite (ha.trans hb)
  apply (finiteSlices x).subset
  intro s hs
  obtain ⟨y,hy⟩ := hp s
  have h : Function.update t i s ∈ rvInterior (fun x : Fin n → X => p ∘ x) A :=
    interior_subset (sub hs)
  refine ⟨y,h.2 _ ?_,hy⟩
  funext j
  by_cases eq : j = i
  · subst j
    simpa only [Function.comp_apply, Function.update_self] using hy
  · simpa only [Function.comp_apply, Function.update_of_ne eq] using hx j

section FirstPartials

variable [hO : Fact (IsOrderConvex O)]

noncomputable local instance partialErrorResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out
local instance partialErrorResidueRing : IsOrderedRing (Residue O) := residue_isOrderedRing O hO.out
noncomputable local instance partialErrorResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out
local instance partialErrorResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- On nonzero residues, the two boundary tests agree. The field locus
is the same set viewed in the ambient field, via the valuation-ring inclusion. -/
theorem embedded_residue_boundary {n : ℕ} (A : Set (Fin n → O))
    (nz : ∀ a ∈ A, ∀ i, IsLocalRing.residue O (a i) ≠ 0) :
    embeddedResidueSet O (rvBoundary (fun a => IsLocalRing.residue O ∘ a) A) =
      rvBoundary (fun a => rv O ∘ a) ((fun a : Fin n → O => Subtype.val ∘ a) '' A) := by
  rw [embeddedResidueSet_eq_image]
  ext t
  constructor
  · rintro ⟨u,⟨⟨a,ha,rfl⟩,b,hb,out⟩,rfl⟩
    have labels (c : Fin n → O) (hc : IsLocalRing.residue O ∘ c = IsLocalRing.residue O ∘ a) :
        rv O ∘ (Subtype.val ∘ c) = residueRV O ∘ (IsLocalRing.residue O ∘ a) := by
      funext j
      have eq : IsLocalRing.residue O (c j) = IsLocalRing.residue O (a j) := congrFun hc j
      change rv O (c j : K) = residueRV O (IsLocalRing.residue O (a j))
      rw [← eq]
      exact (residueRV_residue_of_ne_zero O (c j) (eq.symm ▸ nz a ha j)).symm
    refine ⟨⟨Subtype.val ∘ a,⟨a,ha,rfl⟩,labels a rfl⟩,Subtype.val ∘ b,labels b hb,?_⟩
    rintro ⟨c,hc,h⟩
    have eq : c = b := funext (fun i => Subtype.ext (congrFun h i))
    exact out (eq ▸ hc)
  · rintro ⟨⟨x,⟨a,ha,rfl⟩,hit⟩,y,hy,out⟩
    have hres : residueRV O ∘ (IsLocalRing.residue O ∘ a) = t := by
      rw [← hit]
      funext j
      exact residueRV_residue_of_ne_zero O (a j) (nz a ha j)
    have mem (j : Fin n) : y j ∈ O := by
      apply mem_ring_of_rv_mem_residue O
      exact ⟨IsLocalRing.residue O (a j),(congrFun hres j).trans (congrFun hy j).symm⟩
    let b (j : Fin n) : O := ⟨y j, mem j⟩
    have same : IsLocalRing.residue O ∘ b = IsLocalRing.residue O ∘ a := by
      funext j
      apply (rv_eq_rv_iff_residue_eq O (b j) (a j) (nz a ha j)).mp
      exact (congrFun hy j).trans (congrFun hit j).symm
    exact ⟨_,⟨⟨a,ha,rfl⟩,b,same,fun hb => out ⟨b,hb,rfl⟩⟩,hres⟩

/-- The dimension estimate of Lemma 3.26 passes to the residue
boundary, including the case of an empty boundary. -/
theorem residue_boundary_dimension_lt_of_rv {n : ℕ} (A : Set (Fin n → O))
    (nz : ∀ a ∈ A, ∀ i, IsLocalRing.residue O (a i) ≠ 0) :
    letI := rvOrderTopology O hO.out
    projectionDimensionWithBot
      (rvBoundary (fun a => rv O ∘ a) ((fun a : Fin n → O => Subtype.val ∘ a) '' A)) < (n : WithBot ℕ) →
    projectionDimensionWithBot (rvBoundary (fun a => IsLocalRing.residue O ∘ a) A) < (n : WithBot ℕ) := by
  letI := rvOrderTopology O hO.out
  let B := rvBoundary (fun a : Fin n → O => IsLocalRing.residue O ∘ a) A
  intro dim
  rw [← embedded_residue_boundary O A nz] at dim
  rcases B.eq_empty_or_nonempty with empty | ne
  · change projectionDimensionWithBot B < _
    simp [empty]
  have ne' : (embeddedResidueSet O B).Nonempty := by
    rw [embeddedResidueSet_eq_image]
    exact ne.image _
  have same := embeddedResidueSet_projectionDimension O hO.out B
  rw [finiteTupleProjectionDimension_fin, finiteTupleProjectionDimension_fin] at same
  change dimensionWithBot (embeddedResidueSet O B) (projectionDimension _) < _ at dim
  change dimensionWithBot B (projectionDimension B) < _
  rw [dimensionWithBot_of_nonempty ne',same] at dim
  rwa [dimensionWithBot_of_nonempty ne]

/-- Apply the earlier RV-boundary bound to a definable field locus
and use the induced residue structure to apply ordinary closure tameness. -/
theorem residue_labels_of_rv_boundary_dim
    {L : Language} {E : Type*} [L.Structure K] [L.Structure (Residue O)]
    (power : E → RV0 O → RV0 O) {V : TCsort → Type*}
    {n : ℕ} (A : Set (Fin n → O))
    (nz : ∀ a ∈ A, ∀ i, IsLocalRing.residue O (a i) ≠ 0) :
    let M := canonicalStructure (L := L) O hO.out power
    let F := (fun a : Fin n → O => Subtype.val ∘ a) '' A
    letI := rvOrderTopology O hO.out
    ∀ (v : ∀ s, V s → CanonicalSort O s),
      BlockDefinable M v .vf F →
      HasInducedResidueDefinability O M →
      (∀ D : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L D →
        interior D = ∅ → IsNowhereDense D) →
      projectionDimensionWithBot (rvBoundary (fun a => rv O ∘ a) F) < (n : WithBot ℕ) →
      (univ : Set (Residue O)).Definable L ((fun a => IsLocalRing.residue O ∘ a) '' A) ∧
        IsNowhereDense (rvBoundary (fun a => IsLocalRing.residue O ∘ a) A) ∧
        (interior (rvInterior (fun a => IsLocalRing.residue O ∘ a) A) = ∅ →
          IsNowhereDense (rvInterior (fun a => IsLocalRing.residue O ∘ a) A)) := by
  let M := canonicalStructure (L := L) O hO.out power
  let F := (fun a : Fin n → O => Subtype.val ∘ a) '' A
  letI := rvOrderTopology O hO.out
  dsimp only
  intro v defF induced tame dim
  let D := (fun a : Fin n → O => IsLocalRing.residue O ∘ a) '' A
  let B := rvBoundary (fun a => IsLocalRing.residue O ∘ a) A
  have eq : M.rvMap = rv O := funext (canonicalStructure_rvMap O hO.out power)
  have defB : (univ : Set (Residue O)).Definable L B := by
    apply (induced B).mpr
    rw [show embeddedResidueSet O B = rvBoundary (fun a => rv O ∘ a) F from
      embedded_residue_boundary O A nz]
    have defBound := blockDefinable_boundary M v defF
    rw [eq] at defBound
    exact defBound.sortedDefinableOver_univ_rv M v
  have image_eq : embeddedResidueSet O D = (fun a : Fin n → K => rv O ∘ a) '' F := by
    rw [embeddedResidueSet_eq_image, Set.image_image, Set.image_image]
    apply Set.image_congr
    intro a ha
    funext i
    exact residueRV_residue_of_ne_zero O (a i) (nz a ha i)
  have defD : (univ : Set (Residue O)).Definable L D := by
    apply (induced D).mpr
    rw [image_eq]
    have defImage := blockDefinable_rv_image M v defF
    rw [eq] at defImage
    exact defImage.sortedDefinableOver_univ_rv M v
  refine ⟨defD,tame B defB (dimensionWithBot_lt_arity_iff.mp (residue_boundary_dimension_lt_of_rv O A nz dim)),?_⟩
  have inner : rvInterior (fun a => IsLocalRing.residue O ∘ a) A = D \ B := by
    ext a
    constructor
    · exact fun h => ⟨h.1,fun hh => by obtain ⟨b,he,hb⟩ := hh.2; exact hb (h.2 b he)⟩
    · intro h
      refine ⟨h.1,fun b hb => ?_⟩
      by_contra hn
      exact h.2 ⟨h.1,b,hb,hn⟩
  rw [inner]
  exact tame _ (defD.sdiff defB)

end FirstPartials

end GeneralizedEuler.Section3
