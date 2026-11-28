module

public import Section5.FilteredPositiveIntegration
public import Section5.ObjectBlowupIsp
import all Section5.FilteredPositiveIntegration

/-! Theorem 5.40 in each degree, in the form of the manuscript:
`∫₊ : K₊ VF[k] ≅ K₊ RV[≤ k] / isp[k]` with
`∫₊ [A] = [U]/isp ↔ [A] = [𝕃 U]`.

Here `K₊ RV[≤ k]` is the additive span of the classes of degree at most
`k` (every element is the class of an object of `RV[≤ k]`, by
`RVTaggedObject.exists_of_mem_closure`), `K₊ VF[k]` is the span of the
classes of VF-dimension at most `k`, and `isp[k]` is the restriction of
`isp` to `K₊ RV[≤ k]`. On objects, `isp[k]` is Definition 5.31 by
`ispAtMost_objects`. The equivalence is derived from the existing
filtered equivalence `filteredPositiveLiftEquiv`, whose dimension
hypothesis `dim` is kept as an explicit input. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (neg : rv O (-1) ∈ S.carrier .rv)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Q" => (gradedBlowupCongruence O hO power S neg)

omit [TopologicalSpace K] in
theorem toClass_mem_rvDegreeAtMost {k : ℕ} {U : RVTaggedObject 𝓜 S} (hU : U.DegreeAtMost k) :
    U.toClass ∈ rvDegreeAtMost S k :=
  RVTaggedObject.toClass_mem_closure hU

omit [TopologicalSpace K] in
/-- Every element of `K₊ RV[≤ k]` is the class of an object of `RV[≤ k]`. -/
theorem exists_object_of_mem_rvDegreeAtMost {k : ℕ} {x : RVSemiring 𝓜 S} (hx : x ∈ rvDegreeAtMost S k) :
    ∃ U : RVTaggedObject 𝓜 S, U.DegreeAtMost k ∧ U.toClass = x :=
  RVTaggedObject.exists_of_mem_closure hx

theorem fieldClass_mem_vfDimensionAtMost {k : ℕ} {A : VFObject 𝓜 S} (hA : A.1 ≤ k) :
    fieldClass 𝓜 S A ∈ vfDimensionAtMost S k :=
  AddSubmonoid.subset_closure ⟨A,hA,rfl⟩

/-- The quotient map `K₊ RV[*] → K₊ RV[*]/isp`, restricted to `K₊ RV[≤ k]`. -/
@[expose] def rvAtMostQuotientMap (k : ℕ) : rvDegreeAtMost S k →+ (Q).Quotient :=
  ((Q).mk').toAddMonoidHom.domRestrict (rvDegreeAtMost S k)

/-- `isp[k]` on `K₊ RV[≤ k]`. -/
@[expose] def ispAtMost (k : ℕ) : AddCon (rvDegreeAtMost S k) :=
  AddCon.ker (rvAtMostQuotientMap S neg k)

/-- `K₊ RV[≤ k] / isp[k]`. -/
abbrev RVAtMostModIsp (k : ℕ) := (ispAtMost S neg k).Quotient

omit [TopologicalSpace K] in
theorem ispAtMost_iff (k : ℕ) (x y : rvDegreeAtMost S k) :
    ispAtMost S neg k x y ↔ Q (x : RVSemiring 𝓜 S) y := by
  unfold ispAtMost
  rw [AddCon.ker_rel]
  exact (Q).eq

omit [TopologicalSpace K] in
/-- On objects of `RV[≤ k]`, `isp[k]` is Definition 5.31: isomorphic
blowups. -/
theorem ispAtMost_objects (k : ℕ) (U V : RVTaggedObject 𝓜 S) (hU : U.DegreeAtMost k)
    (hV : V.DegreeAtMost k) :
    ispAtMost S neg k ⟨U.toClass,toClass_mem_rvDegreeAtMost S hU⟩ ⟨V.toClass,toClass_mem_rvDegreeAtMost S hV⟩ ↔
      ObjectIspAtMost O hO power S neg k U V := by
  rw [ispAtMost_iff,objectIspAtMost_iff]
  exact ⟨fun h => ⟨hU,hV,h⟩,fun h => h.2.2⟩

/-- `K₊ RV[≤ k] / isp[k]` is the image of `K₊ RV[≤ k]` in `K₊ RV[*] / isp`. -/
@[expose] def rvAtMostImageEquiv (k : ℕ) :
    RVAtMostModIsp S neg k ≃+ (rvDegreeAtMost S k).map ((Q).mk').toAddMonoidHom :=
  (AddCon.quotientKerEquivRange (rvAtMostQuotientMap S neg k)).trans
    (AddEquiv.addSubmonoidCongr (AddMonoidHom.domRestrict_mrange _ _))

omit [TopologicalSpace K] in
theorem rvAtMostImageEquiv_mk (k : ℕ) (x : rvDegreeAtMost S k) :
    ((rvAtMostImageEquiv S neg k (x : RVAtMostModIsp S neg k) :
      (rvDegreeAtMost S k).map ((Q).mk').toAddMonoidHom) : (Q).Quotient) = (Q).mk' x :=
  rfl

/-- The inclusion `K₊ RV[≤ k] / isp[k] → K₊ RV[*] / isp`. It is injective. -/
@[expose] def rvAtMostInclusion (k : ℕ) : RVAtMostModIsp S neg k →+ (Q).Quotient :=
  (AddSubmonoid.subtype _).comp (rvAtMostImageEquiv S neg k).toAddMonoidHom

omit [TopologicalSpace K] in
theorem rvAtMostInclusion_mk (k : ℕ) (x : rvDegreeAtMost S k) :
    rvAtMostInclusion S neg k (x : RVAtMostModIsp S neg k) = (Q).mk' x :=
  rfl

omit [TopologicalSpace K] in
theorem rvAtMostInclusion_injective (k : ℕ) : Function.Injective (rvAtMostInclusion S neg k) :=
  Subtype.val_injective.comp (rvAtMostImageEquiv S neg k).injective

variable {S neg}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] in
private theorem cast_coe {V A : Type*} [AddCommMonoid V] [AddCommMonoid A] {T T' : AddSubmonoid V}
    (h : T = T') (e : A ≃+ T) (x : A) : ((h ▸ e : A ≃+ T') x : V) = e x := by
  subst h
  rfl

variable [OrderTopology K]

theorem filteredPositiveLiftEquiv_apply (H : IntegrationHypotheses S neg)
    (dim : MixedVFDimensionInvariant S) (k : ℕ)
    (x : (rvDegreeAtMost S k).map ((Q).mk').toAddMonoidHom) :
    (filteredPositiveLiftEquiv S neg H dim k x : VFSemiring 𝓜 S) = positiveLiftEquiv S neg H x := by
  unfold filteredPositiveLiftEquiv
  dsimp only
  exact cast_coe _ _ x

/-- Theorem 5.40 in degree `k`: the canonical isomorphism of
Grothendieck semigroups `∫₊ : K₊ VF[k] → K₊ RV[≤ k] / isp[k]`, obtained
from the filtered equivalence. -/
def positiveIntegralAtMost (H : IntegrationHypotheses S neg) (dim : MixedVFDimensionInvariant S) (k : ℕ) :
    vfDimensionAtMost S k ≃+ RVAtMostModIsp S neg k :=
  ((rvAtMostImageEquiv S neg k).trans (filteredPositiveLiftEquiv S neg H dim k)).symm

theorem positiveIntegralAtMost_symm_mk (H : IntegrationHypotheses S neg) (dim : MixedVFDimensionInvariant S)
    (k : ℕ) (x : rvDegreeAtMost S k) :
    ((positiveIntegralAtMost H dim k).symm (x : RVAtMostModIsp S neg k) : VFSemiring 𝓜 S) =
      liftClassHom H.liftIso x := by
  unfold positiveIntegralAtMost
  rw [AddEquiv.symm_symm,AddEquiv.trans_apply,filteredPositiveLiftEquiv_apply,rvAtMostImageEquiv_mk]
  exact positiveLiftEquiv_mk S neg H x

/-- `∫₊ [A] = [U]/isp[k]` if and only if `[A] = [𝕃 U]`, for classes. -/
theorem positiveIntegralAtMost_eq_iff (H : IntegrationHypotheses S neg) (dim : MixedVFDimensionInvariant S)
    (k : ℕ) (a : vfDimensionAtMost S k) (x : rvDegreeAtMost S k) :
    positiveIntegralAtMost H dim k a = (x : RVAtMostModIsp S neg k) ↔
      (a : VFSemiring 𝓜 S) = liftClassHom H.liftIso x := by
  rw [← positiveIntegralAtMost_symm_mk H dim k x]
  constructor
  · intro h
    rw [← h,AddEquiv.symm_apply_apply]
  · intro h
    have h' : a = (positiveIntegralAtMost H dim k).symm (x : RVAtMostModIsp S neg k) := Subtype.ext h
    rw [h',AddEquiv.apply_symm_apply]

/-- Theorem 5.40 in degree `k` for objects: for `A ∈ VF[k]` and
`U ∈ RV[≤ k]`, `∫₊ [A] = [U]/isp` if and only if `[A] = [𝕃 U]`, where
`𝕃 U` is the tagged union of the lifts of the components of `U`. -/
theorem positiveIntegralAtMost_objects (H : IntegrationHypotheses S neg) (dim : MixedVFDimensionInvariant S)
    (k : ℕ) (A : VFObject 𝓜 S) (hA : A.1 ≤ k) (U : RVTaggedObject 𝓜 S) (hU : U.DegreeAtMost k) :
    positiveIntegralAtMost H dim k ⟨fieldClass 𝓜 S A,fieldClass_mem_vfDimensionAtMost S hA⟩ =
        ((⟨U.toClass,toClass_mem_rvDegreeAtMost S hU⟩ : rvDegreeAtMost S k) : RVAtMostModIsp S neg k) ↔
      fieldClass 𝓜 S A = ∑ l, liftObjectClass (U.2 l) := by
  rw [positiveIntegralAtMost_eq_iff]
  change fieldClass 𝓜 S A = liftClassHom H.liftIso (∑ l, objectClass 𝓜 S (U.2 l)) ↔ _
  rw [map_sum]
  simp only [liftClassHom_class]

/-- The degree-`k` integrals are the restrictions of the semiring
isomorphism `∫₊ : K₊ VF_* → K₊ RV[*]/isp`. -/
theorem positiveIntegralAtMost_total (H : IntegrationHypotheses S neg) (dim : MixedVFDimensionInvariant S)
    (k : ℕ) (a : vfDimensionAtMost S k) :
    rvAtMostInclusion S neg k (positiveIntegralAtMost H dim k a) = (positiveLiftEquiv S neg H).symm a := by
  obtain ⟨x,hx⟩ : ∃ x : rvDegreeAtMost S k,
      (x : RVAtMostModIsp S neg k) = positiveIntegralAtMost H dim k a := AddCon.mk'_surjective _
  have ha : (a : VFSemiring 𝓜 S) = liftClassHom H.liftIso x :=
    (positiveIntegralAtMost_eq_iff H dim k a x).1 hx.symm
  rw [← hx,rvAtMostInclusion_mk,ha,positiveIntegral_lift]

omit [OrderTopology K] in
/-- Theorem 5.40 over a base, for every degree: a canonical
isomorphism `K₊ VF[k] ≅ K₊ RV[≤ k] / isp[k]` with the lift
characterization on objects, compatible with the semiring isomorphism
`∫₊ : K₊ VF_* ≅ K₊ RV[*]/isp`, which is inverse to the lift. -/
@[expose] def HasPerDegreePositiveIntegration (H : IntegrationHypotheses S neg) : Prop :=
  (∀ a : RVSemiring 𝓜 S, (positiveLiftEquiv S neg H).symm (liftClassHom H.liftIso a) = (Q).mk' a) ∧
  ∀ k : ℕ, ∃ I : vfDimensionAtMost S k ≃+ RVAtMostModIsp S neg k,
    (∀ (A : VFObject 𝓜 S) (hA : A.1 ≤ k) (U : RVTaggedObject 𝓜 S) (hU : U.DegreeAtMost k),
      I ⟨fieldClass 𝓜 S A,fieldClass_mem_vfDimensionAtMost S hA⟩ =
          ((⟨U.toClass,toClass_mem_rvDegreeAtMost S hU⟩ : rvDegreeAtMost S k) : RVAtMostModIsp S neg k) ↔
        fieldClass 𝓜 S A = ∑ l, liftObjectClass (U.2 l)) ∧
    (∀ a, rvAtMostInclusion S neg k (I a) = (positiveLiftEquiv S neg H).symm a) ∧
    (∀ (U V : RVTaggedObject 𝓜 S) (hU : U.DegreeAtMost k) (hV : V.DegreeAtMost k),
      ((⟨U.toClass,toClass_mem_rvDegreeAtMost S hU⟩ : rvDegreeAtMost S k) : RVAtMostModIsp S neg k) =
          ((⟨V.toClass,toClass_mem_rvDegreeAtMost S hV⟩ : rvDegreeAtMost S k) : RVAtMostModIsp S neg k) ↔
        ObjectIspAtMost O hO power S neg k U V)

theorem perDegreePositiveIntegration (H : IntegrationHypotheses S neg) (dim : MixedVFDimensionInvariant S) :
    HasPerDegreePositiveIntegration H := by
  refine ⟨positiveIntegral_lift S neg H,fun k => ⟨positiveIntegralAtMost H dim k,
    positiveIntegralAtMost_objects H dim k,positiveIntegralAtMost_total H dim k,?_⟩⟩
  intro U V hU hV
  rw [← ispAtMost_objects S neg k U V hU hV]
  exact AddCon.eq _

end GeneralizedEuler.Section5
