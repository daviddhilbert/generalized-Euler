module

public import Section3.IteratedReduction
public import Section3.RegularPoints
public import Section3.PureResidueLifts
import all Section3.RegularPoints
import all Section3.IteratedReduction
import all Section2.ResidueTopology

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder Set Filter
open scoped Topology

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    [TopologicalSpace k] [OrderTopology k] {n : ℕ}

def LocallyInjectiveOn {X Y : Type*} [TopologicalSpace X] (f : X → Y) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ B, IsOpen B ∧ x ∈ B ∧ InjOn f (A ∩ B)

omit [IsStrictOrderedRing k] [OrderTopology k] in
/-- On any nonempty open set where a square jet is continuous, a
smaller nonempty open set has constant Jacobian rank. -/
theorem exists_constant_rank_patch [IsTopologicalRing k] [T1Space k]
    {f : (Fin n → k) → Fin n → k} {B : Set (Fin n → k)}
    (op : IsOpen B) (ne : B.Nonempty) {p : ℕ} (J : OrderJetOn f (p+1) B) :
    ∃ C ⊆ B, IsOpen C ∧ C.Nonempty ∧ ∃ J' : OrderJetOn f (p+1) C,
      ∀ x ∈ C, ∀ y ∈ C, (J'.jacobian x).rank = (J'.jacobian y).rank := by
  classical
  let attained (r : ℕ) := ∃ x ∈ B, (J.jacobian x).rank = r
  have bound (x : Fin n → k) : (J.jacobian x).rank ≤ n := by
    simpa using (J.jacobian x).rank_le_card_width
  obtain ⟨a, ha⟩ := ne
  obtain ⟨x, hx, hr⟩ := Nat.findGreatest_spec (P := attained) (bound a) ⟨a,ha,rfl⟩
  have maxRank (y : Fin n → k) (hy : y ∈ B) : (J.jacobian y).rank ≤ (J.jacobian x).rank :=
    hr ▸ Nat.le_findGreatest (bound y) (show attained _ from ⟨y,hy,rfl⟩)
  obtain ⟨V, U, e, _, _, normal⟩ := (J.jacobian x).exists_rank_normal_form
  let i := e.symm ∘ Sum.inl
  let minor (y : Fin n → k) := (V * J.jacobian y * U).submatrix i i
  have identity : minor x = 1 := by
    ext j l
    change (V * J.jacobian x * U).submatrix i i j l = _
    rw [normal]
    simp [i,Matrix.submatrix_apply,Matrix.fromBlocks_apply₁₁]
  let C := B ∩ {y | (minor y).det ≠ 0}
  have hC : x ∈ C := ⟨hx, by simp [identity]⟩
  have contJet : Continuous (fun y : B => J.jacobian y.val) := by
    apply continuous_matrix
    intro j l
    exact (continuous_apply j).comp ((J.continuous [l] (by simp)).domRestrict)
  have cont : Continuous (fun y : B => (minor y.val).det) :=
    (((continuous_const.matrix_mul contJet).matrix_mul continuous_const).matrix_submatrix i i).matrix_det
  have openC : IsOpen C := by
    have sub : IsOpen ((Subtype.val : B → _) ⁻¹' {y | (minor y).det ≠ 0}) :=
      isClosed_singleton.isOpen_compl.preimage cont
    obtain ⟨W, hW, eq⟩ := isOpen_induced_iff.mp sub
    have same : C = B ∩ W := by
      ext y
      exact and_congr_right fun hy => Set.ext_iff.mp eq.symm ⟨y,hy⟩
    rw [same]
    exact op.inter hW
  have same (y : Fin n → k) (hy : y ∈ C) : (J.jacobian y).rank = (J.jacobian x).rank := by
    refine (maxRank y hy.1).antisymm ?_
    calc
      (J.jacobian x).rank = (minor y).rank := by simp [Matrix.rank_of_det_ne_zero hy.2]
      _ ≤ (V * J.jacobian y * U).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ (J.jacobian y).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  let J' : OrderJetOn f (p+1) C := ⟨J.entry, J.base, fun w hw => (J.continuous w hw).mono inter_subset_left,
    fun w hw y hy => J.derivative w hw y hy.1⟩
  exact ⟨C, inter_subset_left, openC, ⟨x,hC⟩, J', fun y hy z hz => (same y hy).trans (same z hz).symm⟩

omit [IsStrictOrderedRing k] [OrderTopology k] in
/-- Generic rank in Remark 3.29. On every open box use a smaller
smooth constant-rank patch. The constant-rank theorem supplies a pair
in one fiber on any such open patch of deficient rank. -/
theorem dimension_singular_locus (A : Set (Fin n → k)) (f : (Fin n → k) → Fin n → k)
    (inj : LocallyInjectiveOn f A) (p : ℕ)
    (patch : ∀ B : Set (Fin n → k), IsOpen B → B.Nonempty → B ⊆ A →
      ∃ C ⊆ B, IsOpen C ∧ C.Nonempty ∧ ∃ J : OrderJetOn f (p+1) C,
        ∀ x ∈ C, ∀ y ∈ C, (J.jacobian x).rank = (J.jacobian y).rank)
    (fibers : ∀ C, IsOpen C → C.Nonempty → ∀ J : OrderJetOn f (p+1) C, ∀ r < n,
      (∀ x ∈ C, (J.jacobian x).rank = r) → ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ f x = f y) :
    projectionDimensionWithBot (A \ regularLocus f (p+1)) < (n : WithBot ℕ) ∧
    projectionDimensionWithBot (A \ regularLocus f 0) < (n : WithBot ℕ) := by
  have dense (B : Set (Fin n → k)) (op : IsOpen B) (ne : B.Nonempty) (sub : B ⊆ A) :
      ∃ x ∈ B, x ∈ regularLocus f (p+1) ∧ ContinuousAt f x := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨U,ou,xu,hi⟩ := inj x (sub hx)
    obtain ⟨C,cs,oc,⟨z,hz⟩,J,same⟩ := patch (B ∩ U) (op.inter ou) ⟨x,hx,xu⟩ (inter_subset_left.trans sub)
    have rank : (J.jacobian z).rank = n := by
      by_contra h
      have le : (J.jacobian z).rank ≤ n := by simpa using (J.jacobian z).rank_le_card_width
      obtain ⟨a,ha,b,hb,ne,he⟩ := fibers C oc ⟨z,hz⟩ J _ (lt_of_le_of_ne le h) (fun y hy => same y hy z hz)
      exact ne (hi ⟨sub (cs ha).1,(cs ha).2⟩ ⟨sub (cs hb).1,(cs hb).2⟩ he)
    refine ⟨z,(cs hz).1,⟨C,oc,hz,J,by simpa using rank⟩,?_⟩
    have cont := (J.continuous [] (by simp) z hz).continuousAt (oc.mem_nhds hz)
    rwa [J.base] at cont
  have dim (R : Set (Fin n → k)) (inc : ∀ x, x ∈ regularLocus f (p+1) → ContinuousAt f x → x ∈ R) :
      projectionDimensionWithBot (A \ R) < (n : WithBot ℕ) := by
    apply dimensionWithBot_lt_arity_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro ne
    obtain ⟨x,hx,hreg,hc⟩ := dense _ isOpen_interior ne (interior_subset.trans sdiff_subset)
    exact (interior_subset hx).2 (inc x hreg hc)
  exact ⟨dim _ (fun _ h _ => h),dim _ (fun _ _ h => h)⟩

omit [IsStrictOrderedRing k] [OrderTopology k] in
/-- Generic rank from the existence of smooth subpatches and the
deficient-rank fiber conclusion of the constant rank theorem. -/
theorem dimension_singular_locus_of_smooth_patches [IsTopologicalRing k] [T1Space k]
    (A : Set (Fin n → k)) (f : (Fin n → k) → Fin n → k)
    (inj : LocallyInjectiveOn f A) (p : ℕ)
    (smooth : ∀ B : Set (Fin n → k), IsOpen B → B.Nonempty → B ⊆ A →
      ∃ C ⊆ B, IsOpen C ∧ C.Nonempty ∧ Nonempty (OrderJetOn f (p+1) C))
    (fibers : ∀ C, IsOpen C → C.Nonempty → ∀ J : OrderJetOn f (p+1) C, ∀ r < n,
      (∀ x ∈ C, (J.jacobian x).rank = r) → ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ f x = f y) :
    projectionDimensionWithBot (A \ regularLocus f (p+1)) < (n : WithBot ℕ) ∧
    projectionDimensionWithBot (A \ regularLocus f 0) < (n : WithBot ℕ) := by
  refine dimension_singular_locus A f inj p (fun B op ne sub => ?_) fibers
  obtain ⟨C, cB, hc, hne, ⟨J⟩⟩ := smooth B op ne sub
  obtain ⟨D, dC, hD, dNe, J', rank⟩ := exists_constant_rank_patch hc hne J
  exact ⟨D, dC.trans cB, hD, dNe, J', rank⟩

/-- Relative definable connectedness, allowing parameters in the
residue field when testing a separation. -/
def DefinablyConnectedDomain {k : Type*} [TopologicalSpace k] (L : Language) [L.Structure k]
    (U : Set (Fin n → k)) : Prop :=
  ∀ B : Set (Fin n → k), (univ : Set k).Definable L B → IsClopen ((Subtype.val : U → _) ⁻¹' B) →
    Disjoint U B ∨ U ⊆ B

noncomputable def orderJacobian (g : (Fin n → k) → Fin n → k) (t : Fin n → k) :
    Matrix (Fin n) (Fin n) k := fun i j => orderPartial j (fun x => g x i) t

omit [OrderTopology k] in
theorem orderJacobian_eq_jet {g : (Fin n → k) → Fin n → k} {V : Set (Fin n → k)} (J : OrderJetOn g 1 V)
    {t} (ht : t ∈ V) : orderJacobian g t = J.jacobian t := by
  ext i j
  have h := J.derivative [] (by simp) t ht j i
  rw [J.base] at h
  change orderPartial j (fun x => g x i) t = _
  unfold orderPartial
  rw [dite_eq_left ⟨_,h⟩]
  exact (Exists.choose_spec (⟨_,h⟩ : ∃ s, HasOrderDerivativeAt _ _ s)).unique h

/-- Transfer the constant orientation supplied by the o-minimal
orientation theorem on the regular locus of the specified contraction.
The additional exceptional set comes from 3.32 for the determinant. -/
theorem orientation_of_residue_contraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (O : ValuationSubring K) (hO : IsOrderConvex O) {L : Language} [L.Structure (Residue O)]
    {P : Set (Residue O)} {X : Type*} (label : X → Fin n → Residue O) (fieldDet : X → K)
    (U : Set (Fin n → Residue O)) (g : (Fin n → Residue O) → Fin n → Residue O) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    letI := residueOrderTopology O hO
    IsOpen U → DefinablyConnectedDomain L U → ContinuousOn g U → LocallyInjectiveOn g U →
    (IsOpen U → DefinablyConnectedDomain L U → ContinuousOn g U → LocallyInjectiveOn g U →
      (∀ t ∈ U ∩ regularLocus g 1, 0 < (orderJacobian g t).det) ∨
        (∀ t ∈ U ∩ regularLocus g 1, (orderJacobian g t).det < 0)) →
    P.Definable L (U \ regularLocus g 1) →
    projectionDimensionWithBot (U \ regularLocus g 1) < (n : WithBot ℕ) →
    (∀ B : Set (Fin n → Residue O), P.Definable L B → interior B = ∅ → IsNowhereDense B) →
    (∃ E ⊆ U, P.Definable L E ∧ projectionDimensionWithBot E < (n : WithBot ℕ) ∧
      ∀ x, label x ∈ U \ E → ∃ d : O, (d : K) = fieldDet x ∧ IsLocalRing.residue O d = (orderJacobian g (label x)).det) →
    ∃ V ⊆ U, P.Definable L V ∧ projectionDimensionWithBot V < (n : WithBot ℕ) ∧
      ((∀ x, label x ∈ U \ V → 0 < fieldDet x) ∨ (∀ x, label x ∈ U \ V → fieldDet x < 0)) := by
  let := residueLinearOrder O hO
  let := residue_isOrderedRing O hO
  let := residueOrderTopology O hO
  let : OrderTopology (Residue O) := ⟨rfl⟩
  intro op connected cont inj orientation ds dim tame hE
  obtain ⟨E,sub,de,dimE,val⟩ := hE
  let S := U \ regularLocus g 1
  let V := S ∪ E
  have thin := (tame S ds (dimensionWithBot_lt_arity_iff.mp dim)).union (tame E de (dimensionWithBot_lt_arity_iff.mp dimE))
  have good {t} (ht : t ∈ U \ V) : t ∈ U ∩ regularLocus g 1 ∧ t ∈ U \ E :=
    ⟨⟨ht.1,by_contra (fun no => ht.2 (Or.inl ⟨ht.1,no⟩))⟩,⟨ht.1,fun e => ht.2 (Or.inr e)⟩⟩
  refine ⟨V,union_subset sdiff_subset sub,ds.union de,dimensionWithBot_lt_arity_iff.mpr
    (eq_empty_of_subset_empty ((interior_mono subset_closure).trans thin.subset)),?_⟩
  rcases orientation op connected cont inj with pos | neg
  · left; intro x hx
    obtain ⟨d,he,hr⟩ := val x (good hx).2
    have h := pos _ (good hx).1
    rw [←hr,←(IsLocalRing.residue O).map_zero] at h
    exact he ▸ ((residue_lt_residue_iff O hO).mp h).1
  · right; intro x hx
    obtain ⟨d,he,hr⟩ := val x (good hx).2
    have h := neg _ (good hx).1
    rw [←hr,←(IsLocalRing.residue O).map_zero] at h
    exact he ▸ ((residue_lt_residue_iff O hO).mp h).1

/-- Peterzil–Starchenko, *Computing o-minimal topological invariants using
differential topology*, Theorem 3.2 and its regular-locus setup. -/
@[expose] def HasPeterzilStarchenkoOrientation (L : Language) [L.Structure k] : Prop :=
  ∀ {m : ℕ} (P : Set k) (U : Set (Fin m → k)) (g : (Fin m → k) → Fin m → k),
    P.Definable L U → P.DefinableMap L g →
    IsOpen U → DefinablyConnectedDomain L U → ContinuousOn g U → LocallyInjectiveOn g U →
    P.Definable L (U \ regularLocus g 1) ∧ interior (U \ regularLocus g 1) = ∅ ∧
    ((∀ t ∈ U ∩ regularLocus g 1, 0 < (orderJacobian g t).det) ∨
      (∀ t ∈ U ∩ regularLocus g 1, (orderJacobian g t).det < 0))

section ResidueOrientation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
variable [hO : Fact (IsOrderConvex O)]

noncomputable local instance orientationResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out
local instance orientationResidueOrderedRing : IsOrderedRing (Residue O) :=
  residue_isOrderedRing O hO.out
noncomputable local instance orientationResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out
local instance orientationResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

variable {L : Language} [L.Structure (Residue O)] {P : Set (Residue O)}
    {U : Set (Fin n → Residue O)} {g : (Fin n → Residue O) → Fin n → Residue O}

/-- Over the regular locus of the residue map, the same elementary
section supplies a pure lift of every component and its first partials. -/
theorem exists_pure_lift_on_regular_locus [L.Structure K]
    (F : OrderedFieldTerms L) (hFR : InterpretsOrderedFieldTerms (A := Residue O) F)
    (hFK : InterpretsOrderedFieldTerms (A := K) F)
    (e : Residue O ↪ₑ[L] K) (integral : ∀ r, e r ∈ O)
    (sectionEq : ∀ r, IsLocalRing.residue O ⟨e r, integral r⟩ = r)
    (dg : P.DefinableMap L g) :
    ∃ G : (Fin n → K) → Fin n → K,
      (Set.range (e ∘ (Subtype.val : P → Residue O))).DefinableMap L G ∧
      ∀ a : Fin n → O, (IsLocalRing.residue O) ∘ a ∈ regularLocus g 1 →
        (∀ j, ∃ u : O, (u : K) = G (Subtype.val ∘ a) j ∧
          IsLocalRing.residue O u = g ((IsLocalRing.residue O) ∘ a) j) ∧
        ∀ i j, ∃ u : O, (u : K) = orderJacobian G (Subtype.val ∘ a) j i ∧
          IsLocalRing.residue O u = orderJacobian g ((IsLocalRing.residue O) ∘ a) j i := by
  choose H defH reduceH reduceD using fun j => exists_pure_lift_reducing_partials O F hFR hFK e
    integral sectionEq (fun t => g t j) (dg j)
  refine ⟨fun t j => H j t,defH,fun a ha => ?_⟩
  let t := (IsLocalRing.residue O) ∘ a
  obtain ⟨V,openV,ht,J,_⟩ := ha
  have baseCont : ContinuousAt g t := by
    have h := J.continuous [] (by simp) t ht
    rw [J.base] at h
    exact h.continuousAt (openV.mem_nhds ht)
  refine ⟨fun j => reduceH j a ((continuous_apply j).continuousAt.comp baseCont),fun i j => ?_⟩
  have jetCont : ContinuousAt (fun y => J.entry [i] y j) t :=
    (continuous_apply j).continuousAt.comp
      ((J.continuous [i] (by simp) t ht).continuousAt (openV.mem_nhds ht))
  have eq : (fun y => J.entry [i] y j) =ᶠ[𝓝 t] orderPartial i (fun y => g y j) :=
    (show ∀ᶠ y in 𝓝 t, y ∈ V from openV.mem_nhds ht).mono (fun y hy =>
      (congrFun (congrFun (orderJacobian_eq_jet J hy) j) i).symm)
  exact reduceD j i a (jetCont.congr_of_eventuallyEq eq.symm)

end ResidueOrientation

end GeneralizedEuler.Section3
