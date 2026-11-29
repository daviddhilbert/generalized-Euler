module

public import Section5.UnaryResidueRefinement
import all Section3.UnaryOpenRefinement
import all Section3.CriticalFamilies
import all Section2.Residue
import all Section3.AdjacentCharts

/-! Charts of Remark 3.30 from a scale-free test. Two values of a
contraction are compared by the residue ratio of their leading terms,
which needs no field scale. The test is local; definable connectedness
in the o-minimal residue field makes it global on an interval. -/

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Filter
open scoped Topology

universe u

section Connected

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k] [TopologicalSpace k]
  [OrderTopology k] {L : Language} [L.Structure k]

omit [Field k] [IsStrictOrderedRing k] [TopologicalSpace k] [OrderTopology k] in
private theorem finite_cut_test (omin : IsOMinimal (K := k) L) {Y : Set k}
    (dY : (univ : Set k).Definable₁ L Y) :
    ∃ F : Set k, F.Finite ∧ ∀ x y : k, x ∉ F → y ∉ F → (∀ a ∈ F, x < a ↔ y < a) →
      (x ∈ Y ↔ y ∈ Y) := by
  classical
  obtain ⟨cells,hc,hY⟩ := omin Y dY
  choose ends test using fun (c : cells) => cell_cut_test (hc c.val c.property)
  refine ⟨⋃ c : cells, (ends c : Set k),finite_iUnion (fun c => (ends c).finite_toSet),?_⟩
  intro x y hx hy h
  rw [hY]
  simp only [mem_iUnion]
  refine exists_congr fun c => exists_congr fun hc' => ?_
  refine test ⟨c,hc'⟩ x y (fun h' => hx (mem_iUnion.mpr ⟨⟨c,hc'⟩,h'⟩))
    (fun h' => hy (mem_iUnion.mpr ⟨⟨c,hc'⟩,h'⟩)) (fun a ha => h a (mem_iUnion.mpr ⟨⟨c,hc'⟩,ha⟩))

private theorem no_definable_cut (omin : IsOMinimal (K := k) L) {C Y : Set k} (cv : C.OrdConnected)
    (dY : (univ : Set k).Definable₁ L Y)
    (inside : ∀ x ∈ C, x ∈ Y → ∀ᶠ y in 𝓝 x, y ∈ Y)
    (outside : ∀ x ∈ C, x ∉ Y → ∀ᶠ y in 𝓝 x, y ∉ Y)
    {x y : k} (hx : x ∈ C) (hy : y ∈ C) (hxy : x < y) (hxY : x ∈ Y) (hyY : y ∉ Y) : False := by
  classical
  obtain ⟨F,fF,same⟩ := finite_cut_test omin dY
  let F' : Set k := (F ∩ Icc x y) ∪ {x,y}
  have fF' : F'.Finite := (fF.inter_of_left _).union (toFinite _)
  have sub : F' ⊆ Icc x y := by
    rintro t (⟨_,ht⟩|ht|ht)
    · exact ht
    · rw [ht]
      exact ⟨le_rfl,hxy.le⟩
    · rw [mem_singleton_iff.mp ht]
      exact ⟨hxy.le,le_rfl⟩
  have xF : x ∈ F' := Or.inr (Or.inl rfl)
  have yF : y ∈ F' := Or.inr (Or.inr rfl)
  obtain ⟨a,⟨haF,haY⟩,amax⟩ := Set.exists_max_image (F' ∩ Y) id (fF'.inter_of_left _) ⟨x,xF,hxY⟩
  have hay : a < y := lt_of_le_of_ne (sub haF).2 (fun e => hyY (e ▸ haY))
  obtain ⟨b,⟨hbF,hab⟩,bmin⟩ := Set.exists_min_image {t ∈ F' | a < t} id
    (fF'.subset (sep_subset _ _)) ⟨y,yF,hay⟩
  have hbY : b ∉ Y := fun h => (not_le.mpr hab) (amax b ⟨hbF,h⟩)
  have haC : a ∈ C := cv.out hx hy (sub haF)
  have hbC : b ∈ C := cv.out hx hy (sub hbF)
  have xa : x ≤ a := amax x ⟨xF,hxY⟩
  have by' : b ≤ y := (sub hbF).2
  have gap (z : k) (hz : a < z) (hz' : z < b) : z ∉ F := by
    intro hzF
    have : z ∈ F' := Or.inl ⟨hzF,xa.trans hz.le,hz'.le.trans by'⟩
    exact (not_le.mpr hz') (bmin z ⟨this,hz⟩)
  have cut (z : k) (hz : a < z) (hz' : z < b) (e : k) (he : e ∈ F) : z < e ↔ b ≤ e := by
    by_cases hin : e ∈ Icc x y
    · by_cases hae : a < e
      · have hbe : b ≤ e := bmin e ⟨Or.inl ⟨he,hin⟩,hae⟩
        exact ⟨fun _ => hbe,fun _ => hz'.trans_le hbe⟩
      · have hea : e ≤ a := le_of_not_gt hae
        exact ⟨fun h => absurd (h.trans_le hea) (not_lt.mpr hz.le),
          fun h => absurd (hea.trans_lt (hab.trans_le h)) (lt_irrefl _)⟩
    · rcases not_and_or.mp hin with h | h
      · have hex : e < x := lt_of_not_ge h
        exact ⟨fun h' => absurd (h'.trans (hex.trans_le (xa.trans hz.le))) (lt_irrefl _),
          fun h' => absurd (h'.trans_lt (hex.trans_le (xa.trans hab.le))) (lt_irrefl _)⟩
      · have hye : y < e := lt_of_not_ge h
        exact ⟨fun _ => by'.trans hye.le,fun _ => hz'.trans (by'.trans_lt hye)⟩
  obtain ⟨l₁,u₁,⟨hl₁,hu₁⟩,sub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inside a haC haY)
  obtain ⟨z₁,hz₁,hz₁'⟩ := exists_between (lt_min hu₁ hab)
  obtain ⟨l₂,u₂,⟨hl₂,hu₂⟩,sub₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (outside b hbC hbY)
  obtain ⟨z₂,hz₂,hz₂'⟩ := exists_between (max_lt hl₂ hab)
  have y₁ : z₁ ∈ Y := sub₁ ⟨hl₁.trans hz₁,hz₁'.trans_le (min_le_left _ _)⟩
  have y₂ : z₂ ∉ Y := sub₂ ⟨(le_max_left _ _).trans_lt hz₂,hz₂'.trans hu₂⟩
  have g₁ : z₁ < b := hz₁'.trans_le (min_le_right _ _)
  have g₂ : a < z₂ := (le_max_right _ _).trans_lt hz₂
  exact y₂ ((same z₁ z₂ (gap z₁ hz₁ g₁) (gap z₂ g₂ hz₂')
    (fun e he => (cut z₁ hz₁ g₁ e he).trans (cut z₂ g₂ hz₂' e he).symm)).mp y₁)

/-- Definable connectedness of intervals in an o-minimal field. A
definable set that is relatively open and closed in an interval
contains all of it or none of it. -/
theorem definable_clopen_constant (omin : IsOMinimal (K := k) L) {C Y : Set k}
    (cv : C.OrdConnected) (dY : (univ : Set k).Definable₁ L Y)
    (inside : ∀ x ∈ C, x ∈ Y → ∀ᶠ y in 𝓝 x, y ∈ Y)
    (outside : ∀ x ∈ C, x ∉ Y → ∀ᶠ y in 𝓝 x, y ∉ Y)
    {x y : k} (hx : x ∈ C) (hy : y ∈ C) (hxY : x ∈ Y) : y ∈ Y := by
  by_contra hyY
  rcases lt_trichotomy x y with h | rfl | h
  · exact no_definable_cut omin cv dY inside outside hx hy h hxY hyY
  · exact hyY hxY
  · have dY' : (univ : Set k).Definable₁ L Yᶜ := dY.compl
    exact no_definable_cut omin cv dY' (fun z hz hzY => outside z hz hzY)
      (fun z hz hzY => by simpa using inside z hz (not_not.mp hzY)) hy hx h hyY (not_not.mpr hxY)

end Connected

section ResidueOrder

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  [convexRing : Fact (IsOrderConvex O)]

local notation "convexity" => convexRing.out
local notation "k" => Residue O
local notation "p" => IsLocalRing.residue O

noncomputable local instance ratioChartsResidueLinearOrder : LinearOrder k := residueLinearOrder O convexity
local instance ratioChartsResidueIsOrderedRing : IsOrderedRing k := residue_isOrderedRing O convexity
noncomputable local instance ratioChartsResidueTopology : TopologicalSpace k := residueOrderTopology O convexity
local instance ratioChartsResidueOrderTopology : OrderTopology k := ⟨rfl⟩

/-- The value at `t` is the value at `s` times the residue `z`, both
labels being safe. -/
@[expose] def labelRatio (Safe : Set k) (g : k → RV0 O) (s t z : k) : Prop :=
  s ∈ Safe ∧ t ∈ Safe ∧ g t = residueRV O z * g s

/-- Ratios above one, strictly between zero and one, and equal to one. -/
@[expose] def ratioType : Fin 3 → Set k := ![Ioi 1, Ioo 0 1, {1}]

/-- Points near which consecutive ratios have one given type. -/
@[expose] def localRatioType (Safe : Set k) (g : k → RV0 O) (τ : Fin 3) : Set k :=
  {r | ∃ l u, l < r ∧ r < u ∧ ∀ s, l < s → s < u → ∀ t, l < t → t < u → s < t →
    ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z}

/-- The scale-free test on one interval: positive ratios, one ratio type,
and ratios tending to one. -/
@[expose] def RatioGoodOn (Safe : Set k) (g : k → RV0 O) (l u : k) : Prop :=
  (∀ s, l < s → s < u → ∀ t, l < t → t < u → ∃ z, 0 < z ∧ labelRatio O Safe g s t z) ∧
  (∃ τ : Fin 3, ∀ s, l < s → s < u → ∀ t, l < t → t < u → s < t →
    ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z) ∧
  (∀ s, l < s → s < u → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ t, l < t → t < u → |t - s| < δ →
    ∃ z, |z - 1| < ε ∧ labelRatio O Safe g s t z)

/-- A good label has an interval inside `W` passing the test for both
contractions. -/
@[expose] def RatioGood (Safe W : Set k) (R : Bool → k → RV0 O) (r : k) : Prop :=
  ∃ l u, l < r ∧ r < u ∧ (∀ t, l < t → t < u → t ∈ W) ∧ ∀ a, RatioGoodOn O Safe (R a) l u

variable {O}

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
theorem labelRatio_trans {Safe : Set k} {g : k → RV0 O} {s x y z₁ z₂ : k}
    (h₁ : labelRatio O Safe g s x z₁) (h₂ : labelRatio O Safe g x y z₂) :
    labelRatio O Safe g s y (z₂ * z₁) :=
  ⟨h₁.1,h₂.2.1,by
    rw [h₂.2.2,h₁.2.2,residueRV_mul]
    exact (mul_assoc (residueRV O z₂) (residueRV O z₁) (g s)).symm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
theorem labelRatio_refl {Safe : Set k} {g : k → RV0 O} {s : k} (hs : s ∈ Safe) :
    labelRatio O Safe g s s 1 :=
  ⟨hs,hs,by rw [residueRV_one]; exact (one_mul (g s)).symm⟩

theorem ratioType_mul {τ : Fin 3} {a b : k} (ha : a ∈ ratioType O τ) (hb : b ∈ ratioType O τ) :
    a * b ∈ ratioType O τ := by
  fin_cases τ
  · exact one_lt_mul_of_lt_of_le ha (le_of_lt hb)
  · exact ⟨mul_pos ha.1 hb.1,by nlinarith [ha.1,ha.2,hb.1,hb.2]⟩
  · change a * b = 1
    rw [show a = 1 from ha,show b = 1 from hb,one_mul]

theorem ratioType_disjoint {τ τ' : Fin 3} (ne : τ ≠ τ') {z : k} (h : z ∈ ratioType O τ)
    (h' : z ∈ ratioType O τ') : False := by
  fin_cases τ <;> fin_cases τ'
  · exact ne rfl
  · exact absurd (h'.2.trans (h : (1 : k) < z)) (lt_irrefl _)
  · exact absurd (h : (1 : k) < z) (by rw [show z = 1 from h']; exact lt_irrefl _)
  · exact absurd ((h : z ∈ Ioo (0 : k) 1).2.trans (h' : (1 : k) < z)) (lt_irrefl _)
  · exact ne rfl
  · exact absurd (h : z ∈ Ioo (0 : k) 1).2 (by rw [show z = 1 from h']; exact lt_irrefl _)
  · exact absurd (h' : (1 : k) < z) (by rw [show z = 1 from h]; exact lt_irrefl _)
  · exact absurd (h' : z ∈ Ioo (0 : k) 1).2 (by rw [show z = 1 from h]; exact lt_irrefl _)
  · exact ne rfl

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
theorem residueRV_ne_zero {z : k} (hz : z ≠ 0) : residueRV O z ≠ 0 :=
  fun h => hz (residueRV_injective O (h.trans (residueRV_zero O).symm))

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
/-- Multiplying by an embedded residue multiplies every scaled residue. -/
theorem scaledResidue_residueRV_mul (z : k) (t : RV0 O) (c : K) :
    scaledResidue O (residueRV O z * t) c = z * scaledResidue O t c := by
  classical
  unfold scaledResidue
  have assoc : residueRV O z * t / rv O c = residueRV O z * (t / rv O c) :=
    mul_div_assoc (residueRV O z) t (rv O c)
  rw [assoc]
  by_cases hw : t / rv O c ∈ range (residueRV O)
  · obtain ⟨y,hy⟩ := hw
    rw [←hy,←residueRV_mul,rvResidue_residueRV,rvResidue_residueRV]
  · by_cases hz : z = 0
    · have zero : residueRV O z * (t / rv O c) = residueRV O 0 := by
        rw [hz,residueRV_zero]
        exact zero_mul (t / rv O c)
      rw [zero,rvResidue_residueRV,hz,zero_mul]
    · have out : residueRV O z * (t / rv O c) ∉ range (residueRV O) := by
        rintro ⟨y,hy⟩
        apply hw
        refine ⟨z⁻¹ * y,?_⟩
        have one : residueRV O z⁻¹ * residueRV O z = 1 := by
          rw [←residueRV_mul,inv_mul_cancel₀ hz,residueRV_one]
        rw [residueRV_mul,hy]
        exact (mul_assoc (residueRV O z⁻¹) (residueRV O z) (t / rv O c)).symm.trans
          ((congrArg (· * (t / rv O c)) one).trans (one_mul (t / rv O c)))
      rw [rvResidue_eq_zero_of_not_mem_range O out,rvResidue_eq_zero_of_not_mem_range O hw,mul_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
theorem scaledResidue_zero_left (c : K) : scaledResidue O 0 c = 0 := by
  unfold scaledResidue
  have zero : (0 : RV0 O) / rv O c = residueRV O 0 :=
    (zero_div (G₀ := RV0 O) (rv O c)).trans (residueRV_zero O).symm
  rw [zero,rvResidue_residueRV]

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
theorem unsignedValue_residueRV_mul {z : k} (hz : z ≠ 0) (t : RV0 O) :
    unsignedValue O (residueRV O z * t) = unsignedValue O t := by
  rw [map_mul (unsignedValue O),unsignedValue_residueRV_of_ne_zero O hz,one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing in
/-- On the locus of a nonzero scale value, a leading term is the scale
times its scaled residue. -/
theorem eq_rv_mul_scaledResidue {t : RV0 O} {c : K} (hc : c ≠ 0)
    (hv : unsignedValue O t = O.valuation c) :
    t = rv O c * residueRV O (scaledResidue O t c) := by
  have rc : rv O c ≠ 0 := (rv_eq_zero_iff O).not.mpr hc
  have mem : t / rv O c ∈ range (residueRV O) :=
    div_mem_residueRV_of_equal_unsignedValue O (hv.trans (unsignedValue_rv O c).symm)
  change t = rv O c * residueRV O (rvResidue O (t / rv O c))
  rw [residueRV_rvResidue_of_mem_range O mem,mul_div_cancel₀ (G₀ := RV0 O) _ rc]

variable {L : Language.{u,u}} [L.Structure (Residue O)]

/-- Positive ratios are global on an interval. -/
theorem ratio_positive_on_interval (omin : IsOMinimal (K := k) L) {Safe Q : Set k} (g : k → RV0 O)
    (cv : Q.OrdConnected) (safe : Q ⊆ Safe)
    (loc : ∀ r ∈ Q, ∃ l u, l < r ∧ r < u ∧ ∀ s, l < s → s < u → ∀ t, l < t → t < u →
      ∃ z, 0 < z ∧ labelRatio O Safe g s t z)
    (dE : ∀ s, (univ : Set k).Definable₁ L {t | ∃ z, 0 < z ∧ labelRatio O Safe g s t z})
    {s t : k} (hs : s ∈ Q) (ht : t ∈ Q) : ∃ z, 0 < z ∧ labelRatio O Safe g s t z := by
  refine definable_clopen_constant omin cv (dE s) ?_ ?_ hs ht ⟨1,one_pos,labelRatio_refl (safe hs)⟩
  · rintro x hx ⟨z₁,pz₁,h₁⟩
    obtain ⟨l,u,hl,hu,hloc⟩ := loc x hx
    filter_upwards [Ioo_mem_nhds hl hu] with y ⟨hly,hyu⟩
    obtain ⟨z₂,pz₂,h₂⟩ := hloc x hl hu y hly hyu
    exact ⟨z₂ * z₁,mul_pos pz₂ pz₁,labelRatio_trans h₁ h₂⟩
  · intro x hx hxY
    obtain ⟨l,u,hl,hu,hloc⟩ := loc x hx
    filter_upwards [Ioo_mem_nhds hl hu] with y ⟨hly,hyu⟩
    rintro ⟨z₁,pz₁,h₁⟩
    obtain ⟨z₂,pz₂,h₂⟩ := hloc y hly hyu x hl hu
    exact hxY ⟨z₂ * z₁,mul_pos pz₂ pz₁,labelRatio_trans h₁ h₂⟩

/-- One ratio type holds near every point of an interval where the
contraction does not vanish. -/
theorem ratio_type_on_interval (omin : IsOMinimal (K := k) L) {Safe Q : Set k} (g : k → RV0 O)
    (op : IsOpen Q) (cv : Q.OrdConnected) (nz : ∀ s ∈ Q, g s ≠ 0)
    (loc : ∀ r ∈ Q, ∃ τ, r ∈ localRatioType O Safe g τ)
    (dT : ∀ τ, (univ : Set k).Definable₁ L (localRatioType O Safe g τ))
    {r₀ : k} (h₀ : r₀ ∈ Q) : ∃ τ, ∀ r ∈ Q, r ∈ localRatioType O Safe g τ := by
  obtain ⟨τ,hτ⟩ := loc r₀ h₀
  refine ⟨τ,fun r hr => definable_clopen_constant omin cv (dT τ) ?_ ?_ h₀ hr hτ⟩
  · rintro x hx ⟨l,u,hl,hu,hloc⟩
    filter_upwards [Ioo_mem_nhds hl hu] with y ⟨hly,hyu⟩
    exact ⟨l,u,hly,hyu,hloc⟩
  · intro x hx hxT
    obtain ⟨τ',⟨l,u,hl,hu,hloc⟩⟩ := loc x hx
    have ne : τ' ≠ τ := fun e => hxT (e ▸ ⟨l,u,hl,hu,hloc⟩)
    filter_upwards [Ioo_mem_nhds hl hu,op.mem_nhds hx] with y ⟨hly,hyu⟩ hyQ
    rintro ⟨l',u',hl',hu',hloc'⟩
    obtain ⟨t,hyt,ht⟩ := exists_between (lt_min hyu hu')
    obtain ⟨z,hz,h⟩ := hloc y hly hyu t (hly.trans hyt) (ht.trans_le (min_le_left _ _)) hyt
    obtain ⟨z',hz',h'⟩ := hloc' y hl' hu' t (hl'.trans hyt) (ht.trans_le (min_le_right _ _)) hyt
    have eq : residueRV O z = residueRV O z' :=
      calc residueRV O z = residueRV O z * g y * (g y)⁻¹ :=
            (mul_inv_cancel_right₀ (G₀ := RV0 O) (nz y hyQ) _).symm
        _ = residueRV O z' * g y * (g y)⁻¹ := by rw [←h.2.2,←h'.2.2]
        _ = residueRV O z' := mul_inv_cancel_right₀ (G₀ := RV0 O) (nz y hyQ) _
    rw [residueRV_injective O eq] at hz
    exact ratioType_disjoint ne hz hz'

/-- A ratio type holding near every point holds between any two points
of an interval. -/
theorem ratio_monotone_on_interval (omin : IsOMinimal (K := k) L) {Safe Q : Set k} (g : k → RV0 O)
    (cv : Q.OrdConnected) (τ : Fin 3) (loc : ∀ r ∈ Q, r ∈ localRatioType O Safe g τ)
    (dY : ∀ s, (univ : Set k).Definable₁ L
      {x | ∀ y, s < y → y ≤ x → ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s y z})
    {s t : k} (hs : s ∈ Q) (ht : t ∈ Q) (hst : s < t) :
    ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z := by
  have key := definable_clopen_constant omin cv (dY s) ?_ ?_ hs ht
    (fun y h₁ h₂ => absurd (h₁.trans_le h₂) (lt_irrefl _))
  · exact key t hst le_rfl
  · intro x hx hxY
    by_cases hxs : x < s
    · filter_upwards [Iio_mem_nhds hxs] with x' hx' y hy₁ hy₂
      exact absurd (hy₁.trans_le (hy₂.trans hx'.le)) (lt_irrefl _)
    · have hsx : s ≤ x := le_of_not_gt hxs
      obtain ⟨l,u,hl,hu,hloc⟩ := loc x hx
      filter_upwards [Ioo_mem_nhds hl hu] with x' ⟨_,hx'u⟩ y hy₁ hy₂
      by_cases hyx : y ≤ x
      · exact hxY y hy₁ hyx
      · have hxy : x < y := lt_of_not_ge hyx
        obtain ⟨z₂,hz₂,h₂⟩ := hloc x hl hu y (hl.trans hxy) (hy₂.trans_lt hx'u) hxy
        rcases eq_or_lt_of_le hsx with rfl | hsx'
        · exact ⟨z₂,hz₂,h₂⟩
        · obtain ⟨z₁,hz₁,h₁⟩ := hxY x hsx' le_rfl
          exact ⟨z₂ * z₁,ratioType_mul hz₂ hz₁,labelRatio_trans h₁ h₂⟩
  · intro x hx hxY
    simp only [mem_ofPred_eq,not_forall,not_exists,not_and] at hxY
    obtain ⟨y₀,hy₀,hy₀x,hno⟩ := hxY
    rcases lt_or_eq_of_le hy₀x with hlt | rfl
    · filter_upwards [Ioi_mem_nhds hlt] with x' hx' hY'
      obtain ⟨z,hz,h⟩ := hY' y₀ hy₀ hx'.le
      exact hno z hz h
    · obtain ⟨l,u,hl,hu,hloc⟩ := loc y₀ hx
      obtain ⟨y₁,hy₁,hy₁'⟩ := exists_between (max_lt hl hy₀)
      obtain ⟨w,hw,hr⟩ := hloc y₁ ((le_max_left _ _).trans_lt hy₁) (hy₁'.trans hu) y₀ hl hu hy₁'
      have no₁ : ∀ z, z ∈ ratioType O τ → ¬ labelRatio O Safe g s y₁ z :=
        fun z hz h => hno (w * z) (ratioType_mul hw hz) (labelRatio_trans h hr)
      filter_upwards [Ioi_mem_nhds hy₁'] with x' hx' hY'
      obtain ⟨z,hz,h⟩ := hY' y₁ ((le_max_right _ _).trans_lt hy₁) hx'.le
      exact no₁ z hz h

/-- The charts of Remark 3.30 on an interval of good labels. The branch
is given; values, signs, continuity and monotonicity are global by
definable connectedness. -/
theorem chart_of_ratioGood (omin : IsOMinimal (K := k) L) {m : ℕ} (D : Fin m → Set K)
    (R : Bool → k → RV0 O) {Safe W Q : Set k} (h : Fin m)
    (ne : Q.Nonempty) (op : IsOpen Q) (cv : Q.OrdConnected)
    (pull : ∀ x : O, p x ∈ Q → (x : K) ∈ D h) (wsafe : W ⊆ Safe)
    (good : ∀ r ∈ Q, RatioGood O Safe W R r)
    (dE : ∀ a s, (univ : Set k).Definable₁ L {t | ∃ z, 0 < z ∧ labelRatio O Safe (R a) s t z})
    (dT : ∀ a τ, (univ : Set k).Definable₁ L (localRatioType O Safe (R a) τ))
    (dY : ∀ a τ s, (univ : Set k).Definable₁ L
      {x | ∀ y, s < y → y ≤ x → ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe (R a) s y z}) :
    Nonempty (UnaryResidueChart O D R Q) := by
  classical
  obtain ⟨r₀,h₀⟩ := ne
  have safe : Q ⊆ Safe := fun r hr => by
    obtain ⟨l,u,hl,hu,hW,_⟩ := good r hr
    exact wsafe (hW r hl hu)
  have glob (a : Bool) (s : k) (hs : s ∈ Q) : ∃ z, 0 < z ∧ labelRatio O Safe (R a) r₀ s z :=
    ratio_positive_on_interval omin (R a) cv safe (fun r hr => by
      obtain ⟨l,u,hl,hu,_,hg⟩ := good r hr
      exact ⟨l,u,hl,hu,(hg a).1⟩) (dE a) h₀ hs
  have takeScale (γ : O.ValueGroup) : ∃ c : K, 0 < c ∧ (γ ≠ 0 → O.valuation c = γ) := by
    by_cases hv : γ = 0
    · exact ⟨1,zero_lt_one,fun h => (h hv).elim⟩
    · obtain ⟨x,hx⟩ := O.valuation_surjective γ
      exact ⟨|x|,abs_pos.mpr (fun h => hv (by simpa [h] using hx.symm)),
        fun _ => (valuation_abs O x).trans hx⟩
  choose c cPos cVal using takeScale
  let value (b : Bool) := unsignedValue O (R b r₀)
  have scaled (a b : Bool) (s : k) (hs : s ∈ Q) : ∃ z, 0 < z ∧
      scaledResidue O (R a s) (c (value b)) = z * scaledResidue O (R a r₀) (c (value b)) := by
    obtain ⟨z,pz,_,_,eq⟩ := glob a s hs
    exact ⟨z,pz,by rw [eq,scaledResidue_residueRV_mul]⟩
  refine ⟨⟨h,pull,value,fun b => c (value b),fun b => cPos _,fun b => cVal _,?_,?_,?_⟩⟩
  · intro b r hr
    obtain ⟨z,pz,_,_,eq⟩ := glob b r hr
    rw [eq,unsignedValue_residueRV_mul pz.ne']
  · intro b r s hr hs
    obtain ⟨z,pz,ez⟩ := scaled b b r hr
    obtain ⟨w,pw,ew⟩ := scaled b b s hs
    rw [ez,ew,mul_pos_iff_of_pos_left pz,mul_pos_iff_of_pos_left pw]
  · intro a b
    let N := fun r => scaledResidue O (R a r) (c (value b))
    have sgn (s : k) (hs : s ∈ Q) : ∃ z, 0 < z ∧ N s = z * N r₀ := scaled a b s hs
    refine ⟨?_,?_⟩
    · intro s hs
      apply ContinuousAt.continuousWithinAt
      rw [continuousAt_order_ball]
      intro ε hε
      obtain ⟨l,u,hl,hu,_,hg⟩ := good s hs
      obtain ⟨_,_,hc⟩ := hg a
      have hden : 0 < |N s| + 1 := by positivity
      obtain ⟨δ,hδ,est⟩ := hc s hl hu (ε / (|N s| + 1)) (div_pos hε hden)
      filter_upwards [Ioo_mem_nhds hl hu,(eventually_order_ball s _).mpr ⟨δ,hδ,fun y hy => hy⟩]
        with y ⟨hly,hyu⟩ hyd
      obtain ⟨z,hz,_,_,eq⟩ := est y hly hyu hyd
      have eN : N y = z * N s := by
        change scaledResidue O (R a y) _ = _
        rw [eq,scaledResidue_residueRV_mul]
      change |N y - N s| < ε
      rw [eN,show z * N s - N s = (z - 1) * N s by ring,abs_mul]
      calc |z - 1| * |N s| ≤ ε / (|N s| + 1) * |N s| :=
            mul_le_mul_of_nonneg_right hz.le (abs_nonneg _)
        _ < ε := by
          rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
          nlinarith [abs_nonneg (N s)]
    · by_cases hz : R a r₀ = 0
      · have zero (s : k) (hs : s ∈ Q) : N s = 0 := by
          obtain ⟨z,_,e⟩ := sgn s hs
          rw [e]
          change z * scaledResidue O (R a r₀) _ = 0
          rw [hz,scaledResidue_zero_left,mul_zero]
        exact .const fun x hx y hy => (zero x hx).trans (zero y hy).symm
      · have nzQ (s : k) (hs : s ∈ Q) : R a s ≠ 0 := by
          obtain ⟨z,pz,_,_,eq⟩ := glob a s hs
          rw [eq]
          exact mul_ne_zero (residueRV_ne_zero pz.ne') hz
        obtain ⟨τ,hτ⟩ := ratio_type_on_interval omin (R a) op cv nzQ (fun r hr => by
          obtain ⟨l,u,hl,hu,_,hg⟩ := good r hr
          obtain ⟨_,⟨τ,hτ⟩,_⟩ := hg a
          exact ⟨τ,l,u,hl,hu,hτ⟩) (dT a) h₀
        have rel (s t : k) (hs : s ∈ Q) (ht : t ∈ Q) (hst : s < t) :
            ∃ z, z ∈ ratioType O τ ∧ N t = z * N s := by
          obtain ⟨z,hz,_,_,eq⟩ := ratio_monotone_on_interval omin (R a) cv τ hτ (dY a τ) hs ht hst
          refine ⟨z,hz,?_⟩
          change scaledResidue O (R a t) _ = _
          rw [eq,scaledResidue_residueRV_mul]
        have constOf (one : ∀ s t, s ∈ Q → t ∈ Q → s < t → N t = N s) :
            MonotonePiece N Q := by
          refine .const fun x hx y hy => ?_
          rcases lt_trichotomy x y with hxy | rfl | hxy
          · exact (one x y hx hy hxy).symm
          · rfl
          · exact one y x hy hx hxy
        rcases lt_trichotomy (N r₀) 0 with neg | zero | pos
        · have negQ (s : k) (hs : s ∈ Q) : N s < 0 := by
            obtain ⟨z,pz,e⟩ := sgn s hs
            rw [e]
            exact mul_neg_of_pos_of_neg pz neg
          fin_cases τ
          · refine .decreasing fun x hx y hy hxy => ?_
            obtain ⟨z,hz,e⟩ := rel x y hx hy hxy
            have hz' : (1 : k) < z := hz
            change N y < N x
            rw [e]
            nlinarith [negQ x hx]
          · refine .increasing fun x hx y hy hxy => ?_
            obtain ⟨z,hz,e⟩ := rel x y hx hy hxy
            have hz' : z ∈ Ioo (0 : k) 1 := hz
            change N x < N y
            rw [e]
            nlinarith [negQ x hx,hz'.1,hz'.2]
          · refine constOf fun s t hs ht hst => ?_
            obtain ⟨z,hz,e⟩ := rel s t hs ht hst
            rw [e,show z = 1 from hz,one_mul]
        · refine .const fun x hx y hy => ?_
          obtain ⟨z,_,e⟩ := sgn x hx
          obtain ⟨w,_,e'⟩ := sgn y hy
          change N x = N y
          rw [e,e',zero,mul_zero,mul_zero]
        · have posQ (s : k) (hs : s ∈ Q) : 0 < N s := by
            obtain ⟨z,pz,e⟩ := sgn s hs
            rw [e]
            exact mul_pos pz pos
          fin_cases τ
          · refine .increasing fun x hx y hy hxy => ?_
            obtain ⟨z,hz,e⟩ := rel x y hx hy hxy
            have hz' : (1 : k) < z := hz
            change N x < N y
            rw [e]
            nlinarith [posQ x hx]
          · refine .decreasing fun x hx y hy hxy => ?_
            obtain ⟨z,hz,e⟩ := rel x y hx hy hxy
            have hz' : z ∈ Ioo (0 : k) 1 := hz
            change N y < N x
            rw [e]
            nlinarith [posQ x hx,hz'.1,hz'.2]
          · refine constOf fun s t hs ht hst => ?_
            obtain ⟨z,hz,e⟩ := rel s t hs ht hst
            rw [e,show z = 1 from hz,one_mul]

/-- Every label of an interval with a chart passes the scale-free test. -/
theorem ratioGood_of_chart {m : ℕ} {D : Fin m → Set K} {R : Bool → k → RV0 O} {Safe W U : Set k}
    (C : UnaryResidueChart O D R U) (op : IsOpen U) (sub : U ⊆ W) (safe : U ⊆ Safe)
    {r : k} (hr : r ∈ U) : RatioGood O Safe W R r := by
  obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hr)
  have inU (s : k) (h₁ : l < s) (h₂ : s < u) : s ∈ U := hsub ⟨h₁,h₂⟩
  refine ⟨l,u,hl,hu,fun t h₁ h₂ => sub (inU t h₁ h₂),fun a => ?_⟩
  let c := C.scale a
  let N := fun s => scaledResidue O (R a s) c
  by_cases hγ : C.value a = 0
  · have zero (s : k) (hs : s ∈ U) : R a s = 0 := by
      have hv := C.constant_value a s hs
      rw [hγ] at hv
      obtain ⟨x,hx⟩ := rv_surjective O (R a s)
      rw [←hx,unsignedValue_rv] at hv
      rw [←hx]
      exact (rv_eq_zero_iff O).mpr ((map_eq_zero O.valuation).mp hv)
    have ratio (s t z : k) (hs : s ∈ U) (ht : t ∈ U) : labelRatio O Safe (R a) s t z :=
      ⟨safe hs,safe ht,by rw [zero t ht,zero s hs]; exact (mul_zero (residueRV O z)).symm⟩
    refine ⟨fun s h₁ h₂ t h₃ h₄ => ⟨1,one_pos,ratio s t 1 (inU s h₁ h₂) (inU t h₃ h₄)⟩,
      ⟨2,fun s h₁ h₂ t h₃ h₄ _ => ⟨1,rfl,ratio s t 1 (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩,
      fun s h₁ h₂ ε hε => ⟨1,one_pos,fun t h₃ h₄ _ =>
        ⟨1,by simpa using hε,ratio s t 1 (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩⟩
  · have cv : O.valuation c = C.value a := C.scale_value a hγ
    have cne : c ≠ 0 := (C.positive a).ne'
    have rep (s : k) (hs : s ∈ U) : R a s = rv O c * residueRV O (N s) ∧ N s ≠ 0 := by
      have hv : unsignedValue O (R a s) = O.valuation c := (C.constant_value a s hs).trans cv.symm
      exact ⟨eq_rv_mul_scaledResidue cne hv,(scaledResidue_ne_zero_iff_value O (R a s) cne).mpr hv⟩
    have nz (s : k) (hs : s ∈ U) : N s ≠ 0 := (rep s hs).2
    have ratio (s t : k) (hs : s ∈ U) (ht : t ∈ U) : labelRatio O Safe (R a) s t (N t / N s) := by
      refine ⟨safe hs,safe ht,?_⟩
      rw [(rep t ht).1,(rep s hs).1]
      calc rv O c * residueRV O (N t) = rv O c * residueRV O (N t / N s * N s) := by
            rw [div_mul_cancel₀ _ (nz s hs)]
        _ = residueRV O (N t / N s) * (rv O c * residueRV O (N s)) := by
            rw [residueRV_mul]
            exact mul_left_comm (rv O c) (residueRV O (N t / N s)) (residueRV O (N s))
    have sgn (s t : k) (hs : s ∈ U) (ht : t ∈ U) : (0 < N s ↔ 0 < N t) := C.constant_sign a s t hs ht
    refine ⟨?_,?_,?_⟩
    · intro s h₁ h₂ t h₃ h₄
      have hs := inU s h₁ h₂
      have ht := inU t h₃ h₄
      refine ⟨N t / N s,?_,ratio s t hs ht⟩
      rcases lt_or_gt_of_ne (nz s hs) with neg | pos
      · have neg' : N t < 0 :=
          lt_of_le_of_ne (le_of_not_gt fun h => (not_lt.mpr neg.le) ((sgn s t hs ht).mpr h)) (nz t ht)
        exact div_pos_of_neg_of_neg neg' neg
      · exact div_pos ((sgn s t hs ht).mp pos) pos
    · have mono : MonotonePiece N U := (C.normalized a a).2
      by_cases hp : 0 < N r
      · have posU (s : k) (hs : s ∈ U) : 0 < N s := (sgn r s hr hs).mp hp
        cases mono with
        | const hc =>
          refine ⟨2,fun s h₁ h₂ t h₃ h₄ _ => ⟨N t / N s,?_,ratio s t (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩
          change N t / N s = 1
          rw [hc t (inU t h₃ h₄) s (inU s h₁ h₂),div_self (nz s (inU s h₁ h₂))]
        | increasing hi =>
          refine ⟨0,fun s h₁ h₂ t h₃ h₄ hst => ⟨N t / N s,?_,ratio s t (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩
          exact (one_lt_div (posU s (inU s h₁ h₂))).mpr (hi (inU s h₁ h₂) (inU t h₃ h₄) hst)
        | decreasing hd =>
          refine ⟨1,fun s h₁ h₂ t h₃ h₄ hst => ⟨N t / N s,?_,ratio s t (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩
          exact ⟨div_pos (posU t (inU t h₃ h₄)) (posU s (inU s h₁ h₂)),
            (div_lt_one (posU s (inU s h₁ h₂))).mpr (hd (inU s h₁ h₂) (inU t h₃ h₄) hst)⟩
      · have negU (s : k) (hs : s ∈ U) : N s < 0 :=
          lt_of_le_of_ne (le_of_not_gt fun h => hp ((sgn r s hr hs).mpr h)) (nz s hs)
        cases mono with
        | const hc =>
          refine ⟨2,fun s h₁ h₂ t h₃ h₄ _ => ⟨N t / N s,?_,ratio s t (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩
          change N t / N s = 1
          rw [hc t (inU t h₃ h₄) s (inU s h₁ h₂),div_self (nz s (inU s h₁ h₂))]
        | increasing hi =>
          refine ⟨1,fun s h₁ h₂ t h₃ h₄ hst => ⟨N t / N s,?_,ratio s t (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩
          exact ⟨div_pos_of_neg_of_neg (negU t (inU t h₃ h₄)) (negU s (inU s h₁ h₂)),
            (div_lt_one_of_neg (negU s (inU s h₁ h₂))).mpr (hi (inU s h₁ h₂) (inU t h₃ h₄) hst)⟩
        | decreasing hd =>
          refine ⟨0,fun s h₁ h₂ t h₃ h₄ hst => ⟨N t / N s,?_,ratio s t (inU s h₁ h₂) (inU t h₃ h₄)⟩⟩
          exact (one_lt_div_of_neg (negU s (inU s h₁ h₂))).mpr (hd (inU s h₁ h₂) (inU t h₃ h₄) hst)
    · intro s h₁ h₂ ε hε
      have hs := inU s h₁ h₂
      have cont : ContinuousAt N s := ((C.normalized a a).1).continuousAt (op.mem_nhds hs)
      have hNs : 0 < |N s| := abs_pos.mpr (nz s hs)
      obtain ⟨δ,hδ,est⟩ := (eventually_order_ball s _).mp
        ((continuousAt_order_ball N s).mp cont (ε * |N s|) (mul_pos hε hNs))
      refine ⟨δ,hδ,fun t h₃ h₄ htd => ⟨N t / N s,?_,ratio s t hs (inU t h₃ h₄)⟩⟩
      rw [div_sub_one (nz s hs),abs_div,div_lt_iff₀ hNs]
      exact est t htd

end ResidueOrder

end GeneralizedEuler.Section5
