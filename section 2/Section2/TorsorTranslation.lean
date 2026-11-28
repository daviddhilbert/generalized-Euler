module

public import Section2.HigherLeadingTermDiscs
public import Section2.ValuedFieldFormulas
public import Section2.LeadingTermOrder
public import Section2.ResidueOrder
import all Section2.ValuativeDisc
import all Section2.DiscCodes

/-! The torsors `tor(⌜𝔞⌝)` of Notation 2.34 and their canonical charts in
Remark 2.35.

A class `⌜𝔞⌝ ∈ RVγ` is an element of `VF^× / (1 + Mγ)`; its disc `𝔞` is the
fiber of `rvγ`. Its radius `α` is `v(a) + γ` for any `a ∈ 𝔞`; multiplicatively
it is `r * v(a)`. The torsor `tor(⌜𝔞⌝) ⊆ DC` is the set of codes of the
maximal open subdiscs of the smallest closed disc containing `𝔞`. For `γ = 0` this keeps the
central child `a𝔐`, which is not a fiber of `rv`.

The translation `aff_⌜𝔞⌝ : tor(⌜𝔞⌝) → tor(α)` sends the child of `x` to the
index of the child of `x - c` in the closed disc of radius `α` about `0`, for
any center `c ∈ 𝔞`: the leading term of `x - c` on the outer shell and zero
for the central child. Its graph is defined over `(c, d)` with `v(d) = α` by
a fixed `L_convex` formula, and the defined set does not depend on the choice
of `c ∈ 𝔞` and of `d`. Division by `t ∈ tor^×(α)` gives the residue chart
`aff_{⌜𝔞⌝,t}`, which is `discChildrenChart` for any `d` with `rv(d) = t`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- The group `RVγ = VF^× / (1 + Mγ)` of Notation 2.34, without the
augmented zero. -/
abbrev HigherRV (r : O.ValueGroup) (hr : r ≠ 0) (hr₁ : r ≤ 1) :=
  Kˣ ⧸ higherPrincipalUnits O r hr hr₁

/-- `tor(α) = tor^×(α) ∪ {0}`: the leading terms of value `α` and zero. -/
@[expose]
def torValue (α : O.ValueGroup) : Set (RV0 O) := {w | w = 0 ∨ unsignedValue O w = α}

/-- `tor^×(α)`: the leading terms of value `α`. -/
@[expose]
def torValueUnits (α : O.ValueGroup) : Set (RV0 O) := {w | w ≠ 0 ∧ unsignedValue O w = α}

theorem torValueUnits_subset (α : O.ValueGroup) : torValueUnits O α ⊆ torValue O α :=
  fun _ h => Or.inr h.2

theorem valuation_eq_of_rv_mem_torValueUnits {α : O.ValueGroup} {d : K}
    (hd : rv O d ∈ torValueUnits O α) : O.valuation d = α := by
  rw [← unsignedValue_rv]
  exact hd.2

theorem rv_mem_torValueUnits {α : O.ValueGroup} (hα : α ≠ 0) {d : K} (hd : O.valuation d = α) :
    rv O d ∈ torValueUnits O α := by
  refine ⟨?_, by rw [unsignedValue_rv, hd]⟩
  rw [ne_eq, rv_eq_zero_iff]
  rintro rfl
  exact hα (by rw [← hd, map_zero])

theorem exists_rv_eq_of_mem_torValueUnits {α : O.ValueGroup} {t : RV0 O}
    (ht : t ∈ torValueUnits O α) : ∃ d : K, rv O d = t ∧ O.valuation d = α := by
  obtain ⟨d, rfl⟩ := rv_surjective O t
  exact ⟨d, rfl, valuation_eq_of_rv_mem_torValueUnits O ht⟩

/-- The quotient of an element of `tor(α)` by an element of `tor^×(α)`
lies in the residue field. -/
theorem div_mem_range_residueRV_of_torValue {α : O.ValueGroup} {t w : RV0 O}
    (ht : t ∈ torValueUnits O α) (hw : w ∈ torValue O α) :
    w / t ∈ Set.range (residueRV O) := by
  rw [range_residueRV]
  rcases hw with rfl | hw
  · exact Or.inl (zero_div t)
  · right
    have hα : α ≠ 0 := by
      rw [← ht.2]
      exact (map_ne_zero (G₀ := RV0 O) (unsignedValue O)).mpr ht.1
    rw [map_div₀ (unsignedValue O) w t, hw, ht.2, div_self hα]

section Shell

/-- The index in `tor(α)` of the maximal open subdisc through `z` of the
closed disc of radius `α` about zero. -/
@[expose]
def torShell (α : O.ValueGroup) (z : K) : RV0 O := by
  classical
  exact if O.valuation z < α then 0 else rv O z

theorem torShell_of_lt {α : O.ValueGroup} {z : K} (h : O.valuation z < α) : torShell O α z = 0 := by
  simp only [torShell, h, ↓reduceIte]

theorem torShell_of_not_lt {α : O.ValueGroup} {z : K} (h : ¬O.valuation z < α) :
    torShell O α z = rv O z := by
  simp only [torShell, h, ↓reduceIte]

private theorem ne_zero_of_valuation_eq {α : O.ValueGroup} (hα : α ≠ 0) {z : K}
    (h : O.valuation z = α) : z ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact hα h.symm

/-- Two points of the closed disc of radius `α` about zero have the same
index exactly when they lie in the same maximal open subdisc. -/
theorem torShell_eq_iff {α : O.ValueGroup} (hα : α ≠ 0) {z w : K}
    (hz : O.valuation z ≤ α) (hw : O.valuation w ≤ α) :
    torShell O α z = torShell O α w ↔ O.valuation (z - w) < α := by
  by_cases hz' : O.valuation z < α <;> by_cases hw' : O.valuation w < α
  · rw [torShell_of_lt O hz', torShell_of_lt O hw']
    exact iff_of_true rfl ((O.valuation.map_sub z w).trans_lt (max_lt hz' hw'))
  · have w0 := ne_zero_of_valuation_eq O hα (le_antisymm hw (not_lt.mp hw'))
    rw [torShell_of_lt O hz', torShell_of_not_lt O hw']
    refine iff_of_false (fun h => w0 ((rv_eq_zero_iff O).mp h.symm)) (fun h => hw' ?_)
    rw [show w = z - (z - w) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hz' h)
  · have z0 := ne_zero_of_valuation_eq O hα (le_antisymm hz (not_lt.mp hz'))
    rw [torShell_of_not_lt O hz', torShell_of_lt O hw']
    refine iff_of_false (fun h => z0 ((rv_eq_zero_iff O).mp h)) (fun h => hz' ?_)
    rw [show z = (z - w) + w by ring]
    exact (O.valuation.map_add _ _).trans_lt (max_lt h hw')
  · have hwα : O.valuation w = α := le_antisymm hw (not_lt.mp hw')
    rw [torShell_of_not_lt O hz', torShell_of_not_lt O hw',
      rv_eq_rv_iff_valuation O (ne_zero_of_valuation_eq O hα hwα), hwα]

theorem torShell_mem {α : O.ValueGroup} {z : K} (hz : O.valuation z ≤ α) :
    torShell O α z ∈ torValue O α := by
  by_cases h : O.valuation z < α
  · exact Or.inl (torShell_of_lt O h)
  · right
    rw [torShell_of_not_lt O h, unsignedValue_rv]
    exact le_antisymm hz (not_lt.mp h)

theorem torShell_eq_zero_iff {α : O.ValueGroup} (hα : α ≠ 0) {z : K} :
    torShell O α z = 0 ↔ O.valuation z < α := by
  by_cases h : O.valuation z < α
  · exact iff_of_true (torShell_of_lt O h) h
  · rw [torShell_of_not_lt O h, rv_eq_zero_iff]
    refine iff_of_false (fun hz => h ?_) h
    rw [hz, map_zero]
    exact pos_iff_ne_zero.mpr hα

end Shell

section Torsor

variable {r : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1}

/-- A representative of a class in RVγ. -/
def torRep (q : HigherRV O r hr hr₁) : K := ((Quotient.out q : Kˣ) : K)

theorem torRep_ne_zero (q : HigherRV O r hr hr₁) : torRep O q ≠ 0 := Units.ne_zero _

theorem higherRv_torRep (q : HigherRV O r hr hr₁) :
    higherRv O r hr hr₁ (torRep O q) = (q : HigherRV0 O r hr hr₁) := by
  rw [torRep, higherRv_coe_unit]
  exact congrArg _ (QuotientGroup.out_eq' q)

/-- The disc `𝔞 = rvγ⁻¹(⌜𝔞⌝)`. -/
@[expose]
def torDisc (q : HigherRV O r hr hr₁) : Set K :=
  higherRv O r hr hr₁ ⁻¹' {(q : HigherRV0 O r hr hr₁)}

/-- The radius `rad(𝔞)`, additively `v(a) + γ`. -/
def torRadius (q : HigherRV O r hr hr₁) : O.ValueGroup := r * O.valuation (torRep O q)

theorem torRadius_ne_zero (q : HigherRV O r hr hr₁) : torRadius O q ≠ 0 :=
  higherRv_radius_ne_zero O hr (torRep_ne_zero O q)

theorem torDisc_eq_points (q : HigherRV O r hr hr₁) :
    torDisc O q = DiscCode.points O (higherRvDiscCode O hr hr₁ q) :=
  (higherRvDiscCode_points O hr hr₁ q).symm

theorem torRep_mem_torDisc (q : HigherRV O r hr hr₁) : torRep O q ∈ torDisc O q :=
  higherRv_torRep O q

theorem ne_zero_of_mem_torDisc {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    c ≠ 0 := by
  rintro rfl
  have h : higherRv O r hr hr₁ 0 = (q : HigherRV0 O r hr hr₁) := hc
  rw [map_zero] at h
  exact WithZero.coe_ne_zero h.symm

theorem valuation_eq_of_mem_torDisc {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    O.valuation c = O.valuation (torRep O q) := by
  have h : higherRv O r hr hr₁ c = higherRv O r hr hr₁ (torRep O q) :=
    (show higherRv O r hr hr₁ c = (q : HigherRV0 O r hr hr₁) from hc).trans
      (higherRv_torRep O q).symm
  exact valuation_eq_of_higherRv_eq O hr hr₁ h

theorem torRadius_eq_of_mem {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    torRadius O q = r * O.valuation c := by
  rw [torRadius, valuation_eq_of_mem_torDisc O hc]

/-- `𝔞` is the open disc of radius `rad(𝔞)` about any of its points. -/
theorem torDisc_eq_openDisc {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    torDisc O q = openDisc O c (torRadius O q) := by
  rw [torRadius_eq_of_mem O hc, ← higherRv_fiber_eq_openDisc O hr hr₁ (ne_zero_of_mem_torDisc O hc),
    show higherRv O r hr hr₁ c = (q : HigherRV0 O r hr hr₁) from hc]
  rfl

theorem mem_torDisc_iff_of_mem {q : HigherRV O r hr hr₁} {c x : K} (hc : c ∈ torDisc O q) :
    x ∈ torDisc O q ↔ O.valuation (x - c) < torRadius O q := by
  rw [torDisc_eq_openDisc O hc]
  rfl

theorem higherRvDiscCode_eq_openDiscCode {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    higherRvDiscCode O hr hr₁ q = openDiscCode O c (torRadius O q) (torRadius_ne_zero O q) := by
  apply DiscCode.points_injective O
  rw [← torDisc_eq_points, openDiscCode_points, torDisc_eq_openDisc O hc]

/-- The smallest closed disc containing `𝔞`. -/
def torParent (q : HigherRV O r hr hr₁) : Set K := closedDisc O (torRep O q) (torRadius O q)

theorem torParent_eq_of_mem {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    torParent O q = closedDisc O c (torRadius O q) := by
  have h : c ∈ openDisc O (torRep O q) (torRadius O q) := by
    rw [← torDisc_eq_openDisc O (torRep_mem_torDisc O q)]
    exact hc
  exact (closedDisc_change_center O (openDisc_subset_closedDisc O h)).symm

theorem torDisc_subset_torParent (q : HigherRV O r hr hr₁) : torDisc O q ⊆ torParent O q := by
  rw [torDisc_eq_openDisc O (torRep_mem_torDisc O q)]
  exact openDisc_subset_closedDisc O

/-- With dense values (for instance a divisible value group), `torParent`
is the smallest closed disc containing `𝔞`. -/
theorem torParent_minimal [DenselyOrdered O.ValueGroup] (q : HigherRV O r hr hr₁) {b : K}
    {s : O.ValueGroup} (h : torDisc O q ⊆ closedDisc O b s) : torParent O q ⊆ closedDisc O b s := by
  rw [torDisc_eq_openDisc O (torRep_mem_torDisc O q)] at h
  exact closedDisc_minimal_parent O (torRadius_ne_zero O q) h

/-- Notation 2.34: `tor(⌜𝔞⌝) ⊆ DC`, the codes of the maximal open
subdiscs of the smallest closed disc containing `𝔞`. -/
@[expose]
def torCodes (q : HigherRV O r hr hr₁) : Set (DiscCode O) :=
  {D | ∃ x ∈ torParent O q, D = openDiscCode O x (torRadius O q) (torRadius_ne_zero O q)}

theorem openDiscCode_mem_torCodes {q : HigherRV O r hr hr₁} {x : K} (hx : x ∈ torParent O q) :
    openDiscCode O x (torRadius O q) (torRadius_ne_zero O q) ∈ torCodes O q :=
  ⟨x, hx, rfl⟩

theorem higherRvDiscCode_mem_torCodes (q : HigherRV O r hr hr₁) :
    higherRvDiscCode O hr hr₁ q ∈ torCodes O q :=
  ⟨torRep O q, torDisc_subset_torParent O q (torRep_mem_torDisc O q),
    higherRvDiscCode_eq_openDiscCode O (torRep_mem_torDisc O q)⟩

/-- A member of `tor(⌜𝔞⌝)` is the open disc of radius `rad(𝔞)` about any
of its points, and its points lie in the closed parent. -/
theorem points_of_mem_torCodes {q : HigherRV O r hr hr₁} {D : DiscCode O} (hD : D ∈ torCodes O q)
    {x : K} (hx : x ∈ DiscCode.points O D) :
    x ∈ torParent O q ∧ D = openDiscCode O x (torRadius O q) (torRadius_ne_zero O q) := by
  obtain ⟨y, hy, rfl⟩ := hD
  rw [openDiscCode_points] at hx
  refine ⟨?_, (openDiscCode_change_center O _ hx).symm⟩
  rw [torParent, ← closedDisc_change_center O hy]
  exact openDisc_subset_closedDisc O hx

theorem points_nonempty_of_mem_torCodes {q : HigherRV O r hr hr₁} {D : DiscCode O}
    (hD : D ∈ torCodes O q) : (DiscCode.points O D).Nonempty := by
  obtain ⟨y, -, rfl⟩ := hD
  exact ⟨y, mem_openDisc_center O (torRadius_ne_zero O q) y⟩

/-- The members of `tor(⌜𝔞⌝)` are the maximal proper open subdiscs of the
parent: each is a proper subdisc, and every proper open subdisc of the
parent meeting it lies in it. -/
theorem torCodes_maximal {q : HigherRV O r hr hr₁} {D : DiscCode O} (hD : D ∈ torCodes O q) :
    DiscCode.points O D ⊂ torParent O q ∧
      ∀ (b : K) (s : O.ValueGroup), openDisc O b s ⊂ torParent O q →
        (openDisc O b s ∩ DiscCode.points O D).Nonempty → openDisc O b s ⊆ DiscCode.points O D := by
  obtain ⟨y, hy, rfl⟩ := hD
  rw [openDiscCode_points]
  refine ⟨?_, fun b s hsub ⟨z, hzb, hzy⟩ => ?_⟩
  · rw [torParent]
    exact (openChild_maximal_proper O (torRadius_ne_zero O q) hy).2
  · rw [torParent] at hsub
    rw [← openDisc_change_center O hzy]
    exact openDisc_maximal_proper O hzb hsub

/-- Two classes with the same disc radius whose discs are children of the
same closed disc have the same torsor. -/
theorem torCodes_eq_of_mem {q q₁ : HigherRV O r hr hr₁}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q) :
    torRadius O q₁ = torRadius O q ∧ torParent O q₁ = torParent O q ∧
      torCodes O q₁ = torCodes O q := by
  have ha₁ : torRep O q₁ ∈ DiscCode.points O (higherRvDiscCode O hr hr₁ q₁) := by
    rw [← torDisc_eq_points]
    exact torRep_mem_torDisc O q₁
  obtain ⟨hpar, hcode⟩ := points_of_mem_torCodes O h₁ ha₁
  rw [higherRvDiscCode_eq_openDiscCode O (torRep_mem_torDisc O q₁)] at hcode
  have hp := congrArg (DiscCode.points O) hcode
  rw [openDiscCode_points, openDiscCode_points] at hp
  have hrad : torRadius O q₁ = torRadius O q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨z, hz⟩ := O.valuation_surjective (torRadius O q₁)
      have hmem : torRep O q₁ + z ∈ openDisc O (torRep O q₁) (torRadius O q) := by
        change O.valuation (torRep O q₁ + z - torRep O q₁) < torRadius O q
        rwa [add_sub_cancel_left, hz]
      rw [← hp] at hmem
      change O.valuation (torRep O q₁ + z - torRep O q₁) < torRadius O q₁ at hmem
      rw [add_sub_cancel_left, hz] at hmem
      exact lt_irrefl _ hmem
    · obtain ⟨z, hz⟩ := O.valuation_surjective (torRadius O q)
      have hmem : torRep O q₁ + z ∈ openDisc O (torRep O q₁) (torRadius O q₁) := by
        change O.valuation (torRep O q₁ + z - torRep O q₁) < torRadius O q₁
        rwa [add_sub_cancel_left, hz]
      rw [hp] at hmem
      change O.valuation (torRep O q₁ + z - torRep O q₁) < torRadius O q at hmem
      rw [add_sub_cancel_left, hz] at hmem
      exact lt_irrefl _ hmem
  have hparent : torParent O q₁ = torParent O q := by
    rw [torParent, hrad]
    exact closedDisc_change_center O hpar
  refine ⟨hrad, hparent, ?_⟩
  ext D
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hparent ▸ hx, ?_⟩
    apply DiscCode.points_injective O
    rw [openDiscCode_points, openDiscCode_points, hrad]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hparent.symm ▸ hx, ?_⟩
    apply DiscCode.points_injective O
    rw [openDiscCode_points, openDiscCode_points, hrad]

/-- Notation 2.34: if `γ > 0`, the members of `tor(⌜𝔞⌝)` are the fibers of
`rvγ` on the parent closed disc. -/
theorem torCodes_eq_higherRv_fibers (hlt : r < 1) (q : HigherRV O r hr hr₁) :
    torCodes O q = higherRvDiscCode O hr hr₁ '' (higherRv O r hr hr₁ '' torParent O q) := by
  have hvx {x : K} (hx : x ∈ torParent O q) : O.valuation x = O.valuation (torRep O q) := by
    have ha0 : 0 < O.valuation (torRep O q) :=
      pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr (torRep_ne_zero O q))
    have hsmall : torRadius O q < O.valuation (torRep O q) := by
      rw [torRadius]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlt ha0
    exact O.valuation.map_eq_of_sub_lt ((show O.valuation (x - torRep O q) ≤ torRadius O q
      from hx).trans_lt hsmall)
  have hx0 {x : K} (hx : x ∈ torParent O q) : x ≠ 0 := by
    intro h
    have := hvx hx
    rw [h, map_zero] at this
    exact (map_ne_zero O.valuation).mpr (torRep_ne_zero O q) this.symm
  have hcode {x : K} (hx : x ∈ torParent O q) :
      higherRvDiscCode O hr hr₁ (higherRv O r hr hr₁ x) =
        openDiscCode O x (torRadius O q) (torRadius_ne_zero O q) := by
    rw [higherRvDiscCode_higherRv O hr hr₁ (hx0 hx)]
    apply DiscCode.points_injective O
    rw [openDiscCode_points, openDiscCode_points, torRadius, hvx hx]
  ext D
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hcode hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hcode hx⟩

/-- Notation 2.34: for `γ = 0` the parent `a𝒪` keeps its central
maximal open subdisc `a𝔐`, coded by the open disc about zero. -/
theorem central_child_mem_torCodes (h₁ : r = 1) (q : HigherRV O r hr hr₁) :
    openDiscCode O 0 (torRadius O q) (torRadius_ne_zero O q) ∈ torCodes O q := by
  refine ⟨0, ?_, rfl⟩
  change O.valuation (0 - torRep O q) ≤ r * O.valuation (torRep O q)
  rw [zero_sub, O.valuation.map_neg]
  exact le_mul_of_one_le_left zero_le h₁.ge

/-- Notation 2.34: if `γ = 0` and `α = rad(𝔞)`, the smallest closed disc
containing `𝔞` is `𝒪_α`, the closed disc of radius `α` about zero. -/
theorem torParent_eq_closedDisc_zero (h₁ : r = 1) (q : HigherRV O r hr hr₁) :
    torParent O q = closedDisc O 0 (torRadius O q) := by
  obtain ⟨x, hx, hcode⟩ := central_child_mem_torCodes O h₁ q
  have h0 : (0 : K) ∈ torParent O q := by
    have hp := congrArg (DiscCode.points O) hcode
    rw [openDiscCode_points, openDiscCode_points] at hp
    have hmem : (0 : K) ∈ openDisc O x (torRadius O q) := by
      rw [← hp]
      exact mem_openDisc_center O (torRadius_ne_zero O q) 0
    rw [torParent, ← closedDisc_change_center O hx]
    exact openDisc_subset_closedDisc O hmem
  rw [torParent]
  exact (closedDisc_change_center O h0).symm

/-- If the valuation is nontrivial, the central child for `γ = 0` is
not a fiber of `rv`, so `tor(⌜𝔞⌝)` is not a set of RV-discs. -/
theorem central_child_not_mem_range (h₁ : r = 1) {m : K} (hm0 : m ≠ 0)
    (hm : O.valuation m < 1) (q : HigherRV O r hr hr₁) :
    openDiscCode O 0 (torRadius O q) (torRadius_ne_zero O q) ∉
      Set.range (higherRvDiscCode O hr hr₁) := by
  rintro ⟨p, hp⟩
  have hpts := congrArg (DiscCode.points O) hp
  rw [higherRvDiscCode_points, openDiscCode_points] at hpts
  have h0 : (0 : K) ∈ higherRv O r hr hr₁ ⁻¹' {p} := by
    rw [hpts]
    exact mem_openDisc_center O (torRadius_ne_zero O q) 0
  have hp0 : p = 0 := by
    have h : higherRv O r hr hr₁ 0 = p := h0
    rw [map_zero] at h
    exact h.symm
  have hma : m * torRep O q ∈ higherRv O r hr hr₁ ⁻¹' {p} := by
    rw [hpts]
    change O.valuation (m * torRep O q - 0) < torRadius O q
    rw [sub_zero, map_mul, torRadius]
    refine (mul_lt_mul_of_pos_right hm
      (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr (torRep_ne_zero O q)))).trans_le ?_
    exact (congrArg (fun z => z * O.valuation (torRep O q)) h₁.symm).le
  have h : higherRv O r hr hr₁ (m * torRep O q) = p := hma
  rw [hp0, higherRv_eq_zero_iff] at h
  exact mul_ne_zero hm0 (torRep_ne_zero O q) h

/-- The children of the closed disc of radius `rad(𝔞)` about a center,
presented as the quotient `DiscChildren`, map to their codes. -/
@[expose]
def childCode (c : K) {s : O.ValueGroup} (hs : s ≠ 0) : DiscChildren O c s hs → DiscCode O :=
  Quotient.lift (fun x : closedDisc O c s => openDiscCode O (x : K) s hs)
    (fun x y h => openDiscCode_change_center O hs
      ((openChildSetoid_fiber O c hs x y).mp (Quotient.sound h)))

theorem childCode_mk (c : K) {s : O.ValueGroup} (hs : s ≠ 0) (x : closedDisc O c s) :
    childCode O c hs ⟦x⟧ = openDiscCode O (x : K) s hs :=
  rfl

theorem childCode_injective (c : K) {s : O.ValueGroup} (hs : s ≠ 0) :
    Function.Injective (childCode O c hs) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      apply (openChildSetoid_fiber O c hs x y).mpr
      have hp := congrArg (DiscCode.points O) h
      rw [childCode_mk, childCode_mk, openDiscCode_points, openDiscCode_points] at hp
      rw [← hp]
      exact mem_openDisc_center O hs _

/-- `tor(⌜𝔞⌝)` is in bijection with the type `DiscChildren` of the parent
presented about any center `c ∈ 𝔞`. -/
theorem range_childCode {q : HigherRV O r hr hr₁} {c : K} (hc : c ∈ torDisc O q) :
    Set.range (childCode O c (torRadius_ne_zero O q)) = torCodes O q := by
  ext D
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x =>
      exact ⟨x, (torParent_eq_of_mem O hc).symm ▸ x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [torParent_eq_of_mem O hc] at hx
    exact ⟨⟦⟨x, hx⟩⟧, rfl⟩

/-- Remark 2.35: the canonical translation `aff_⌜𝔞⌝ : tor(⌜𝔞⌝) → tor(α)`.
A child goes to the index of its translate by `-c` in the closed disc of
radius `α` about zero; see `torTranslate_of_mem` for the independence of
the center `c ∈ 𝔞` and of the point of the child. Outside `tor(⌜𝔞⌝)` the
value is irrelevant. -/
@[expose]
def torTranslate (q : HigherRV O r hr hr₁) (D : DiscCode O) : RV0 O := by
  classical
  exact if h : (DiscCode.points O D).Nonempty then
    torShell O (torRadius O q) (h.some - torRep O q) else 0

/-- Remark 2.35: `aff_⌜𝔞⌝` is computed with any center `c ∈ 𝔞` and any point
`x` of the child, as the leading term of `x - c` on the outer shell and zero
on the central child. -/
theorem torTranslate_of_mem {q : HigherRV O r hr hr₁} {D : DiscCode O} (hD : D ∈ torCodes O q)
    {c x : K} (hc : c ∈ torDisc O q) (hx : x ∈ DiscCode.points O D) :
    torTranslate O q D = torShell O (torRadius O q) (x - c) := by
  classical
  have hα := torRadius_ne_zero O q
  have hne := points_nonempty_of_mem_torCodes O hD
  simp only [torTranslate, hne, ↓reduceDIte]
  obtain ⟨hxpar, hDx⟩ := points_of_mem_torCodes O hD hx
  have hmem := hne.some_mem
  generalize hne.some = y at hmem ⊢
  have hy : y ∈ openDisc O x (torRadius O q) := by
    rw [hDx, openDiscCode_points] at hmem
    exact hmem
  change O.valuation (y - x) < torRadius O q at hy
  have hca : O.valuation (c - torRep O q) < torRadius O q :=
    (mem_torDisc_iff_of_mem O (torRep_mem_torDisc O q)).mp hc
  have hxa : O.valuation (x - torRep O q) ≤ torRadius O q := hxpar
  have hxc : O.valuation (x - c) ≤ torRadius O q := by
    rw [torParent_eq_of_mem O hc] at hxpar
    exact hxpar
  have hya : O.valuation (y - torRep O q) ≤ torRadius O q := by
    rw [← sub_add_sub_cancel y x (torRep O q)]
    exact (O.valuation.map_add _ _).trans (max_le hy.le hxa)
  apply (torShell_eq_iff O hα hya hxc).mpr
  rw [show y - torRep O q - (x - c) = (y - x) + (c - torRep O q) by ring]
  exact (O.valuation.map_add _ _).trans_lt (max_lt hy hca)

theorem torTranslate_openDiscCode {q : HigherRV O r hr hr₁} {c x : K} (hc : c ∈ torDisc O q)
    (hx : x ∈ torParent O q) :
    torTranslate O q (openDiscCode O x (torRadius O q) (torRadius_ne_zero O q)) =
      torShell O (torRadius O q) (x - c) :=
  torTranslate_of_mem O (openDiscCode_mem_torCodes O hx) hc
    (mem_openDisc_center O (torRadius_ne_zero O q) x)

/-- `aff_⌜𝔞⌝` sends `⌜𝔞⌝` to zero. -/
theorem torTranslate_self (q : HigherRV O r hr hr₁) :
    torTranslate O q (higherRvDiscCode O hr hr₁ q) = 0 := by
  have h := torRep_mem_torDisc O q
  rw [torTranslate_of_mem O (higherRvDiscCode_mem_torCodes O q) h
    (by rw [← torDisc_eq_points]; exact h), sub_self]
  exact torShell_of_lt O (by rw [map_zero]; exact pos_iff_ne_zero.mpr (torRadius_ne_zero O q))

/-- For `γ = 0`, `aff_⌜𝔞⌝` sends the central child `a𝔐` to the
leading term of `-c` for any `c ∈ 𝔞` (and `⌜𝔞⌝` itself to zero). -/
theorem torTranslate_central_child (h₁ : r = 1) {q : HigherRV O r hr hr₁} {c : K}
    (hc : c ∈ torDisc O q) :
    torTranslate O q (openDiscCode O 0 (torRadius O q) (torRadius_ne_zero O q)) = rv O (-c) := by
  have h0 : (0 : K) ∈ torParent O q := by
    rw [torParent_eq_closedDisc_zero O h₁ q]
    exact mem_closedDisc_center O _ 0
  rw [torTranslate_openDiscCode O hc h0, zero_sub]
  refine torShell_of_not_lt O (not_lt.mpr (le_of_eq ?_))
  rw [O.valuation.map_neg, torRadius_eq_of_mem O hc, h₁, one_mul]

theorem torTranslate_mapsTo (q : HigherRV O r hr hr₁) :
    Set.MapsTo (torTranslate O q) (torCodes O q) (torValue O (torRadius O q)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [torTranslate_openDiscCode O (torRep_mem_torDisc O q) hx]
  exact torShell_mem O hx

theorem torTranslate_injOn (q : HigherRV O r hr hr₁) :
    Set.InjOn (torTranslate O q) (torCodes O q) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [torTranslate_openDiscCode O (torRep_mem_torDisc O q) hx,
    torTranslate_openDiscCode O (torRep_mem_torDisc O q) hy,
    torShell_eq_iff O (torRadius_ne_zero O q) hx hy, sub_sub_sub_cancel_right] at h
  exact openDiscCode_change_center O _ h

theorem torTranslate_surjOn (q : HigherRV O r hr hr₁) :
    Set.SurjOn (torTranslate O q) (torCodes O q) (torValue O (torRadius O q)) := by
  rintro w (rfl | hw)
  · exact ⟨_, higherRvDiscCode_mem_torCodes O q, torTranslate_self O q⟩
  · obtain ⟨z, rfl⟩ := rv_surjective O w
    have hz : O.valuation z = torRadius O q := by rwa [unsignedValue_rv] at hw
    have hmem : torRep O q + z ∈ torParent O q := by
      change O.valuation (torRep O q + z - torRep O q) ≤ torRadius O q
      rw [add_sub_cancel_left, hz]
    refine ⟨_, openDiscCode_mem_torCodes O hmem, ?_⟩
    rw [torTranslate_openDiscCode O (torRep_mem_torDisc O q) hmem, add_sub_cancel_left,
      torShell_of_not_lt O (by rw [hz]; exact lt_irrefl _)]

/-- Remark 2.35: `aff_⌜𝔞⌝` is a bijection `tor(⌜𝔞⌝) → tor(α)`. -/
theorem torTranslate_bijOn (q : HigherRV O r hr hr₁) :
    Set.BijOn (torTranslate O q) (torCodes O q) (torValue O (torRadius O q)) :=
  ⟨torTranslate_mapsTo O q, torTranslate_injOn O q, torTranslate_surjOn O q⟩

theorem torTranslate_eq_zero_iff {q : HigherRV O r hr hr₁} {D : DiscCode O}
    (hD : D ∈ torCodes O q) : torTranslate O q D = 0 ↔ D = higherRvDiscCode O hr hr₁ q := by
  constructor
  · intro h
    exact torTranslate_injOn O q hD (higherRvDiscCode_mem_torCodes O q)
      (h.trans (torTranslate_self O q).symm)
  · rintro rfl
    exact torTranslate_self O q

/-- Changing the distinguished child: the classes of the children of the
same closed disc give the same torsor, and their translations agree on
`⌜𝔞₁⌝` exactly when the classes agree. -/
theorem torTranslate_child_eq_zero_iff {q q₁ : HigherRV O r hr hr₁}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q) :
    torTranslate O q (higherRvDiscCode O hr hr₁ q₁) = 0 ↔ q₁ = q := by
  rw [torTranslate_eq_zero_iff O h₁]
  constructor
  · intro h
    exact WithZero.coe_injective (higherRvDiscCode_injective O hr hr₁ h)
  · rintro rfl
    rfl

end Torsor

section Order

variable [LinearOrder K] [IsStrictOrderedRing K] {r : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1}

/-- The order of VF on discs: every point of `D` is below every point of `E`. -/
@[expose]
def DiscCode.Below (D E : DiscCode O) : Prop :=
  ∀ x ∈ DiscCode.points O D, ∀ y ∈ DiscCode.points O E, x < y

/-- Notation 2.34: the embedding `RVγ ∪ {0} → DC` is order preserving for
the order of VF on disjoint discs. -/
theorem higherRvDiscCode_lt_iff_below (hO : IsOrderConvex O) {q q' : HigherRV0 O r hr hr₁} :
    letI := higherRvLinearOrder O hr hr₁ hO
    q < q' ↔ DiscCode.Below O (higherRvDiscCode O hr hr₁ q) (higherRvDiscCode O hr hr₁ q') :=
  higherRvDiscCode_lt_iff O hr hr₁ hO

/-- `tor^×(⌜𝔞⌝) = tor(⌜𝔞⌝) ∖ ⌜𝔞⌝`. -/
@[expose]
def torCodesUnits (q : HigherRV O r hr hr₁) : Set (DiscCode O) :=
  torCodes O q \ {higherRvDiscCode O hr hr₁ q}

/-- `tor^+(⌜𝔞⌝)`: the children above `𝔞`. -/
@[expose]
def torCodesPos (q : HigherRV O r hr hr₁) : Set (DiscCode O) :=
  {D | D ∈ torCodes O q ∧ DiscCode.Below O (higherRvDiscCode O hr hr₁ q) D}

/-- `tor^-(⌜𝔞⌝)`: the children below `𝔞`. -/
@[expose]
def torCodesNeg (q : HigherRV O r hr hr₁) : Set (DiscCode O) :=
  {D | D ∈ torCodes O q ∧ DiscCode.Below O D (higherRvDiscCode O hr hr₁ q)}

/-- Distinct children of a closed disc are ordered as their points. -/
theorem below_openDiscCode_iff (hO : IsOrderConvex O) {s : O.ValueGroup} (hs : s ≠ 0) (x y : K) :
    DiscCode.Below O (openDiscCode O x s hs) (openDiscCode O y s hs) ↔
      x < y ∧ ¬O.valuation (x - y) < s := by
  have conn (c : K) : Set.OrdConnected (openDisc O c s) :=
    valuativeDisc_ordConnected O hO c (Set.Iio s) (fun {_ _} hab hb => lt_of_le_of_lt hab hb)
  constructor
  · intro h
    have hxy := h x (mem_openDisc_center O hs x) y (mem_openDisc_center O hs y)
    refine ⟨hxy, fun hv => lt_irrefl y (h y ?_ y (mem_openDisc_center O hs y))⟩
    rw [openDiscCode_points]
    change O.valuation (y - x) < s
    rwa [← neg_sub, O.valuation.map_neg]
  · rintro ⟨hxy, hv⟩ x' hx' y' hy'
    rw [openDiscCode_points] at hx' hy'
    by_contra hle'
    have hle : y' ≤ x' := not_lt.mp hle'
    rcases le_or_gt y' x with h | h
    · have hmem : x ∈ openDisc O y s :=
        (conn y).out hy' (mem_openDisc_center O hs y) ⟨h, hxy.le⟩
      exact hv hmem
    · have hmem : y' ∈ openDisc O x s :=
        (conn x).out (mem_openDisc_center O hs x) hx' ⟨h.le, hle⟩
      apply hv
      change O.valuation (y' - x) < s at hmem
      change O.valuation (y' - y) < s at hy'
      rw [show x - y = (y' - y) - (y' - x) by ring]
      exact (O.valuation.map_sub _ _).trans_lt (max_lt hy' hmem)

private theorem abs_lt_abs_of_valuation_lt (hO : IsOrderConvex O) {z w : K}
    (h : O.valuation z < O.valuation w) : |z| < |w| := by
  refine lt_of_not_ge fun hle => ?_
  exact (valuation_le_of_abs_le_abs O hO hle).not_gt h

set_option linter.style.haveILetI false in
/-- The index map on the closed disc of radius `α` about zero is ordered
as the field on distinct children. -/
theorem torShell_lt_iff (hO : IsOrderConvex O) {α : O.ValueGroup} (hα : α ≠ 0) {z w : K}
    (hz : O.valuation z ≤ α) (hw : O.valuation w ≤ α) :
    letI := rvLinearOrder O hO
    torShell O α z < torShell O α w ↔ z < w ∧ ¬O.valuation (z - w) < α := by
  letI := rvLinearOrder O hO
  by_cases hz' : O.valuation z < α <;> by_cases hw' : O.valuation w < α
  · rw [torShell_of_lt O hz', torShell_of_lt O hw']
    exact iff_of_false (lt_irrefl _) (fun h => h.2 ((O.valuation.map_sub z w).trans_lt
      (max_lt hz' hw')))
  · have hwα : O.valuation w = α := le_antisymm hw (not_lt.mp hw')
    have hlt : O.valuation z < O.valuation w := hwα ▸ hz'
    have habs := abs_lt_abs_of_valuation_lt O hO hlt
    have hsub : O.valuation (z - w) = α := by
      rw [← hwα, ← O.valuation.map_neg, neg_sub]
      exact O.valuation.map_sub_eq_of_lt_left hlt
    rw [torShell_of_lt O hz', torShell_of_not_lt O hw', zero_lt_rv_iff O hO, hsub]
    simp only [lt_irrefl, not_false_eq_true, and_true]
    constructor
    · intro hpos
      calc z ≤ |z| := le_abs_self z
        _ < |w| := habs
        _ = w := abs_of_pos hpos
    · intro hzw
      by_contra hneg'
      have hneg : w ≤ 0 := not_lt.mp hneg'
      have : w < z := by
        calc w = -|w| := by rw [abs_of_nonpos hneg, neg_neg]
          _ < -|z| := neg_lt_neg habs
          _ ≤ z := neg_abs_le z
      exact lt_asymm hzw this
  · have hzα : O.valuation z = α := le_antisymm hz (not_lt.mp hz')
    have hlt : O.valuation w < O.valuation z := hzα ▸ hw'
    have habs := abs_lt_abs_of_valuation_lt O hO hlt
    have hsub : O.valuation (z - w) = α := by
      rw [← hzα]
      exact O.valuation.map_sub_eq_of_lt_left hlt
    rw [torShell_of_not_lt O hz', torShell_of_lt O hw', rv_lt_zero_iff O hO, hsub]
    simp only [lt_irrefl, not_false_eq_true, and_true]
    constructor
    · intro hneg
      calc z = -|z| := by rw [abs_of_neg hneg, neg_neg]
        _ < -|w| := neg_lt_neg habs
        _ ≤ w := neg_abs_le w
    · intro hzw
      by_contra hpos'
      have hpos : 0 ≤ z := not_lt.mp hpos'
      have : w < z := by
        calc w ≤ |w| := le_abs_self w
          _ < |z| := habs
          _ = z := abs_of_nonneg hpos
      exact lt_asymm hzw this
  · have hwα : O.valuation w = α := le_antisymm hw (not_lt.mp hw')
    rw [torShell_of_not_lt O hz', torShell_of_not_lt O hw', rv_lt_rv_iff O hO,
      ne_eq, rv_eq_rv_iff_valuation O (ne_zero_of_valuation_eq O hα hwα), hwα]

/-- Remark 2.35: `aff_⌜𝔞⌝` is order preserving, for the order of the
children as in VF and the order of RV₀. -/
theorem torTranslate_lt_iff (hO : IsOrderConvex O) {q : HigherRV O r hr hr₁} {D E : DiscCode O}
    (hD : D ∈ torCodes O q) (hE : E ∈ torCodes O q) :
    letI := rvLinearOrder O hO
    DiscCode.Below O D E ↔ torTranslate O q D < torTranslate O q E := by
  obtain ⟨x, hx, rfl⟩ := hD
  obtain ⟨y, hy, rfl⟩ := hE
  rw [torTranslate_openDiscCode O (torRep_mem_torDisc O q) hx,
    torTranslate_openDiscCode O (torRep_mem_torDisc O q) hy,
    torShell_lt_iff O hO (torRadius_ne_zero O q) hx hy, below_openDiscCode_iff O hO,
    sub_sub_sub_cancel_right, sub_lt_sub_iff_right]

set_option linter.style.haveILetI false in
/-- The children of a closed disc are linearly ordered as in VF. -/
theorem torCodes_trichotomy (hO : IsOrderConvex O) {q : HigherRV O r hr hr₁} {D E : DiscCode O}
    (hD : D ∈ torCodes O q) (hE : E ∈ torCodes O q) :
    DiscCode.Below O D E ∨ D = E ∨ DiscCode.Below O E D := by
  letI := rvLinearOrder O hO
  rcases lt_trichotomy (torTranslate O q D) (torTranslate O q E) with h | h | h
  · exact Or.inl ((torTranslate_lt_iff O hO hD hE).mpr h)
  · exact Or.inr (Or.inl (torTranslate_injOn O q hD hE h))
  · exact Or.inr (Or.inr ((torTranslate_lt_iff O hO hE hD).mpr h))

theorem mem_torCodesPos_iff (hO : IsOrderConvex O) {q : HigherRV O r hr hr₁} {D : DiscCode O}
    (hD : D ∈ torCodes O q) :
    letI := rvLinearOrder O hO
    D ∈ torCodesPos O q ↔ 0 < torTranslate O q D := by
  rw [← torTranslate_self O q]
  exact (and_iff_right hD).trans (torTranslate_lt_iff O hO (higherRvDiscCode_mem_torCodes O q) hD)

theorem mem_torCodesNeg_iff (hO : IsOrderConvex O) {q : HigherRV O r hr hr₁} {D : DiscCode O}
    (hD : D ∈ torCodes O q) :
    letI := rvLinearOrder O hO
    D ∈ torCodesNeg O q ↔ torTranslate O q D < 0 := by
  rw [← torTranslate_self O q]
  exact (and_iff_right hD).trans (torTranslate_lt_iff O hO hD (higherRvDiscCode_mem_torCodes O q))

set_option linter.style.haveILetI false in
/-- `tor(⌜𝔞⌝)` is the disjoint union of `tor^-(⌜𝔞⌝)`, `⌜𝔞⌝` and `tor^+(⌜𝔞⌝)`. -/
theorem torCodes_eq_neg_union_pos (hO : IsOrderConvex O) (q : HigherRV O r hr hr₁) :
    torCodes O q = torCodesNeg O q ∪ {higherRvDiscCode O hr hr₁ q} ∪ torCodesPos O q ∧
      torCodesUnits O q = torCodesNeg O q ∪ torCodesPos O q := by
  letI := rvLinearOrder O hO
  have key (D : DiscCode O) (hD : D ∈ torCodes O q) :
      D ∈ torCodesNeg O q ∨ D = higherRvDiscCode O hr hr₁ q ∨ D ∈ torCodesPos O q := by
    rw [mem_torCodesNeg_iff O hO hD, mem_torCodesPos_iff O hO hD, ← torTranslate_eq_zero_iff O hD]
    rcases lt_trichotomy (torTranslate O q D) 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have neg_ne {D : DiscCode O} (hD : D ∈ torCodesNeg O q) : D ≠ higherRvDiscCode O hr hr₁ q := by
    intro h
    have := (mem_torCodesNeg_iff O hO hD.1).mp hD
    rw [(torTranslate_eq_zero_iff O hD.1).mpr h] at this
    exact lt_irrefl _ this
  have pos_ne {D : DiscCode O} (hD : D ∈ torCodesPos O q) : D ≠ higherRvDiscCode O hr hr₁ q := by
    intro h
    have := (mem_torCodesPos_iff O hO hD.1).mp hD
    rw [(torTranslate_eq_zero_iff O hD.1).mpr h] at this
    exact lt_irrefl _ this
  constructor
  · ext D
    constructor
    · intro hD
      rcases key D hD with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact h.1
      · rw [Set.mem_singleton_iff.mp h]
        exact higherRvDiscCode_mem_torCodes O q
      · exact h.1
  · ext D
    constructor
    · rintro ⟨hD, hne⟩
      rcases key D hD with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨h.1, neg_ne h⟩
      · exact ⟨h.1, pos_ne h⟩

end Order

section Chart

variable {r : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1}

/-- Remark 2.35: the residue chart `aff_{⌜𝔞⌝,t} : tor(⌜𝔞⌝) → K`, the
multiplicative translation of `aff_⌜𝔞⌝` by `t ∈ tor^×(α)`. -/
@[expose]
def torChartK (q : HigherRV O r hr hr₁) (t : RV0 O) (D : DiscCode O) : Residue O :=
  rvResidue O (torTranslate O q D / t)

theorem totalResidue_eq_zero_of_valuation_lt_one {u : K} (hu : O.valuation u < 1) :
    totalResidue O u = 0 := by
  have hmem : u ∈ O := (O.valuation_le_one_iff u).mp hu.le
  rw [totalResidue_of_mem O hmem, ← map_zero (IsLocalRing.residue O)]
  apply (residue_eq_iff_valuation_sub_lt_one O _ _).mpr
  change O.valuation (u - 0) < 1
  rwa [sub_zero]

theorem totalResidue_sub {u w : K} (hu : u ∈ O) (hw : w ∈ O) :
    totalResidue O (u - w) = totalResidue O u - totalResidue O w := by
  rw [totalResidue_of_mem O hu, totalResidue_of_mem O hw,
    totalResidue_of_mem O (O.sub_mem hu hw), ← map_sub]
  rfl

/-- On the closed disc of radius `v(d)` about zero, the index divided by
`rv(d)` is the residue of the quotient by `d`. -/
theorem rvResidue_torShell_div {α : O.ValueGroup} {d z : K} (hd : O.valuation d = α) :
    rvResidue O (torShell O α z / rv O d) = totalResidue O (z / d) := by
  by_cases h : O.valuation z < α
  · rw [torShell_of_lt O h, zero_div (G₀ := RV0 O), ← residueRV_zero O, rvResidue_residueRV]
    refine (totalResidue_eq_zero_of_valuation_lt_one O ?_).symm
    have hα : 0 < α := lt_of_le_of_lt zero_le h
    rw [map_div₀, hd, div_lt_one₀ hα]
    exact h
  · rw [torShell_of_not_lt O h, ← map_div₀ (G₀ := K) (G₀' := RV0 O) (rv O) z d, rvResidue_rv]

/-- The chart `aff_{⌜𝔞⌝,rv(d)}` is computed with any center `c ∈ 𝔞` and any
point `x` of the child as the residue of `(x - c)/d`. -/
theorem torChartK_of_mem {q : HigherRV O r hr hr₁} {D : DiscCode O} (hD : D ∈ torCodes O q)
    {c d x : K} (hc : c ∈ torDisc O q) (hd : O.valuation d = torRadius O q)
    (hx : x ∈ DiscCode.points O D) :
    torChartK O q (rv O d) D = totalResidue O ((x - c) / d) := by
  rw [torChartK, torTranslate_of_mem O hD hc hx]
  exact rvResidue_torShell_div O hd

/-- Remark 2.35: the chart `aff_{⌜𝔞⌝,t}` is the residue chart
`discChildrenChart` of the parent presented about any center `c ∈ 𝔞`, for
any `d` with `rv(d) = t`. -/
theorem torChartK_eq_discChildrenChart {q : HigherRV O r hr hr₁} {c d : K} (hc : c ∈ torDisc O q)
    (hd : O.valuation d = torRadius O q) (x : closedDisc O c (torRadius O q)) :
    torChartK O q (rv O d) (childCode O c (torRadius_ne_zero O q) ⟦x⟧) =
      discChildrenChart O c d (torRadius_ne_zero O q) hd ⟦x⟧ := by
  have hD : childCode O c (torRadius_ne_zero O q) ⟦x⟧ ∈ torCodes O q := by
    rw [← range_childCode O hc]
    exact ⟨_, rfl⟩
  rw [torChartK_of_mem O hD hc hd (x := (x : K))
    (by rw [childCode_mk, openDiscCode_points]; exact mem_openDisc_center O (torRadius_ne_zero O q) _)]
  have hmem : ((x : K) - c) / d ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, hd,
      div_le_one₀ (pos_iff_ne_zero.mpr (torRadius_ne_zero O q))]
    exact x.property
  rw [totalResidue_of_mem O hmem]
  rfl

/-- Remark 2.35: for `t ∈ tor^×(α)`, `aff_{⌜𝔞⌝,t}` is a bijection
`tor(⌜𝔞⌝) → K`. -/
theorem torChartK_bijOn {q : HigherRV O r hr hr₁} {t : RV0 O}
    (ht : t ∈ torValueUnits O (torRadius O q)) :
    Set.BijOn (torChartK O q t) (torCodes O q) Set.univ := by
  have hg : Set.BijOn (fun w : RV0 O => rvResidue O (w / t)) (torValue O (torRadius O q))
      Set.univ := by
    refine ⟨fun _ _ => Set.mem_univ _, fun w hw w' hw' h => ?_, fun ρ _ => ?_⟩
    · have e := congrArg (residueRV O) h
      simp only at e
      rw [residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV_of_torValue O ht hw),
        residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV_of_torValue O ht hw')] at e
      exact (div_left_inj' (G₀ := RV0 O) ht.1).mp e
    · refine ⟨t * residueRV O ρ, ?_, ?_⟩
      · by_cases hρ : ρ = 0
        · left
          rw [hρ, residueRV_zero, mul_zero (M₀ := RV0 O)]
        · right
          rw [map_mul, unsignedValue_residueRV_of_ne_zero O hρ, mul_one, ht.2]
      · have h0 := ht.1
        simp only
        rw [show t * residueRV O ρ / t = residueRV O ρ by field_simp, rvResidue_residueRV]
  exact hg.comp (torTranslate_bijOn O q)

/-- Changing `t` to `t'` in `tor^×(α)` multiplies the chart by the nonzero
residue of `t/t'`. -/
theorem torChartK_change {q : HigherRV O r hr hr₁} {t t' : RV0 O}
    (ht : t ∈ torValueUnits O (torRadius O q)) (ht' : t' ∈ torValueUnits O (torRadius O q))
    {D : DiscCode O} (hD : D ∈ torCodes O q) :
    torChartK O q t' D = rvResidue O (t / t') * torChartK O q t D := by
  have hw := torTranslate_mapsTo O q hD
  apply residueRV_injective O
  rw [torChartK, torChartK, residueRV_mul,
    residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV_of_torValue O ht' hw),
    residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV_of_torValue O ht hw),
    residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV_of_torValue O ht'
      (torValueUnits_subset O _ ht))]
  have h₁ := ht.1
  have h₂ := ht'.1
  field_simp

theorem rvResidue_div_ne_zero {α : O.ValueGroup} {t t' : RV0 O} (ht : t ∈ torValueUnits O α)
    (ht' : t' ∈ torValueUnits O α) : rvResidue O (t / t') ≠ 0 := by
  intro h
  have e := residueRV_rvResidue_of_mem_range O
    (div_mem_range_residueRV_of_torValue O ht' (torValueUnits_subset O _ ht))
  rw [h, residueRV_zero] at e
  exact div_ne_zero (G₀ := RV0 O) ht.1 ht'.1 e.symm

theorem residueRV_rvResidue_div {α : O.ValueGroup} {t t' : RV0 O} (ht : t ∈ torValueUnits O α)
    (ht' : t' ∈ torValueUnits O α) : residueRV O (rvResidue O (t / t')) = t / t' :=
  residueRV_rvResidue_of_mem_range O
    (div_mem_range_residueRV_of_torValue O ht' (torValueUnits_subset O _ ht))

/-- Changing the distinguished child `𝔞` to another child `𝔞₁` of the
same closed disc translates the chart by the coordinate of `⌜𝔞₁⌝`. -/
theorem torChartK_change_child {q q₁ : HigherRV O r hr hr₁}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q) {t : RV0 O}
    (ht : t ∈ torValueUnits O (torRadius O q)) {D : DiscCode O} (hD : D ∈ torCodes O q) :
    torChartK O q₁ t D = torChartK O q t D - torChartK O q t (higherRvDiscCode O hr hr₁ q₁) := by
  obtain ⟨hrad, hpar, hcodes⟩ := torCodes_eq_of_mem O h₁
  obtain ⟨d, rfl, hd⟩ := exists_rv_eq_of_mem_torValueUnits O ht
  obtain ⟨x, hx⟩ := points_nonempty_of_mem_torCodes O hD
  have hc := torRep_mem_torDisc O q
  have hc₁ := torRep_mem_torDisc O q₁
  have hc₁' : torRep O q₁ ∈ DiscCode.points O (higherRvDiscCode O hr hr₁ q₁) := by
    rw [← torDisc_eq_points]
    exact hc₁
  rw [torChartK_of_mem O (hcodes ▸ hD) hc₁ (hd.trans hrad.symm) hx,
    torChartK_of_mem O hD hc hd hx, torChartK_of_mem O h₁ hc hd hc₁']
  have hα : 0 < torRadius O q := pos_iff_ne_zero.mpr (torRadius_ne_zero O q)
  have mem {y : K} (hy : y ∈ torParent O q) : (y - torRep O q) / d ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, hd, div_le_one₀ hα]
    exact hy
  have hxpar := (points_of_mem_torCodes O hD hx).1
  have hc₁par : torRep O q₁ ∈ torParent O q := hpar ▸ torDisc_subset_torParent O q₁ hc₁
  rw [← totalResidue_sub O (mem hxpar) (mem hc₁par)]
  congr 1
  have hd0 : d ≠ 0 := ne_zero_of_valuation_eq O (torRadius_ne_zero O q) hd
  field_simp
  ring

end Chart

section Definability

universe u v a

variable {L : Language.{u, v}} [L.Structure K] {r : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1}

private def fvSub {α : Type a} (F : FieldTerms (convexLanguage L))
    (x y : (convexLanguage L).Term α) : (convexLanguage L).Term α :=
  F.sub.subst (Fin.cases x (fun _ => y))

private def fvMul {α : Type a} (F : FieldTerms (convexLanguage L))
    (x y : (convexLanguage L).Term α) : (convexLanguage L).Term α :=
  F.mul.subst (Fin.cases x (fun _ => y))

private def fvZero {α : Type a} (F : FieldTerms (convexLanguage L)) : (convexLanguage L).Term α :=
  F.zero.relabel Empty.elim

set_option linter.style.haveILetI false in
private theorem realize_fvSub {α : Type a} {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (x y : (convexLanguage L).Term α) (w : α → K) :
    letI := convexStructure O L
    (fvSub F x y).realize w = x.realize w - y.realize w := by
  letI := convexStructure O L
  rw [fvSub, Term.realize_subst, hF.sub]
  rfl

set_option linter.style.haveILetI false in
private theorem realize_fvMul {α : Type a} {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (x y : (convexLanguage L).Term α) (w : α → K) :
    letI := convexStructure O L
    (fvMul F x y).realize w = x.realize w * y.realize w := by
  letI := convexStructure O L
  rw [fvMul, Term.realize_subst, hF.mul]
  rfl

set_option linter.style.haveILetI false in
private theorem realize_fvZero {α : Type a} {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F) (w : α → K) :
    letI := convexStructure O L
    (fvZero F).realize w = 0 := by
  letI := convexStructure O L
  rw [fvZero, Term.realize_relabel]
  exact Subsingleton.elim (w ∘ Empty.elim) (Empty.elim : Empty → K) ▸ hF.zero

/-- An `L_convex` formula in the variables `(x, y, c, d)` defining, over a
center `c ∈ 𝔞` and a `d` with `v(d) = rad(𝔞)`, the pullback to `VF²` of the
graph of `aff_⌜𝔞⌝`: `x` lies in the parent and `rv(y) = aff_⌜𝔞⌝(child of x)`. -/
noncomputable def torTranslateGraphFormula (F : FieldTerms (convexLanguage L)) :
    (convexLanguage L).Formula (Fin 4) :=
  discMemberFormula F true (.var 0) (.var 2) (.var 3) ⊓
    ((discMemberFormula F false (.var 0) (.var 2) (.var 3) ⊓ (Term.var 1).equal (fvZero F)) ⊔
      ((discMemberFormula F false (.var 0) (.var 2) (.var 3)).not ⊓
        rvEqualFormula F (.var 1) (fvSub F (.var 0) (.var 2))))

set_option linter.style.haveILetI false in
/-- Remark 2.35, definability of `aff_⌜𝔞⌝`: over any center `c ∈ 𝔞` and any
`d` with `v(d) = rad(𝔞)` the formula defines the graph of `aff_⌜𝔞⌝`. -/
theorem realize_torTranslateGraphFormula {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {q : HigherRV O r hr hr₁} {c d : K} (hc : c ∈ torDisc O q) (hd : O.valuation d = torRadius O q)
    (x y : K) :
    letI := convexStructure O L
    (torTranslateGraphFormula F).Realize ![x, y, c, d] ↔
      x ∈ torParent O q ∧
        rv O y = torTranslate O q (openDiscCode O x (torRadius O q) (torRadius_ne_zero O q)) := by
  letI := convexStructure O L
  have e0 : (![x, y, c, d] : Fin 4 → K) 0 = x := rfl
  have e1 : (![x, y, c, d] : Fin 4 → K) 1 = y := rfl
  have e2 : (![x, y, c, d] : Fin 4 → K) 2 = c := rfl
  have e3 : (![x, y, c, d] : Fin 4 → K) 3 = d := rfl
  simp only [torTranslateGraphFormula, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_equal, realize_discMemberFormula O hF,
    realize_rvEqualFormula O hF, realize_fvSub O hF, realize_fvZero O hF, Term.realize_var,
    e0, e1, e2, e3, ↓reduceIte, Bool.false_eq_true, hd]
  rw [← torParent_eq_of_mem O hc]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [torTranslate_openDiscCode O hc hx]
    rcases h with ⟨hopen, rfl⟩ | ⟨hopen, hrv⟩
    · rw [map_zero, torShell_of_lt O hopen]
    · rw [torShell_of_not_lt O hopen, hrv]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [torTranslate_openDiscCode O hc hx] at h
    by_cases hopen : x ∈ openDisc O c (torRadius O q)
    · rw [torShell_of_lt O hopen, rv_eq_zero_iff] at h
      exact Or.inl ⟨hopen, h⟩
    · rw [torShell_of_not_lt O hopen] at h
      exact Or.inr ⟨hopen, h⟩

set_option linter.style.haveILetI false in
/-- The set defined by the graph formula does not depend on the center
`c ∈ 𝔞` nor on `d` with `v(d) = rad(𝔞)`: the graph of `aff_⌜𝔞⌝` is
definable over `⌜𝔞⌝`. -/
theorem torTranslateGraphFormula_invariant {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {q : HigherRV O r hr hr₁} {c c' d d' : K} (hc : c ∈ torDisc O q) (hc' : c' ∈ torDisc O q)
    (hd : O.valuation d = torRadius O q) (hd' : O.valuation d' = torRadius O q) (x y : K) :
    letI := convexStructure O L
    (torTranslateGraphFormula F).Realize ![x, y, c, d] ↔
      (torTranslateGraphFormula F).Realize ![x, y, c', d'] := by
  rw [realize_torTranslateGraphFormula O hF hc hd, realize_torTranslateGraphFormula O hF hc' hd']

/-- An `L_convex` formula in `(x, y, c, d)` defining, over `c ∈ 𝔞` and `d`,
the pullback of the graph of `aff_{⌜𝔞⌝,rv(d)}`: `y ∈ 𝒪` and
`v(x - y d - c) < v(d)`. -/
noncomputable def torChartGraphFormula (F : FieldTerms (convexLanguage L)) :
    (convexLanguage L).Formula (Fin 4) :=
  valuationRingFormula (.var 1) ⊓
    discMemberFormula F false (fvSub F (.var 0) (fvMul F (.var 1) (.var 3))) (.var 2) (.var 3)

set_option linter.style.haveILetI false in
/-- Remark 2.35, definability of `aff_{⌜𝔞⌝,t}` over `(c, d)` with
`c ∈ 𝔞` and `rv(d) = t`: the formula holds exactly when `x` is in the parent,
`y ∈ 𝒪`, and the residue of `y` is the chart value of the child of `x`. -/
theorem realize_torChartGraphFormula {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {q : HigherRV O r hr hr₁} {c d : K} (hc : c ∈ torDisc O q) (hd : O.valuation d = torRadius O q)
    (x y : K) :
    letI := convexStructure O L
    (torChartGraphFormula F).Realize ![x, y, c, d] ↔
      x ∈ torParent O q ∧ y ∈ O ∧
        totalResidue O y =
          torChartK O q (rv O d) (openDiscCode O x (torRadius O q) (torRadius_ne_zero O q)) := by
  letI := convexStructure O L
  have e0 : (![x, y, c, d] : Fin 4 → K) 0 = x := rfl
  have e1 : (![x, y, c, d] : Fin 4 → K) 1 = y := rfl
  have e2 : (![x, y, c, d] : Fin 4 → K) 2 = c := rfl
  have e3 : (![x, y, c, d] : Fin 4 → K) 3 = d := rfl
  simp only [torChartGraphFormula, Formula.realize_inf, realize_valuationRingFormula,
    realize_discMemberFormula O hF, realize_fvSub O hF, realize_fvMul O hF, Term.realize_var,
    e0, e1, e2, e3, ↓reduceIte, Bool.false_eq_true, hd]
  have hα : 0 < torRadius O q := pos_iff_ne_zero.mpr (torRadius_ne_zero O q)
  have hd0 : d ≠ 0 := ne_zero_of_valuation_eq O (torRadius_ne_zero O q) hd
  have hdpos : 0 < O.valuation d := hd ▸ hα
  have key (hx : x ∈ torParent O q) :
      torChartK O q (rv O d) (openDiscCode O x (torRadius O q) (torRadius_ne_zero O q)) =
        totalResidue O ((x - c) / d) :=
    torChartK_of_mem O (openDiscCode_mem_torCodes O hx) hc hd
      (mem_openDisc_center O (torRadius_ne_zero O q) x)
  have hquot : (x - c) / d - y = (x - y * d - c) / d := by
    field_simp
    ring
  constructor
  · rintro ⟨hy, hopen⟩
    change O.valuation (x - y * d - c) < torRadius O q at hopen
    have hyv : O.valuation y ≤ 1 := (O.valuation_le_one_iff y).mpr hy
    have hx : x ∈ torParent O q := by
      rw [torParent_eq_of_mem O hc]
      change O.valuation (x - c) ≤ torRadius O q
      rw [show x - c = (x - y * d - c) + y * d by ring]
      refine (O.valuation.map_add _ _).trans (max_le hopen.le ?_)
      rw [map_mul, hd]
      exact mul_le_of_le_one_left zero_le hyv
    refine ⟨hx, hy, ?_⟩
    rw [key hx]
    have hxc : (x - c) / d ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, hd, div_le_one₀ hα]
      have h := hx
      rw [torParent_eq_of_mem O hc] at h
      exact h
    rw [totalResidue_of_mem O hy, totalResidue_of_mem O hxc]
    apply (residue_eq_iff_valuation_sub_lt_one O _ _).mpr
    change O.valuation (y - (x - c) / d) < 1
    rw [← neg_sub, O.valuation.map_neg, hquot, map_div₀, div_lt_one₀ hdpos, hd]
    exact hopen
  · rintro ⟨hx, hy, hres⟩
    refine ⟨hy, ?_⟩
    change O.valuation (x - y * d - c) < torRadius O q
    rw [key hx] at hres
    have hxc : (x - c) / d ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, hd, div_le_one₀ hα]
      have h := hx
      rw [torParent_eq_of_mem O hc] at h
      exact h
    rw [totalResidue_of_mem O hy, totalResidue_of_mem O hxc] at hres
    have h := (residue_eq_iff_valuation_sub_lt_one O _ _).mp hres
    change O.valuation (y - (x - c) / d) < 1 at h
    rw [← neg_sub, O.valuation.map_neg, hquot, map_div₀, div_lt_one₀ hdpos, hd] at h
    exact h

set_option linter.style.haveILetI false in
/-- The set defined by the chart graph formula depends only on `⌜𝔞⌝` and
on `t = rv(d)`, not on the center `c ∈ 𝔞` nor on the representative `d`. -/
theorem torChartGraphFormula_invariant {F : FieldTerms (convexLanguage L)}
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    {q : HigherRV O r hr hr₁} {c c' d d' : K} (hc : c ∈ torDisc O q) (hc' : c' ∈ torDisc O q)
    (hd : O.valuation d = torRadius O q) (hdd' : rv O d = rv O d') (x y : K) :
    letI := convexStructure O L
    (torChartGraphFormula F).Realize ![x, y, c, d] ↔
      (torChartGraphFormula F).Realize ![x, y, c', d'] := by
  have hd' : O.valuation d' = torRadius O q := by
    rw [← unsignedValue_rv, ← hdd', unsignedValue_rv, hd]
  rw [realize_torChartGraphFormula O hF hc hd, realize_torChartGraphFormula O hF hc' hd', hdd']

end Definability

end GeneralizedEuler.Section2
