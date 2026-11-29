module

public import Section2.TorsorTranslation
public import Section2.TorsorDerivative

/-! Definition 2.36: the derivative of a map between residue torsors.

Let `⌜𝔞⌝ ∈ RVγ`, `⌜𝔟⌝ ∈ RVδ` with radii `α`, `β`, and let
`f : tor(⌜𝔞⌝) → tor(⌜𝔟⌝)`; as in `TorsorRegularity`, `f` is a map of disc
codes sending `tor(⌜𝔞⌝)` into `tor(⌜𝔟⌝)`. For `t ∈ tor^×(α)` and
`s ∈ tor^×(β)` the map is read in the charts of Remark 2.35 as
`f_{⌜𝔞⌝,⌜𝔟⌝,t,s} = aff_{⌜𝔟⌝,s} ∘ f ∘ aff_{⌜𝔞⌝,t}⁻¹ : K → K`. If this map has
derivative `ρ` at `aff_{⌜𝔞⌝,t}(⌜𝔡⌝)` in the order topology of the residue
field, the derivative of `f` at `⌜𝔡⌝` is `s t⁻¹ ρ ∈ tor(β − α)`.

The value does not depend on `t` and `s` (`hasTorDerivAt_iff`) nor on the
distinguished children `𝔞`, `𝔟` of the two closed discs
(`hasTorDerivAt_change_child`): the changes of charts are affine maps of
the residue field, scalings for `t` and `s` and translations for the
children, and `HasOrderDerivativeAt.affine_change` applies. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

variable {K : Type*} [Field K] (O : ValuationSubring K)

instance torDiscCodeNonempty : Nonempty (DiscCode O) := ⟨closedDiscCode O 0 0⟩

section Charts

variable {r : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1}

/-- The inverse of the chart `aff_{⌜𝔞⌝,t} : tor(⌜𝔞⌝) → K`. -/
@[expose]
def torChartInv (q : HigherRV O r hr hr₁) (t : RV0 O) : Residue O → DiscCode O :=
  Function.invFunOn (torChartK O q t) (torCodes O q)

variable {q : HigherRV O r hr hr₁} {t : RV0 O}

theorem torChartInv_mem (ht : t ∈ torValueUnits O (torRadius O q)) (ρ : Residue O) :
    torChartInv O q t ρ ∈ torCodes O q :=
  Function.invFunOn_mem ((torChartK_bijOn O ht).surjOn (Set.mem_univ ρ))

theorem torChartK_torChartInv (ht : t ∈ torValueUnits O (torRadius O q)) (ρ : Residue O) :
    torChartK O q t (torChartInv O q t ρ) = ρ :=
  Function.invFunOn_eq ((torChartK_bijOn O ht).surjOn (Set.mem_univ ρ))

theorem torChartInv_torChartK (ht : t ∈ torValueUnits O (torRadius O q)) {D : DiscCode O}
    (hD : D ∈ torCodes O q) : torChartInv O q t (torChartK O q t D) = D :=
  (torChartK_bijOn O ht).injOn (torChartInv_mem O ht _) hD (torChartK_torChartInv O ht _)

/-- Changing `t` to `t'` rescales the inverse chart. -/
theorem torChartInv_change {t' : RV0 O} (ht : t ∈ torValueUnits O (torRadius O q))
    (ht' : t' ∈ torValueUnits O (torRadius O q)) (z : Residue O) :
    torChartInv O q t' z = torChartInv O q t (z / rvResidue O (t / t')) := by
  have hl := rvResidue_div_ne_zero O ht ht'
  have hD := torChartInv_mem O ht (z / rvResidue O (t / t'))
  have hval : torChartK O q t' (torChartInv O q t (z / rvResidue O (t / t'))) = z := by
    rw [torChartK_change O ht ht' hD, torChartK_torChartInv O ht, mul_div_cancel₀ _ hl]
  calc torChartInv O q t' z = torChartInv O q t' (torChartK O q t' (torChartInv O q t (z / rvResidue O (t / t')))) := by rw [hval]
    _ = _ := torChartInv_torChartK O ht' hD

/-- Changing the distinguished child translates the inverse chart. -/
theorem torChartInv_change_child {q₁ : HigherRV O r hr hr₁}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q) (ht : t ∈ torValueUnits O (torRadius O q))
    (z : Residue O) :
    torChartInv O q₁ t z =
      torChartInv O q t (z + torChartK O q t (higherRvDiscCode O hr hr₁ q₁)) := by
  obtain ⟨hrad, -, hcodes⟩ := torCodes_eq_of_mem O h₁
  have ht₁ : t ∈ torValueUnits O (torRadius O q₁) := hrad ▸ ht
  have hD := torChartInv_mem O ht (z + torChartK O q t (higherRvDiscCode O hr hr₁ q₁))
  have hval : torChartK O q₁ t
      (torChartInv O q t (z + torChartK O q t (higherRvDiscCode O hr hr₁ q₁))) = z := by
    rw [torChartK_change_child O h₁ ht hD, torChartK_torChartInv O ht, add_sub_cancel_right]
  calc torChartInv O q₁ t z = torChartInv O q₁ t (torChartK O q₁ t
        (torChartInv O q t (z + torChartK O q t (higherRvDiscCode O hr hr₁ q₁)))) := by rw [hval]
    _ = _ := torChartInv_torChartK O ht₁ (hcodes ▸ hD)

end Charts

section Coordinates

variable {r r' : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1} {hr' : r' ≠ 0} {hr₁' : r' ≤ 1}

/-- Definition 2.36: the map `f_{⌜𝔞⌝,⌜𝔟⌝,t,s} = aff_{⌜𝔟⌝,s} ∘ f ∘ aff_{⌜𝔞⌝,t}⁻¹`
of the residue field. -/
@[expose]
def torMapCoord (q : HigherRV O r hr hr₁) (q' : HigherRV O r' hr' hr₁') (t s : RV0 O)
    (f : DiscCode O → DiscCode O) : Residue O → Residue O :=
  fun ρ => torChartK O q' s (f (torChartInv O q t ρ))

variable {q : HigherRV O r hr hr₁} {q' : HigherRV O r' hr' hr₁'} {f : DiscCode O → DiscCode O}

theorem torMapCoord_torChartK {t s : RV0 O} (ht : t ∈ torValueUnits O (torRadius O q))
    {D : DiscCode O} (hD : D ∈ torCodes O q) :
    torMapCoord O q q' t s f (torChartK O q t D) = torChartK O q' s (f D) := by
  rw [torMapCoord, torChartInv_torChartK O ht hD]

/-- Changing `t`, `s` conjugates the coordinate map by scalings. -/
theorem torMapCoord_change (hf : Set.MapsTo f (torCodes O q) (torCodes O q')) {t t' s s' : RV0 O}
    (ht : t ∈ torValueUnits O (torRadius O q)) (ht' : t' ∈ torValueUnits O (torRadius O q))
    (hs : s ∈ torValueUnits O (torRadius O q')) (hs' : s' ∈ torValueUnits O (torRadius O q'))
    (z : Residue O) :
    torMapCoord O q q' t' s' f z =
      rvResidue O (s / s') * torMapCoord O q q' t s f (z / rvResidue O (t / t')) := by
  rw [torMapCoord, torMapCoord, torChartInv_change O ht ht',
    torChartK_change O hs hs' (hf (torChartInv_mem O ht _))]

/-- Changing the distinguished children conjugates the coordinate map by
translations. -/
theorem torMapCoord_change_child {q₁ : HigherRV O r hr hr₁} {q₁' : HigherRV O r' hr' hr₁'}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q)
    (h₁' : higherRvDiscCode O hr' hr₁' q₁' ∈ torCodes O q')
    (hf : Set.MapsTo f (torCodes O q) (torCodes O q')) {t s : RV0 O}
    (ht : t ∈ torValueUnits O (torRadius O q)) (hs : s ∈ torValueUnits O (torRadius O q'))
    (z : Residue O) :
    torMapCoord O q₁ q₁' t s f z =
      torMapCoord O q q' t s f (z + torChartK O q t (higherRvDiscCode O hr hr₁ q₁)) -
        torChartK O q' s (higherRvDiscCode O hr' hr₁' q₁') := by
  rw [torMapCoord, torMapCoord, torChartInv_change_child O h₁ ht,
    torChartK_change_child O h₁' hs (hf (torChartInv_mem O ht _))]

end Coordinates

section Derivative

variable [LinearOrder K] [IsStrictOrderedRing K] [hO : Fact (IsOrderConvex O)]

noncomputable local instance torDerivResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out

local instance torDerivResidueStrictOrderedRing : IsStrictOrderedRing (Residue O) :=
  @IsOrderedRing.toIsStrictOrderedRing (Residue O) _ _ (residue_isOrderedRing O hO.out) _ _

variable {r r' : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1} {hr' : r' ≠ 0} {hr₁' : r' ≤ 1}

/-- Definition 2.36: the value `s t⁻¹ ρ` of the derivative, where `ρ` is
the derivative in the charts `t`, `s`. -/
@[expose]
def torDerivValue (t s : RV0 O) (ρ : Residue O) : RV0 O := s / t * residueRV O ρ

/-- The derivative lies in `tor(β − α)`; multiplicatively, its value is
`β / α` unless it is zero. -/
theorem torDerivValue_mem {α β : O.ValueGroup} {t s : RV0 O} (ht : t ∈ torValueUnits O α)
    (hs : s ∈ torValueUnits O β) (ρ : Residue O) : torDerivValue O t s ρ ∈ torValue O (β / α) := by
  by_cases hρ : ρ = 0
  · left
    rw [torDerivValue, hρ, residueRV_zero, mul_zero (M₀ := RV0 O)]
  · right
    rw [torDerivValue, map_mul, map_div₀ (unsignedValue O) s t, hs.2, ht.2,
      unsignedValue_residueRV_of_ne_zero O hρ, mul_one]

/-- Definition 2.36: `f : tor(⌜𝔞⌝) → tor(⌜𝔟⌝)` has derivative `w` at `⌜𝔡⌝`
if for some charts `t ∈ tor^×(α)` and `s ∈ tor^×(β)` the coordinate map
`f_{⌜𝔞⌝,⌜𝔟⌝,t,s}` has a derivative `ρ` at `aff_{⌜𝔞⌝,t}(⌜𝔡⌝)` and
`w = s t⁻¹ ρ`. -/
@[expose]
def HasTorDerivAt (q : HigherRV O r hr hr₁) (q' : HigherRV O r' hr' hr₁')
    (f : DiscCode O → DiscCode O) (D : DiscCode O) (w : RV0 O) : Prop :=
  ∃ t ∈ torValueUnits O (torRadius O q), ∃ s ∈ torValueUnits O (torRadius O q'),
    ∃ ρ : Residue O, HasOrderDerivativeAt (torMapCoord O q q' t s f) (torChartK O q t D) ρ ∧
      w = torDerivValue O t s ρ

variable {q : HigherRV O r hr hr₁} {q' : HigherRV O r' hr' hr₁'} {f : DiscCode O → DiscCode O}

/-- The derivative in the charts `t'`, `s'` is obtained from the one in the
charts `t`, `s`, and both give the same value `s t⁻¹ ρ`. -/
theorem hasOrderDerivativeAt_torMapCoord_change (hf : Set.MapsTo f (torCodes O q) (torCodes O q'))
    {t t' s s' : RV0 O} (ht : t ∈ torValueUnits O (torRadius O q))
    (ht' : t' ∈ torValueUnits O (torRadius O q)) (hs : s ∈ torValueUnits O (torRadius O q'))
    (hs' : s' ∈ torValueUnits O (torRadius O q')) {D : DiscCode O} (hD : D ∈ torCodes O q)
    {ρ : Residue O} (h : HasOrderDerivativeAt (torMapCoord O q q' t s f) (torChartK O q t D) ρ) :
    HasOrderDerivativeAt (torMapCoord O q q' t' s' f) (torChartK O q t' D)
        (rvResidue O (s / s') / rvResidue O (t / t') * ρ) ∧
      torDerivValue O t' s' (rvResidue O (s / s') / rvResidue O (t / t') * ρ) =
        torDerivValue O t s ρ := by
  have hl := rvResidue_div_ne_zero O ht ht'
  have hm := rvResidue_div_ne_zero O hs hs'
  refine ⟨?_, ?_⟩
  · have h2 := h.affine_change (rvResidue O (t / t')) (rvResidue O (s / s')) 0 0 hl hm
    have hfun : (fun z => (0 : Residue O) + rvResidue O (s / s') *
        torMapCoord O q q' t s f ((z - 0) / rvResidue O (t / t'))) =
        torMapCoord O q q' t' s' f := by
      funext z
      rw [torMapCoord_change O hf ht ht' hs hs', zero_add, sub_zero]
    rw [hfun, zero_add, ← torChartK_change O ht ht' hD] at h2
    exact h2
  · have ht0 := ht.1
    have ht0' := ht'.1
    have hs0 := hs.1
    have hs0' := hs'.1
    rw [torDerivValue, torDerivValue, residueRV_mul, div_eq_mul_inv, residueRV_mul, residueRV_inv,
      residueRV_rvResidue_div O hs hs', residueRV_rvResidue_div O ht ht']
    field_simp

/-- Definition 2.36 is well posed: for any charts `t ∈ tor^×(α)` and
`s ∈ tor^×(β)`, `f` has derivative `w` at `⌜𝔡⌝` exactly when the coordinate
map in these charts has a derivative `ρ` with `w = s t⁻¹ ρ`. -/
theorem hasTorDerivAt_iff (hf : Set.MapsTo f (torCodes O q) (torCodes O q')) {t s : RV0 O}
    (ht : t ∈ torValueUnits O (torRadius O q)) (hs : s ∈ torValueUnits O (torRadius O q'))
    {D : DiscCode O} (hD : D ∈ torCodes O q) {w : RV0 O} :
    HasTorDerivAt O q q' f D w ↔
      ∃ ρ : Residue O, HasOrderDerivativeAt (torMapCoord O q q' t s f) (torChartK O q t D) ρ ∧
        w = torDerivValue O t s ρ := by
  constructor
  · rintro ⟨t₀, ht₀, s₀, hs₀, ρ₀, hρ₀, rfl⟩
    obtain ⟨h, hv⟩ := hasOrderDerivativeAt_torMapCoord_change O hf ht₀ ht hs₀ hs hD hρ₀
    exact ⟨_, h, hv.symm⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨t, ht, s, hs, ρ, hρ, rfl⟩

/-- The derivative is unique. -/
theorem HasTorDerivAt.unique (hf : Set.MapsTo f (torCodes O q) (torCodes O q'))
    {D : DiscCode O} (hD : D ∈ torCodes O q) {w w' : RV0 O}
    (h : HasTorDerivAt O q q' f D w) (h' : HasTorDerivAt O q q' f D w') : w = w' := by
  obtain ⟨t, ht, s, hs, ρ, hρ, rfl⟩ := h
  obtain ⟨ρ', hρ', rfl⟩ := (hasTorDerivAt_iff O hf ht hs hD).mp h'
  rw [hρ.unique hρ']

/-- The derivative lies in `tor(β − α)`. -/
theorem HasTorDerivAt.mem_torValue {D : DiscCode O} {w : RV0 O}
    (h : HasTorDerivAt O q q' f D w) : w ∈ torValue O (torRadius O q' / torRadius O q) := by
  obtain ⟨t, ht, s, hs, ρ, -, rfl⟩ := h
  exact torDerivValue_mem O ht hs ρ

private theorem HasTorDerivAt.of_child {q₁ : HigherRV O r hr hr₁} {q₁' : HigherRV O r' hr' hr₁'}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q)
    (h₁' : higherRvDiscCode O hr' hr₁' q₁' ∈ torCodes O q')
    (hf : Set.MapsTo f (torCodes O q) (torCodes O q')) {D : DiscCode O} (hD : D ∈ torCodes O q)
    {w : RV0 O} (h : HasTorDerivAt O q₁ q₁' f D w) : HasTorDerivAt O q q' f D w := by
  obtain ⟨hrad, -, -⟩ := torCodes_eq_of_mem O h₁
  obtain ⟨hrad', -, -⟩ := torCodes_eq_of_mem O h₁'
  obtain ⟨t, ht, s, hs, ρ, hρ, rfl⟩ := h
  rw [hrad] at ht
  rw [hrad'] at hs
  refine ⟨t, ht, s, hs, ρ, ?_, rfl⟩
  set κ := torChartK O q t (higherRvDiscCode O hr hr₁ q₁)
  set κ' := torChartK O q' s (higherRvDiscCode O hr' hr₁' q₁')
  have h2 := hρ.affine_change 1 1 κ κ' one_ne_zero one_ne_zero
  have hfun : (fun z => κ' + 1 * torMapCoord O q₁ q₁' t s f ((z - κ) / 1)) =
      torMapCoord O q q' t s f := by
    funext z
    rw [torMapCoord_change_child O h₁ h₁' hf ht hs, div_one, sub_add_cancel, one_mul,
      add_sub_cancel]
  have hpt : κ + 1 * torChartK O q₁ t D = torChartK O q t D := by
    rw [torChartK_change_child O h₁ ht hD, one_mul, add_sub_cancel]
  rw [hfun, hpt, div_one, one_mul] at h2
  exact h2

/-- Definition 2.36 does not depend on the choice of the distinguished
children: if `𝔞₁` is another maximal open subdisc of the closed parent of
`𝔞`, and likewise `𝔟₁` for `𝔟`, the derivatives computed from `⌜𝔞₁⌝`,
`⌜𝔟₁⌝` and from `⌜𝔞⌝`, `⌜𝔟⌝` agree. -/
theorem hasTorDerivAt_change_child {q₁ : HigherRV O r hr hr₁} {q₁' : HigherRV O r' hr' hr₁'}
    (h₁ : higherRvDiscCode O hr hr₁ q₁ ∈ torCodes O q)
    (h₁' : higherRvDiscCode O hr' hr₁' q₁' ∈ torCodes O q')
    (hf : Set.MapsTo f (torCodes O q) (torCodes O q')) {D : DiscCode O} (hD : D ∈ torCodes O q)
    {w : RV0 O} : HasTorDerivAt O q₁ q₁' f D w ↔ HasTorDerivAt O q q' f D w := by
  obtain ⟨-, -, hcodes⟩ := torCodes_eq_of_mem O h₁
  obtain ⟨-, -, hcodes'⟩ := torCodes_eq_of_mem O h₁'
  refine ⟨HasTorDerivAt.of_child O h₁ h₁' hf hD, HasTorDerivAt.of_child O ?_ ?_ ?_ ?_⟩
  · rw [hcodes]
    exact higherRvDiscCode_mem_torCodes O q
  · rw [hcodes']
    exact higherRvDiscCode_mem_torCodes O q'
  · rwa [hcodes, hcodes']
  · rwa [hcodes]

/-- Definition 2.36: the derivative `d/dx f(⌜𝔡⌝) ∈ tor(β − α)`, when it
exists (and zero otherwise). -/
@[expose]
def torDeriv (q : HigherRV O r hr hr₁) (q' : HigherRV O r' hr' hr₁')
    (f : DiscCode O → DiscCode O) (D : DiscCode O) : RV0 O := by
  classical
  exact if h : ∃ w, HasTorDerivAt O q q' f D w then h.choose else 0

theorem torDeriv_eq (hf : Set.MapsTo f (torCodes O q) (torCodes O q')) {D : DiscCode O}
    (hD : D ∈ torCodes O q) {w : RV0 O} (h : HasTorDerivAt O q q' f D w) :
    torDeriv O q q' f D = w := by
  have hex : ∃ w, HasTorDerivAt O q q' f D w := ⟨w, h⟩
  simp only [torDeriv, hex, ↓reduceDIte]
  exact HasTorDerivAt.unique O hf hD hex.choose_spec h

end Derivative

end GeneralizedEuler.Section2
