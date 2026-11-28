module

public import Section5.ZeroBlowupObject
public import Section2.ValueFiberTopology
public import Section2.DimensionWithBot

/-! An elementary blowup forces the label image to have RV dimension
below the degree. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

section General

variable {X : Type*} [TopologicalSpace X]

/-- If deleting one coordinate is finite-to-one on `D`, no full
coordinate projection of `D` has interior, provided nonempty open
subsets of `X` are infinite. A box in the interior would contain a
whole open segment of one deletion fiber. -/
theorem projectionDimension_lt_of_finite_deletion
    (openInfinite : ∀ W : Set X, IsOpen W → W.Nonempty → W.Infinite)
    {k : ℕ} (D : Set (Fin (k+1) → X)) (j : Fin (k+1))
    (finiteDelete : ∀ t : Fin k → X, {u ∈ D | u ∘ j.succAbove = t}.Finite) :
    projectionDimension D < k + 1 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · have h : projectionDimension (∅ : Set (Fin (k+1) → X)) ≤ 0 :=
      projectionDimension_le_iff.mpr (fun m p _ hi => by
        obtain ⟨z, hz⟩ := hi
        obtain ⟨_, ⟨_, h, _⟩, _⟩ := interior_subset hz)
    omega
  have hle : projectionDimension D ≤ k + 1 :=
    projectionDimension_le_iff.mpr (fun m _ hm => absurd m.isLt (by omega))
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hint := hasInteriorProjection_projectionDimension hD
  rw [heq] at hint
  obtain ⟨e, z, hz⟩ := hint
  have surj : Function.Surjective e := Finite.injective_iff_surjective.mp e.injective
  obtain ⟨i₀, hi₀⟩ := surj j
  let g := Function.surjInv surj
  have hg (i : Fin (k+1)) : e (g i) = i := Function.surjInv_eq surj i
  let W := interior (coordinateProjection e '' D)
  let line (s : X) : Fin (k+1) → X := Function.update z i₀ s
  have cont : Continuous line := continuous_const.update i₀ continuous_id
  let V := line ⁻¹' W
  have openV : IsOpen V := isOpen_interior.preimage cont
  have memV : z i₀ ∈ V := by
    change Function.update z i₀ (z i₀) ∈ W
    rw [Function.update_eq_self]
    exact hz
  let t : Fin k → X := fun i => z (g (j.succAbove i))
  have cover : V ⊆ (fun u : Fin (k+1) → X => u j) '' {u ∈ D | u ∘ j.succAbove = t} := by
    intro s hs
    obtain ⟨u, hu, hue⟩ := interior_subset hs
    have coord (i : Fin (k+1)) : u (e i) = line s i := congrFun hue i
    refine ⟨u, ⟨hu, ?_⟩, ?_⟩
    · funext i
      have ne : g (j.succAbove i) ≠ i₀ := by
        intro h
        apply Fin.succAbove_ne j i
        rw [← hg (j.succAbove i), h, hi₀]
      change u (j.succAbove i) = z (g (j.succAbove i))
      have h := coord (g (j.succAbove i))
      rw [hg] at h
      rw [h]
      exact Function.update_of_ne ne s z
    · change u j = s
      rw [← hi₀, coord]
      exact Function.update_self i₀ s z
  exact (openInfinite V openV ⟨_, memV⟩) (((finiteDelete t).image _).subset cover)

theorem projectionDimensionWithBot_lt_of_finite_deletion
    (openInfinite : ∀ W : Set X, IsOpen W → W.Nonempty → W.Infinite)
    {k : ℕ} (D : Set (Fin (k+1) → X)) (j : Fin (k+1))
    (finiteDelete : ∀ t : Fin k → X, {u ∈ D | u ∘ j.succAbove = t}.Finite) :
    projectionDimensionWithBot D < ((k + 1 : ℕ) : WithBot ℕ) := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hD]
  exact WithBot.coe_lt_coe.mpr
    (projectionDimension_lt_of_finite_deletion openInfinite D j finiteDelete)

end General

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power

set_option linter.style.haveILetI false in
/-- Nonempty open sets in the signed RV order are infinite, since that
order is dense without endpoints. -/
theorem rv_open_infinite :
    letI := rvOrderTopology O hO
    ∀ W : Set (RV0 O), IsOpen W → W.Nonempty → W.Infinite := by
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  letI : OrderTopology (RV0 O) := ⟨rfl⟩
  letI : DenselyOrdered (RV0 O) := rv_denselyOrdered O hO
  letI : NoMinOrder (RV0 O) := (rv_noEndpoints O hO).1
  letI : NoMaxOrder (RV0 O) := (rv_noEndpoints O hO).2
  intro W hW ⟨x, hx⟩
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hx)
  exact (Set.Ioo_infinite (hl.trans hu)).mono hsub

set_option linter.style.haveILetI false in
/-- The sentence after Remark 5.28. If `(U, f) ∈ RV[k+1]` has an
elementary blowup in the `j`th coordinate, that is, the deletion of
the `j`th coordinate is finite-to-one on `f(U)` (the hypothesis of
`zeroBlowupObject` and `positiveBlowupObject`), then
`dim_RV(f(U)) < k+1`. Here `dim_RV` is the projection dimension in the
signed RV order topology. -/
theorem elementaryBlowup_label_dimension_lt (U : RVObject 𝓜 S (k+1)) (j : Fin (k+1))
    (finiteDelete : ∀ t : Fin k → RV0 O, {u ∈ Set.range U.label | u ∘ j.succAbove = t}.Finite) :
    letI := rvOrderTopology O hO
    projectionDimension (Set.range U.label) < k + 1 :=
  letI := rvOrderTopology O hO
  projectionDimension_lt_of_finite_deletion (rv_open_infinite O hO) _ j finiteDelete

set_option linter.style.haveILetI false in
/-- The same bound for the dimension of Definition 2.25, with `⊥` for
the empty set. -/
theorem elementaryBlowup_label_dimensionWithBot_lt (U : RVObject 𝓜 S (k+1)) (j : Fin (k+1))
    (finiteDelete : ∀ t : Fin k → RV0 O, {u ∈ Set.range U.label | u ∘ j.succAbove = t}.Finite) :
    letI := rvOrderTopology O hO
    projectionDimensionWithBot (Set.range U.label) < ((k + 1 : ℕ) : WithBot ℕ) :=
  letI := rvOrderTopology O hO
  projectionDimensionWithBot_lt_of_finite_deletion (rv_open_infinite O hO) _ j finiteDelete

end GeneralizedEuler.Section5
