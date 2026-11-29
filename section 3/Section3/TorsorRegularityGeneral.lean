module

public import Section3.TorsorRegularity
public import Section2.TorsorMapDerivative
import all Section3.TorsorRegularity

set_option linter.style.haveILetI false

/-! Remark 3.29 for maps `tor(u)^n → tor(v)^m` with `u ∈ RVγ^n`, `v ∈ RVδ^m`
(Notation 2.34, Remark 2.35, Definition 2.36).

The torsor `tor(u) = ∏ tor(u i)` is a set of tuples of disc codes. The
canonical translations `aff_{u i}` of Remark 2.35 identify it with
`tor(α) = ∏ tor(α i)`, `α i = rad(u i)`; a map `f : tor(u) → tor(v)`
corresponds to a map `tor(α) → tor(β)` (`torCodeTransfer`). As in Remark 2.35,
definable subsets and maps of `tor(u)` are those that correspond to
definable ones of `tor(α)`, and `dim_RV` of a subset of `tor(u)` is that of
its image in `tor(α)`. The regular locus of `f` is read in the residue
charts `aff_{u,t}`, `aff_{v,s}`. It does not depend on `t` and `s` (scalings)
nor on the distinguished children `u i`, `v j` of the closed discs
(translations), since `mem_regularLocus_affineConj_iff` applies to all affine
changes. The dimension bounds of `TorsorRegularity` transfer along the
bijection. -/

public section

noncomputable section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set Filter FirstOrder FirstOrder.Language
open scoped Topology

universe u

section Torsor

variable {K : Type*} [Field K] (O : ValuationSubring K)
  {n m : ℕ} {r r' : O.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1} {hr' : r' ≠ 0} {hr₁' : r' ≤ 1}

/-- `tor(u) = ∏ tor(u i)` for `u ∈ RVγ^n`, a set of tuples of disc codes. -/
@[expose]
def torCodesPi (u : Fin n → HigherRV O r hr hr₁) : Set (Fin n → DiscCode O) :=
  {D | ∀ i, D i ∈ torCodes O (u i)}

/-- The radii `α i = rad(u i)`. -/
@[expose]
def torRadiusPi (u : Fin n → HigherRV O r hr hr₁) : Fin n → O.ValueGroup :=
  fun i => torRadius O (u i)

/-- The translation `aff_u : tor(u) → tor(α)`, coordinatewise. -/
@[expose]
def torTranslatePi (u : Fin n → HigherRV O r hr hr₁) (D : Fin n → DiscCode O) : Fin n → RV0 O :=
  fun i => torTranslate O (u i) (D i)

/-- The residue chart `aff_{u,t} : tor(u) → K^n`, coordinatewise. -/
@[expose]
def torChartPi (u : Fin n → HigherRV O r hr hr₁) (t : Fin n → RV0 O) (D : Fin n → DiscCode O) :
    Fin n → Residue O :=
  fun i => torChartK O (u i) (t i) (D i)

/-- `aff_u` is a bijection `tor(u) → tor(α)`. -/
theorem torTranslatePi_bijOn (u : Fin n → HigherRV O r hr hr₁) :
    BijOn (torTranslatePi O u) (torCodesPi O u) (torsorSet O (torRadiusPi O u)) := by
  refine ⟨fun D hD i => torTranslate_mapsTo O (u i) (hD i),
    fun D hD E hE h => funext fun i => torTranslate_injOn O (u i) (hD i) (hE i) (congrFun h i),
    fun x hx => ?_⟩
  have h := fun i => torTranslate_surjOn O (u i) (hx i)
  choose D hD hDx using h
  exact ⟨D, hD, funext hDx⟩

theorem isTorChart_torRadiusPi_iff (u : Fin n → HigherRV O r hr hr₁) (t : Fin n → RV0 O) :
    IsTorChart (torRadiusPi O u) t ↔ ∀ i, t i ∈ torValueUnits O (torRadius O (u i)) :=
  Iff.rfl

/-- The chart `aff_{u,t}` is the chart `torCoord t` of `tor(α)` after `aff_u`. -/
theorem torChartPi_eq (u : Fin n → HigherRV O r hr hr₁) (t : Fin n → RV0 O)
    (D : Fin n → DiscCode O) : torChartPi O u t D = torCoord O t (torTranslatePi O u D) := by
  funext i
  rfl

theorem exists_torChartPi_eq {u : Fin n → HigherRV O r hr hr₁} {t : Fin n → RV0 O}
    (ht : ∀ i, t i ∈ torValueUnits O (torRadius O (u i))) (ρ : Fin n → Residue O) :
    ∃ D ∈ torCodesPi O u, torChartPi O u t D = ρ := by
  have h := fun i => (torChartK_bijOn O (ht i)).surjOn (mem_univ (ρ i))
  choose D hD hDρ using h
  exact ⟨D, hD, funext hDρ⟩

/-- The map `tor(α) → tor(β)` corresponding to `f : tor(u) → tor(v)` under
`aff_u` and `aff_v` (Remark 2.35). -/
@[expose]
def torCodeTransfer (u : Fin n → HigherRV O r hr hr₁) (v : Fin m → HigherRV O r' hr' hr₁')
    (f : (Fin n → DiscCode O) → Fin m → DiscCode O) : (Fin n → RV0 O) → Fin m → RV0 O :=
  fun x => torTranslatePi O v (f (Function.invFunOn (torTranslatePi O u) (torCodesPi O u) x))

variable {u : Fin n → HigherRV O r hr hr₁} {v : Fin m → HigherRV O r' hr' hr₁'}
  {f : (Fin n → DiscCode O) → Fin m → DiscCode O}

theorem torCodeTransfer_torTranslatePi {D : Fin n → DiscCode O} (hD : D ∈ torCodesPi O u) :
    torCodeTransfer O u v f (torTranslatePi O u D) = torTranslatePi O v (f D) := by
  rw [torCodeTransfer, (torTranslatePi_bijOn O u).invOn_invFunOn.1 hD]

theorem torCodeTransfer_mapsTo (hf : MapsTo f (torCodesPi O u) (torCodesPi O v)) :
    MapsTo (torCodeTransfer O u v f) (torsorSet O (torRadiusPi O u))
      (torsorSet O (torRadiusPi O v)) := by
  intro x hx
  obtain ⟨D, hD, rfl⟩ := (torTranslatePi_bijOn O u).surjOn hx
  rw [torCodeTransfer_torTranslatePi O hD]
  exact (torTranslatePi_bijOn O v).mapsTo (hf hD)

/-- Changing the distinguished children: the tuples `u₁` of classes whose
discs are children of the same closed discs give the same torsor. -/
theorem torCodesPi_eq_of_mem {u₁ : Fin n → HigherRV O r hr hr₁}
    (h₁ : ∀ i, higherRvDiscCode O hr hr₁ (u₁ i) ∈ torCodes O (u i)) :
    torRadiusPi O u₁ = torRadiusPi O u ∧ torCodesPi O u₁ = torCodesPi O u := by
  refine ⟨funext fun i => (torCodes_eq_of_mem O (h₁ i)).1, ?_⟩
  ext D
  exact forall_congr' fun i => by rw [(torCodes_eq_of_mem O (h₁ i)).2.2]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The coordinate map of the transfer in the charts `t`, `s` is the map
`f_{u,v,t,s} = aff_{v,s} ∘ f ∘ aff_{u,t}⁻¹` of Definition 2.36. -/
theorem torConj_transfer_torChartPi {t : Fin n → RV0 O} {s : Fin m → RV0 O}
    (ht : ∀ i, t i ∈ torValueUnits O (torRadius O (u i))) {D : Fin n → DiscCode O}
    (hD : D ∈ torCodesPi O u) :
    torConj O t s (torCodeTransfer O u v f) (torChartPi O u t D) = torChartPi O v s (f D) := by
  show torCoord O s (torCodeTransfer O u v f (torChart O t (torCoord O t (torTranslatePi O u D)))) = _
  rw [torChart_torCoord ht ((torTranslatePi_bijOn O u).mapsTo hD),
    torCodeTransfer_torTranslatePi O hD, torChartPi_eq]

section Topology

variable [hO : Fact (IsOrderConvex O)]

noncomputable local instance torGenResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out
local instance torGenResidueOrderedRing : IsOrderedRing (Residue O) :=
  residue_isOrderedRing O hO.out
noncomputable local instance torGenResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out
local instance torGenResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

variable (u v f)

/-- Remark 3.29 for `f : tor(u) → tor(v)`: the regular locus, read in the
residue charts `aff_{u,t}` and `aff_{v,s}`. -/
@[expose]
def torCodeRegularLocus (t : Fin n → RV0 O) (s : Fin m → RV0 O) (p : ℕ) :
    Set (Fin n → DiscCode O) :=
  torTranslatePi O u ⁻¹' torRegularLocus t s (torCodeTransfer O u v f) p

variable {u v f}

theorem mem_torCodeRegularLocus_iff {t : Fin n → RV0 O} {s : Fin m → RV0 O} {p : ℕ}
    {D : Fin n → DiscCode O} :
    D ∈ torCodeRegularLocus O u v f t s p ↔
      torChartPi O u t D ∈ regularLocus (torConj O t s (torCodeTransfer O u v f)) p :=
  Iff.rfl

/-- The regular locus does not depend on the charts `t`, `s`. -/
theorem torCodeRegularLocus_chart_independent (hf : MapsTo f (torCodesPi O u) (torCodesPi O v))
    {t t' : Fin n → RV0 O} {s s' : Fin m → RV0 O}
    (ht : ∀ i, t i ∈ torValueUnits O (torRadius O (u i)))
    (ht' : ∀ i, t' i ∈ torValueUnits O (torRadius O (u i)))
    (hs : ∀ j, s j ∈ torValueUnits O (torRadius O (v j)))
    (hs' : ∀ j, s' j ∈ torValueUnits O (torRadius O (v j))) (p : ℕ) {D : Fin n → DiscCode O}
    (hD : D ∈ torCodesPi O u) :
    D ∈ torCodeRegularLocus O u v f t' s' p ↔ D ∈ torCodeRegularLocus O u v f t s p :=
  torRegularLocus_chart_independent (torCodeTransfer_mapsTo O hf) ht ht' hs hs' p
    ((torTranslatePi_bijOn O u).mapsTo hD)

/-- The regular locus does not depend on the distinguished children `u i`,
`v j` of the closed discs: the charts differ by translations. -/
theorem torCodeRegularLocus_change_child {u₁ : Fin n → HigherRV O r hr hr₁}
    {v₁ : Fin m → HigherRV O r' hr' hr₁'}
    (h₁ : ∀ i, higherRvDiscCode O hr hr₁ (u₁ i) ∈ torCodes O (u i))
    (h₁' : ∀ j, higherRvDiscCode O hr' hr₁' (v₁ j) ∈ torCodes O (v j))
    (hf : MapsTo f (torCodesPi O u) (torCodesPi O v)) {t : Fin n → RV0 O} {s : Fin m → RV0 O}
    (ht : ∀ i, t i ∈ torValueUnits O (torRadius O (u i)))
    (hs : ∀ j, s j ∈ torValueUnits O (torRadius O (v j))) (p : ℕ) {D : Fin n → DiscCode O}
    (hD : D ∈ torCodesPi O u) :
    D ∈ torCodeRegularLocus O u₁ v₁ f t s p ↔ D ∈ torCodeRegularLocus O u v f t s p := by
  obtain ⟨hrad, hcodes⟩ := torCodesPi_eq_of_mem O h₁
  obtain ⟨hrad', hcodes'⟩ := torCodesPi_eq_of_mem O h₁'
  have ht₁ : ∀ i, t i ∈ torValueUnits O (torRadius O (u₁ i)) := fun i => by
    rw [(torCodes_eq_of_mem O (h₁ i)).1]
    exact ht i
  have hf₁ : MapsTo f (torCodesPi O u₁) (torCodesPi O v₁) := by rwa [hcodes, hcodes']
  let κ : Fin n → Residue O := fun i => torChartK O (u i) (t i) (higherRvDiscCode O hr hr₁ (u₁ i))
  let κ' : Fin m → Residue O :=
    fun j => torChartK O (v j) (s j) (higherRvDiscCode O hr' hr₁' (v₁ j))
  have chart {E : Fin n → DiscCode O} (hE : E ∈ torCodesPi O u) :
      torChartPi O u₁ t E = coordAffine (fun _ => 1) (fun i => -κ i) (torChartPi O u t E) := by
    funext i
    simp only [torChartPi, coordAffine, one_mul, κ]
    rw [torChartK_change_child O (h₁ i) (ht i) (hE i), sub_eq_add_neg]
  have chart' {E : Fin m → DiscCode O} (hE : E ∈ torCodesPi O v) :
      torChartPi O v₁ s E = coordAffine (fun _ => 1) (fun j => -κ' j) (torChartPi O v s E) := by
    funext j
    simp only [torChartPi, coordAffine, one_mul, κ']
    rw [torChartK_change_child O (h₁' j) (hs j) (hE j), sub_eq_add_neg]
  have conj : torConj O t s (torCodeTransfer O u₁ v₁ f) =
      affineConj (fun _ => 1) (fun i => -κ i) (fun _ => 1) (fun j => -κ' j)
        (torConj O t s (torCodeTransfer O u v f)) := by
    funext ρ
    obtain ⟨E, hE, rfl⟩ := exists_torChartPi_eq O ht₁ ρ
    have hEu : E ∈ torCodesPi O u := hcodes ▸ hE
    rw [torConj_transfer_torChartPi O ht₁ hE, affineConj, chart hEu,
      coordAffineInv_coordAffine (fun _ => one_ne_zero), torConj_transfer_torChartPi O ht hEu,
      chart' (hf hEu)]
  rw [mem_torCodeRegularLocus_iff, mem_torCodeRegularLocus_iff, conj, chart hD]
  exact mem_regularLocus_affineConj_iff _ _ (fun _ => one_ne_zero) (fun _ => one_ne_zero) p _

end Topology

end Torsor

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Remark 3.29 for `tor(u)`, part one: a definable map `f : tor(u) → tor(v)`
(`u ∈ RVγ^n`, `v ∈ RVδ^m`, any parameters; definable means that its
transfer to `tor(α) → tor(β)` along `aff_u`, `aff_v` is definable, as in
Remark 2.35) is `C^p` in the residue charts `aff_{u,t}`, `aff_{v,s}` off a
subset of `tor(u)` of RV-dimension `< n`. -/
theorem canonical_torCode_generic_smoothness (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF)
    (calculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      haveI : OrderTopology N := ⟨rfl⟩
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
        HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    HasInducedResidueDefinability d.ring d.structureOn →
    ∀ {n m : ℕ} {r r' : d.ring.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1} {hr' : r' ≠ 0}
      {hr₁' : r' ≤ 1} (u : Fin n → HigherRV d.ring r hr hr₁) (v : Fin m → HigherRV d.ring r' hr' hr₁')
      (f : (Fin n → DiscCode d.ring) → Fin m → DiscCode d.ring),
      MapsTo f (torCodesPi d.ring u) (torCodesPi d.ring v) →
      (∀ j, SortedDefinableOver d.structureOn (fun _ => univ)
        {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort d.ring s |
          w .rv ∘ some ∈ torsorSet d.ring (torRadiusPi d.ring u) ∧
            w .rv none = torCodeTransfer d.ring u v f (w .rv ∘ some) j}) →
      ∀ (t : Fin n → RV0 d.ring) (s : Fin m → RV0 d.ring),
        (∀ i, t i ∈ torValueUnits d.ring (torRadius d.ring (u i))) → (∀ i, 0 < t i) →
        (∀ j, s j ∈ torValueUnits d.ring (torRadius d.ring (v j))) →
      ∀ p : ℕ, ∃ U ⊆ torCodesPi d.ring u, IsOpen (torChartPi d.ring u t '' U) ∧
        projectionDimensionWithBot (torTranslatePi d.ring u '' (torCodesPi d.ring u \ U)) <
          (n : WithBot ℕ) ∧
        Nonempty (OrderJetOn (torConj d.ring t s (torCodeTransfer d.ring u v f)) p
          (torChartPi d.ring u t '' U)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  intro induced n m r r' hr hr₁ hr' hr₁' u v f hf graphs t s ht pos hs p
  have bij := torTranslatePi_bijOn d.ring u
  obtain ⟨U₀, hU₀, hopen, hdim, hjet⟩ := canonical_torsor_generic_smoothness d hd calculus
    induced (torRadiusPi d.ring u) (torRadiusPi d.ring v) (torCodeTransfer d.ring u v f)
    (torCodeTransfer_mapsTo d.ring hf) graphs t s ht pos hs p
  have himage : torTranslatePi d.ring u '' (torCodesPi d.ring u ∩
      torTranslatePi d.ring u ⁻¹' U₀) = U₀ := by
    rw [image_inter_preimage, bij.image_eq]
    exact inter_eq_right.mpr hU₀
  have hchart : torChartPi d.ring u t '' (torCodesPi d.ring u ∩ torTranslatePi d.ring u ⁻¹' U₀) =
      torCoord d.ring t '' U₀ := by
    rw [show torChartPi d.ring u t = torCoord d.ring t ∘ torTranslatePi d.ring u from
      funext fun D => torChartPi_eq d.ring u t D, image_comp, himage]
  have hdiff : torTranslatePi d.ring u '' (torCodesPi d.ring u \
      (torCodesPi d.ring u ∩ torTranslatePi d.ring u ⁻¹' U₀)) =
      torsorSet d.ring (torRadiusPi d.ring u) \ U₀ := by
    rw [sdiff_self_inter, image_sdiff_preimage, bij.image_eq]
  refine ⟨torCodesPi d.ring u ∩ torTranslatePi d.ring u ⁻¹' U₀, inter_subset_left, ?_, ?_, ?_⟩
  · rw [hchart]
    exact hopen
  · rw [hdiff]
    exact hdim
  · rw [hchart]
    exact hjet

/-- Remark 3.29 for `tor(u)`, part two: for a definable map
`f : tor(u)^n → tor(v)^n` that is locally injective in the residue charts on
`A ⊆ tor(u)`, the complements in `A` of the regular loci have RV-dimension
`< n`. The regular locus does not depend on the charts nor on the
distinguished children (`torCodeRegularLocus_chart_independent`,
`torCodeRegularLocus_change_child`). -/
theorem canonical_torCode_regular_locus (d : CanonicalQEModel T Tv F graph K)
    (hd : d.satisfiesTCVF)
    (calculus : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      haveI : OrderTopology N := ⟨rfl⟩
      N ⊨ T → InterpretsOrderedFieldTerms (A := N) F →
        HasOMinimalGenericSmoothness L N ∧ HasConstantRankFibers L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := Preorder.topology (Residue d.ring)
    haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
    letI := rvLinearOrder d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    HasInducedResidueDefinability d.ring d.structureOn →
    ∀ {n : ℕ} {r r' : d.ring.ValueGroup} {hr : r ≠ 0} {hr₁ : r ≤ 1} {hr' : r' ≠ 0}
      {hr₁' : r' ≤ 1} (u : Fin n → HigherRV d.ring r hr hr₁) (v : Fin n → HigherRV d.ring r' hr' hr₁')
      (f : (Fin n → DiscCode d.ring) → Fin n → DiscCode d.ring),
      MapsTo f (torCodesPi d.ring u) (torCodesPi d.ring v) →
      (∀ j, SortedDefinableOver d.structureOn (fun _ => univ)
        {w : ∀ s, RVVariables (Option (Fin n)) s → CanonicalSort d.ring s |
          w .rv ∘ some ∈ torsorSet d.ring (torRadiusPi d.ring u) ∧
            w .rv none = torCodeTransfer d.ring u v f (w .rv ∘ some) j}) →
      ∀ (t s : Fin n → RV0 d.ring),
        (∀ i, t i ∈ torValueUnits d.ring (torRadius d.ring (u i))) → (∀ i, 0 < t i) →
        (∀ j, s j ∈ torValueUnits d.ring (torRadius d.ring (v j))) →
      ∀ A ⊆ torCodesPi d.ring u,
        LocallyInjectiveOn (torConj d.ring t s (torCodeTransfer d.ring u v f))
          (torChartPi d.ring u t '' A) →
      ∀ p : ℕ,
        projectionDimensionWithBot
            (torTranslatePi d.ring u '' (A \ torCodeRegularLocus d.ring u v f t s (p+1))) <
          (n : WithBot ℕ) ∧
        projectionDimensionWithBot
            (torTranslatePi d.ring u '' (A \ torCodeRegularLocus d.ring u v f t s 0)) <
          (n : WithBot ℕ) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  haveI : OrderTopology (Residue d.ring) := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  intro induced n r r' hr hr₁ hr' hr₁' u v f hf graphs t s ht pos hs A hA inj p
  have bij := torTranslatePi_bijOn d.ring u
  have hA₀ : torTranslatePi d.ring u '' A ⊆ torsorSet d.ring (torRadiusPi d.ring u) :=
    (image_mono hA).trans bij.image_eq.subset
  have inj₀ : LocallyInjectiveOn (torConj d.ring t s (torCodeTransfer d.ring u v f))
      (torCoord d.ring t '' (torTranslatePi d.ring u '' A)) := by
    rw [image_image]
    exact inj
  obtain ⟨dim₁, dim₀⟩ := canonical_torsor_regular_locus d hd calculus induced
    (torRadiusPi d.ring u) (torRadiusPi d.ring v) (torCodeTransfer d.ring u v f)
    (torCodeTransfer_mapsTo d.ring hf) graphs t s ht pos hs _ hA₀ inj₀ p
  have himage (q : ℕ) : torTranslatePi d.ring u '' (A \ torCodeRegularLocus d.ring u v f t s q) =
      torTranslatePi d.ring u '' A \ torRegularLocus t s (torCodeTransfer d.ring u v f) q :=
    image_sdiff_preimage
  rw [himage, himage]
  exact ⟨dim₁, dim₀⟩

end Canonical

end GeneralizedEuler.Section3
