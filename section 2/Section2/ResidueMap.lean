module

public import Section2.LeadingTermMap
public import Section2.SortedStructure
public import Section2.ResidueOrder
public import Mathlib.ModelTheory.Substructures
import Mathlib.Order.Zorn

/-! Compatibility of residue maps and leading-term maps. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

variable {K F : Type*} [Field K] [Field F] (O : ValuationSubring K) (P : ValuationSubring F)
  (f : K →+* F) (hf : RespectsValuationRing O P f)

include hf in
theorem map_mem_nonunits_iff (x : K) : f x ∈ P.nonunits ↔ x ∈ O.nonunits := by
  rw [P.mem_nonunits_iff_or, O.mem_nonunits_iff_or, ← map_inv₀ f, hf, map_eq_zero]

/-- The induced map of valuation rings. -/
@[expose]
def mapValuationRing : O →+* P :=
  (f.comp O.subtype).codRestrict P.toSubring (fun x => (hf x).mpr x.property)

@[simp] theorem coe_mapValuationRing (x : O) :
    (mapValuationRing O P f hf x : F) = f (x : K) := rfl

/-- The induced map of residue fields. -/
@[expose]
def mapResidue : Residue O →+* Residue P :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal O)
    ((IsLocalRing.residue P).comp (mapValuationRing O P f hf)) (by
      intro x hx
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      apply P.coe_mem_nonunits_iff.mp
      exact (map_mem_nonunits_iff O P f hf (x : K)).mpr (O.coe_mem_nonunits_iff.mpr hx))

@[simp] theorem mapResidue_residue (x : O) :
    mapResidue O P f hf (IsLocalRing.residue O x) =
      IsLocalRing.residue P (mapValuationRing O P f hf x) := rfl

/-- An ordered valued-field embedding induces a strictly monotone
map between the two residue fields in their quotient orders. -/
theorem mapResidue_strictMono [LinearOrder K] [IsStrictOrderedRing K]
    [LinearOrder F] [IsStrictOrderedRing F] (hO : IsOrderConvex O) (hP : IsOrderConvex P)
    (hmono : StrictMono f) :
    letI := residueLinearOrder O hO
    letI := residueLinearOrder P hP
    StrictMono (mapResidue O P f hf) := by
  intro r s h
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := O) r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := O) s
  rw [mapResidue_residue, mapResidue_residue, residue_lt_residue_iff P hP]
  obtain ⟨hxy, hne⟩ := (residue_lt_residue_iff O hO).mp h
  exact ⟨hmono hxy, fun he => hne ((mapResidue O P f hf).injective he)⟩

theorem mapRV_residueRV (r : Residue O) :
    mapRV O P f hf (residueRV O r) = residueRV P (mapResidue O P f hf r) := by
  by_cases hr : r = 0
  · rw [hr, map_zero, residueRV_zero, residueRV_zero, mapRV_zero]
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective r
  have hres : IsLocalRing.residue P (mapValuationRing O P f hf x) ≠ 0 := by
    rw [← mapResidue_residue, hx, map_ne_zero]
    exact hr
  rw [← hx, residueRV_residue_of_ne_zero O x (hx.trans_ne hr),
    mapRV_rv, mapResidue_residue, residueRV_residue_of_ne_zero P _ hres, coe_mapValuationRing]

theorem mapRV_in_residue_iff (t : RV0 O) :
    mapRV O P f hf t ∈ Set.range (residueRV P) ↔ t ∈ Set.range (residueRV O) := by
  rw [range_residueRV, range_residueRV]
  change mapRV O P f hf t = 0 ∨ unsignedValue P (mapRV O P f hf t) = 1 ↔
    t = 0 ∨ unsignedValue O t = 1
  rw [mapRV_value_one_iff]
  exact or_congr_left (by
    rw [← mapRV_zero O P f hf]
    exact (mapRV O P f hf).injective.eq_iff)

/-- The image of the natural residue map consists of the residues
whose leading terms come from the source field. -/
theorem mem_range_mapResidue_iff (r : Residue P) :
    r ∈ Set.range (mapResidue O P f hf) ↔
      residueRV P r ∈ Set.range (fun x => rv P (f x)) := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨x, hx⟩ := rv_surjective O (residueRV O s)
    refine ⟨x, ?_⟩
    change rv P (f x) = _
    rw [← mapRV_rv O P f hf, hx, mapRV_residueRV]
  · rintro ⟨x, hx⟩
    change rv P (f x) = residueRV P r at hx
    have himage : mapRV O P f hf (rv O x) ∈ Set.range (residueRV P) := by
      rw [mapRV_rv, hx]
      exact Set.mem_range_self r
    obtain ⟨s, hs⟩ := (mapRV_in_residue_iff O P f hf _).mp himage
    refine ⟨s, residueRV_injective P ?_⟩
    rw [← mapRV_residueRV, hs, mapRV_rv, hx]

theorem rvResidue_mapRV (t : RV0 O) :
    rvResidue P (mapRV O P f hf t) = mapResidue O P f hf (rvResidue O t) := by
  by_cases ht : t ∈ Set.range (residueRV O)
  · obtain ⟨r, rfl⟩ := ht
    rw [mapRV_residueRV, rvResidue_residueRV, rvResidue_residueRV]
  · rw [rvResidue_eq_zero_of_not_mem_range O ht, map_zero]
    exact rvResidue_eq_zero_of_not_mem_range P ((mapRV_in_residue_iff O P f hf t).not.mpr ht)

/-- Reductions of compatible field functions commute with the induced
residue map. This applies to the named continuous symbols in Ax. 8. -/
theorem mapResidue_commutes_of_matching {n : ℕ}
    (g : (Fin n → K) → K) (g' : (Fin n → F) → F)
    (gO : (Fin n → Residue O) → Residue O) (gP : (Fin n → Residue P) → Residue P)
    (hg : ∀ x, f (g x) = g' (f ∘ x))
    (hO : ∀ a : Fin n → O, ∃ h : g (fun i => (a i : K)) ∈ O,
      IsLocalRing.residue O ⟨g (fun i => (a i : K)), h⟩ = gO (IsLocalRing.residue O ∘ a))
    (hP : ∀ a : Fin n → P, ∃ h : g' (fun i => (a i : F)) ∈ P,
      IsLocalRing.residue P ⟨g' (fun i => (a i : F)), h⟩ = gP (IsLocalRing.residue P ∘ a))
    (a : Fin n → Residue O) :
    mapResidue O P f hf (gO a) = gP (mapResidue O P f hf ∘ a) := by
  have lift (i : Fin n) : ∃ b : O, IsLocalRing.residue O b = a i :=
    IsLocalRing.residue_surjective (a i)
  choose b hb using lift
  have hb' : IsLocalRing.residue O ∘ b = a := funext hb
  let bP : Fin n → P := mapValuationRing O P f hf ∘ b
  obtain ⟨hgO, hgo⟩ := hO b
  obtain ⟨hgP, hgp⟩ := hP bP
  let cO : O := ⟨g (fun i => (b i : K)), hgO⟩
  let cP : P := ⟨g' (fun i => (bP i : F)), hgP⟩
  have hc : mapValuationRing O P f hf cO = cP := by
    apply Subtype.ext
    exact hg (fun i => (b i : K))
  have hbP : IsLocalRing.residue P ∘ bP = mapResidue O P f hf ∘ a := by
    funext i
    change IsLocalRing.residue P (mapValuationRing O P f hf (b i)) =
      mapResidue O P f hf (a i)
    rw [← mapResidue_residue, hb]
  rw [hb'] at hgo
  rw [hbP] at hgp
  calc
    _ = mapResidue O P f hf (IsLocalRing.residue O cO) := congrArg _ hgo.symm
    _ = IsLocalRing.residue P (mapValuationRing O P f hf cO) := mapResidue_residue O P f hf cO
    _ = IsLocalRing.residue P cP := congrArg _ hc
    _ = _ := hgp

/-- A compatible residue operation commutes with the induced RV map,
including arguments outside the residue field. -/
theorem mapRV_extendResidueOperation {n : ℕ}
    (g : (Fin n → Residue O) → Residue O) (g' : (Fin n → Residue P) → Residue P)
    (hg : ∀ x, mapResidue O P f hf (g x) = g' (mapResidue O P f hf ∘ x))
    (a : Fin n → RV0 O) :
    mapRV O P f hf (extendResidueOperation O g a) =
      extendResidueOperation P g' (mapRV O P f hf ∘ a) := by
  classical
  by_cases h : ∀ i, a i ∈ Set.range (residueRV O)
  · have h' : ∀ i, (mapRV O P f hf ∘ a) i ∈ Set.range (residueRV P) :=
      fun i => (mapRV_in_residue_iff O P f hf _).mpr (h i)
    rw [extendResidueOperation_of_mem_range O g h, extendResidueOperation_of_mem_range P g' h',
      mapRV_residueRV, hg]
    congr 2
    funext i
    exact (rvResidue_mapRV O P f hf (a i)).symm
  · rw [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [extendResidueOperation_off_residue O g ⟨i, hi⟩,
      extendResidueOperation_off_residue P g' ⟨i, (mapRV_in_residue_iff O P f hf _).not.mpr hi⟩,
      mapRV_zero]

section ResidueSections

open FirstOrder FirstOrder.Language

variable {L : Language} [L.Structure K] [L.Structure F]
  [L.Structure (Residue O)] [L.Structure (Residue P)]

/-- A residue section in the field language of the canonical residue
model. In van den Dries and Lewenberg, Theorem 2.12 and Remark 2.16,
every maximal elementary submodel inside the ring gives such a section. -/
structure LanguageResidueSection (L : Language) [L.Structure K] [L.Structure (Residue O)] where
  lift : Residue O ↪[L] K
  integral : ∀ r, lift r ∈ O
  reduce : ∀ r, IsLocalRing.residue O ⟨lift r, integral r⟩ = r

/-- The maximal elementary sections of the canonical residue model
(van den Dries–Lewenberg, (2.7), (2.12) and (2.16)). In the universal
field language with QE, field-language substructures are elementary. -/
structure HasResidueSections : Prop where
  contained : ∃ B : L.Substructure K, (B : Set K) ⊆ O
  sections : ∀ D : L.Substructure K, Maximal (fun C : L.Substructure K => (C : Set K) ⊆ O) D →
    ∃ s : LanguageResidueSection O L, Set.range s.lift = (D : Set K)

include hf in
/-- Compatible residue sections make the induced residue map an
embedding in the full field language. -/
theorem exists_residueEmbedding_of_compatible_sections
    (i : K ↪[L] F) (hi : ∀ x, i x = f x)
    (source : LanguageResidueSection O L) (target : LanguageResidueSection P L)
    (h : ∀ r, i (source.lift r) ∈ Set.range target.lift) :
    ∃ e : Residue O ↪[L] Residue P, ∀ r, e r = mapResidue O P f hf r := by
  let m := mapResidue O P f hf
  have commutes (r : Residue O) : target.lift (m r) = i (source.lift r) := by
    obtain ⟨s, hs⟩ := h r
    have hr : m r = s := by
      rw [← source.reduce r, mapResidue_residue]
      refine (congrArg (IsLocalRing.residue P) ?_).trans (target.reduce s)
      exact Subtype.ext (by
        rw [coe_mapValuationRing]
        exact (hi _).symm.trans hs.symm)
    rw [hr, hs]
  let e : Residue O ↪[L] Residue P :=
    { toFun := m
      inj' := m.injective
      map_fun' := by
        intro n symbol a
        apply target.lift.injective
        rw [commutes, source.lift.map_fun, i.map_fun, target.lift.map_fun]
        congr 1
        funext j
        exact (commutes (a j)).symm
      map_rel' := by
        intro n symbol a
        have hm : target.lift ∘ (m ∘ a) = i ∘ (source.lift ∘ a) := funext (fun j => commutes (a j))
        rw [← target.lift.map_rel, hm, i.map_rel, source.lift.map_rel] }
  exact ⟨e, fun _ => rfl⟩

private theorem exists_maximal_substructure_in_ring
    {A : Type*} [Field A] [L.Structure A] (V : ValuationSubring A)
    (B : L.Substructure A) (hB : (B : Set A) ⊆ V) :
    ∃ C : L.Substructure A, B ≤ C ∧ Maximal (fun D : L.Substructure A => (D : Set A) ⊆ V) C := by
  apply zorn_le_nonempty₀ {D : L.Substructure A | (D : Set A) ⊆ V} _ B hB
  intro c hc chain D hD
  refine ⟨sSup c, ?_, fun E hE => le_sSup hE⟩
  intro x hx
  obtain ⟨E, hE, hmem⟩ :=
    (Substructure.mem_sSup_of_directedOn ⟨D, hD⟩ chain.directedOn).mp hx
  exact hc hE hmem

theorem HasResidueSections.exists_section (h : HasResidueSections (L := L) O) :
    ∃ (D : L.Substructure K) (s : LanguageResidueSection O L), Set.range s.lift = (D : Set K) := by
  obtain ⟨B, hB⟩ := h.contained
  obtain ⟨D, _, hD⟩ := exists_maximal_substructure_in_ring O B hB
  obtain ⟨s, hs⟩ := h.sections D hD
  exact ⟨D, s, hs⟩

include hf in
/-- The residue-section theorem gives the natural residue embedding. For
a universal theory with QE and named field operations, the language
substructures here are elementary. Start with a maximal substructure
inside the source ring and extend its image to one inside the target ring. -/
theorem exists_residueEmbedding_of_maximal_sections
    (i : K ↪[L] F) (hi : ∀ x, i x = f x)
    (B : L.Substructure K) (hB : (B : Set K) ⊆ O)
    (source : ∀ D : L.Substructure K, Maximal (fun C : L.Substructure K => (C : Set K) ⊆ O) D →
      ∃ s : LanguageResidueSection O L, Set.range s.lift = (D : Set K))
    (target : ∀ D : L.Substructure F, Maximal (fun C : L.Substructure F => (C : Set F) ⊆ P) D →
      ∃ s : LanguageResidueSection P L, Set.range s.lift = (D : Set F)) :
    ∃ e : Residue O ↪[L] Residue P, ∀ r, e r = mapResidue O P f hf r := by
  obtain ⟨D, _, hD⟩ := exists_maximal_substructure_in_ring O B hB
  have hImage : (D.map i.toHom : Set F) ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    rw [show i.toHom x = f x from hi x]
    exact (hf x).mpr (hD.prop hx)
  obtain ⟨C, hDC, hC⟩ := exists_maximal_substructure_in_ring P (D.map i.toHom) hImage
  obtain ⟨s, hs⟩ := source D hD
  obtain ⟨t, ht⟩ := target C hC
  apply exists_residueEmbedding_of_compatible_sections O P f hf i hi s t
  intro r
  rw [ht]
  apply hDC
  exact ⟨s.lift r, hs ▸ Set.mem_range_self r, rfl⟩

include hf in
theorem exists_residueEmbedding_of_sections
    (i : K ↪[L] F) (hi : ∀ x, i x = f x)
    (source : HasResidueSections (L := L) O) (target : HasResidueSections (L := L) P) :
    ∃ e : Residue O ↪[L] Residue P, ∀ r, e r = mapResidue O P f hf r := by
  obtain ⟨B, hB⟩ := source.contained
  exact exists_residueEmbedding_of_maximal_sections O P f hf i hi B hB source.sections target.sections

end ResidueSections

end GeneralizedEuler.Section2
