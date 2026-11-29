module

public import Section5.CanonicalNamedPolydiscImages
public import Section3.SaturatedAtomicDisc
public import Section2.CanonicalHollyNormalForm
import all Section5.CanonicalPreparation
import all Section3.DiscParameters
import all Section3.DiscAtomicSlices
import all Section2.ConvexLanguage
import all Section2.RecoveredValuedField
import all Section2.SortedFormulaSubstitution

/-! The first assertion of Lemma 3.12 over the fixed two-sorted base,
possibly with further named disc codes: an atomic set in any product of
the sorts VF and RV remains atomic after naming a value `γ`.

* Unary value sets. The unary form of van den Dries (1997), Theorem B,
  that a definable set of values is a finite union of points and open
  intervals, is derived from Holly normal form: the end discs of the
  valuative intervals of the pullback have finitely many values, and the
  set of values is constant between them.
* Finite support. A sorted formula depends only on finitely many of its
  variables, read off from its translation into the valued field.
* Automorphisms. Two points of an atom are conjugate by an automorphism
  of the canonical structure that fixes the base field, finitely many
  base RV elements and the named disc codes. It comes from strong
  homogeneity of the saturated valued field, applied to field
  representatives of the RV coordinates, and induces an ordered
  automorphism of the value group.
* Value choice. The bad values of a formula form a definable set of
  values invariant under these automorphisms; canonical value choice
  (`atomic_tests_with_value`) shows that it is empty. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

section ValueCells

/-- A set in a linear order that is constant between consecutive
elements of a finite set meeting every lower set is a finite union of
unary cells. -/
theorem cells_of_constant_off_finite {Γ : Type*} [LinearOrder Γ] (B : Set Γ) (E : Finset Γ)
    (below : ∀ γ, ∃ e ∈ E, e ≤ γ)
    (const : ∀ γ δ, γ < δ → (∀ e ∈ E, e < γ ∨ δ < e) → (γ ∈ B ↔ δ ∈ B)) :
    ∃ C : Finset (Set Γ), (∀ T ∈ C, IsUnaryCell T) ∧ B = ⋃ T ∈ C, T := by
  classical
  let C : Finset (Set Γ) := (E.filter (· ∈ B)).image (fun e => {e}) ∪
    ((E ×ˢ E).filter (fun p => Ioo p.1 p.2 ⊆ B)).image (fun p => Ioo p.1 p.2) ∪
    (E.filter (fun e => Ioi e ⊆ B)).image Ioi
  refine ⟨C, fun T hT => ?_, ?_⟩
  · simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hT
    rcases hT with (⟨e, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨e, _, rfl⟩
    · exact Or.inr (Or.inl ⟨e, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p.1, p.2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))
  · ext γ
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hγ
      by_cases hE : γ ∈ E
      · exact ⟨{γ}, by simp [C, hE, hγ], rfl⟩
      have lowerNe : (E.filter (· < γ)).Nonempty := by
        obtain ⟨e, he, hle⟩ := below γ
        exact ⟨e, Finset.mem_filter.mpr ⟨he, lt_of_le_of_ne hle (fun h => hE (h ▸ he))⟩⟩
      let a := (E.filter (· < γ)).max' lowerNe
      have aMem := Finset.mem_filter.mp ((E.filter (· < γ)).max'_mem lowerNe)
      have aMax (e : Γ) (he : e ∈ E) (hlt : e < γ) : e ≤ a :=
        (E.filter (· < γ)).le_max' e (Finset.mem_filter.mpr ⟨he, hlt⟩)
      by_cases upper : (E.filter (γ < ·)).Nonempty
      · let b := (E.filter (γ < ·)).min' upper
        have bMem := Finset.mem_filter.mp ((E.filter (γ < ·)).min'_mem upper)
        have bMin (e : Γ) (he : e ∈ E) (hlt : γ < e) : b ≤ e :=
          (E.filter (γ < ·)).min'_le e (Finset.mem_filter.mpr ⟨he, hlt⟩)
        have sub : Ioo a b ⊆ B := by
          intro δ hδ
          rcases lt_trichotomy δ γ with h | rfl | h
          · refine (const δ γ h (fun e he => ?_)).mpr hγ
            by_cases hlt : e < γ
            · exact Or.inl ((aMax e he hlt).trans_lt hδ.1)
            · exact Or.inr (lt_of_le_of_ne (not_lt.mp hlt) (fun h' => hE (h' ▸ he)))
          · exact hγ
          · refine (const γ δ h (fun e he => ?_)).mp hγ
            by_cases hlt : e < γ
            · exact Or.inl hlt
            · exact Or.inr (hδ.2.trans_le (bMin e he
                (lt_of_le_of_ne (not_lt.mp hlt) (fun h' => hE (h' ▸ he)))))
        refine ⟨Ioo a b, ?_, aMem.2, bMem.2⟩
        simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
        exact Or.inl (Or.inr ⟨(a, b), ⟨⟨aMem.1, bMem.1⟩, sub⟩, rfl⟩)
      · have allBelow (e : Γ) (he : e ∈ E) : e < γ := by
          by_contra hlt
          exact upper ⟨e, Finset.mem_filter.mpr ⟨he,
            lt_of_le_of_ne (not_lt.mp hlt) (fun h' => hE (h' ▸ he))⟩⟩
        have sub : Ioi a ⊆ B := by
          intro δ hδ
          rcases lt_trichotomy δ γ with h | rfl | h
          · exact (const δ γ h (fun e he =>
              Or.inl ((aMax e he (allBelow e he)).trans_lt hδ))).mpr hγ
          · exact hγ
          · exact (const γ δ h (fun e he => Or.inl (allBelow e he))).mp hγ
        refine ⟨Ioi a, ?_, aMem.2⟩
        simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact Or.inr ⟨a, ⟨aMem.1, sub⟩, rfl⟩
    · rintro ⟨T, hT, hγ⟩
      simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hT
      rcases hT with (⟨e, ⟨_, he⟩, rfl⟩ | ⟨p, ⟨_, sub⟩, rfl⟩) | ⟨e, ⟨_, sub⟩, rfl⟩
      · rw [mem_singleton_iff.mp hγ]; exact he
      · exact sub hγ
      · exact sub hγ

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  (hO : IsOrderConvex O)

include hO in
/-- The value comparison behind Holly normal form for value sets. If a
disc point lies between two positive points and the disc either misses
`0` or lies below the upper point, then the center's value or the radius
lies between their values. -/
theorem disc_value_between {D : Set K} {c : K} {r : O.ValueGroup}
    (hD : D = openDisc O c r ∨ D = closedDisc O c r) {x y d : K} (hx : 0 < x)
    (hd : d ∈ D) (hxd : x ≤ d) (hdy : d ≤ y) (above : 0 ∈ D → ∀ e ∈ D, e < y) :
    (O.valuation x ≤ O.valuation c ∧ O.valuation c ≤ O.valuation y) ∨
      (O.valuation x ≤ r ∧ r ≤ O.valuation y) := by
  have vxd : O.valuation x ≤ O.valuation d := valuation_le_of_nonneg_le O hO hx.le hxd
  have vdy : O.valuation d ≤ O.valuation y :=
    valuation_le_of_nonneg_le O hO (hx.le.trans hxd) hdy
  by_cases h0 : (0 : K) ∈ D
  · have yOut : y ∉ D := fun hy => lt_irrefl y (above h0 y hy)
    right
    rcases hD with rfl | rfl
    · rw [← openDisc_change_center O h0] at hd yOut
      have dLt : O.valuation d < r := by simpa [openDisc] using hd
      have yGe : r ≤ O.valuation y := by simpa [openDisc] using yOut
      exact ⟨(vxd.trans dLt.le), yGe⟩
    · rw [← closedDisc_change_center O h0] at hd yOut
      have dLe : O.valuation d ≤ r := by simpa [closedDisc] using hd
      have yGt : r < O.valuation y := by simpa [closedDisc] using yOut
      exact ⟨vxd.trans dLe, yGt.le⟩
  · left
    have dEq : O.valuation d = O.valuation c := by
      rcases hD with rfl | rfl
      · have far : r ≤ O.valuation c := by
          have h : ¬ O.valuation (0 - c) < r := h0
          rwa [zero_sub, O.valuation.map_neg, not_lt] at h
        exact Valuation.map_eq_of_sub_lt _ ((show O.valuation (d - c) < r from hd).trans_le far)
      · have far : r < O.valuation c := by
          have h : ¬ O.valuation (0 - c) ≤ r := h0
          rwa [zero_sub, O.valuation.map_neg, not_le] at h
        exact Valuation.map_eq_of_sub_lt _ ((show O.valuation (d - c) ≤ r from hd).trans_lt far)
    exact ⟨dEq ▸ vxd, dEq ▸ vdy⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- Lower end conditions are upward closed. -/
theorem allowedAbove_mono' (e : Option (ValuativeIntervalEnd (K := K))) {x y : K} (hxy : x ≤ y)
    (h : allowedAbove e x) : allowedAbove e y := by
  rcases e with _ | ⟨D, b⟩
  · trivial
  cases b
  · exact fun d hd => (h d hd).trans_le hxy
  · obtain ⟨d, hd, hle⟩ := h
    exact ⟨d, hd, hle.trans hxy⟩

omit [Field K] [IsStrictOrderedRing K] in
/-- Upper end conditions are downward closed. -/
theorem allowedBelow_anti' (e : Option (ValuativeIntervalEnd (K := K))) {x y : K} (hxy : x ≤ y)
    (h : allowedBelow e y) : allowedBelow e x := by
  rcases e with _ | ⟨D, b⟩
  · trivial
  cases b
  · exact fun d hd => hxy.trans_lt (h d hd)
  · obtain ⟨d, hd, hle⟩ := h
    exact ⟨d, hd, hxy.trans hle⟩

include hO in
/-- An upper end that separates two positive points has its center's
value or its radius between their values. -/
theorem upper_end_value_between (e : ValuativeIntervalEnd (K := K)) {c : K} {r : O.ValueGroup}
    (hD : e.disc = openDisc O c r ∨ e.disc = closedDisc O c r) {x y : K} (hx : 0 < x)
    (hin : allowedBelow (some e) x) (hout : ¬ allowedBelow (some e) y) :
    (O.valuation x ≤ O.valuation c ∧ O.valuation c ≤ O.valuation y) ∨
      (O.valuation x ≤ r ∧ r ≤ O.valuation y) := by
  obtain ⟨D, b⟩ := e
  cases b
  · simp only [allowedBelow, not_forall, not_lt] at hin hout
    obtain ⟨d, hd, hdy⟩ := hout
    exact disc_value_between O hO hD hx hd (hin d hd).le hdy
      (fun h0 _ _ => absurd (hin 0 h0) (not_lt.mpr hx.le))
  · simp only [allowedBelow, not_exists, not_and, not_le] at hin hout
    obtain ⟨d, hd, hxd⟩ := hin
    exact disc_value_between O hO hD hx hd hxd (hout d hd).le (fun _ e he => hout e he)

include hO in
/-- A lower end that separates two positive points has its center's
value or its radius between their values. -/
theorem lower_end_value_between (e : ValuativeIntervalEnd (K := K)) {c : K} {r : O.ValueGroup}
    (hD : e.disc = openDisc O c r ∨ e.disc = closedDisc O c r) {x y : K} (hx : 0 < x)
    (hout : ¬ allowedAbove (some e) x) (hin : allowedAbove (some e) y) :
    (O.valuation x ≤ O.valuation c ∧ O.valuation c ≤ O.valuation y) ∨
      (O.valuation x ≤ r ∧ r ≤ O.valuation y) := by
  obtain ⟨D, b⟩ := e
  cases b
  · simp only [allowedAbove, not_forall, not_lt] at hin hout
    obtain ⟨d, hd, hxd⟩ := hout
    exact disc_value_between O hO hD hx hd hxd (hin d hd).le (fun _ e he => hin e he)
  · simp only [allowedAbove, not_exists, not_and, not_le] at hin hout
    obtain ⟨d, hd, hdy⟩ := hin
    exact disc_value_between O hO hD hx hd (hout d hd).le hdy
      (fun h0 _ _ => absurd (hout 0 h0) (not_lt.mpr hx.le))

include hO in
/-- Holly normal form of the pullback of a set of values makes the set
constant between the finitely many values of the centers and radii of
the end discs. -/
theorem value_set_constant_of_holly (B : Set O.ValueGroup)
    (holly : UnaryValuativeSet O (O.valuation ⁻¹' B)) :
    ∃ E : Finset O.ValueGroup, (0 : O.ValueGroup) ∈ E ∧
      ∀ γ δ, γ < δ → (∀ e ∈ E, e < γ ∨ δ < e) → (γ ∈ B ↔ δ ∈ B) := by
  classical
  obtain ⟨pieces, hp, -⟩ := existsUnique_hollyDecomposition O hO holly
  have ends (D : pieces) := (hp.1 D.val D.property).2
  choose lo hi hlo hhi heq using ends
  have data (e : ValuativeIntervalEnd (K := K)) (he : IsEndDisc O e.disc) :
      ∃ c : K, ∃ r : O.ValueGroup, e.disc = openDisc O c r ∨ e.disc = closedDisc O c r := by
    rcases he with ⟨c, hc⟩ | ⟨c, r, _, h⟩
    · exact ⟨c, 0, Or.inr (hc.trans
        ((closedDiscCode_zero_points O c).symm.trans (closedDiscCode_points O c 0)))⟩
    · exact ⟨c, r, h⟩
  let vals : Option (ValuativeIntervalEnd (K := K)) → Finset O.ValueGroup
    | none => ∅
    | some e => if h : ∃ c : K, ∃ r : O.ValueGroup, e.disc = openDisc O c r ∨ e.disc = closedDisc O c r
        then {O.valuation h.choose, h.choose_spec.choose} else ∅
  let E : Finset O.ValueGroup := insert 0 (Finset.univ.biUnion (fun D : pieces => vals (lo D) ∪ vals (hi D)))
  refine ⟨E, Finset.mem_insert_self _ _, fun γ δ hγδ gap => ?_⟩
  have endIn (D : pieces) (e : ValuativeIntervalEnd (K := K)) (he : IsEndDisc O e.disc)
      (hside : lo D = some e ∨ hi D = some e) {x y : K}
      (between : let h := data e he
        (O.valuation x ≤ O.valuation h.choose ∧ O.valuation h.choose ≤ O.valuation y) ∨
          (O.valuation x ≤ h.choose_spec.choose ∧ h.choose_spec.choose ≤ O.valuation y))
      (hxγ : O.valuation x = γ) (hyδ : O.valuation y = δ) : False := by
    have mem (w : O.ValueGroup) (hw : w = O.valuation (data e he).choose ∨
        w = (data e he).choose_spec.choose) : w ∈ E := by
      apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨D, Finset.mem_univ _, ?_⟩
      have hv : w ∈ vals (some e) := by
        simp only [vals, data e he, dite_true]
        rcases hw with rfl | rfl <;> simp
      rcases hside with h | h
      · exact Finset.mem_union_left _ (h ▸ hv)
      · exact Finset.mem_union_right _ (h ▸ hv)
    rcases between with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases gap _ (mem _ (Or.inl rfl)) with h | h
      · exact (hxγ ▸ h1).not_gt h
      · exact (hyδ ▸ h2).not_gt h
    · rcases gap _ (mem _ (Or.inr rfl)) with h | h
      · exact (hxγ ▸ h1).not_gt h
      · exact (hyδ ▸ h2).not_gt h
  have γpos : 0 < γ := by
    rcases gap 0 (Finset.mem_insert_self _ _) with h | h
    · exact h
    · exact absurd h (not_lt.mpr zero_le)
  have positive (ρ : O.ValueGroup) (hρ : ρ ≠ 0) : ∃ z : K, 0 < z ∧ O.valuation z = ρ := by
    obtain ⟨z, hz⟩ := O.valuation_surjective ρ
    refine ⟨|z|, abs_pos.mpr (fun h => hρ (by rw [← hz, h, map_zero])), ?_⟩
    rw [valuation_abs, hz]
  obtain ⟨x, hx, hxγ⟩ := positive γ γpos.ne'
  obtain ⟨y, hy, hyδ⟩ := positive δ (γpos.trans hγδ).ne'
  have hxy : x ≤ y := by
    by_contra h
    exact (hyδ ▸ hxγ ▸ valuation_le_of_nonneg_le O hO hy.le (not_le.mp h).le).not_gt hγδ
  have cover := hp.2.1
  constructor
  · intro hγ
    by_contra hδ
    have xU : x ∈ O.valuation ⁻¹' B := by rw [mem_preimage, hxγ]; exact hγ
    have yU : y ∉ O.valuation ⁻¹' B := by rw [mem_preimage, hyδ]; exact hδ
    rw [cover] at xU yU
    obtain ⟨D, hD, xD⟩ := mem_iUnion₂.mp xU
    let D' : pieces := ⟨D, hD⟩
    have xI : x ∈ valuativeInterval (lo D') (hi D') := by rw [← heq D']; exact xD
    have yI : y ∉ valuativeInterval (lo D') (hi D') := fun h =>
      yU (mem_iUnion₂.mpr ⟨D, hD, by have h' := heq D'; change D = _ at h'; rw [h']; exact h⟩)
    have yAbove := allowedAbove_mono' (lo D') hxy xI.1
    have yBelow : ¬ allowedBelow (hi D') y := fun h => yI ⟨yAbove, h⟩
    cases hhiD : hi D' with
    | none => rw [hhiD] at yBelow; exact yBelow trivial
    | some e =>
      have he := hhi D' e (by rw [hhiD]; rfl)
      have xBelow : allowedBelow (some e) x := hhiD ▸ xI.2
      rw [hhiD] at yBelow
      exact endIn D' e he (Or.inr hhiD)
        (upper_end_value_between O hO e (data e he).choose_spec.choose_spec hx xBelow yBelow) hxγ hyδ
  · intro hδ
    by_contra hγ
    have yU : y ∈ O.valuation ⁻¹' B := by rw [mem_preimage, hyδ]; exact hδ
    have xU : x ∉ O.valuation ⁻¹' B := by rw [mem_preimage, hxγ]; exact hγ
    rw [cover] at xU yU
    obtain ⟨D, hD, yD⟩ := mem_iUnion₂.mp yU
    let D' : pieces := ⟨D, hD⟩
    have yI : y ∈ valuativeInterval (lo D') (hi D') := by rw [← heq D']; exact yD
    have xI : x ∉ valuativeInterval (lo D') (hi D') := fun h =>
      xU (mem_iUnion₂.mpr ⟨D, hD, by have h' := heq D'; change D = _ at h'; rw [h']; exact h⟩)
    have xBelow := allowedBelow_anti' (hi D') hxy yI.2
    have xAbove : ¬ allowedAbove (lo D') x := fun h => xI ⟨h, xBelow⟩
    cases hloD : lo D' with
    | none => rw [hloD] at xAbove; exact xAbove trivial
    | some e =>
      have he := hlo D' e (by rw [hloD]; rfl)
      have yAbove : allowedAbove (some e) y := hloD ▸ yI.1
      rw [hloD] at xAbove
      exact endIn D' e he (Or.inl hloD)
        (lower_end_value_between O hO e (data e he).choose_spec.choose_spec hx xAbove yAbove) hxγ hyδ

include hO in
/-- The unary value-group form of van den Dries (1997), Theorem B,
from Holly normal form: a set of values whose pullback to the field is
a finite union of valuative intervals is a finite union of points and
open intervals. -/
theorem value_cells_of_holly (B : Set O.ValueGroup)
    (holly : UnaryValuativeSet O (O.valuation ⁻¹' B)) :
    ∃ C : Finset (Set O.ValueGroup), (∀ T ∈ C, IsUnaryCell T) ∧ B = ⋃ T ∈ C, T := by
  obtain ⟨E, zero, const⟩ := value_set_constant_of_holly O hO B holly
  exact cells_of_constant_off_finite B E (fun γ => ⟨0, zero, zero_le⟩) const

end ValueCells

section FiniteSupport

variable {L : Language} {E : Type*} {J : Language} {A : Type*} [J.Structure A]
  {X : TCsort → Type*} {M : SortedStructure L E X} {I : QuotientInterpretation J L E}

/-- A sorted formula depends only on finitely many of its variables: those
free in its translation into a structure realizing the interpretation. -/
theorem sortedFormula_finite_support (R : RealizesQuotientInterpretation I (A := A) M)
    {Var : TCsort → Type*} (φ : SortedFormula L E Var) :
    ∃ F : Finset (TaggedVar Var), ∀ w w' : ∀ s, Var s → X s,
      (∀ i ∈ F, w i.1 i.2 = w' i.1 i.2) → (φ.realize M w ↔ φ.realize M w') := by
  classical
  let θ := I.translate φ
  refine ⟨θ.freeVarFinset, fun w w' agree => ?_⟩
  let v : TaggedVar Var → A := fun i => (R.surjective i.1 (w i.1 i.2)).choose
  let v' : TaggedVar Var → A := fun i =>
    if i ∈ θ.freeVarFinset then v i else (R.surjective i.1 (w' i.1 i.2)).choose
  have hv : R.assignment v = w := by
    funext s i
    rw [RealizesQuotientInterpretation.assignment_apply]
    exact (R.surjective s (w s i)).choose_spec
  have hv' : R.assignment v' = w' := by
    funext s i
    rw [RealizesQuotientInterpretation.assignment_apply]
    by_cases h : (⟨s, i⟩ : TaggedVar Var) ∈ θ.freeVarFinset
    · simp only [v', h, ite_true]
      exact (R.surjective s (w s i)).choose_spec.trans (agree _ h)
    · simp only [v', h, ite_false]
      exact (R.surjective s (w' s i)).choose_spec
  rw [← hv, ← hv', ← R.realize_translate, ← R.realize_translate]
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := θ) (f := Subtype.val) (v := v)
    (xs := default) v (fun _ => rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := θ) (f := Subtype.val) (v := v)
    (xs := default) v' (fun a => by simp only [v', a.property, ite_true])
  exact h1.symm.trans h2

end FiniteSupport


section Homogeneity

/-- Adding finitely many names keeps a parameter set small. -/
theorem card_sum_finite_le {α : Type u} {β : Type} [Finite β] {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (h : #α ≤ μ) : #(α ⊕ β) ≤ μ := by
  rw [Cardinal.mk_sum, Cardinal.lift_uzero]
  exact Cardinal.add_le_of_le hμ h ((Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0).trans hμ)

variable {J : Language.{u,u}} {K : Type u} [J.Structure K]

/-- Strong homogeneity of a saturated structure over a small parameter
set and a class of finite tuples presented by a formula. If every formula
true of a source tuple and a member of the class is satisfied by some
tuple in a target set and some member of the class, then an automorphism
fixes the parameters, maps the source tuple into the target set and
preserves the class. -/
theorem exists_automorphism_into_target {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (sat : SaturatedExtension.IsSat (L := J) K κ) (hom : SaturatedExtension.IsSH (L := J) K κ)
    (B : Set K) (small : #B ≤ μ) {W I P : Type} [Fintype W] [Fintype I] [Fintype P]
    (C : Set (I → K)) (eqn : J.Formula (I ⊕ I)) (c : I → K) (hc : c ∈ C)
    (sameClass : ∀ c ∈ C, ∀ d, eqn.Realize (Sum.elim c d) ↔ d ∈ C)
    (τ : J.Formula (P ⊕ W)) (p : P → K) (x : W → K)
    (finite : ∀ θ : J.Formula ((B : Type u) ⊕ (W ⊕ I)),
      θ.Realize (Sum.elim Subtype.val (Sum.elim x c)) →
      ∃ z : W → K, ∃ d ∈ C, τ.Realize (Sum.elim p z) ∧
        θ.Realize (Sum.elim Subtype.val (Sum.elim z d))) :
    ∃ g : K ≃[J] K, (∀ b : B, g b.val = b.val) ∧ τ.Realize (Sum.elim p (g ∘ x)) ∧
      (fun z : I → K => g ∘ z) '' C = C := by
  classical
  let n := Fintype.card (W ⊕ I)
  let e := Fintype.equivFin (W ⊕ I)
  let Pa := ((B : Type u) ⊕ P) ⊕ I
  let params : Pa → K := Sum.elim (Sum.elim Subtype.val p) c
  have paSmall : #Pa ≤ μ := card_sum_finite_le hμ (card_sum_finite_le hμ small)
  let zOf (b : Fin n → K) : W → K := fun w => b (e (.inl w))
  let dOf (b : Fin n → K) : I → K := fun i => b (e (.inr i))
  let code : J.Formula (Pa ⊕ Fin n) :=
    eqn.relabel (Sum.elim (fun i => .inl (.inr i)) (fun i => .inr (e (.inr i))))
  let target : J.Formula (Pa ⊕ Fin n) :=
    τ.relabel (Sum.elim (fun q => .inl (.inl (.inr q))) (fun w => .inr (e (.inl w))))
  let move (θ : J.Formula ((B : Type u) ⊕ (W ⊕ I))) : J.Formula (Pa ⊕ Fin n) :=
    θ.relabel (Sum.elim (fun b => .inl (.inl (.inl b))) (fun j => .inr (e j)))
  let source := {θ : J.Formula ((B : Type u) ⊕ (W ⊕ I)) |
    θ.Realize (Sum.elim Subtype.val (Sum.elim x c))}
  let Δ := insert code (insert target (move '' source))
  have evalCode (b : Fin n → K) :
      code.Realize (Sum.elim params b) ↔ eqn.Realize (Sum.elim c (dOf b)) := by
    rw [Formula.realize_relabel]
    apply Iff.of_eq
    congr 1
    funext i
    cases i <;> rfl
  have evalTarget (b : Fin n → K) :
      target.Realize (Sum.elim params b) ↔ τ.Realize (Sum.elim p (zOf b)) := by
    rw [Formula.realize_relabel]
    apply Iff.of_eq
    congr 1
    funext i
    cases i <;> rfl
  have evalMove (θ : J.Formula ((B : Type u) ⊕ (W ⊕ I))) (b : Fin n → K) :
      (move θ).Realize (Sum.elim params b) ↔
        θ.Realize (Sum.elim Subtype.val (Sum.elim (zOf b) (dOf b))) := by
    rw [Formula.realize_relabel]
    apply Iff.of_eq
    congr 1
    funext i
    rcases i with i | i | i <;> rfl
  have finSat : ∀ U : Finset (J.Formula (Pa ⊕ Fin n)), (U : Set _) ⊆ Δ →
      ∃ b : Fin n → K, ∀ φ ∈ U, φ.Realize (Sum.elim params b) := by
    intro U hU
    have hErase : (↑((U.erase code).erase target) : Set _) ⊆ move '' source := by
      intro φ hφ
      obtain ⟨h2, hφ'⟩ := Finset.mem_erase.mp hφ
      obtain ⟨h1, hφU⟩ := Finset.mem_erase.mp hφ'
      exact ((hU hφU).resolve_left h1).resolve_left h2
    obtain ⟨V, hV, moved⟩ := Finset.subset_set_image_iff.mp hErase
    let θ : J.Formula ((B : Type u) ⊕ (W ⊕ I)) := Formula.iInf (fun φ : V => φ.val)
    have hθ : θ.Realize (Sum.elim Subtype.val (Sum.elim x c)) :=
      Formula.realize_iInf.mpr (fun φ => hV φ.property)
    obtain ⟨z, d, hd, hτ, hz⟩ := finite θ hθ
    let b : Fin n → K := Sum.elim z d ∘ e.symm
    have hzb : zOf b = z := funext fun w => by simp [zOf, b]
    have hdb : dOf b = d := funext fun i => by simp [dOf, b]
    refine ⟨b, fun φ hφ => ?_⟩
    by_cases h1 : φ = code
    · subst h1
      rw [evalCode, hdb]
      exact (sameClass c hc d).mpr hd
    by_cases h2 : φ = target
    · subst h2
      rw [evalTarget, hzb]
      exact hτ
    have hmem : φ ∈ (U.erase code).erase target :=
      Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hφ⟩⟩
    rw [← moved] at hmem
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hmem
    rw [evalMove, hzb, hdb]
    exact Formula.realize_iInf.mp hz ⟨ψ, hψ⟩
  obtain ⟨b, hb⟩ := realize_finitely_satisfiable_field_tuple hμ
    (fun _ h => sat.realizesFieldTypes (h.trans_lt hκ)) n paSmall params Δ finSat
  let z := zOf b
  let d := dOf b
  have dC : d ∈ C := (sameClass c hc d).mp ((evalCode b).mp (hb code (Set.mem_insert _ _)))
  have zτ : τ.Realize (Sum.elim p z) :=
    (evalTarget b).mp (hb target (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have transfer (θ : J.Formula ((B : Type u) ⊕ (W ⊕ I))) (h : θ ∈ source) :
      θ.Realize (Sum.elim Subtype.val (Sum.elim z d)) :=
    (evalMove θ b).mp (hb _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨θ, h, rfl⟩)))
  have agree (θ : J.Formula ((B : Type u) ⊕ (W ⊕ I))) :
      θ.Realize (Sum.elim Subtype.val (Sum.elim x c)) ↔
        θ.Realize (Sum.elim Subtype.val (Sum.elim z d)) := by
    refine ⟨transfer θ, fun h => ?_⟩
    by_contra no
    exact (Formula.realize_not.mp (transfer θ.not (Formula.realize_not.mpr no))) h
  let Names := (B : Type u) ⊕ (W ⊕ I)
  have namesSmall : #Names < κ := (card_sum_finite_le hμ small).trans_lt hκ
  have elementary : SaturatedExtension.PartElem (L := J)
      (Sum.elim Subtype.val (Sum.elim x c) : Names → K) (Sum.elim Subtype.val (Sum.elim z d)) := by
    intro k φ a
    have eval (v : Names → K) :
        (φ.toFormula.relabel (Sum.elim id a)).Realize v ↔ φ.Realize v (v ∘ a) := by
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      rfl
    exact (eval _).symm.trans ((agree _).trans (eval _))
  obtain ⟨g, hg⟩ := hom Names _ _ namesSmall elementary
  have gx : g ∘ x = z := funext fun w => hg (.inr (.inl w))
  have gc : g ∘ c = d := funext fun i => hg (.inr (.inr i))
  have preserves (y : I → K) : y ∈ C ↔ g ∘ y ∈ C := by
    have h := g.toElementaryEmbedding.map_formula eqn (Sum.elim c y)
    change eqn.Realize (g ∘ Sum.elim c y) ↔ eqn.Realize (Sum.elim c y) at h
    have assigns : g ∘ Sum.elim c y = Sum.elim d (g ∘ y) := by
      funext i
      cases i with
      | inl i => exact congrFun gc i
      | inr i => rfl
    rw [assigns, sameClass d dC, sameClass c hc] at h
    exact h.symm
  refine ⟨g, fun b => hg (.inl b), gx ▸ zτ, ?_⟩
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (preserves y).mp hy
  · intro hy
    let w := g.symm ∘ y
    have hw : g ∘ w = y := funext fun i => g.apply_symm_apply (y i)
    exact ⟨w, (preserves w).mpr (hw.symm ▸ hy), hw⟩

end Homogeneity


section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- The unary value-group form of van den Dries (1997), Theorem B, in a
canonical model, from Holly normal form: a set of values whose pullback
to the field is definable (with any parameters) is constant between the
elements of a finite set of values containing `0`. -/
theorem canonical_value_set_constant (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier
        {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    ∀ (P : ∀ s, Set (CanonicalSort d.ring s)) (Bv : Set d.ring.ValueGroup),
    SortedDefinableOver d.structureOn P
      {w : fieldAssignment 1 (CanonicalSort d.ring) | d.ring.valuation (w .vf 0) ∈ Bv} →
    ∃ E : Finset d.ring.ValueGroup, (0 : d.ring.ValueGroup) ∈ E ∧
      ∀ γ δ, γ < δ → (∀ e ∈ E, e < γ ∨ δ < e) → (γ ∈ Bv ↔ δ ∈ Bv) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro holly P Bv hBv
  let top : SortedSubstructure d.structureOn := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩
  exact value_set_constant_of_holly d.ring d.convex Bv
    (holly top _ (hBv.mono (fun _ => subset_univ _)))

set_option linter.style.haveILetI false in
/-- Theorem B (unary form) in the shape of the `cells` hypothesis of the
canonical Section 3 results: every set of values whose pullback is
definable in the valued field is a finite union of points and open
intervals. Derived from Holly normal form. -/
theorem canonical_value_cells (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier
        {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    ∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro holly U hU
  exact value_cells_of_holly d.ring d.convex U (canonical_holly_of_field_definition d holly _ hU)

set_option linter.style.haveILetI false in
/-- A field formula over the base field, the field representatives of
the RV coordinates of a point, and a member of the representative class
of the named disc codes and finitely many base RV elements, quantified
existentially over the representatives, defines a set over the
two-sorted base and the codes. -/
theorem rv_coordinates_test_definable (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (S : SortedSubstructure d.structureOn) {m : ℕ} (closed : Fin m → Bool)
      (C : Fin m → DiscCode d.ring) {Q : Type} [Fintype Q] (name : Q → S.carrier .rv) {p q : ℕ}
      (θ : (convexLanguage L).Formula
        ((S.carrier .vf : Type u) ⊕ ((Fin p ⊕ Fin q) ⊕ (Fin m ⊕ (Fin m ⊕ Q))))),
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
      {w : SortedAssignment (CanonicalSort d.ring) (MixedVariables p (Fin q)) |
        ∃ b : Fin q → K, (∀ j, rv d.ring (b j) = w .rv j) ∧
          ∃ a ∈ DiscRVRepresentativeClass d.ring closed C (fun k => (name k).val),
            θ.Realize (Sum.elim Subtype.val (Sum.elim (Sum.elim (w .vf) b) a))} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S m closed C Q _ name p q θ
  classical
  let O := d.ring
  let N := d.structureOn
  let Z := CanonicalSort O
  let V := MixedVariables p (Fin q)
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin m ⊕ V s)
  let Ix := Fin q ⊕ (Fin m ⊕ Q)
  let k := Fintype.card Ix
  let ex := Fintype.equivFin Ix
  let Y := AddSortedBlock W .vf k
  let blk (i : Ix) : SortedTerm L E Y .vf := .var (.inr ⟨ex i, ⟨rfl⟩⟩)
  let tagOf : Ix → SortedTerm L E Y .rv
    | .inl j => .var (.inl (.inr (.inr j)))
    | .inr (.inl i) => .var (.inl (.inr (.inl i)))
    | .inr (.inr k) => .var (.inl (.inl (name k)))
  let eqn (j : Fin k) : SortedFormula L E Y := .equal (rvOfVF (blk (ex.symm j))) (tagOf (ex.symm j))
  let checks := SortedFormula.allOf (List.ofFn eqn)
  let names : ((S.carrier .vf : Type u) ⊕ ((Fin p ⊕ Fin q) ⊕ (Fin m ⊕ (Fin m ⊕ Q)))) ⊕ Fin 0 →
      SortedTerm L E Y .vf :=
    Sum.elim (fun
      | .inl b => .var (.inl (.inl b))
      | .inr (.inl (.inl j)) => .var (.inl (.inr (.inr j)))
      | .inr (.inl (.inr j)) => blk (.inl j)
      | .inr (.inr (.inl i)) => .var (.inl (.inr (.inl i)))
      | .inr (.inr (.inr (.inl i))) => blk (.inr (.inl i))
      | .inr (.inr (.inr (.inr k))) => blk (.inr (.inr k))) Fin.elim0
  let lifted := liftValuedFormula terms.minusOne θ names
  let ψ : SortedFormula L E W := (checks.conjunction lifted).exBlock .vf k
  have h := named_disc_test_of_ex_representatives S terms d.orderedTerms closed C ψ
  convert h using 1
  ext w
  simp only [mem_ofPred_eq]
  have structure_eq : valuedStructureOfSorted d.structureOn (recoveredRing d.structureOn terms.minusOne) =
      convexStructure d.ring L :=
    recoveredValuedStructure_canonical_eq O d.convex d.rvPowers.pow terms.minusOne
      d.orderedTerms.realize_minusOne
  have evalψ (c : Fin m → K) (t : Fin m → RV0 O) :
      ψ.realize N (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s))) ↔
        ∃ bk : Fin k → K, ((∀ j, rv O (bk (ex (.inl j))) = w .rv j) ∧
          (∀ i, rv O (bk (ex (.inr (.inl i)))) = t i) ∧
          (∀ k', rv O (bk (ex (.inr (.inr k')))) = (name k').val)) ∧
          θ.Realize (Sum.elim Subtype.val (Sum.elim (Sum.elim (w .vf) (fun j => bk (ex (.inl j))))
            (Sum.elim c (Sum.elim (fun i => bk (ex (.inr (.inl i))))
              (fun k' => bk (ex (.inr (.inr k')))))))) := by
    let v (s : TCsort) : W s → Z s := Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (w s))
    change ((checks.conjunction lifted).exBlock .vf k).realize N v ↔ _
    rw [SortedFormula.realize_exBlock]
    refine exists_congr fun bk => ?_
    rw [SortedFormula.realize_conjunction]
    apply and_congr
    · let tagVal : Ix → RV0 O
        | .inl j => w .rv j
        | .inr (.inl i) => t i
        | .inr (.inr k') => (name k').val
      have one (j : Fin k) : (eqn j).realize N (appendSortedBlock v bk) ↔
          rv O (bk j) = tagVal (ex.symm j) := by
        simp only [eqn, rvOfVF, blk, SortedFormula.realize, SortedTerm.realize,
          SortedStructure.funMap_rv, Fin.cases_zero, appendSortedBlock, Equiv.apply_symm_apply]
        rw [show N.rvMap (bk j) = rv O (bk j) from
          canonicalStructure_rvMap (L := L) O d.convex d.rvPowers.pow (bk j)]
        rcases ex.symm j with j' | i | k' <;> rfl
      simp only [checks, SortedFormula.realize_allOf, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, one]
      constructor
      · intro all
        refine ⟨fun j => ?_, fun i => ?_, fun k' => ?_⟩
        · simpa using all (ex (.inl j))
        · simpa using all (ex (.inr (.inl i)))
        · simpa using all (ex (.inr (.inr k')))
      · rintro ⟨h1, h2, h3⟩ j
        obtain ⟨i, rfl⟩ := ex.surjective j
        rw [Equiv.symm_apply_apply]
        rcases i with j' | i | k'
        · exact h1 j'
        · exact h2 i
        · exact h3 k'
    · dsimp only [lifted]
      rw [realize_liftValuedFormula, structure_eq, Formula.boundedFormula_realize_eq_realize]
      apply Iff.of_eq
      congr 1
      funext i
      rcases i with b | (j | j) | (i | i | k') <;> rfl
  constructor
  · rintro ⟨b, hb, a, ha, hθ⟩
    let c : Fin m → K := fun i => a (.inl i)
    let t : Fin m → RV0 O := fun i => rv O (a (.inr (.inl i)))
    have rep : representsDiscTuple O closed C c t := fun i => by
      simpa only [c, t, unsignedValue_rv] using ha.1 i
    let bk : Fin k → K := Sum.elim b (fun i => a (.inr i)) ∘ ex.symm
    have key : Sum.elim (Sum.elim (w .vf) (fun j => bk (ex (.inl j))))
        (Sum.elim c (Sum.elim (fun i => bk (ex (.inr (.inl i))))
          (fun k' => bk (ex (.inr (.inr k')))))) = Sum.elim (Sum.elim (w .vf) b) a := by
      funext i
      rcases i with (j | j) | (i | i | k') <;> simp [bk, c]
    refine ⟨c, t, rep, (evalψ c t).mpr ⟨bk, ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro j; simpa [bk] using hb j
    · intro i; simp [bk, t]
    · intro k'; simpa [bk] using ha.2 k'
    · rw [key]; exact hθ
  · rintro ⟨c, t, rep, hψ⟩
    obtain ⟨bk, ⟨h1, h2, h3⟩, hθ⟩ := (evalψ c t).mp hψ
    refine ⟨fun j => bk (ex (.inl j)), h1, Sum.elim c (Sum.elim (fun i => bk (ex (.inr (.inl i))))
      (fun k' => bk (ex (.inr (.inr k'))))), ⟨fun i => ?_, fun k' => h3 k'⟩, hθ⟩
    have e := congrArg (unsignedValue O) (h2 i)
    rw [unsignedValue_rv] at e
    change (C i).points O = (if closed i then closedDisc else openDisc) O (c i)
      (O.valuation (bk (ex (.inr (.inl i)))))
    rw [e]
    exact rep i

set_option linter.style.haveILetI false in
/-- An automorphism of the valued field of a canonical model induces an
ordered automorphism of the value group. -/
theorem canonical_value_equiv_of_automorphism (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := convexStructure d.ring L
    ∀ g : K ≃[convexLanguage L] K, ∃ ĝ : d.ring.ValueGroup ≃*o d.ring.ValueGroup,
      ∀ z, d.ring.valuation (g z) = ĝ (d.ring.valuation z) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := convexStructure d.ring L
  intro g
  let plain : K ↪[L] K :=
    { toFun := g
      inj' := g.injective
      map_fun' := fun s a => g.map_fun (.inl s) a
      map_rel' := fun s a => g.map_rel (.inl s) a }
  let ringMap := ringHomOfFieldEmbedding terms d.orderedTerms d.orderedTerms plain
  have hmap (x : K) : ringMap x = g x :=
    ringHomOfFieldEmbedding_apply terms d.orderedTerms d.orderedTerms plain x
  let e : K ≃+* K := RingEquiv.ofBijective ringMap ⟨fun a b h => g.injective (by rwa [hmap, hmap] at h),
    fun y => ⟨g.symm y, (hmap _).trans (g.apply_symm_apply y)⟩⟩
  have he (z : K) : e z = g z := (RingEquiv.ofBijective_apply _ _ z).trans (hmap z)
  have respects : RespectsValuationRing d.ring d.ring e.toRingHom := by
    intro a
    rw [show e.toRingHom a = g a from he a]
    exact g.map_rel (.inr .mem) (fun _ => a)
  exact ⟨valuationRingEquiv d.ring e respects, fun z => by
    rw [← he z]
    exact (valuationRingEquiv_valuation d.ring e respects z).symm⟩

set_option linter.style.haveILetI false in
/-- Two points of an atom in a product of the sorts VF and RV, over a
small two-sorted base and named disc codes, are conjugate by an
automorphism of the canonical structure fixing the base field, any given
finite family of base RV elements and the codes. The automorphism acts
on the value group by an ordered automorphism. -/
theorem canonical_automorphism_of_atom {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) ≤ μ →
    ∀ {m : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode d.ring) (c₀ : Fin m → K)
      (t₀ : Fin m → RV0 d.ring), representsDiscTuple d.ring closed C c₀ t₀ →
    ∀ {Q : Type} [Fintype Q] (name : Q → S.carrier .rv) {p q : ℕ}
      (A : Set (SortedAssignment (CanonicalSort d.ring) (MixedVariables p (Fin q)))),
    GeneratesType {U | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow
      S.carrier closed C U} A →
    ∀ x ∈ A, ∀ y ∈ A, ∃ (σ : SortedIsomorphism d.structureOn d.structureOn)
      (ĝ : d.ring.ValueGroup ≃*o d.ring.ValueGroup),
      (∀ b ∈ S.carrier .vf, σ.toEmbedding .vf b = b) ∧
      (∀ k, σ.toEmbedding .rv (name k).val = (name k).val) ∧
      (∀ c t, representsDiscTuple d.ring closed C c t ↔ representsDiscTuple d.ring closed C
        (fun i => σ.toEmbedding .vf (c i)) (fun i => σ.toEmbedding .rv (t i))) ∧
      (∀ w, unsignedValue d.ring (σ.toEmbedding .rv w) = ĝ (unsignedValue d.ring w)) ∧
      (fun s i => σ.toEmbedding s (x s i)) = y := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat hom S small m closed C c₀ t₀ rep Q _ name p q A atom x hx y hy
  classical
  let O := d.ring
  obtain ⟨R, idVF, repRV, _⟩ := d.realizes_interpretedTheory hd presentation
  have hF := (d.orderedTerms.valued O).toInterpretsFieldTerms
  let Ix := Fin m ⊕ (Fin m ⊕ Q)
  let Cl := DiscRVRepresentativeClass O closed C (fun k => (name k).val)
  obtain ⟨eqn, eqnSpec⟩ := discRVRepresentativeClass_formula O hF closed C (fun k => (name k).val)
  obtain ⟨a₀, ha₀⟩ := discRVRepresentativeClass_nonempty O rep (fun k => (name k).val)
  choose ax hax using fun j : Fin q => rv_surjective O (x .rv j)
  choose ay hay using fun j : Fin q => rv_surjective O (y .rv j)
  let x' : Fin p ⊕ Fin q → K := Sum.elim (x .vf) ax
  let pr : Fin p ⊕ Fin q → K := Sum.elim (y .vf) ay
  let τ : (convexLanguage L).Formula ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) :=
    Formula.iInf (fun w : Fin p ⊕ Fin q => match w with
      | .inl j => (Term.var (.inr (.inl j))).equal (Term.var (.inl (.inl j)))
      | .inr j => rvEqualFormula terms.valued.toFieldTerms (.var (.inr (.inr j))) (.var (.inl (.inr j))))
  have τEval (z : Fin p ⊕ Fin q → K) : τ.Realize (Sum.elim pr z) ↔
      (∀ j, z (.inl j) = y .vf j) ∧ ∀ j, rv O (z (.inr j)) = y .rv j := by
    rw [Formula.realize_iInf]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := h (.inl j)
        simpa [Formula.realize_equal, pr] using this
      · have := h (.inr j)
        rw [realize_rvEqualFormula O hF] at this
        simpa [pr, hay] using this
    · rintro ⟨h1, h2⟩ w
      rcases w with j | j
      · simp [Formula.realize_equal, pr, h1 j]
      · change (rvEqualFormula terms.valued.toFieldTerms _ _).Realize _
        rw [realize_rvEqualFormula O hF]
        simpa [pr, hay] using h2 j
  have finite : ∀ θ : (convexLanguage L).Formula ((S.carrier .vf : Type u) ⊕ ((Fin p ⊕ Fin q) ⊕ Ix)),
      θ.Realize (Sum.elim Subtype.val (Sum.elim x' a₀)) →
      ∃ z : Fin p ⊕ Fin q → K, ∃ dd ∈ Cl, τ.Realize (Sum.elim pr z) ∧
        θ.Realize (Sum.elim Subtype.val (Sum.elim z dd)) := by
    intro θ hθ
    have hdef := rv_coordinates_test_definable d S closed C name θ
    have xD : x ∈ {w : SortedAssignment (CanonicalSort O) (MixedVariables p (Fin q)) |
        ∃ b : Fin q → K, (∀ j, rv O (b j) = w .rv j) ∧
          ∃ a ∈ DiscRVRepresentativeClass O closed C (fun k => (name k).val),
            θ.Realize (Sum.elim Subtype.val (Sum.elim (Sum.elim (w .vf) b) a))} :=
      ⟨ax, hax, a₀, ha₀, hθ⟩
    obtain ⟨bb, hbb, dd, hdd, hθy⟩ := (atom.uniform _ hdef x hx y hy).mp xD
    exact ⟨Sum.elim (y .vf) bb, dd, hdd, (τEval _).mpr ⟨fun _ => rfl, hbb⟩, hθy⟩
  obtain ⟨g, gfix, gτ, gC⟩ := exists_automorphism_into_target hμ hκ sat hom (S.carrier .vf) small
    Cl eqn a₀ ha₀ eqnSpec τ pr x' finite
  obtain ⟨σ, hσ⟩ := exists_sortedIsomorphism_of_interpreted_automorphism _ R g
  have σvf (z : K) : σ.toEmbedding .vf z = g z := by
    have h := hσ .vf z
    rwa [idVF, idVF] at h
  have σrv (z : K) : σ.toEmbedding .rv (rv O z) = rv O (g z) := by
    have h := hσ .rv z
    rwa [repRV, repRV] at h
  obtain ⟨ĝ, hĝ⟩ := canonical_value_equiv_of_automorphism d g
  obtain ⟨gx1, gx2⟩ := (τEval _).mp gτ
  have inCl (dd : Ix → K) (h : dd ∈ Cl) : g ∘ dd ∈ Cl := gC ▸ ⟨dd, h, rfl⟩
  have fromCl (dd : Ix → K) (h : g ∘ dd ∈ Cl) : dd ∈ Cl := by
    rw [← gC] at h
    obtain ⟨b, hb, he⟩ := h
    have hbd : b = dd := funext fun i => g.injective (congrFun he i)
    exact hbd ▸ hb
  refine ⟨σ, ĝ, fun b hb => (σvf b).trans (gfix ⟨b, hb⟩), fun k => ?_, fun c t => ?_,
    fun w => ?_, ?_⟩
  · have e1 : rv O (a₀ (.inr (.inr k))) = (name k).val := ha₀.2 k
    have e2 : rv O (g (a₀ (.inr (.inr k)))) = (name k).val := (inCl a₀ ha₀).2 k
    calc σ.toEmbedding .rv (name k).val = σ.toEmbedding .rv (rv O (a₀ (.inr (.inr k)))) := by rw [e1]
      _ = rv O (g (a₀ (.inr (.inr k)))) := σrv _
      _ = (name k).val := e2
  · choose r hr using fun i => rv_surjective O (t i)
    let a : Ix → K := Sum.elim c (Sum.elim r (fun k => a₀ (.inr (.inr k))))
    have left : representsDiscTuple O closed C c t ↔ a ∈ Cl := by
      constructor
      · intro h
        refine ⟨fun i => ?_, fun k => ha₀.2 k⟩
        have := h i
        rw [← hr i, unsignedValue_rv] at this
        exact this
      · intro h i
        have := h.1 i
        rw [← hr i, unsignedValue_rv]
        exact this
    have right : representsDiscTuple O closed C (fun i => σ.toEmbedding .vf (c i))
        (fun i => σ.toEmbedding .rv (t i)) ↔ g ∘ a ∈ Cl := by
      constructor
      · intro h
        refine ⟨fun i => ?_, fun k => (inCl a₀ ha₀).2 k⟩
        have hi : (C i).points O = (if closed i then closedDisc else openDisc) O
            (σ.toEmbedding .vf (c i)) (unsignedValue O (σ.toEmbedding .rv (t i))) := h i
        rw [← hr i, σrv, σvf, unsignedValue_rv] at hi
        exact hi
      · intro h i
        have hi := h.1 i
        show (C i).points O = (if closed i then closedDisc else openDisc) O
            (σ.toEmbedding .vf (c i)) (unsignedValue O (σ.toEmbedding .rv (t i)))
        rw [← hr i, σrv, σvf, unsignedValue_rv]
        exact hi
    rw [left, right]
    exact ⟨inCl a, fromCl a⟩
  · obtain ⟨z, rfl⟩ := rv_surjective O w
    rw [σrv, unsignedValue_rv, unsignedValue_rv, hĝ]
  · funext s i
    cases s with
    | vf => exact (σvf _).trans (gx1 i)
    | rv =>
      rw [← hax i, σrv]
      exact gx2 i


/-- Lemma 3.12, first assertion, over every small two-sorted base of a
canonical model with a nontrivial value, possibly with named disc codes:
a set `A` of points of `VF^p × RV^q` that is atomic over the base `S` and
the codes `C` remains atomic after also naming any value `γ`. The value
is named as the code of the closed disc of radius `γ` about `0`. -/
@[expose] def CanonicalAtomicValues (d : CanonicalQEModel T Tv terms graph K)
    (μ : Cardinal.{u}) : Prop :=
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    (∃ t : S.carrier .rv, t.val ≠ 0 ∧ unsignedValue d.ring t.val ≠ 1) →
  ∀ {m : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode d.ring) (c₀ : Fin m → K)
    (t₀ : Fin m → RV0 d.ring), representsDiscTuple d.ring closed C c₀ t₀ →
  ∀ {p q : ℕ} (A : Set (SortedAssignment (CanonicalSort d.ring) (MixedVariables p (Fin q)))),
    AtomicOver {U | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow
      S.carrier closed C U} A →
  ∀ γ : d.ring.ValueGroup,
    AtomicOver {U | definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow
      S.carrier (Fin.append closed ![true]) (Fin.append C ![closedDiscCode d.ring 0 γ]) U} A

set_option linter.style.haveILetI false in
/-- Lemma 3.12, first assertion, in a canonical model that is saturated
and strongly homogeneous as a valued field, from Holly normal form for
unary sets with arbitrary parameters. -/
theorem canonical_atomic_after_naming_value_of_saturation {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSat (L := convexLanguage L) K κ →
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ (B : SortedSubstructure d.structureOn) (U : Set K),
      SortedDefinableOver d.structureOn B.carrier
        {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    CanonicalAtomicValues d μ := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro sat hom holly S small val m closed C c₀ t₀ rep p q A atom γ
  classical
  let O := d.ring
  let M := d.structureOn
  let Z := CanonicalSort O
  let V := MixedVariables p (Fin q)
  have nd : O.valuation.IsNontrivial := by
    letI := residueLinearOrder d.ring d.convex
    letI := Preorder.topology K
    letI := Preorder.topology (Residue d.ring)
    exact hd.1.nontrivial
  letI := d.powers.value_denselyOrdered O nd
  have noMax : NoMaxOrder O.ValueGroup := by
    obtain ⟨x, hx, sm⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp nd
    have large : 1 < (O.valuation x)⁻¹ :=
      (one_lt_inv₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hx))).mpr sm
    refine ⟨fun v => ?_⟩
    by_cases hv : v = 0
    · exact ⟨1, hv ▸ zero_lt_one⟩
    · exact ⟨v * (O.valuation x)⁻¹,
        by simpa only [mul_one] using mul_lt_mul_of_pos_left large (pos_iff_ne_zero.mpr hv)⟩
  have vfSmall : #(S.carrier .vf) ≤ μ :=
    (Cardinal.mk_le_of_injective (f := fun x : S.carrier .vf =>
      (⟨.vf, x⟩ : TaggedVar (fun s => (S.carrier s : Type u))))
      (fun _ _ h => by cases h; rfl)).trans small
  have zeroBase : (0 : K) ∈ S.carrier .vf := by
    let fld := vfReductOfSortedSubstructure d.ring d.convex d.rvPowers.pow S
    exact (mem_subfieldOfFieldSubstructure terms d.orderedTerms fld _).mp (zero_mem _)
  obtain ⟨t0, t0ne, t0val⟩ := val
  refine ⟨definableWithDiscParameters_reindex (Fin.castAdd 1) (fun i => Fin.append_left _ _ i)
    (fun i => Fin.append_left _ _ i) atom.1, atom.2.nonempty, fun U hU x hx y hy => ?_⟩
  have defA := atom.1
  obtain ⟨φ, hφ⟩ := hU
  obtain ⟨α, hα⟩ := atom.1
  obtain ⟨R, -, -, -⟩ := d.realizes_interpretedTheory hd presentation
  obtain ⟨Fα, hFα⟩ := sortedFormula_finite_support R α
  obtain ⟨Fφ, hFφ⟩ := sortedFormula_finite_support R φ
  -- the finitely many base RV elements used, and the nontrivial one
  let Qs : Set (S.carrier .rv) :=
    {t | (⟨.rv, .inl t⟩ : TaggedVar (fun s => (S.carrier s : Type u) ⊕ (Fin m ⊕ V s))) ∈ Fα} ∪
    {t | (⟨.rv, .inl t⟩ : TaggedVar (fun s => (S.carrier s : Type u) ⊕ (Fin (m + 1) ⊕ V s))) ∈ Fφ} ∪
    {t0}
  have Qfin : Qs.Finite := by
    refine ((Fα.finite_toSet.preimage ?_).union (Fφ.finite_toSet.preimage ?_)).union
      (finite_singleton _)
    · intro a _ b _ h
      simpa using h
    · intro a _ b _ h
      simpa using h
  letI : Fintype Qs := Qfin.fintype
  -- the automorphisms used to move points of the atom
  let Good (σ : SortedIsomorphism M M) (ĝ : O.ValueGroup ≃*o O.ValueGroup) : Prop :=
    (∀ b ∈ S.carrier .vf, σ.toEmbedding .vf b = b) ∧
    (∀ k : Qs, σ.toEmbedding .rv k.val.val = k.val.val) ∧
    (∀ c t, representsDiscTuple O closed C c t ↔ representsDiscTuple O closed C
      (fun i => σ.toEmbedding .vf (c i)) (fun i => σ.toEmbedding .rv (t i))) ∧
    (∀ w, unsignedValue O (σ.toEmbedding .rv w) = ĝ (unsignedValue O w))
  let Idx := {pr : SortedIsomorphism M M × (O.ValueGroup ≃*o O.ValueGroup) // Good pr.1 pr.2}
  let act (σ : SortedIsomorphism M M) (z : SortedAssignment Z V) : SortedAssignment Z V :=
    fun s j => σ.toEmbedding s (z s j)
  have actBij (σ : SortedIsomorphism M M) : Function.Bijective (act σ) :=
    ⟨fun a b h => funext fun s => funext fun j =>
      (σ.toEmbedding s).injective (congrFun (congrFun h s) j),
     fun w => ⟨fun s j => (σ.surjective s (w s j)).choose,
      funext fun s => funext fun j => (σ.surjective s (w s j)).choose_spec⟩⟩
  let move (i : Idx) : SortedAssignment Z V ≃ SortedAssignment Z V :=
    Equiv.ofBijective (act i.val.1) (actBij i.val.1)
  -- the relation tested at a value
  let assign (c : Fin m → K) (t : Fin m → RV0 O) (w : RV0 O) (z : SortedAssignment Z V) (s : TCsort) :
      (S.carrier s : Type u) ⊕ (Fin (m + 1) ⊕ V s) → Z s :=
    Sum.elim Subtype.val (Sum.elim (discAssignment O (Fin.append c ![0]) (Fin.append t ![w]) s) (z s))
  let Rel (z : SortedAssignment Z V) (ρ : O.ValueGroup) : Prop :=
    ∃ c t, representsDiscTuple O closed C c t ∧ ∃ w, unsignedValue O w = ρ ∧ φ.realize M (assign c t w z)
  have newRep (c : Fin m → K) (t : Fin m → RV0 O) (w : RV0 O)
      (hct : representsDiscTuple O closed C c t) (hw : unsignedValue O w = γ) :
      representsDiscTuple O (Fin.append closed ![true]) (Fin.append C ![closedDiscCode O 0 γ])
        (Fin.append c ![0]) (Fin.append t ![w]) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact hct i
    · rw [Fin.fin_one_eq_zero j]
      simp [hw]
  obtain ⟨bγ, hbγ⟩ := O.valuation_surjective γ
  have relγ (z : SortedAssignment Z V) : Rel z γ ↔ z ∈ U := by
    constructor
    · rintro ⟨c, t, hct, w, hw, h⟩
      exact (hφ _ _ (newRep c t w hct hw) z).mpr h
    · intro hz
      have hw : unsignedValue O (rv O bγ) = γ := by rw [unsignedValue_rv, hbγ]
      exact ⟨c₀, t₀, rep, rv O bγ, hw, (hφ _ _ (newRep _ _ _ rep hw) z).mp hz⟩
  -- the automorphisms preserve the atom
  have pres (i : Idx) (z : SortedAssignment Z V) : move i z ∈ A ↔ z ∈ A := by
    obtain ⟨⟨σ, ĝ⟩, hvf, hrv, hrep, -⟩ := i
    change act σ z ∈ A ↔ z ∈ A
    rw [hα c₀ t₀ rep z, hα _ _ ((hrep c₀ t₀).mp rep) (act σ z)]
    refine (hFα _ _ ?_).trans (σ.realize_iff α _)
    rintro ⟨s, j⟩ hj
    rw [SortedEmbedding.mapAssignment_apply]
    rcases j with b | k | k
    · cases s with
      | vf => exact (hvf b.val b.property).symm
      | rv => exact (hrv ⟨b, Or.inl (Or.inl hj)⟩).symm
    · cases s <;> rfl
    · cases s <;> rfl
  -- the automorphisms transport the relation
  have transport (i : Idx) (c : Fin m → K) (t : Fin m → RV0 O) (w : RV0 O) (z : SortedAssignment Z V) :
      φ.realize M (assign c t w z) ↔ φ.realize M (assign (fun k => i.val.1.toEmbedding .vf (c k))
        (fun k => i.val.1.toEmbedding .rv (t k)) (i.val.1.toEmbedding .rv w) (act i.val.1 z)) := by
    obtain ⟨⟨σ, ĝ⟩, hvf, hrv, -, -⟩ := i
    refine (σ.realize_iff φ _).symm.trans (hFφ _ _ ?_)
    rintro ⟨s, j⟩ hj
    rw [SortedEmbedding.mapAssignment_apply]
    rcases j with b | k | k
    · cases s with
      | vf => exact hvf b.val b.property
      | rv => exact hrv ⟨b, Or.inl (Or.inr hj)⟩
    · cases s with
      | vf =>
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_left]
        · rw [Fin.fin_one_eq_zero k]
          simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_right,
            Matrix.cons_val_zero]
          exact hvf 0 zeroBase
      | rv =>
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_left]
        · rw [Fin.fin_one_eq_zero k]
          simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_right,
            Matrix.cons_val_zero]
    · cases s <;> rfl
  have equiv (i : Idx) (z : SortedAssignment Z V) (ρ : O.ValueGroup) :
      Rel (move i z) (i.val.2 ρ) ↔ Rel z ρ := by
    obtain ⟨⟨σ, ĝ⟩, hvf, hrv, hrep, hval⟩ := i
    constructor
    · rintro ⟨c, t, hct, w, hw, h⟩
      let inv (s : TCsort) (e : Z s) : Z s := (σ.surjective s e).choose
      have hinv (s : TCsort) (e : Z s) : σ.toEmbedding s (inv s e) = e :=
        (σ.surjective s e).choose_spec
      have hc : (fun k => σ.toEmbedding .vf (inv .vf (c k))) = c := funext fun k => hinv _ _
      have ht : (fun k => σ.toEmbedding .rv (inv .rv (t k))) = t := funext fun k => hinv _ _
      refine ⟨fun k => inv .vf (c k), fun k => inv .rv (t k), (hrep _ _).mpr (by rw [hc, ht]; exact hct),
        inv .rv w, ?_, ?_⟩
      · have h1 := hval (inv .rv w)
        simp only at h1
        rw [hinv] at h1
        exact EquivLike.injective ĝ (h1.symm.trans hw)
      · have tr := transport ⟨(σ, ĝ), hvf, hrv, hrep, hval⟩ (fun k => inv .vf (c k))
          (fun k => inv .rv (t k)) (inv .rv w) z
        simp only at tr
        rw [hc, ht, hinv] at tr
        exact tr.mpr h
    · rintro ⟨c, t, hct, w, hw, h⟩
      refine ⟨fun k => σ.toEmbedding .vf (c k), fun k => σ.toEmbedding .rv (t k),
        (hrep c t).mp hct, σ.toEmbedding .rv w, by rw [hval, hw], ?_⟩
      exact (transport ⟨(σ, ĝ), hvf, hrv, hrep, hval⟩ c t w z).mp h
  -- any two points of the atom are conjugate
  have trans : ∀ z ∈ A, ∀ w ∈ A, ∃ i, move i z = w := by
    intro z hz w hw
    let eQ := Fintype.equivFin Qs
    obtain ⟨σ, ĝ, h1, h2, h3, h4, h5⟩ := canonical_automorphism_of_atom d hd presentation hμ hκ sat hom
      S vfSmall closed C c₀ t₀ rep (fun k : Fin (Fintype.card Qs) => (eQ.symm k).val) A atom.2 z hz w hw
    refine ⟨⟨(σ, ĝ), h1, fun k => ?_, h3, h4⟩, h5⟩
    have h := h2 (eQ k)
    rwa [Equiv.symm_apply_apply] at h
  -- the nontrivial step of the base is fixed
  let s0 := unsignedValue O t0.val
  have s0ne : s0 ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := rv_surjective O t0.val
    have hz0 : O.valuation z = 0 := by rw [← unsignedValue_rv, hz]; exact h
    exact t0ne (hz ▸ (rv_eq_zero_iff O).mpr ((map_eq_zero O.valuation).mp hz0))
  let step := if 1 < s0 then s0 else s0⁻¹
  have hs : 1 < step := by
    by_cases h : 1 < s0
    · simp only [step, h, ite_true]
    · simp only [step, h, ite_false]
      exact (one_lt_inv₀ (pos_iff_ne_zero.mpr s0ne)).mpr (lt_of_le_of_ne (not_lt.mp h) t0val)
  have fixed (i : Idx) : i.val.2 step = step := by
    obtain ⟨⟨σ, ĝ⟩, -, hrv, -, hval⟩ := i
    have h0 : ĝ s0 = s0 :=
      (hval t0.val).symm.trans (congrArg (unsignedValue O) (hrv ⟨t0, Or.inr rfl⟩))
    change ĝ step = step
    by_cases h : 1 < s0
    · simp only [step, h, ite_true]; exact h0
    · simp only [step, h, ite_false]
      change ĝ.toMulEquiv s0⁻¹ = s0⁻¹
      rw [map_inv₀]
      exact congrArg _ h0
  -- the bad values form a definable set of values
  let Bad := {s | (∃ x ∈ A, Rel x s) ∧ ∃ y ∈ A, ¬Rel y s}
  let W2 := SumVariables (MixedVariables 1 Empty) V
  let Wψ (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin m ⊕ W2 s)
  let Y := AddSortedBlock Wψ .rv 1
  let rφ (s : TCsort) : (S.carrier s : Type u) ⊕ (Fin (m + 1) ⊕ V s) → SortedTerm L E Y s
    | .inl b => .var (.inl (.inl b))
    | .inr (.inl i) => match s with
      | .vf => Fin.addCases (motive := fun _ => SortedTerm L E Y .vf)
          (fun i => .var (.inl (.inr (.inl i)))) (fun _ => .var (.inl (.inl ⟨0, zeroBase⟩))) i
      | .rv => Fin.addCases (motive := fun _ => SortedTerm L E Y .rv)
          (fun i => .var (.inl (.inr (.inl i)))) (fun _ => .var (.inr ⟨0, ⟨rfl⟩⟩)) i
    | .inr (.inr j) => .var (.inl (.inr (.inr (.inr j))))
  let ψ : SortedFormula L E Wψ :=
    ((rvSameUnsignedValueFormula (.var (.inr ⟨0, ⟨rfl⟩⟩))
      (rvOfVF (.var (.inl (.inr (.inr (.inl (0 : Fin 1)))))))).conjunction
      (substituteSortedTerms rφ φ)).exBlock .rv 1
  have hG := named_disc_test_of_ex_representatives S terms d.orderedTerms closed C ψ
  have evalψ (c : Fin m → K) (t : Fin m → RV0 O) (zz : ∀ s, W2 s → Z s) :
      ψ.realize M (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (zz s))) ↔
        ∃ w, unsignedValue O w = O.valuation (zz .vf (.inl 0)) ∧
          φ.realize M (assign c t w (fun s => zz s ∘ Sum.inr)) := by
    rw [SortedFormula.realize_exBlock]
    constructor
    · rintro ⟨u, hu⟩
      rw [SortedFormula.realize_conjunction] at hu
      refine ⟨u 0, ?_, ?_⟩
      · have h := (realize_rvSameUnsignedValueFormula O d.convex d.rvPowers.pow _ _ _).mp hu.1
        refine h.trans ?_
        simp only [rvOfVF, SortedTerm.realize, SortedStructure.funMap_rv, Fin.cases_zero]
        rw [canonicalStructure_rvMap (L := L) O d.convex d.rvPowers.pow, unsignedValue_rv]
        rfl
      · have h := (realize_substituteSortedTerms M φ rφ _).mp hu.2
        convert h using 1
        funext s j
        rcases j with b | k | k
        · rfl
        · cases s with
          | vf =>
            refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_left, rφ,
                Fin.addCases_left]
              rfl
            · rw [Fin.fin_one_eq_zero k]
              simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_right, rφ,
                Fin.addCases_right, Matrix.cons_val_zero]
              rfl
          | rv =>
            refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_left, rφ,
                Fin.addCases_left]
              rfl
            · rw [Fin.fin_one_eq_zero k]
              simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_right, rφ,
                Fin.addCases_right, Matrix.cons_val_zero]
              rfl
        · cases s <;> rfl
    · rintro ⟨w, hw, h⟩
      refine ⟨fun _ => w, ?_⟩
      rw [SortedFormula.realize_conjunction]
      constructor
      · refine (realize_rvSameUnsignedValueFormula O d.convex d.rvPowers.pow _ _ _).mpr (hw.trans ?_)
        simp only [rvOfVF, SortedTerm.realize, SortedStructure.funMap_rv, Fin.cases_zero]
        rw [canonicalStructure_rvMap (L := L) O d.convex d.rvPowers.pow, unsignedValue_rv]
        rfl
      · refine (realize_substituteSortedTerms M φ rφ _).mpr ?_
        convert h using 1
        funext s j
        rcases j with b | k | k
        · rfl
        · cases s with
          | vf =>
            refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_left, rφ,
                Fin.addCases_left]
              rfl
            · rw [Fin.fin_one_eq_zero k]
              simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_right, rφ,
                Fin.addCases_right, Matrix.cons_val_zero]
              rfl
          | rv =>
            refine Fin.addCases (fun k => ?_) (fun k => ?_) k
            · simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_left, rφ,
                Fin.addCases_left]
              rfl
            · rw [Fin.fin_one_eq_zero k]
              simp only [assign, discAssignment, Sum.elim_inr, Sum.elim_inl, Fin.append_right, rφ,
                Fin.addCases_right, Matrix.cons_val_zero]
              rfl
        · cases s <;> rfl
  let P0 : ∀ s, Set (Z s) := fun s => S.carrier s ∪ range (discAssignment O c₀ t₀ s)
  have hGset : SortedDefinableOver M P0
      {zz : SortedAssignment Z W2 | Rel (fun s => zz s ∘ Sum.inr) (O.valuation (zz .vf (.inl 0)))} := by
    have h := hG.withRepresentatives O d.convex d.rvPowers.pow rep
    have hset : {zz : SortedAssignment Z W2 | Rel (fun s => zz s ∘ Sum.inr)
        (O.valuation (zz .vf (.inl 0)))} = {zz : ∀ s, W2 s → Z s | ∃ c t,
          representsDiscTuple O closed C c t ∧
          ψ.realize M (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (zz s)))} := by
      ext zz
      simp only [mem_ofPred_eq, evalψ]
      constructor
      · rintro ⟨c, t, hct, w, hw, h⟩
        exact ⟨c, t, hct, w, hw, h⟩
      · rintro ⟨c, t, hct, w, hw, h⟩
        exact ⟨c, t, hct, w, hw, h⟩
    rw [hset]
    exact h
  have hA0 : SortedDefinableOver M P0 A := defA.withRepresentatives O d.convex d.rvPowers.pow rep
  let Rrel (w : SortedAssignment Z (MixedVariables 1 Empty)) (z : SortedAssignment Z V) : Prop :=
    Rel z (O.valuation (w .vf 0))
  have hR : DefinableRelation M P0 Rrel := hGset
  have hRc : DefinableRelation M P0 (fun w z => ¬ Rrel w z) := hGset.compl
  have hBad : SortedDefinableOver M P0
      {w : fieldAssignment 1 (CanonicalSort d.ring) | d.ring.valuation (w .vf 0) ∈ Bad} := by
    have h := (DefinableRelation.preimage hR hA0).inter (DefinableRelation.preimage hRc hA0)
    convert h using 1
    ext w
    exact Iff.rfl
  obtain ⟨Ev, zeroE, const⟩ := canonical_value_set_constant d holly P0 Bad hBad
  have cells : ∀ Bs : Set O.ValueGroup, (Bs = Bad ∨ ∃ a, Bs = Ioi a \ Bad) →
      ∃ Cs : Finset (Set O.ValueGroup), (∀ T ∈ Cs, IsUnaryCell T) ∧ Bs = ⋃ T ∈ Cs, T := by
    rintro Bs (rfl | ⟨a, rfl⟩)
    · exact cells_of_constant_off_finite _ Ev (fun _ => ⟨0, zeroE, zero_le⟩) const
    · refine cells_of_constant_off_finite _ (insert a Ev)
        (fun _ => ⟨0, Finset.mem_insert_of_mem zeroE, zero_le⟩) (fun γ' δ' hγδ gap => ?_)
      have rest := const γ' δ' hγδ (fun e he => gap e (Finset.mem_insert_of_mem he))
      simp only [mem_sdiff, mem_Ioi]
      rcases gap a (Finset.mem_insert_self _ _) with h | h
      · exact and_congr (iff_of_true h (h.trans hγδ)) (not_congr rest)
      · exact and_congr (iff_of_false (not_lt.mpr (hγδ.trans h).le) (not_lt.mpr h.le)) (not_congr rest)
  have main := atomic_tests_with_value O A move pres trans (fun i => i.val.2) step hs fixed
    (d.powers.value_has_square_root O) Rel equiv cells γ x hx y hy
  exact (relγ x).symm.trans (main.trans (relγ y))

set_option linter.style.haveILetI false in
/-- Lemma 3.12, first assertion, over the fixed two-sorted base: in the
canonical saturated and strongly homogeneous elementary extension of
Section 2, for every small two-sorted base `S` with a nontrivial value
and every tuple of named disc codes, a set of points of `VF^p × RV^q`
that is atomic over `S` and the codes stays atomic after naming any
value `γ`. The inputs are those of the headline theorem; Holly normal
form comes from van den Dries (1997), Proposition 7.6, and it gives the
unary form of van den Dries (1997), Theorem B, used for value choice. -/
theorem canonical_elementary_extension_atomic_after_naming_value [T.IsUniversal] {G : ℕ → Type u}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (pair : ∀ (F : Type u) (V : (convexLanguage L).Structure F),
      letI := V; F ⊨ Tv → Nonempty (ProperTConvexPair T terms F V))
    (residueModel : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      [L.Structure F] (O : ValuationSubring F),
      letI := Preorder.topology F
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F],
      letI := Preorder.topology F
      InterpretsOrderedFieldTerms (A := F) terms → F ⊨ T → ∃ pow : NamedFieldPowers F graph,
        ∀ e, Continuous (fun x : PositiveField F => (pow.pow e x : F)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE terms graph)
    (exchange : ∀ (F : Type u) [L.Structure F] [F ⊨ T], HasDefinableClosureExchange L F)
    (tyne : ∀ {F : Type u} (c : CanonicalQEModel T Tv terms graph F), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{u,u,u} T terms)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    letI := d.field
    ∃ (N : Type u) (c : CanonicalQEModel T Tv terms graph N)
      (e : SortedEmbedding d.structureOn c.structureOn), c.satisfiesTCVF ∧
      CanonicalAtomicValues c μ ∧
      ∀ {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → CanonicalSort d.ring s),
        φ.realize c.structureOn (e.mapAssignment v) ↔ φ.realize d.structureOn v := by
  letI := d.field
  obtain ⟨N, c, e, hc, _, ⟨sat, hom⟩, elem⟩ := canonical_extension_with_valued_homogeneity
    d hd (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM presentation pair residueModel
    powers pullback wilkie exchange
  exact ⟨N, c, e, hc, canonical_atomic_after_naming_value_of_saturation c hc presentation hμ
    (Order.lt_succ μ) sat hom (c.canonical_unaryValuativeSet hc presentation residueModel powers tyne
      vanDenDries), elem⟩

end Canonical

end GeneralizedEuler.Section5
