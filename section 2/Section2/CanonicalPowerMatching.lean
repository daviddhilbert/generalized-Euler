module

public import Section2.AdjunctionPowers
public import Section2.FieldDefinableClosure
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.Basic
import all Section2.ConvexLanguage

/-! Descent of all named powers from residue matching on a T-convex pair. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {E : Type w} [Field E]
  {graph : E → L.Formula (Fin 2)} {K : Type*}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]

private def halfTerm (F : OrderedFieldTerms L) : L.Term Empty :=
  let negOne := F.sub.subst (Fin.cases F.zero (fun _ => F.one))
  F.inv.subst (fun _ => F.sub.subst (Fin.cases F.one (fun _ => negOne)))

private theorem realize_halfTerm (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) :
    (halfTerm F).realize Empty.elim = (1 / 2 : K) := by
  have h (a b : L.Term Empty) :
      (F.sub.subst (Fin.cases a (fun _ => b))).realize (Empty.elim : Empty → K) =
        a.realize Empty.elim - b.realize Empty.elim := by
    rw [Term.realize_subst, hF.sub]
    rfl
  rw [halfTerm, Term.realize_subst, hF.inv, h, h, hF.one, hF.zero]
  ring

private def powerAboveHalfFormula (F : OrderedFieldTerms L) (φ : L.Formula (Fin 2)) :
    L.Formula (Option (Fin 1)) :=
  let x : L.Term (Option (Fin 1)) := .var (some 0)
  let y : L.Term (Option (Fin 1)) := .var none
  let half : L.Term (Option (Fin 1)) := (halfTerm F).relabel Empty.elim
  let above := Relations.formula F.le (Fin.cases half (fun _ => x))
  (above ⊓ φ.subst (Fin.cases x (fun _ => y))) ⊔
    (above.not ⊓ φ.subst (Fin.cases half (fun _ => y)))

private def atLeastHalf (x : K) : PositiveField K :=
  ⟨max (1 / 2) x, (one_div_pos.mpr zero_lt_two).trans_le (le_max_left _ _)⟩

private theorem atLeastHalf_eq (x : PositiveField K) (h : (1 / 2 : K) ≤ (x : K)) :
    atLeastHalf (x : K) = x :=
  Subtype.ext (max_eq_right h)

private theorem defines_powerAboveHalf (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) (g : NamedFieldPowers K graph) (e : E) :
    DefinesTotalFunction (powerAboveHalfFormula F (graph e))
      (fun x => (g.pow e (atLeastHalf (x 0)) : K)) := by
  apply DefinesTotalFunction.of_realize
  intro a
  have hhalf : ((halfTerm F).relabel (Empty.elim : Empty → Option (Fin 1))).realize a =
      (1 / 2 : K) := by
    rw [Term.realize_relabel]
    exact Subsingleton.elim (a ∘ Empty.elim) Empty.elim ▸ realize_halfTerm F hF
  have hs (t : L.Term (Option (Fin 1))) :
      Formula.Realize ((graph e).subst (Fin.cases t (fun _ => .var none))) a ↔
        totalFieldPower (g.pow e) (t.realize a) = a none := by
    simp only [Formula.Realize, BoundedFormula.realize_subst]
    exact g.defines e _
  have hCases (x y : L.Term (Option (Fin 1))) :
      Fin.cases x (fun _ => y) (1 : Fin 2) = y := rfl
  simp only [powerAboveHalfFormula, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel, hF.le, hs, Fin.cases_zero, hCases, Term.realize_var, hhalf]
  by_cases h : (1 / 2 : K) ≤ a (some 0)
  · have hp := (one_div_pos.mpr (zero_lt_two : (0 : K) < 2)).trans_le h
    simp only [h, true_and, not_true_eq_false, false_and, or_false, Function.comp_apply]
    rw [atLeastHalf_eq (⟨_, hp⟩ : PositiveField K) h, totalFieldPower_positive (g.pow e) ⟨_, hp⟩]
  · have hp : (0 : K) < 1 / 2 := one_div_pos.mpr zero_lt_two
    simp only [h, false_and, not_false_eq_true, true_and, false_or, Function.comp_apply]
    rw [show atLeastHalf (a (some 0)) = ⟨1 / 2, hp⟩ from Subtype.ext (max_eq_left (le_of_not_ge h)),
      totalFieldPower_positive (g.pow e) ⟨_, hp⟩]

variable [TopologicalSpace K] [OrderTopology K]
  (O : ValuationSubring K) [L.Structure (Residue O)] [TopologicalSpace (Residue O)]

/-- Apply the residue-matching theorem to the power clamped below at `1/2`.
The clamp agrees with the original power on principal units. Using it on a
positive unit or its inverse, and also using the opposite exponent, shows
that the powers preserve valuation units. -/
theorem exists_namedRVPowers_of_matching (hO : IsOrderConvex O) (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) (g : NamedFieldPowers K graph)
    (hcontinuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)))
    (hMatch : MatchesContinuousFunctions L O) : Nonempty (NamedRVPowers O g.pow) := by
  have hc : Continuous (atLeastHalf : K → PositiveField K) :=
    (continuous_const.max continuous_id).subtype_mk _
  have reductions (e : E) := hMatch 1 _ _ (defines_powerAboveHalf F hF g e)
    ((hcontinuous e).comp (hc.comp (continuous_apply 0)))
  choose res _ _ hres using reductions
  have resOne (e : E) : res e (fun _ => 1) = 1 := by
    obtain ⟨hmem, h⟩ := hres e (fun _ => 1)
    have hOne : atLeastHalf (1 : K) = 1 := atLeastHalf_eq 1 (by norm_num)
    have heq : (⟨g.pow e (atLeastHalf ((1 : O) : K)), hmem⟩ : O) = 1 :=
      Subtype.ext (by simp [hOne])
    calc
      res e (fun _ => 1) = res e (fun _ => IsLocalRing.residue O (1 : O)) := by rw [map_one]
      _ = IsLocalRing.residue O _ := h.symm
      _ = 1 := (congrArg (IsLocalRing.residue O) heq).trans (map_one _)
  have principal (e : E) (x : PositiveField K) (hx : (x : K) - 1 ∈ O.nonunits) :
      (g.pow e x : K) - 1 ∈ O.nonunits := by
    let u := Units.mk0 (x : K) x.property.ne'
    have hu : u ∈ O.principalUnitGroup :=
      (O.mem_principalUnitGroup_iff u).mpr (O.mem_nonunits_iff.mp hx)
    have hhalf := (principalUnit_bounds O hO hu).1.le
    have hxO : (x : K) ∈ O := (O.valuation_le_one_iff _).mp
      ((O.mem_unitGroup_iff u).mp (O.principal_units_le_units hu)).le
    let z : O := ⟨x, hxO⟩
    have hz : IsLocalRing.residue O z = 1 := by
      have hzero : IsLocalRing.residue O (z - 1) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr (O.coe_mem_nonunits_iff.mp hx)
      simpa only [map_sub, map_one, sub_eq_zero] using hzero
    obtain ⟨hout, h⟩ : ∃ h : (g.pow e x : K) ∈ O,
        IsLocalRing.residue O ⟨g.pow e x, h⟩ = res e (fun _ => IsLocalRing.residue O z) := by
      simpa only [show atLeastHalf ((z : O) : K) = x from atLeastHalf_eq x hhalf]
        using hres e (fun _ => z)
    have hzero : IsLocalRing.residue O (⟨g.pow e x, hout⟩ - 1) = 0 := by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr (h.trans (by simp only [hz, resOne]))
    exact O.coe_mem_nonunits_iff.mpr ((IsLocalRing.residue_eq_zero_iff _).mp hzero)
  have integral (e : E) (x : PositiveField K) (hx : (x : K) ∈ O)
      (hhalf : (1 / 2 : K) ≤ (x : K)) : (g.pow e x : K) ∈ O := by
    have h := (hres e (fun _ => (⟨x, hx⟩ : O))).choose
    rwa [atLeastHalf_eq x hhalf] at h
  have valOne (e : E) (x : PositiveField K) (hx : O.valuation (x : K) = 1)
      (hhalf : (1 / 2 : K) ≤ (x : K)) : O.valuation (g.pow e x : K) = 1 := by
    have hxO := (O.valuation_le_one_iff _).mp hx.le
    have hInv : g.pow (-e) x = (g.pow e x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← g.add, neg_add_cancel, g.zero]
    have hle := (O.valuation_le_one_iff _).mpr (integral e x hxO hhalf)
    have hge := (O.valuation_le_one_iff _).mpr (integral (-e) x hxO hhalf)
    rw [hInv] at hge
    change O.valuation ((g.pow e x : K)⁻¹) ≤ 1 at hge
    have hpos := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr (g.pow e x).property.ne')
    rw [map_inv₀, inv_le_one₀ hpos] at hge
    exact le_antisymm hle hge
  have units (e : E) (x : PositiveField K) (hx : O.valuation (x : K) = 1) :
      O.valuation (g.pow e x : K) = 1 := by
    by_cases hhalf : (1 / 2 : K) ≤ (x : K)
    · exact valOne e x hx hhalf
    · have h : (1 / 2 : K) ≤ (x⁻¹ : PositiveField K).val := calc
        (1 / 2 : K) ≤ 1 := by norm_num
        _ ≤ (x : K)⁻¹ := (one_le_inv₀ x.property).mpr
          ((le_of_not_ge hhalf).trans (by norm_num))
      have h := valOne e x⁻¹ (by change O.valuation ((x : K)⁻¹) = 1; simp [hx]) h
      rw [map_inv] at h
      change O.valuation ((g.pow e x : K)⁻¹) = 1 at h
      simpa using h
  choose P hP using fun e => (existsUnique_leadingTermPower O (g.pow e) (principal e)).exists
  exact ⟨⟨P, fun e => (hP e).1, fun e => (hP e).2, units⟩⟩

set_option linter.style.haveILetI false in
/-- Positive RV powers preserve the embedded residue substructures.
Use the clamped power on a positive lift of the residue or on its
inverse, then use the defining graph in the residue-field theory. -/
theorem rvPower_mem_residueSubstructure_of_matching {T : L.Theory} [T.IsUniversal]
    (hQE : EliminatesQuantifiers T) [Residue O ⊨ T]
    (hO : IsOrderConvex O) (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (g : NamedFieldPowers K graph) (P : NamedRVPowers O g.pow)
    (hcontinuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)))
    (hMatch : MatchesContinuousFunctions L O)
    (hResidue : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    (D : L.Substructure (Residue O)) (e : E) (r : Residue O) (hr : r ∈ D)
    (positive : IsPositiveRV O (residueRV O r)) :
    ∃ q ∈ D, P.pow e (residueRV O r) = residueRV O q := by
  letI := residueLinearOrder O hO
  letI := rvLinearOrder O hO
  have rpos : 0 < r := (residueRV_strictMono O hO).lt_iff_lt.mp (by
    obtain ⟨v, hv⟩ := positive
    rw [residueRV_zero, ← hv]
    exact (zero_lt_rv_iff O hO).mpr v.property)
  have half (e : E) (x : O) (pos : 0 < (x : K)) (vx : O.valuation (x : K) = 1)
      (hx : (1 / 2 : K) ≤ (x : K)) (old : IsLocalRing.residue O x ∈ D) :
      ∃ q ∈ D, rv O (g.pow e ⟨(x : K), pos⟩ : K) = residueRV O q := by
    let u : PositiveField K := ⟨(x : K), pos⟩
    have hc : Continuous (atLeastHalf : K → PositiveField K) :=
      (continuous_const.max continuous_id).subtype_mk _
    obtain ⟨f, hf, _, reduce⟩ := hMatch 1 _ _ (defines_powerAboveHalf F hF g e)
      ((hcontinuous e).comp (hc.comp (continuous_apply 0)))
    let y := IsLocalRing.residue O x
    let q := f (fun _ => y)
    let ρ : Option (Fin 1) → Fin 1 ⊕ Unit := fun i => i.elim (.inr ()) Sum.inl
    obtain ⟨term, ht⟩ := exists_term_of_uniquely_definable hQE (fun _ : Fin 1 => y) q
      ((powerAboveHalfFormula F (graph e)).relabel ρ) (by
        intro z
        rw [Formula.realize_relabel, hf.realize_iff]
        exact eq_comm)
    have inD : q ∈ D := ht ▸ term.realize_mem (fun _ => y) (fun _ => old)
    obtain ⟨mem, red⟩ : ∃ h : (g.pow e u : K) ∈ O, IsLocalRing.residue O ⟨g.pow e u,h⟩ = q := by
      simpa only [show atLeastHalf (x : K) = u from atLeastHalf_eq u hx] using reduce (fun _ => x)
    have unit : IsUnit (⟨(g.pow e u : K),mem⟩ : O) := (O.valuation_eq_one_iff _).mpr (P.units e u vx)
    have eq := residueRV_residue_of_ne_zero O _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr unit)
    exact ⟨q, inD, (red ▸ eq).symm⟩
  obtain ⟨x, hx, red⟩ := exists_positive_residue_representative O hO rpos
  let u : PositiveField K := ⟨x.val,hx⟩
  have unit : O.valuation (x : K) = 1 := (O.valuation_eq_one_iff x).mp
    ((IsLocalRing.residue_ne_zero_iff_isUnit x).mp (red.trans_ne rpos.ne'))
  have lead : rv O (x : K) = residueRV O r :=
    (residueRV_residue_of_ne_zero O x (red.trans_ne rpos.ne')).symm.trans (congrArg (residueRV O) red)
  rw [← lead, P.agrees e u]
  by_cases large : (1 / 2 : K) ≤ (x : K)
  · exact half e x hx unit large (red.symm ▸ hr)
  · let z : O := ⟨(x : K)⁻¹, (O.valuation_le_one_iff _).mp (by rw [map_inv₀,unit,inv_one])⟩
    have zpos : 0 < (z : K) := inv_pos.mpr hx
    have zv : O.valuation (z : K) = 1 := by change O.valuation ((x : K)⁻¹) = 1; rw [map_inv₀, unit, inv_one]
    have zlarge : (1 / 2 : K) ≤ (z : K) := (by norm_num : (1 / 2 : K) ≤ 1).trans
      ((one_le_inv₀ hx).mpr ((not_le.mp large).le.trans (by norm_num)))
    have hmul : z * x = 1 := Subtype.ext (inv_mul_cancel₀ hx.ne')
    have zr : IsLocalRing.residue O z = r⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← red, ← map_mul, hmul, map_one]
    have rinv : r⁻¹ ∈ D := (hResidue.inv (fun _ => r)) ▸ F.inv.realize_mem (fun _ => r) (fun _ => hr)
    have powNeg : g.pow (-e) u = (g.pow e u)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← g.add, neg_add_cancel, g.zero]
    have same : g.pow (-e) ⟨(z : K),zpos⟩ = g.pow e u := by
      change g.pow (-e) u⁻¹ = g.pow e u
      rw [map_inv, powNeg, inv_inv]
    obtain ⟨q, hq, eq⟩ := half (-e) z zpos zv zlarge (zr.symm ▸ rinv)
    exact ⟨q,hq,by rwa [same] at eq⟩

end GeneralizedEuler.Section2
