module

public import Section2.CanonicalPowerMatching
public import Section2.RVVectorSpace
import all Section2.CanonicalPowerMatching

/-! The canonical RV power and the named power of the residue model
agree on positive residues. The same formula works over every base. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

variable {L : Language} {E K : Type*} [Field E] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [L.Structure K] [TopologicalSpace K] [OrderTopology K]
  {graph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
theorem namedRVPower_residue_eq (O : ValuationSubring K) (hO : IsOrderConvex O)
    [L.Structure (Residue O)] [TopologicalSpace (Residue O)]
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    (g : NamedFieldPowers K graph) (P : NamedRVPowers O g.pow)
    (continuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)))
    (matching : MatchesContinuousFunctions L O) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    ∀ (q : NamedFieldPowers (Residue O) graph), InterpretsOrderedFieldTerms (A := Residue O) F →
    ∀ e r, rvResidue O (P.pow e (residueRV O r)) = totalFieldPower (q.pow e) r := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro q hQ e r
  have nonpos (y : Residue O) (hy : ¬ 0 < y) : ¬IsPositiveRV O (residueRV O y) := by
    letI := rvLinearOrder O hO
    rw [isPositiveRV_iff_pos O hO, ← residueRV_zero O]
    exact fun h => hy ((residueRV_strictMono O hO).lt_iff_lt.mp h)
  by_cases positive : 0 < r
  swap
  · rw [P.offPositive e _ (nonpos r positive), ← residueRV_zero O, rvResidue_residueRV,
      totalFieldPower_of_not_pos _ positive]
  have lift_compatible (e : E) (r : Residue O) (hr : 1 ≤ r) :
      P.pow e (residueRV O r) = residueRV O (q.pow e ⟨r, zero_lt_one.trans_le hr⟩ : Residue O) := by
    obtain ⟨x,_,hx⟩ := exists_positive_residue_representative O hO (zero_lt_one.trans_le hr)
    let a : O := max 1 x
    have reduce : IsLocalRing.residue O a = r := by
      change IsLocalRing.residue O (max 1 x) = r
      rw [(residue_monotone O hO).map_max, map_one, hx, max_eq_right hr]
    have a1 : (1 : K) ≤ a.val := le_max_left _ _
    have av : 0 < a.val := zero_lt_one.trans_le a1
    let aPos : PositiveField K := ⟨a.val,av⟩
    let rPos : PositiveField (Residue O) := ⟨r,zero_lt_one.trans_le hr⟩
    have hClamp : atLeastHalf a.val = aPos := atLeastHalf_eq aPos ((by norm_num : (1 / 2 : K) ≤ 1).trans a1)
    have rClamp : atLeastHalf r = rPos := atLeastHalf_eq rPos
      ((by norm_num : (1 / 2 : Residue O) ≤ 1).trans hr)
    have hc : Continuous (atLeastHalf : K → PositiveField K) :=
      (continuous_const.max continuous_id).subtype_mk _
    obtain ⟨mem, red⟩ := matching.reduces (defines_powerAboveHalf F hF g e)
      ((continuous e).comp (hc.comp (continuous_apply 0))) (defines_powerAboveHalf F hQ q e) (fun _ => a)
    simp only [hClamp] at red mem
    have red' : IsLocalRing.residue O ⟨(g.pow e aPos : K),mem⟩ = (q.pow e rPos : Residue O) := by
      change IsLocalRing.residue O ⟨(g.pow e aPos : K),mem⟩ =
        (q.pow e (atLeastHalf (IsLocalRing.residue O a)) : Residue O) at red
      rw [reduce, rClamp] at red
      exact red
    have lead : rv O a.val = residueRV O r :=
      (residueRV_residue_of_ne_zero O a (reduce.trans_ne rPos.property.ne')).symm.trans (congrArg _ reduce)
    calc
      P.pow e (residueRV O r) = rv O (g.pow e aPos : K) := by
        rw [← lead]
        exact P.agrees e aPos
      _ = residueRV O (q.pow e rPos : Residue O) :=
        (residueRV_residue_of_ne_zero O ⟨_,mem⟩ (red'.trans_ne (q.pow e rPos).property.ne')).symm.trans (congrArg _ red')
  let u : PositiveField (Residue O) := ⟨r,positive⟩
  have hpow : P.pow e (residueRV O r) = residueRV O (q.pow e u : Residue O) := by
    rcases le_or_gt 1 r with hr | hr
    · exact lift_compatible e r hr
    · have hi := (one_le_inv₀ positive).mpr hr.le
      have hflip := lift_compatible e r⁻¹ hi
      have hp : P.pow e (residueRV O r) = (P.pow e (residueRV O r⁻¹))⁻¹ := by
        obtain ⟨x,hx,red⟩ := exists_positive_residue_representative O hO positive
        let b : PositiveField K := ⟨x.val,hx⟩
        have h : residueRV O r = rv O x.val := by
          rw [← red]
          exact residueRV_residue_of_ne_zero O x (red.trans_ne positive.ne')
        have h' : residueRV O r⁻¹ = rv O ((b⁻¹ : PositiveField K) : K) := by
          rw [residueRV_inv, h]
          exact (rv_inv O x.val).symm
        rw [h', h, P.agrees e b, P.agrees e b⁻¹, map_inv]
        change rv O (g.pow e b : K) = (rv O ((g.pow e b : K)⁻¹))⁻¹
        rw [rv_inv]
        exact (inv_inv ((rv O) (g.pow e b : K))).symm
      rw [hp, hflip]
      have eU : (⟨r⁻¹,zero_lt_one.trans_le hi⟩ : PositiveField (Residue O)) = u⁻¹ := rfl
      rw [eU, map_inv]
      change (residueRV O (q.pow e u : Residue O)⁻¹)⁻¹ = _
      rw [residueRV_inv]
      exact inv_inv (residueRV O (q.pow e u : Residue O))
  rw [hpow, rvResidue_residueRV, totalFieldPower_positive (q.pow e) u]

end GeneralizedEuler.Section2
