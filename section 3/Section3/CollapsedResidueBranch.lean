module

public import Section3.SliceExceptions
public import Section3.AdjacentCharts
public import Section3.PiecewiseOrderCalculus
import all Section3.SliceExceptions
import all Section3.AdjacentCharts
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open Set GeneralizedEuler.Section2

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K) (hO : IsOrderConvex O)

/-- The strict-value case of 3.30 gives a single constant on the entire
projected branch. Reducing its field mean-value identity compares any
two distinct residues, even in a non-Archimedean residue field. -/
theorem ResidueBranch.constant_of_strict_value {B : Set O} {g d : O → K} {c : K}
    (D : ResidueBranch O hO B g d c) (convex : B.OrdConnected)
    (cn : c ≠ 0) (small : ∀ x ∈ B, O.valuation (d x) < O.valuation c) :
    ∀ x ∈ IsLocalRing.residue O '' B, ∀ y ∈ IsLocalRing.residue O '' B, D.residueValue x = D.residueValue y := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  by_cases h : IsLocalRing.residue O x = IsLocalRing.residue O y
  · exact congrArg _ h
  obtain ⟨z,hz,eqn⟩ := D.meanValue x hx y hy h
  have bz := convex.uIcc_subset hx hy hz
  have zs : O.valuation (D.fieldDerivative z : K) < 1 := by
    rw [D.derivative z bz,map_div₀,div_lt_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr cn))]
    exact small z bz
  have zero : IsLocalRing.residue O (D.fieldDerivative z) = 0 := by
    simpa using (residue_eq_iff_valuation_sub_lt_one O (D.fieldDerivative z) 0).mpr (by simpa using zs)
  have sec := residue_secant_eq O h eqn
  rw [zero,D.contracts x hx,D.contracts y hy] at sec
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp sec).resolve_right (sub_ne_zero.mpr (Ne.symm h)))).symm

/-- Normalize a branch of Remark 3.30 using the actual RV contractions.
One nondegenerate secant proves integrality of the derivative throughout
the branch. The same mean-value calculation gives the derivative of
the normalized residue function and constancy in the strict-value case. -/
theorem normalize_contractible_residue_branch {B : Set O}
    (convex : B.OrdConnected) (g d : O → K) (G H : Residue O → RV0 O)
    {c : K} (cn : c ≠ 0) (value : ∀ x ∈ B, O.valuation (g x) = O.valuation c)
    (derValue : ∀ x ∈ B, ∀ y ∈ B, O.valuation (d x) = O.valuation (d y))
    (contracts : ∀ x ∈ B, rv O (g x) = G (IsLocalRing.residue O x))
    (contractsD : ∀ x ∈ B, rv O (d x) = H (IsLocalRing.residue O x))
    {a b : O} (ha : a ∈ B) (hb : b ∈ B) (different : IsLocalRing.residue O a ≠ IsLocalRing.residue O b)
    (meanValue : ∀ x ∈ B, ∀ y ∈ B, IsLocalRing.residue O x ≠ IsLocalRing.residue O y →
      ∃ z ∈ uIcc x y, g y - g x = ((y : K) - x) * d z) :
    letI := residueLinearOrder O hO
    let U := twoSidedLabels (IsLocalRing.residue O) B
    (∀ r ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ U, |s-r| < δ →
      |scaledResidue O (H s) c - scaledResidue O (H r) c| < ε) →
    (∀ x ∈ B, O.valuation (d x) ≤ O.valuation c) ∧
    (∀ r ∈ U, HasOrderDerivativeAt (fun s => scaledResidue O (G s) c) r
      (scaledResidue O (H r) c)) ∧
    ((∀ x ∈ B, O.valuation (d x) < O.valuation c) →
      ∀ r ∈ IsLocalRing.residue O '' B, ∀ s ∈ IsLocalRing.residue O '' B,
        scaledResidue O (G r) c = scaledResidue O (G s) c) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  dsimp only
  intro continuity
  classical
  have nonzero := (map_ne_zero O.valuation).mpr cn
  have gO (x : O) (hx : x ∈ B) : g x/c ∈ O := by
    rw [←O.valuation_le_one_iff,map_div₀,value x hx,div_self nonzero]
  let F (x : O) : O := if hx : x ∈ B then ⟨g x/c,gO x hx⟩ else 0
  have fv (x : O) (hx : x ∈ B) : (F x : K) = g x/c := by simp [F,hx]
  have sec (x : O) (hx : x ∈ B) (y : O) (hy : y ∈ B)
      (hne : IsLocalRing.residue O x ≠ IsLocalRing.residue O y) :
      ∃ z ∈ uIcc x y, (F y : K) - F x = ((y : K)-x)*(d z/c) := by
    obtain ⟨z,hz,he⟩ := meanValue x hx y hy hne
    refine ⟨z,hz,?_⟩
    rw [fv y hy,fv x hx,←sub_div,he,mul_div_assoc]
  have dO := integral_derivative_on_branch O B F (fun x => d x/c) ha hb different
    (fun x hx y hy => by rw [map_div₀,map_div₀,derValue x hx y hy])
    (fun x hx y hy hne => by
      obtain ⟨z,hz,he⟩ := sec x hx y hy hne
      exact ⟨z,convex.uIcc_subset hx hy hz,he⟩)
  let D (x : O) : O := if hx : x ∈ B then ⟨d x/c,dO x hx⟩ else 0
  have dv (x : O) (hx : x ∈ B) : (D x : K) = d x/c := by simp [D,hx]
  let R : ResidueBranch O hO B g d c :=
    ⟨F,D,fv,dv,fun r => scaledResidue O (G r) c,fun r => scaledResidue O (H r) c,
      (fun x hx => by rw [← contracts x hx,scaledResidue_of_rv,←fv x hx,totalResidue_of_mem O (F x).property]),
      (fun x hx => by rw [← contractsD x hx,scaledResidue_of_rv,←dv x hx,totalResidue_of_mem O (D x).property]),
      continuity,fun x hx y hy ne => by
        obtain ⟨z,hz,he⟩ := sec x hx y hy ne
        exact ⟨z,hz,(dv z (convex.uIcc_subset hx hy hz)).symm ▸ he⟩⟩
  refine ⟨fun x hx => ?_,?_,R.constant_of_strict_value O hO convex cn⟩
  · have h := O.valuation_le_one (⟨_,dO x hx⟩ : O)
    change O.valuation (d x/c) ≤ 1 at h
    rw [map_div₀] at h
    exact (div_le_one₀ (pos_iff_ne_zero.mpr nonzero)).mp h
  · exact R.derivative_on_twoSidedLabels O hO convex

variable [TopologicalSpace K] [OrderTopology K] {L : FirstOrder.Language} [L.Structure K]

/-- The pullback of an open residue interval is open in the field. -/
theorem field_preimage_residue_Ioo_open (l u : Residue O) :
    letI := residueLinearOrder O hO
    IsOpen ((Subtype.val : O → K) '' (IsLocalRing.residue O ⁻¹' Ioo l u)) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  let p := IsLocalRing.residue O
  let U := Ioo l u
  let B := p ⁻¹' U
  let A := (Subtype.val : O → K) '' B
  have label (r : Residue O) (hr : r ∈ U) : ∃ x ∈ B, p x = r := by
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective r
    refine ⟨x,?_,hx⟩
    change p x ∈ U
    rwa [hx]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,lr,rx⟩ := exists_between (show l < p x from hx.1)
  obtain ⟨s,xs,su⟩ := exists_between (show p x < u from hx.2)
  obtain ⟨a,ha,ar⟩ := label r ⟨lr,rx.trans hx.2⟩
  obtain ⟨z,hz,zs⟩ := label s ⟨hx.1.trans xs,su⟩
  have pm := residue_monotone O hO
  have inside : Ioo (a : K) (z : K) ⊆ A := by
    intro w hw
    have wo : w ∈ O := hO.out a.property z.property ⟨hw.1.le,hw.2.le⟩
    exact ⟨⟨w,wo⟩,⟨(lr.trans_eq ar.symm).trans_le (pm hw.1.le),
      (pm hw.2.le).trans_lt (zs.trans_lt su)⟩,rfl⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds (pm.reflect_lt (ar.symm ▸ rx))
    (pm.reflect_lt (zs.symm ▸ xs))) inside

/-- On a common open residue interval the actual field derivative
supplies the mean-value comparison on its pure branch. -/
theorem normalized_unary_chart_of_pure_branch
    (pure : HasPureUnaryCalculus (K := K) L) (f d b : K → K)
    (df : (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b (a 0))) :
    letI := residueLinearOrder O hO
    ∀ (l u : Residue O), l < u →
    let U := Ioo l u
    (∀ x : O, IsLocalRing.residue O x ∈ U → b x = f x) →
    (∀ x : O, IsLocalRing.residue O x ∈ U → HasOrderDerivativeAt f x (d x)) →
    ∀ (G H : Residue O → RV0 O) (c : K), c ≠ 0 →
    (∀ x : O, IsLocalRing.residue O x ∈ U → O.valuation (f x) = O.valuation c) →
    SingleSliceValue O U (fun x => d x) →
    (∀ x : O, IsLocalRing.residue O x ∈ U → rv O (f x) = G (IsLocalRing.residue O x)) →
    (∀ x : O, IsLocalRing.residue O x ∈ U → rv O (d x) = H (IsLocalRing.residue O x)) →
    (∀ r ∈ U, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ U, |s-r| < δ →
      |scaledResidue O (H s) c - scaledResidue O (H r) c| < ε) →
    (∀ x : O, IsLocalRing.residue O x ∈ U → O.valuation (d x) ≤ O.valuation c) ∧
    (∀ r ∈ U, HasOrderDerivativeAt (fun s => scaledResidue O (G s) c) r
      (scaledResidue O (H r) c)) ∧
    (∀ x : O, IsLocalRing.residue O x ∈ U → O.valuation (d x) = O.valuation c →
      scaledResidue O (H (IsLocalRing.residue O x)) c ≠ 0 ∧
      rv O (d x) = rv O c * residueRV O (scaledResidue O (H (IsLocalRing.residue O x)) c)) ∧
    ((∀ x : O, IsLocalRing.residue O x ∈ U → O.valuation (d x) < O.valuation c) →
      ∀ r ∈ U, ∀ s ∈ U, scaledResidue O (G r) c = scaledResidue O (G s) c) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro l u lt
  dsimp only
  intro agree derivative G H c ne val valD cont contD continuity
  let p := IsLocalRing.residue O
  let U := Ioo l u
  let B := p ⁻¹' U
  have cv : B.OrdConnected := ordConnected_Ioo.preimage_mono (residue_monotone O hO)
  have label (r : Residue O) (hr : r ∈ U) : ∃ x ∈ B, p x = r := by
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective r
    refine ⟨x,?_,hx⟩
    change p x ∈ U
    rwa [hx]
  have labels : twoSidedLabels p B = U := by
    ext r
    constructor
    · rintro ⟨⟨a,ha,ar⟩,q,hq,rq⟩
      exact ⟨(show l < p a from ha.1).trans ar,rq.trans (show p q < u from hq.2)⟩
    · intro hr
      obtain ⟨a,la,ar⟩ := exists_between hr.1
      obtain ⟨q,rq,qu⟩ := exists_between hr.2
      obtain ⟨x,hx,eq⟩ := label a ⟨la,ar.trans hr.2⟩
      obtain ⟨y,hy,eq'⟩ := label q ⟨hr.1.trans rq,qu⟩
      exact ⟨⟨x,hx,eq.symm ▸ ar⟩,y,hy,eq'.symm ▸ rq⟩
  let A : Set K := (Subtype.val : O → K) '' B
  have op : IsOpen A := field_preimage_residue_Ioo_open O hO l u
  have eqA : EqOn f b A := by
    rintro _ ⟨x,hx,rfl⟩
    exact (agree x hx).symm
  have mvt (x : O) (hx : x ∈ B) (y : O) (hy : y ∈ B) (hne : p x ≠ p y) :
      ∃ z ∈ uIcc x y, f y - f x = ((y : K)-x) * d z := by
    have step (a q : O) (ha : a ∈ B) (hq : q ∈ B) (hlt : a < q) :
        ∃ z ∈ uIcc a q, f q - f a = ((q : K)-a) * d z := by
      have lift (v : K) (hv : v ∈ Icc (a : K) q) : v ∈ O := hO.out a.property q.property hv
      have vb (v : K) (hv : v ∈ Icc (a : K) q) : (⟨v,lift v hv⟩ : O) ∈ B := cv.out ha hq hv
      have deriv (v : K) (hv : v ∈ Icc (a : K) q) :
          HasOrderDerivativeAt b v (d v) := derivative_of_eqOn_open op ⟨⟨v,lift v hv⟩,vb v hv,rfl⟩
        eqA (derivative ⟨v,lift v hv⟩ (vb v hv))
      obtain ⟨z,hz,w,hw,eq⟩ := (pure b df).2 (a : K) q hlt (fun v hv => ⟨d v,deriv v hv⟩)
      have hz' := Ioo_subset_Icc_self hz
      let Z : O := ⟨z,lift z hz'⟩
      refine ⟨Z,Icc_subset_uIcc hz',?_⟩
      rw [←agree a ha,←agree q hq]
      exact eq.trans (congrArg _ (hw.unique (deriv z hz')))
    rcases lt_or_gt_of_ne (fun e : x = y => hne (congrArg p e)) with h | h
    · exact step x y hx hy h
    · obtain ⟨z,hz,eq⟩ := step y x hy hx h
      exact ⟨z,(uIcc_comm y x) ▸ hz,by linarith only [eq]⟩
  obtain ⟨r,lr,ru⟩ := exists_between lt
  obtain ⟨s,rs,su⟩ := exists_between ru
  obtain ⟨a,ha,ar⟩ := label r ⟨lr,ru⟩
  obtain ⟨z,hz,zs⟩ := label s ⟨lr.trans rs,su⟩
  have neLabel : p a ≠ p z := by rw [ar,zs]; exact rs.ne
  have result := normalize_contractible_residue_branch O hO cv (fun x => f x) (fun x => d x)
    G H ne val (fun x hx y hy => valD x y hx hy) cont contD ha hz neLabel mvt
  rw [labels] at result
  obtain ⟨integ,der,collapse⟩ := result continuity
  refine ⟨integ,der,?_,?_⟩
  · intro x hx he
    let t := H (p x) / rv O c
    have rvne := (rv_eq_zero_iff O).not.mpr ne
    have unit : unsignedValue O t = 1 := by
      change unsignedValue O (H (IsLocalRing.residue O x) / rv O c) = 1
      rw [←contD x hx,map_div₀ (G₀ := RV0 O) (G₀' := O.ValueGroup) (unsignedValue O),
        unsignedValue_rv,unsignedValue_rv,he,
        div_self ((map_ne_zero O.valuation).mpr ne)]
    have rr : residueRV O (rvResidue O t) = t := residueRV_rvResidue_of_mem_range O (by
      rw [range_residueRV]
      exact Or.inr unit)
    change rvResidue O t ≠ 0 ∧ rv O (d x) = rv O c * residueRV O (rvResidue O t)
    refine ⟨fun h => ?_,?_⟩
    · rw [h,residueRV_zero] at rr
      rw [←rr,map_zero] at unit
      exact zero_ne_one unit
    · rw [rr]
      change rv O (d x) = rv O c * (H (IsLocalRing.residue O x) / rv O c)
      rw [←contD x hx]
      exact (mul_div_cancel₀ (G₀ := RV0 O) _ rvne).symm
  · intro ht r hr s hs
    obtain ⟨x,hx,he⟩ := label r hr
    obtain ⟨y,hy,he'⟩ := label s hs
    exact collapse ht _ ⟨x,hx,he⟩ _ ⟨y,hy,he'⟩

end GeneralizedEuler.Section3
