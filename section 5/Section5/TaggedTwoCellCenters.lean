module

public import Section5.TwoCellFamilyCharts
public import Section5.TaggedCenterGraphs
import all Section3.AffineSlopes

/-! Fixed-base definable centers for the two projections of a family of
2-cells, compatible with the positioning functions on the balanced tags.

For a tag whose fiber is not a product, the positioning function `ε` is an
rv-affine bijection from the first projection onto the second one. The
centers are chosen so that either the first center lies in the first
projection and the second center is its image under `ε`, or neither center
lies in its projection. In both cases `ε` matches the translated
leading-term fibers about the two centers and preserves the zero leading
term. This is the tag-dependent form of the simultaneous special bijections
of Lemma 5.10 used in the proof of Lemma 5.25. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M} {k : ℕ}

local notation "Z" => CanonicalSort O

/-- Fixed-base definable centers of the two projections of a family of
2-cells and the inverse positioning function on the balanced tags. -/
structure TwoCellCenterData {A : RetainedFieldFamily M S 2 k} (G : TwoCellFamily A) where
  centerD : (A.tags → RV0 O) → K
  centerE : (A.tags → RV0 O) → K
  inverse : K → (A.tags → RV0 O) → K
  opposite : (A.tags → RV0 O) → RV0 O
  centerDDef : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (RVVariables A.tags))
    (b : fieldAssignment 1 Z) => centerD (a .rv) = b .vf 0)
  centerEDef : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (RVVariables A.tags))
    (b : fieldAssignment 1 Z) => centerE (a .rv) = b .vf 0)
  inverseDef : DefinableRelation M S.carrier (fun (a : SortedAssignment Z (MixedVariables 1 A.tags))
    (b : fieldAssignment 1 Z) => inverse (a .vf 0) (a .rv) = b .vf 0)
  centersD : ∀ q, CentersFiber O (A.factorProjection 0) q (centerD q)
  centersE : ∀ q, CentersFiber O (A.factorProjection 1) q (centerE q)
  reverse : ∀ q, q ∉ A.productFibers → ∀ x y,
    (x,y) ∈ A.pairFiber q ↔ (y,q) ∈ A.factorProjection 1 ∧ rv O (x - inverse y q) = opposite q
  opposite_zero : ∀ q, opposite q = 0 ↔ G.paradigm q = 0
  maps : ∀ q, q ∉ A.productFibers → ∀ x, (x,q) ∈ A.factorProjection 0 →
    (G.position x q,q) ∈ A.factorProjection 1
  onto : ∀ q, q ∉ A.productFibers → ∀ y, (y,q) ∈ A.factorProjection 1 →
    (inverse y q,q) ∈ A.factorProjection 0 ∧ G.position (inverse y q) q = y
  compatible : ∀ q, q ∉ A.productFibers → ∀ x x',
    (x,q) ∈ A.factorProjection 0 → (x',q) ∈ A.factorProjection 0 →
    (rv O (G.position x q - centerE q) = rv O (G.position x' q - centerE q) ↔
      rv O (x - centerD q) = rv O (x' - centerD q))
  compatibleZero : ∀ q, q ∉ A.productFibers → ∀ x, (x,q) ∈ A.factorProjection 0 →
    (rv O (G.position x q - centerE q) = 0 ↔ rv O (x - centerD q) = 0)

section Canonical

variable [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S₀ : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power

/-- Compatible fixed-base definable centers exist for every family of
2-cells. -/
theorem TwoCellFamily.exists_centerData
    (head : HeadPreparationHypotheses O hO power S₀) (chart : PositioningChartHypotheses S₀)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1) (default : S₀.carrier .vf)
    {A : RetainedFieldFamily 𝓜 S₀ 2 k} (G : TwoCellFamily A) :
    Nonempty (TwoCellCenterData G) := by
  classical
  let fp0 := A.factorProjection 0
  let fp1 := A.factorProjection 1
  let f (x : K) (q : A.tags → RV0 O) := G.position x q
  let prod := A.productFibers
  let : Finite A.tags := A.finiteTags
  obtain ⟨cD₀,defD₀,centD₀⟩ := tagged_definable_center O hO power S₀ head
    (chart.saturatedCenters A.tags A.finiteTags) chart.immediate he small default fp0
    (A.factorProjection_mixed_definable 0) G.firstDomain_shape
  obtain ⟨cE₀,defE₀,centE₀⟩ := tagged_definable_center O hO power S₀ head
    (chart.saturatedCenters A.tags A.finiteTags) chart.immediate he small default fp1
    (A.factorProjection_mixed_definable 1) G.secondDomain_shape
  obtain ⟨g,defG,ginv⟩ := G.definable_inverse_on_nonproduct default
  choose ca cb ra rb slope hra hrb src dst second affine radius using G.nonproduct_chart
  let opposite (q : A.tags → RV0 O) : RV0 O :=
    if h : q ∉ prod then oppositeParadigm O (G.paradigm q) (slope q h) else G.paradigm q
  let inD (q : A.tags → RV0 O) : Prop := (cD₀ q,q) ∈ fp0
  let inE (q : A.tags → RV0 O) : Prop := (cE₀ q,q) ∈ fp1
  let cD (q : A.tags → RV0 O) : K := if q ∉ prod ∧ ¬ inD q ∧ inE q then g (cE₀ q) q else cD₀ q
  let cE (q : A.tags → RV0 O) : K := if q ∉ prod ∧ inD q then f (cD₀ q) q else cE₀ q
  have prodDef : SortedDefinableOver 𝓜 S₀.carrier {a : SortedAssignment Z (RVVariables A.tags) | a .rv ∉ prod} :=
    A.productFibers_definable.compl
  have inDDef := tag_center_mem_definable cD₀ defD₀ fp0 (A.factorProjection_mixed_definable 0)
  have inEDef := tag_center_mem_definable cE₀ defE₀ fp1 (A.factorProjection_mixed_definable 1)
  have defCD : DefinableRelation 𝓜 S₀.carrier (fun (a : SortedAssignment Z (RVVariables A.tags))
      (b : fieldAssignment 1 Z) => cD (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph (prodDef.inter (inDDef.compl.inter inEDef)) (fun a => cD (a .rv))
      (fun a => g (cE₀ (a .rv)) (a .rv)) (fun a => cD₀ (a .rv))
      (tag_compose_graph cE₀ g defE₀ defG) defD₀
      (fun a ha => by exact ite_eq_left ha) (fun a ha => by exact ite_eq_right ha)
  have defCE : DefinableRelation 𝓜 S₀.carrier (fun (a : SortedAssignment Z (RVVariables A.tags))
      (b : fieldAssignment 1 Z) => cE (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph (prodDef.inter inDDef) (fun a => cE (a .rv))
      (fun a => f (cD₀ (a .rv)) (a .rv)) (fun a => cE₀ (a .rv))
      (tag_compose_graph cD₀ f defD₀ G.positionDef) defE₀
      (fun a ha => by exact ite_eq_left ha) (fun a ha => by exact ite_eq_right ha)
  -- the balanced charts
  have domEq (q : A.tags → RV0 O) (h : q ∉ prod) (x : K) : (x,q) ∈ fp0 ↔ x ∈ openDisc O (ca q h) (ra q h) := by
    change x ∈ A.firstDomain q ↔ _
    rw [src q h]
  have secEq (q : A.tags → RV0 O) (h : q ∉ prod) (y : K) : (y,q) ∈ fp1 ↔ y ∈ openDisc O (cb q h) (rb q h) :=
    second q h y
  have mapsTo (q : A.tags → RV0 O) (h : q ∉ prod) (x : K) (hx : (x,q) ∈ fp0) : (f x q,q) ∈ fp1 := by
    rw [secEq q h,← dst q h]
    exact Set.mem_image_of_mem _ hx
  have onto (q : A.tags → RV0 O) (h : q ∉ prod) (y : K) (hy : (y,q) ∈ fp1) :
      (g y q,q) ∈ fp0 ∧ f (g y q) q = y := by
    rw [secEq q h,← dst q h] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [ginv q h x hx]
    exact ⟨hx,rfl⟩
  have reverse (q : A.tags → RV0 O) (h : q ∉ prod) (x y : K) :
      (x,y) ∈ A.pairFiber q ↔ (y,q) ∈ fp1 ∧ rv O (x - g y q) = opposite q := by
    let B := openDisc O (cb q h) (rb q h)
    have eSrc : A.firstDomain q = openDisc O (ca q h) (ra q h) := src q h
    have aff : RVAffineOn O (openDisc O (ca q h) (ra q h)) (fun x => f x q) (slope q h) :=
      eSrc ▸ affine q h
    have eImg : (fun x => f x q) '' openDisc O (ca q h) (ra q h) = B :=
      (congrArg ((fun x => f x q) '' ·) eSrc).symm.trans (dst q h)
    have short := oppositeParadigm_small_of_target_radius O (hra q h) aff eImg (radius q h)
    have target (p : K × K) (hp : p ∈ positionedCell O (openDisc O (ca q h) (ra q h)) (fun x => f x q) (G.paradigm q)) :
        p.2 ∈ B := by
      have inside : f p.1 q ∈ B := eImg ▸ Set.mem_image_of_mem (fun x => f x q) hp.1
      change p.2 ∈ openDisc O (cb q h) (rb q h)
      rw [← openDisc_change_center O inside]
      change O.valuation (p.2 - f p.1 q) < rb q h
      rw [← unsignedValue_rv,show rv O (p.2 - f p.1 q) = G.paradigm q from hp.2]
      exact radius q h
    have inv (y : K) (hy : y ∈ B) : g y q ∈ openDisc O (ca q h) (ra q h) ∧ f (g y q) q = y := by
      have o := onto q h y ((secEq q h y).2 hy)
      exact ⟨(domEq q h _).1 o.1,o.2⟩
    rw [G.shapes,eSrc]
    refine (positionedCell_reverse_mem O B aff short target inv x y).trans ?_
    refine and_congr (secEq q h y).symm ?_
    rw [show opposite q = oppositeParadigm O (G.paradigm q) (slope q h) from dite_eq_left h]
  -- the case analysis for the compatible centers
  have cases (q : A.tags → RV0 O) (h : q ∉ prod) :
      (∃ c, (c,q) ∈ fp0 ∧ cD q = c ∧ cE q = f c q) ∨ ((cD q,q) ∉ fp0 ∧ (cE q,q) ∉ fp1) := by
    by_cases hd : inD q
    · refine .inl ⟨cD₀ q,hd,?_,?_⟩
      · exact ite_eq_right (fun e => e.2.1 hd)
      · exact ite_eq_left ⟨h,hd⟩
    · by_cases hc : inE q
      · have o := onto q h _ hc
        refine .inl ⟨g (cE₀ q) q,o.1,ite_eq_left ⟨h,hd,hc⟩,?_⟩
        rw [o.2]
        exact ite_eq_right (fun e => hd e.2)
      · refine .inr ⟨?_,?_⟩
        · rw [show cD q = cD₀ q from ite_eq_right (fun e => hc e.2.2)]
          exact hd
        · rw [show cE q = cE₀ q from ite_eq_right (fun e => hd e.2)]
          exact hc
  refine ⟨{
    centerD := cD
    centerE := cE
    inverse := g
    opposite := opposite
    centerDDef := defCD
    centerEDef := defCE
    inverseDef := defG
    centersD := ?_
    centersE := ?_
    reverse := reverse
    opposite_zero := ?_
    maps := mapsTo
    onto := onto
    compatible := ?_
    compatibleZero := ?_ }⟩
  · intro q
    by_cases hc : q ∉ prod ∧ ¬ inD q ∧ inE q
    · rw [show cD q = g (cE₀ q) q from ite_eq_left hc]
      have o := (onto q hc.1 _ hc.2.2).1
      intro x y e
      rw [domEq q hc.1,domEq q hc.1]
      exact centers_openDisc O ((domEq q hc.1 _).1 o) e
    · rw [show cD q = cD₀ q from ite_eq_right hc]
      exact centD₀ q
  · intro q
    by_cases hc : q ∉ prod ∧ inD q
    · rw [show cE q = f (cD₀ q) q from ite_eq_left hc]
      have o := mapsTo q hc.1 _ hc.2
      intro x y e
      rw [secEq q hc.1,secEq q hc.1]
      exact centers_openDisc O ((secEq q hc.1 _).1 o) e
    · rw [show cE q = cE₀ q from ite_eq_right hc]
      exact centE₀ q
  · intro q
    by_cases h : q ∉ prod
    · rw [show opposite q = oppositeParadigm O (G.paradigm q) (slope q h) from dite_eq_left h]
      exact opposite_paradigm_zero_iff O _ _
    · rw [show opposite q = G.paradigm q from dite_eq_right h]
  · intro q h x x' hx hx'
    rcases cases q h with ⟨c,hc,eD,eE⟩ | ⟨nD,nE⟩
    · have aff : RVAffineOn O (A.firstDomain q) (fun x => f x q) (slope q h) := affine q h
      rw [eD,eE]
      change rv O (f x q - f c q) = rv O (f x' q - f c q) ↔ _
      rw [aff x hx c hc,aff x' hx' c hc]
      exact ⟨rv_mul_left_cancel O WithZero.coe_ne_zero,fun e => by rw [e]⟩
    · have d₁ := (domEq q h x).1 hx
      have d₂ := (domEq q h x').1 hx'
      have nD' : cD q ∉ openDisc O (ca q h) (ra q h) := fun m => nD ((domEq q h _).2 m)
      have nE' : cE q ∉ openDisc O (cb q h) (rb q h) := fun m => nE ((secEq q h _).2 m)
      have e₁ := rv_sub_eq_of_not_mem_openDisc O nD' d₁ d₂
      have e₂ := rv_sub_eq_of_not_mem_openDisc O nE' ((secEq q h _).1 (mapsTo q h x hx))
        ((secEq q h _).1 (mapsTo q h x' hx'))
      exact ⟨fun _ => e₁,fun _ => e₂⟩
  · intro q h x hx
    rcases cases q h with ⟨c,hc,eD,eE⟩ | ⟨nD,nE⟩
    · have aff : RVAffineOn O (A.firstDomain q) (fun x => f x q) (slope q h) := affine q h
      rw [eD,eE]
      change rv O (f x q - f c q) = 0 ↔ _
      rw [aff x hx c hc]
      exact ⟨fun e => ((mul_eq_zero (M₀ := RV0 O)).1 e).resolve_left WithZero.coe_ne_zero,
        fun e => by rw [e]; exact mul_zero (M₀ := RV0 O) _⟩
    · exact ⟨fun e => (rv_sub_ne_zero_of_not_mem O (D := {y | (y,q) ∈ fp1}) nE (mapsTo q h x hx) e).elim,
        fun e => (rv_sub_ne_zero_of_not_mem O (D := {y | (y,q) ∈ fp0}) nD hx e).elim⟩

end Canonical

end GeneralizedEuler.Section5
