module

public import Section5.TwoCellContractionOrders
public import Section5.TaggedDefinableCenters
public import Section5.PartialFieldFunctions
import all Section3.AffineSlopes

/-! Charts of a family of 2-cells in the sense of Definition 5.19. A tag
whose fiber is not a product carries a balanced cell: both projections are
open discs, the positioning function is rv-affine between them with the
strict radius inequality, and its inverse is definable over the fixed base.
Every fiber of either projection is empty, a point or an open disc. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder

universe z

section Discs

variable {K : Type z} [Field K] (O : ValuationSubring K)

/-- A translated leading-term fiber is a point or an open disc. -/
theorem rvFiber_shape (w : K) (t : RV0 O) :
    (∃ v, {y | rv O (y - w) = t} = {v}) ∨ ∃ c r, r ≠ 0 ∧ {y | rv O (y - w) = t} = openDisc O c r := by
  by_cases ht : t = 0
  · refine .inl ⟨w,?_⟩
    ext y
    change rv O (y - w) = t ↔ y = w
    rw [ht,rv_eq_zero_iff,sub_eq_zero]
  · obtain ⟨z,hz⟩ := rv_surjective O t
    have nz : z ≠ 0 := fun e => ht (hz ▸ e ▸ (rv_eq_zero_iff O).2 rfl)
    refine .inr ⟨w + z,O.valuation z,(map_ne_zero _).2 nz,?_⟩
    ext y
    change rv O (y - w) = t ↔ O.valuation (y - (w + z)) < O.valuation z
    rw [← hz,rv_eq_rv_iff_valuation O nz,sub_sub]

/-- Points of an open disc have the same leading term of their difference
with a point outside the disc. -/
theorem rv_sub_eq_of_not_mem_openDisc {a c : K} {r : O.ValueGroup} (hc : c ∉ openDisc O a r)
    {x y : K} (hx : x ∈ openDisc O a r) (hy : y ∈ openDisc O a r) : rv O (x - c) = rv O (y - c) := by
  have far : r ≤ O.valuation (x - c) := by
    by_contra! h
    apply hc
    rw [← openDisc_change_center O hx]
    change O.valuation (c - x) < r
    rwa [← O.valuation.map_neg,neg_sub]
  have close : O.valuation (y - x) < r := by
    rw [← sub_sub_sub_cancel_right y x a]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hy hx)
  have ne : x - c ≠ 0 := by
    intro e
    rw [e,map_zero] at far
    exact (lt_of_le_of_lt zero_le close).ne' (le_antisymm far zero_le) |>.elim
  symm
  apply (rv_eq_rv_iff_valuation O ne).2
  rw [sub_sub_sub_cancel_right]
  exact close.trans_le far

theorem rv_sub_ne_zero_of_not_mem {D : Set K} {c x : K} (hc : c ∉ D) (hx : x ∈ D) : rv O (x - c) ≠ 0 := by
  rw [Ne,rv_eq_zero_iff,sub_eq_zero]
  rintro rfl
  exact hc hx

end Discs

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M} {k : ℕ}

local notation "Z" => CanonicalSort O

namespace RetainedFieldFamily

variable (A : RetainedFieldFamily M S 2 k)

theorem pairFiber_iff_product {q : A.tags → RV0 O} (hq : q ∈ A.productFibers) (x y : K) :
    (x,y) ∈ A.pairFiber q ↔ (x,q) ∈ A.factorProjection 0 ∧ (y,q) ∈ A.factorProjection 1 := by
  constructor
  · intro h
    let b : Fin 2 → K := Fin.cases x (fun _ => y)
    exact ⟨⟨b,h,rfl⟩,⟨b,h,rfl⟩⟩
  · rintro ⟨h₀,h₁⟩
    let b : Fin 2 → K := Fin.cases x (fun _ => y)
    exact hq b h₀ h₁

theorem secondDomain_iff_pair (q : A.tags → RV0 O) (y : K) :
    (y,q) ∈ A.factorProjection 1 ↔ ∃ x, (x,y) ∈ A.pairFiber q := by
  constructor
  · rintro ⟨b,h,eq⟩
    have e : (Fin.cases (b 0) (fun _ => y) : Fin 2 → K) = b := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      rw [Fin.eq_zero j]
      exact eq.symm
    exact ⟨b 0,by change (Fin.cases (b 0) (fun _ => y),q) ∈ A.carrier; rwa [e]⟩
  · rintro ⟨x,h⟩
    let b : Fin 2 → K := Fin.cases x (fun _ => y)
    exact ⟨b,h,rfl⟩

end RetainedFieldFamily

namespace TwoCellFamily

variable {A : RetainedFieldFamily M S 2 k} (G : TwoCellFamily A)

/-- A tag whose fiber is not a product carries a balanced 2-cell: the
first projection is an open disc, the positioning function is rv-affine
onto the open disc of the second projection, and the paradigm is strictly
smaller than its radius. -/
theorem nonproduct_chart (q : A.tags → RV0 O) (bad : q ∉ A.productFibers) :
    ∃ (a b : K) (r s : O.ValueGroup) (u : RV O), r ≠ 0 ∧ s ≠ 0 ∧
      A.firstDomain q = openDisc O a r ∧ (fun x => G.position x q) '' A.firstDomain q = openDisc O b s ∧
      (∀ y, (y,q) ∈ A.factorProjection 1 ↔ y ∈ openDisc O b s) ∧
      RVAffineOn O (A.firstDomain q) (fun x => G.position x q) u ∧ unsignedValue O (G.paradigm q) < s := by
  have bal : (A.pairFiber q).Nonempty ∧ IsBalancedIn O (A.pairFiber q) (fun x => G.position x q) := by
    by_contra h
    exact bad (G.productFiber_of_not_balanced q h)
  obtain ⟨⟨p,hp⟩,c,d,r,s,g,u,t₁,t₂,hr,hs,src,dst,dtd,affine,_⟩ := bal
  have dom : A.firstDomain q = openDisc O c r := (A.firstDomain_eq_image q).trans src
  have img : (fun x => G.position x q) '' A.firstDomain q = openDisc O d s := by
    rw [dom]
    exact dtd.1.image_eq
  refine ⟨c,d,r,s,u,hr,hs,dom,img,?_,dom ▸ affine,?_⟩
  · intro y
    rw [A.secondDomain_iff_pair,← dst]
    exact ⟨fun ⟨x,h⟩ => ⟨(x,y),h,rfl⟩,fun ⟨w,h,e⟩ => ⟨w.1,e ▸ h⟩⟩
  · by_contra! large
    have hx : p.1 ∈ A.firstDomain q := (A.firstDomain_eq_image q) ▸ ⟨p,hp,rfl⟩
    have maps : Set.MapsTo (fun x => G.position x q) (A.firstDomain q) (openDisc O d s) :=
      fun x hx => img ▸ Set.mem_image_of_mem _ hx
    have prod := positionedCell_product_of_radius O hs hx maps large
    exact bad (A.productFiber_of_pairFiber_eq q _ _ ((G.shapes q).trans prod))

theorem position_injective_on_nonproduct (q : A.tags → RV0 O) (bad : q ∉ A.productFibers) :
    Set.InjOn (fun x => G.position x q) (A.firstDomain q) := by
  obtain ⟨_,_,_,_,u,_,_,_,_,_,affine,_⟩ := G.nonproduct_chart q bad
  intro x hx y hy e
  have h := affine x hx y hy
  rw [sub_eq_zero.2 e,map_zero] at h
  exact sub_eq_zero.1 ((rv_eq_zero_iff O).1 ((mul_eq_zero (M₀ := RV0 O)).1 h.symm |>.resolve_left WithZero.coe_ne_zero))

/-- On a nonproduct tag the inverse of the positioning function is
definable over the fixed base. -/
theorem definable_inverse_on_nonproduct (default : S.carrier .vf) :
    ∃ g : K → (A.tags → RV0 O) → K,
      DefinableRelation M S.carrier (fun
        (a : SortedAssignment Z (MixedVariables 1 A.tags)) (b : fieldAssignment 1 Z) =>
        g (a .vf 0) (a .rv) = b .vf 0) ∧
      ∀ q, q ∉ A.productFibers → ∀ x ∈ A.firstDomain q, g (G.position x q) q = x := by
  let U := MixedVariables 1 A.tags
  let V := MixedVariables 1 Empty
  let W := SumVariables U V
  let Q := RVVariables A.tags
  let R (y : SortedAssignment Z U) (x : fieldAssignment 1 Z) :=
    y .rv ∉ A.productFibers ∧ x .vf 0 ∈ A.firstDomain (y .rv) ∧
      G.position (x .vf 0) (y .rv) = y .vf 0
  let old : (s : TCsort) → Q s → W s
    | .vf => PEmpty.elim
    | .rv => Sum.inl
  let dom : (s : TCsort) → U s → W s
    | .vf => Sum.inr
    | .rv => Sum.inl
  let swapFields : (s : TCsort) → W s → W s
    | .vf => Sum.swap
    | .rv => id
  have prod := A.productFibers_definable.compl.pullback_relabel old
  have source := (A.factorProjection_mixed_definable 0).pullback_relabel dom
  have position := G.positionDef
  unfold DefinableRelation at position
  have dR : DefinableRelation M S.carrier R :=
    prod.inter (source.inter (position.pullback_relabel swapFields))
  have unique (a : SortedAssignment Z U) (x y : fieldAssignment 1 Z) (hx : R a x) (hy : R a y) :
      x = y := by
    have h := G.position_injective_on_nonproduct (a .rv) hx.1 hx.2.1 hy.2.1 (hx.2.2.trans hy.2.2.symm)
    exact fieldAssignment_ext (fun i => by rw [Fin.eq_zero i]; exact h)
  obtain ⟨value,ev,defValue⟩ := definable_partial_field_function R dR unique default
  let inputs (x : K) (q : A.tags → RV0 O) : SortedAssignment Z U := mixedAssignment (fun _ => x) q
  have eval (a : SortedAssignment Z U) : inputs (a .vf 0) (a .rv) = a := by
    funext s i
    cases s
    · rw [Fin.eq_zero i]
      rfl
    · rfl
  refine ⟨fun x q => value (inputs x q),defValue.congr ?_,?_⟩
  · intro a b
    change _ ↔ value (inputs (a .vf 0) (a .rv)) = b .vf 0
    rw [eval]
  · intro q bad x hx
    let a := inputs (G.position x q) q
    let b : fieldAssignment 1 Z := fieldTupleAssignment (fun _ => x)
    exact ev a b ⟨bad,hx,rfl⟩

include G in
/-- Every fiber of the first projection is empty, a point or an open disc. -/
theorem firstDomain_shape (q : A.tags → RV0 O) :
    (∀ x, (x,q) ∉ A.factorProjection 0) ∨ (∃ w, {x | (x,q) ∈ A.factorProjection 0} = {w}) ∨
      ∃ c r, r ≠ 0 ∧ {x | (x,q) ∈ A.factorProjection 0} = openDisc O c r := by
  by_cases ne : (A.pairFiber q).Nonempty
  · have cell := (G.cells q ne).oneCell
    have e : {x | (x,q) ∈ A.factorProjection 0} = Prod.fst '' A.pairFiber q := A.firstDomain_eq_image q
    rw [e]
    rcases cell with ⟨a,h⟩ | ⟨c,r,_,hr,h,_⟩
    · exact .inr (.inl ⟨a,h⟩)
    · exact .inr (.inr ⟨c,r,hr,h⟩)
  · refine .inl (fun x hx => ne ?_)
    obtain ⟨y,hy⟩ := (A.firstDomain_iff_pair q x).1 hx
    exact ⟨_,hy⟩

include G in
/-- Every fiber of the second projection is empty, a point or an open disc. -/
theorem secondDomain_shape (q : A.tags → RV0 O) :
    (∀ y, (y,q) ∉ A.factorProjection 1) ∨ (∃ w, {y | (y,q) ∈ A.factorProjection 1} = {w}) ∨
      ∃ c r, r ≠ 0 ∧ {y | (y,q) ∈ A.factorProjection 1} = openDisc O c r := by
  by_cases ne : (A.pairFiber q).Nonempty
  · by_cases hq : q ∈ A.productFibers
    · obtain ⟨p,hp⟩ := ne
      have hx : (p.1,q) ∈ A.factorProjection 0 := (A.pairFiber_iff_product hq p.1 p.2).1 hp |>.1
      have hx' : p.1 ∈ A.firstDomain q := hx
      have e : {y | (y,q) ∈ A.factorProjection 1} = {y | rv O (y - G.position p.1 q) = G.paradigm q} := by
        ext y
        change (y,q) ∈ A.factorProjection 1 ↔ _
        rw [← (A.pairFiber_iff_product hq p.1 y).trans (and_iff_right hx),G.shapes q]
        exact and_iff_right hx'
      rw [e]
      exact .inr (rvFiber_shape O _ _)
    · obtain ⟨_,b,_,s,_,_,hs,_,_,second,_,_⟩ := G.nonproduct_chart q hq
      exact .inr (.inr ⟨b,s,hs,Set.ext second⟩)
  · refine .inl (fun y hy => ne ?_)
    obtain ⟨x,hx⟩ := (A.secondDomain_iff_pair q y).1 hy
    exact ⟨_,hx⟩

end TwoCellFamily

end GeneralizedEuler.Section5
