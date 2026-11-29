module

public import Section5.TaggedTwoCellGeometry
import all Section3.AffineSlopes

/-! Definition 5.19 of 1-cells and 2-cells, with Definition 5.17 of a
balanced positioning function, and the parameterized version over the
RV tags of a retained family. The positioning function and the paradigm
of the family are definable over the fixed base. An affine 2-cell family
gives the tagged geometry used by the contraction comparisons. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder

universe z

section Cells

variable {K : Type z} [Field K] (O : ValuationSubring K)

/-- The fiber `A_a` of a subset of `VF²` over a first coordinate. -/
@[expose] def verticalFiber (A : Set (K × K)) (a : K) : Set K := {y | (a,y) ∈ A}

/-- Definition 5.19, 1-cells in `VF`: a point, or an open disc contained in a
single RV-disc. -/
@[expose] def IsOneCell (D : Set K) : Prop :=
  (∃ a, D = {a}) ∨
    ∃ (c : K) (r : O.ValueGroup) (s : RV0 O), r ≠ 0 ∧ D = openDisc O c r ∧ D ⊆ rv O ⁻¹' {s}

/-- Definition 5.17. The function `f : pr₁ A → pr₂ A` is a bijection between
open discs with dtdp, it is rv-affine, and there are paradigms `t₁`, `t₂` with
`A_a = t₂^♯ + f(a)` and `f⁻¹(A_a) = a - t₁^♯` for every `a ∈ pr₁ A`. Here
`t^♯ + b = {y | rv(y-b) = t}` and `a - t^♯ = {x | rv(a-x) = t}`. -/
@[expose] def IsBalancedIn (A : Set (K × K)) (f : K → K) : Prop :=
  ∃ (c d : K) (r s : O.ValueGroup) (g : K → K) (u : RV O) (t₁ t₂ : RV0 O),
    r ≠ 0 ∧ s ≠ 0 ∧ Prod.fst '' A = openDisc O c r ∧ Prod.snd '' A = openDisc O d s ∧
    DiscToDiscOn O (openDisc O c r) (openDisc O d s) f g ∧ RVAffineOn O (openDisc O c r) f u ∧
    ∀ a ∈ openDisc O c r, verticalFiber A a = {y | rv O (y - f a) = t₂} ∧
      {x ∈ openDisc O c r | f x ∈ verticalFiber A a} = {x | rv O (a - x) = t₁}

/-- The radius condition in 5.19(3b): the image of the 1-cell is a point, or
an open disc whose radius is at least `|vrv(t)|` in the additive notation of the
manuscript, i.e. at most `unsignedValue t` multiplicatively. -/
@[expose] def ImageRadiusAtLeast (B : Set K) (t : RV0 O) : Prop :=
  (∃ b, B = {b}) ∨ ∃ (b : K) (s : O.ValueGroup), s ≠ 0 ∧ B = openDisc O b s ∧ s ≤ unsignedValue O t

/-- Definition 5.19: `A ⊆ VF²` is a 2-cell with positioning function `ε` and
paradigm `t`. -/
structure IsTwoCell (A : Set (K × K)) (ε : K → K) (t : RV0 O) : Prop where
  /-- `A` is contained in a single RV-polydisc. -/
  polydisc : ∃ s₁ s₂ : RV0 O, A ⊆ (rv O ⁻¹' {s₁}) ×ˢ (rv O ⁻¹' {s₂})
  /-- `pr₁ A` is a 1-cell. -/
  oneCell : IsOneCell O (Prod.fst '' A)
  /-- `A_a = t^♯ + ε(a)` for every `a ∈ pr₁ A`. -/
  positioned : ∀ a ∈ Prod.fst '' A, verticalFiber A a = {y | rv O (y - ε a) = t}
  /-- The three possibilities (a), (b), (c). -/
  kind : (∀ a ∈ Prod.fst '' A, ∀ b ∈ Prod.fst '' A, ε a = ε b) ∨
    (t ≠ 0 ∧ Set.InjOn ε (Prod.fst '' A) ∧
      (∃ g, DiscToDiscOn O (Prod.fst '' A) (ε '' (Prod.fst '' A)) ε g) ∧
      ImageRadiusAtLeast O (ε '' (Prod.fst '' A)) t) ∨
    IsBalancedIn O A ε

/-- Value-affine maps from an open disc onto an open disc are concentric. -/
theorem valAffine_concentric {c b : K} {r s k : O.ValueGroup} (hr : r ≠ 0) (hk : k ≠ 0)
    {f : K → K} (image : f '' openDisc O c r = openDisc O b s)
    (hv : ValAffineOn O (openDisc O c r) f k) :
    ConcentricOn O (openDisc O c r) f := by
  intro c' r' hr' sub
  refine ⟨f c',k * r',mul_ne_zero hk hr',?_⟩
  have hc' : c' ∈ openDisc O c r := sub (mem_openDisc_center O hr' c')
  have hs : s = k * r := radius_eq_shift_mul O hr hk image hv
  have hk' : 0 < k := pos_iff_ne_zero.mpr hk
  have le : r' ≤ r := by
    by_contra! lt
    obtain ⟨z,hz⟩ := O.valuation_surjective r
    have mem : z + c' ∈ openDisc O c' r' := by
      change O.valuation (z + c' - c') < r'
      rw [add_sub_cancel_right,hz]
      exact lt
    have bad := sub mem
    rw [← openDisc_change_center O hc'] at bad
    change O.valuation (z + c' - c') < r at bad
    rw [add_sub_cancel_right,hz] at bad
    exact lt_irrefl _ bad
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change O.valuation (f x - f c') < k * r'
    rw [hv x (sub hx) c' hc']
    exact mul_lt_mul_of_pos_left hx hk'
  · intro hy
    change O.valuation (y - f c') < k * r' at hy
    have hfc : f c' ∈ openDisc O b s := image ▸ Set.mem_image_of_mem f hc'
    have hyB : y ∈ openDisc O b s := by
      rw [← openDisc_change_center O hfc]
      change O.valuation (y - f c') < s
      rw [hs]
      exact hy.trans_le (by gcongr)
    have hy' : y ∈ f '' openDisc O c r := image.symm ▸ hyB
    obtain ⟨x,hx,rfl⟩ := hy'
    refine ⟨x,?_,rfl⟩
    change O.valuation (x - c') < r'
    rw [hv x hx c' hc'] at hy
    exact lt_of_mul_lt_mul_left' hy

/-- An rv-affine map from an open disc onto an open disc has dtdp. -/
theorem rvAffine_discToDisc {c b : K} {r s : O.ValueGroup} (hr : r ≠ 0) {f : K → K} {u : RV O}
    (affine : RVAffineOn O (openDisc O c r) f u) (image : f '' openDisc O c r = openDisc O b s) :
    ∃ g, DiscToDiscOn O (openDisc O c r) (openDisc O b s) f g := by
  classical
  let D := openDisc O c r
  let B := openDisc O b s
  let k := unsignedValueUnit O u
  have hk : k ≠ 0 := ((Group.isUnit u).map (unsignedValueUnit O)).ne_zero
  have hv : ValAffineOn O D f k := affine.toValAffine O
  have inj : Set.InjOn f D := by
    intro x hx y hy e
    have h := affine x hx y hy
    rw [sub_eq_zero.2 e,map_zero] at h
    exact sub_eq_zero.1 ((rv_eq_zero_iff O).1
      ((mul_eq_zero (M₀ := RV0 O)).1 h.symm |>.resolve_left WithZero.coe_ne_zero))
  have bij : Set.BijOn f D B := ⟨fun x hx => show f x ∈ openDisc O b s from image ▸ Set.mem_image_of_mem f hx,inj,
    fun y hy => (image.symm ▸ hy : y ∈ f '' D)⟩
  let := (⟨0⟩ : Nonempty K)
  let g := Function.invFunOn f D
  have inv : Set.InvOn g f D B := bij.invOn_invFunOn
  have gbij : Set.BijOn g B D := bij.symm inv.symm
  have gimage : g '' openDisc O b s = openDisc O c r := gbij.image_eq
  have hs : s ≠ 0 := by
    rw [radius_eq_shift_mul O hr hk image hv]
    exact mul_ne_zero hk hr
  have gv : ValAffineOn O B g k⁻¹ := by
    intro y hy y' hy'
    have e := hv (g y) (gbij.mapsTo hy) (g y') (gbij.mapsTo hy')
    rw [inv.2 hy,inv.2 hy'] at e
    rw [e,← mul_assoc,inv_mul_cancel₀ hk,one_mul]
  refine ⟨g,bij,inv,valAffine_concentric O hr hk image hv,
    valAffine_concentric O hs (inv_ne_zero hk) gimage gv⟩

end Cells

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M} {k : ℕ}

local notation "Z" => CanonicalSort O

theorem RetainedFieldFamily.firstDomain_eq_image (A : RetainedFieldFamily M S 2 k)
    (q : A.tags → RV0 O) : A.firstDomain q = Prod.fst '' A.pairFiber q := by
  ext x
  rw [A.firstDomain_iff_pair]
  exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,fun ⟨p,h,e⟩ => ⟨p.2,e ▸ h⟩⟩

/-- The parameterized Definition 5.19 for a retained family with two field
coordinates. Every nonempty fiber over an RV tag is a 2-cell, and the
positioning functions and paradigms are given uniformly by functions whose
graphs are definable over the fixed base. -/
structure TwoCellFamily (A : RetainedFieldFamily M S 2 k) where
  position : K → (A.tags → RV0 O) → K
  paradigm : (A.tags → RV0 O) → RV0 O
  positionDef : DefinableRelation M S.carrier (fun
    (a : SortedAssignment Z (MixedVariables 1 A.tags))
    (b : fieldAssignment 1 Z) => position (a .vf 0) (a .rv) = b .vf 0)
  paradigmDef : DefinableRelation M S.carrier (fun
    (a : SortedAssignment Z (RVVariables A.tags))
    (b : SortedAssignment Z (RVVariables (Fin 1))) => paradigm (a .rv) = b .rv 0)
  cells : ∀ q, (A.pairFiber q).Nonempty →
    IsTwoCell O (A.pairFiber q) (fun x => position x q) (paradigm q)

namespace TwoCellFamily

variable {A : RetainedFieldFamily M S 2 k} (G : TwoCellFamily A)

theorem shapes (q : A.tags → RV0 O) :
    A.pairFiber q = positionedCell O (A.firstDomain q) (fun x => G.position x q) (G.paradigm q) := by
  rw [A.firstDomain_eq_image]
  by_cases ne : (A.pairFiber q).Nonempty
  · have pos := (G.cells q ne).positioned
    ext p
    constructor
    · intro hp
      have m : p.1 ∈ Prod.fst '' A.pairFiber q := ⟨p,hp,rfl⟩
      have h : p.2 ∈ verticalFiber (A.pairFiber q) p.1 := hp
      rw [pos p.1 m] at h
      exact ⟨m,h⟩
    · rintro ⟨m,h⟩
      have h' : p.2 ∈ {y | rv O (y - G.position p.1 q) = G.paradigm q} := h
      rw [← pos p.1 m] at h'
      exact h'
  · rw [Set.not_nonempty_iff_eq_empty.1 ne]
    ext p
    simp [positionedCell]

/-- Every 2-cell family is a tagged positioned family. -/
@[expose] def toTaggedPositioningData : TaggedPositioningData A where
  position := G.position
  paradigm := G.paradigm
  positionDef := G.positionDef
  paradigmDef := G.paradigmDef
  shapes := G.shapes

/-- On each nonempty fiber, the positioning function is constant or
rv-affine on the first projection. The construction in Lemma 5.20 has this
property. Case (3b) of Definition 5.19 does not require it. -/
@[expose] def AffineLeaves : Prop :=
  ∀ q, (A.pairFiber q).Nonempty →
    (∀ x ∈ Prod.fst '' A.pairFiber q, ∀ y ∈ Prod.fst '' A.pairFiber q, G.position x q = G.position y q) ∨
      ∃ u : RV O, RVAffineOn O (Prod.fst '' A.pairFiber q) (fun x => G.position x q) u

/-- An affine 2-cell family gives the tagged two-cell geometry. -/
@[expose] def toTaggedTwoCellGeometry (aff : G.AffineLeaves) : TaggedTwoCellGeometry A where
  toTaggedPositioningData := G.toTaggedPositioningData
  leaves := by
    intro q
    change (∀ x ∈ A.firstDomain q, ∀ y ∈ A.firstDomain q, G.position x q = G.position y q) ∨
      ∃ (a b : K) (r s : O.ValueGroup) (u : RV O), r ≠ 0 ∧ s ≠ 0 ∧
        A.firstDomain q = openDisc O a r ∧ (fun x => G.position x q) '' A.firstDomain q = openDisc O b s ∧
        RVAffineOn O (A.firstDomain q) (fun x => G.position x q) u
    rw [A.firstDomain_eq_image]
    by_cases ne : (A.pairFiber q).Nonempty
    · have cell := G.cells q ne
      rcases cell.kind with constant | ⟨_,_,⟨g,dtd⟩,_⟩ | ⟨c,d,r,s,_,u,_,_,hr,hs,src,dst,dtd,affine,_⟩
      · exact Or.inl constant
      · rcases aff q ne with constant | ⟨u,affine⟩
        · exact Or.inl constant
        rcases cell.oneCell with ⟨a,point⟩ | ⟨c,r,_,hr,disc,_⟩
        · refine Or.inl (fun x hx y hy => ?_)
          rw [point] at hx hy
          rw [Set.mem_singleton_iff.1 hx,Set.mem_singleton_iff.1 hy]
        · obtain ⟨b,s,hs,image⟩ := dtd.2.2.1 c r hr (disc ▸ subset_rfl)
          refine Or.inr ⟨c,b,r,s,u,hr,hs,disc,?_,affine⟩
          rw [disc]
          exact image
      · refine Or.inr ⟨c,d,r,s,u,hr,hs,src,?_,src ▸ affine⟩
        rw [src]
        exact dtd.1.image_eq
    · rw [Set.not_nonempty_iff_eq_empty.1 ne]
      exact Or.inl (fun x hx => by simp at hx)

theorem toTaggedTwoCellGeometry_position (aff : G.AffineLeaves) :
    (G.toTaggedTwoCellGeometry aff).position = G.position := rfl

theorem toTaggedTwoCellGeometry_paradigm (aff : G.AffineLeaves) :
    (G.toTaggedTwoCellGeometry aff).paradigm = G.paradigm := rfl

end TwoCellFamily

end GeneralizedEuler.Section5
