module

public import Section5.TwoCellDefinition
public import Section5.TaggedProductContractionComparison
public import Section5.BalancedCellRuns
public import Section5.PositioningChartHypotheses
public import Section4.BaseAndDimension
import all Section3.AffineSlopes

/-! Lemma 5.25. Two contraction orders of a definable 2-cell have equal
graded classes. A 2-cell of type (a) or (b) is a product in each fiber,
which settles every tagged family of such cells. For a 2-cell in `VF²`
of type (c), the elementary base supplies named centers, the paradigm and
the slope, and the balanced runs compare exactly. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder
  FirstOrder.Language

universe z

section Witness

variable {L : Language} {E : Type*} {Z : TCsort → Type z}

/-- The field analogue of `rv_base_witness`: over an elementary base every
nonempty definable set of field tuples has a point in the base. -/
theorem vf_base_witness (M : SortedStructure L E Z) (S : SortedSubstructure M)
    (elementary : ∀ {Var : TCsort → Type z} (φ : SortedFormula L E Var)
      (a : ∀ s, Var s → S.carrier s),
      φ.realize S.structureOn a ↔ φ.realize M (fun s => Subtype.val ∘ a s))
    {n : ℕ} {U : Set (fieldAssignment n Z)} (hd : SortedDefinableOver M S.carrier U)
    (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ i, x .vf i ∈ S.carrier .vf := by
  obtain ⟨φ,hφ⟩ := hd
  let rename (s : TCsort) : (S.carrier s ⊕ MixedVariables n Empty s) →
      AddSortedBlock (fun t => (S.carrier t : Type _)) .vf n s :=
    Sum.map id (by cases s; exacts [fun i => ⟨i,⟨rfl⟩⟩, Empty.elim])
  let θ := φ.relabel rename
  have spec (x : Fin n → Z .vf) :
      θ.realize M (appendSortedBlock (fun _ => Subtype.val) x) ↔ fieldTupleAssignment x ∈ U := by
    have hh := (hφ (fieldTupleAssignment x)).symm
    rw [SortedFormula.realize_relabel]
    convert hh using 2
    funext s i
    cases s <;> rcases i with i | i <;> first | rfl | exact i.elim
  obtain ⟨x,hx⟩ := hne
  have hx' : fieldTupleAssignment (x .vf) ∈ U := by
    rwa [show fieldTupleAssignment (x .vf) = x from fieldAssignment_ext (fun _ => rfl)]
  have ex := (θ.realize_exBlock M .vf _).mpr ⟨x .vf,(spec (x .vf)).mpr hx'⟩
  let params (s : TCsort) (t : S.carrier s) : S.carrier s := t
  obtain ⟨y,hy⟩ := (θ.realize_exBlock S.structureOn .vf _).mp
    ((elementary (θ.exBlock .vf n) params).mpr ex)
  refine ⟨fieldTupleAssignment (fun i => (y i).val),(spec _).mp ?_,fun i => (y i).property⟩
  have lift := (elementary θ (appendSortedBlock params y)).mp hy
  have eq : appendSortedBlock (fun _ => Subtype.val) (fun i => (y i).val) =
      (fun s => Subtype.val ∘ appendSortedBlock params y s) := by
    funext s i
    rcases i with i | ⟨i,⟨he⟩⟩
    · rfl
    · cases he; rfl
  rw [eq]
  exact lift

end Witness

section Product

variable {K : Type z} [Field K] {O : ValuationSubring K}
  {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M} {k : ℕ}

/-- A 2-cell of type (a) or (b) is the product of its projections. -/
theorem TwoCellFamily.productFiber_of_not_balanced {A : RetainedFieldFamily M S 2 k}
    (G : TwoCellFamily A) (q : A.tags → RV0 O)
    (bal : ¬ ((A.pairFiber q).Nonempty ∧ IsBalancedIn O (A.pairFiber q) (fun x => G.position x q))) :
    q ∈ A.productFibers := by
  let D := A.firstDomain q
  let f (x : K) := G.position x q
  let t := G.paradigm q
  have constantProduct (x₀ : K) (hx₀ : x₀ ∈ D) (const : ∀ x ∈ D, f x = f x₀) : q ∈ A.productFibers :=
    A.productFiber_of_pairFiber_eq q D _ ((G.shapes q).trans (constant_positioned_cell_product O D f (f x₀) t const))
  by_cases ne : (A.pairFiber q).Nonempty
  · have cell := G.cells q ne
    have dom : Prod.fst '' A.pairFiber q = D := (A.firstDomain_eq_image q).symm
    obtain ⟨p,hp⟩ := ne
    have hx₀ : p.1 ∈ D := dom ▸ ⟨p,hp,rfl⟩
    rcases cell.kind with constant | ⟨_,_,_,⟨b,point⟩ | ⟨b,s,hs,image,large⟩⟩ | balanced
    · rw [dom] at constant
      exact constantProduct p.1 hx₀ (fun x hx => constant x hx p.1 hx₀)
    · rw [dom] at point
      refine constantProduct p.1 hx₀ (fun x hx => ?_)
      have h₁ : f x ∈ f '' D := Set.mem_image_of_mem f hx
      have h₂ : f p.1 ∈ f '' D := Set.mem_image_of_mem f hx₀
      rw [point] at h₁ h₂
      exact h₁.trans h₂.symm
    · rw [dom] at image
      have maps : Set.MapsTo f D (openDisc O b s) := fun x hx => image ▸ Set.mem_image_of_mem f hx
      exact A.productFiber_of_pairFiber_eq q D _
        ((G.shapes q).trans (positionedCell_product_of_radius O hs hx₀ maps large))
    · exact (bal ⟨⟨p,hp⟩,balanced⟩).elim
  · intro b h₀ _
    obtain ⟨x,hx,ex⟩ := h₀
    exact (ne ⟨(x 0,x 1),by
      change (Fin.cases (x 0) (fun _ => x 1),q) ∈ A.carrier
      have e : (Fin.cases (x 0) (fun _ => x 1) : Fin 2 → K) = x := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        rw [Fin.eq_zero j]
        rfl
      rw [e]
      exact hx⟩).elim

end Product

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
local notation "U₁" => MixedVariables 1 Empty

/-- Lemma 5.25 for every tagged family of 2-cells of types (a) and (b):
both contraction orders are actual standard contraction runs with equal
graded terminal classes. -/
theorem product_two_cell_contraction_orders
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    (A : RetainedFieldFamily 𝓜 S 2 k) (G : TwoCellFamily A)
    (notBalanced : ∀ q, ¬ ((A.pairFiber q).Nonempty ∧
      IsBalancedIn O (A.pairFiber q) (fun x => G.position x q)))
    (zero : S.carrier .rv) (hz : zero.val = 0) :
    ∃ (U V : RetainedFieldFamily 𝓜 S 0 (k+2)) (a b : ℕ) (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
      HeadContractionRun A U ∧ HeadContractionRun (A.permuteVF (Equiv.swap 0 1)) V ∧
        U.terminalGradedClass idx zero hz = V.terminalGradedClass idy zero hz := by
  have shape (x : Fin 2 → K) (t : A.tags → RV0 O) : (x,t) ∈ A.carrier ↔
      (x 0,t) ∈ A.factorProjection 0 ∧ (x 1,t) ∈ A.factorProjection 1 := by
    constructor
    · intro h
      exact ⟨⟨x,h,rfl⟩,⟨x,h,rfl⟩⟩
    · rintro ⟨h₀,h₁⟩
      exact G.productFiber_of_not_balanced t (notBalanced t) x h₀ h₁
  exact tagged_product_contraction_orders_of_definable_factors O hO power S A
    (A.factorProjection 0) (A.factorProjection 1) shape
    (A.factorProjection_mixed_definable 0) (A.factorProjection_mixed_definable 1)
    head.fieldTerms head.minusOne head.minusOne_realizes head.fieldTerms_realize
    (chart.saturatedCenters A.tags A.finiteTags) chart.immediate zero hz

/-- Lemma 5.25. Let `C ⊆ VF²` be a definable 2-cell, with positioning
function and paradigm definable over the base. There are standard
contractions in the two orders whose graded terminal classes are equal.
The base is assumed to be an elementary substructure, as it is in Section 5
by Hypothesis 5.11 and Corollary 2.17. -/
theorem two_cell_contraction_runs
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    (elementary : ∀ {Var : TCsort → Type z} (φ : SortedFormula L E Var)
      (a : ∀ s, Var s → S.carrier s),
      φ.realize S.structureOn a ↔ φ.realize 𝓜 (fun s => Subtype.val ∘ a s))
    (C : Set (K × K)) (defC : SortedDefinableOver 𝓜 S.carrier (fieldPairAssignment O ⁻¹' C))
    (G : TwoCellFamily (RetainedFieldFamily.fieldPairSet hO power S C defC))
    (zero : S.carrier .rv) (hz : zero.val = 0) :
    ∃ (U V : RetainedFieldFamily 𝓜 S 0 2) (a b : ℕ) (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
      HeadContractionRun (RetainedFieldFamily.fieldPairSet hO power S C defC) U ∧
      HeadContractionRun ((RetainedFieldFamily.fieldPairSet hO power S C defC).permuteVF (Equiv.swap 0 1)) V ∧
        U.terminalGradedClass idx zero hz = V.terminalGradedClass idy zero hz := by
  classical
  let A := RetainedFieldFamily.fieldPairSet hO power S C defC
  let q₀ : A.tags → RV0 O := fun e => e.elim
  have uniq (q : A.tags → RV0 O) : q = q₀ := funext (fun e => e.elim)
  by_cases bal : (A.pairFiber q₀).Nonempty ∧ IsBalancedIn O (A.pairFiber q₀) (fun x => G.position x q₀)
  swap
  · refine product_two_cell_contraction_orders S head chart A G (fun q => ?_) zero hz
    rw [uniq q]
    exact bal
  obtain ⟨f₀,hf₀⟩ : ∃ f₀ : K → K, f₀ = fun x => G.position x q₀ := ⟨_,rfl⟩
  rw [← hf₀] at bal
  obtain ⟨ne,c,d,r,s,g,u,t₁,t₂,hr,hs,src,dst,dtd,affine,fib⟩ := bal
  let t := G.paradigm q₀
  let D := openDisc O c r
  let E' := openDisc O d s
  have hD : c ∈ D := mem_openDisc_center O hr c
  have shape : A.pairFiber q₀ = positionedCell O D f₀ t := by
    rw [G.shapes q₀,A.firstDomain_eq_image,src,hf₀]
  have pairC : A.pairFiber q₀ = C := Set.ext fun p => Iff.rfl
  have vert (a : K) (ha : a ∈ D) : verticalFiber (A.pairFiber q₀) a = {y | rv O (y - f₀ a) = t} := by
    rw [shape]
    ext y
    exact ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩
  have preimg (a : K) (ha : a ∈ D) : {x ∈ D | rv O (f₀ x - f₀ a) = t} = {x | rv O (a - x) = t₁} := by
    rw [← (fib a ha).2,vert a ha]
    rfl
  -- definability of the two projections and of the positioning function
  have defD : SortedDefinableOver 𝓜 S.carrier {x : fieldAssignment 1 Z | x .vf 0 ∈ D} := by
    have h := A.factorProjection_mixed_definable 0
    have e : {x : fieldAssignment 1 Z | x .vf 0 ∈ D} =
        {a : SortedAssignment Z (MixedVariables 1 A.tags) | (a .vf 0,a .rv) ∈ A.factorProjection 0} := by
      ext x
      change x .vf 0 ∈ D ↔ (x .vf 0,x .rv) ∈ A.factorProjection 0
      rw [uniq (x .rv)]
      change x .vf 0 ∈ D ↔ x .vf 0 ∈ A.firstDomain q₀
      rw [A.firstDomain_eq_image,src]
    rw [e]
    exact h
  have defE : SortedDefinableOver 𝓜 S.carrier {x : fieldAssignment 1 Z | x .vf 0 ∈ E'} := by
    have h := A.factorProjection_mixed_definable 1
    have e : {x : fieldAssignment 1 Z | x .vf 0 ∈ E'} =
        {a : SortedAssignment Z (MixedVariables 1 A.tags) | (a .vf 0,a .rv) ∈ A.factorProjection 1} := by
      ext x
      change x .vf 0 ∈ openDisc O d s ↔ ∃ b : Fin 2 → K, (b,x .rv) ∈ A.carrier ∧ b 1 = x .vf 0
      rw [← dst]
      constructor
      · rintro ⟨p,hp,e⟩
        let b : Fin 2 → K := Fin.cases p.1 (fun _ => p.2)
        refine ⟨b,?_,e⟩
        change fieldTupleAssignment b ∈ fieldPairAssignment O ⁻¹' C
        exact hp
      · rintro ⟨b,hb,e⟩
        refine ⟨(b 0,b 1),?_,e⟩
        change fieldTupleAssignment b ∈ fieldPairAssignment O ⁻¹' C at hb
        exact hb
    rw [e]
    exact h
  have defF : DefinableRelation 𝓜 S.carrier (fun (x y : fieldAssignment 1 Z) => f₀ (x .vf 0) = y .vf 0) := by
    apply G.positionDef.congr
    intro x y
    change G.position (x .vf 0) (x .rv) = y .vf 0 ↔ f₀ (x .vf 0) = y .vf 0
    rw [hf₀,uniq (x .rv)]
  have defPoint (p : S.carrier .vf) : SortedDefinableOver 𝓜 S.carrier {x : fieldAssignment 1 Z | x .vf 0 = p.val} :=
    SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := U₁) .vf 0 (.var (.inl p))
  -- named points from the elementary base
  obtain ⟨x₀,hx₀,hxS⟩ := vf_base_witness 𝓜 S elementary defD ⟨fieldTupleAssignment (fun _ => c),hD⟩
  obtain ⟨a₀,ha₀⟩ : ∃ a₀ : S.carrier .vf, a₀.val ∈ D := ⟨⟨x₀ .vf 0,hxS 0⟩,hx₀⟩
  obtain ⟨y₀,hy₀,hyS⟩ := vf_base_witness 𝓜 S elementary (defF.image (defPoint a₀))
    ⟨fieldTupleAssignment (fun _ => f₀ a₀.val),fieldTupleAssignment (fun _ => a₀.val),rfl,rfl⟩
  obtain ⟨b₀,center⟩ : ∃ b₀ : S.carrier .vf, f₀ a₀.val = b₀.val := by
    obtain ⟨x,hx,e⟩ := hy₀
    refine ⟨⟨y₀ .vf 0,hyS 0⟩,?_⟩
    change f₀ a₀.val = y₀ .vf 0
    rw [← e]
    exact congrArg f₀ hx.symm
  have : Finite A.tags := A.finiteTags
  have top : SortedDefinableOver 𝓜 S.carrier (Set.univ : Set (SortedAssignment Z (RVVariables A.tags))) :=
    ⟨.imp .falsum .falsum,fun _ => ⟨fun _ h => h,fun _ => Set.mem_univ _⟩⟩
  have defT : isRVSet 𝓜 S {w : Fin 1 → RV0 O | w 0 = t} := by
    have h := G.paradigmDef.image top
    unfold isRVSet
    convert h using 1
    ext w
    constructor
    · intro hw
      exact ⟨rvAssignment q₀,Set.mem_univ _,hw.symm⟩
    · rintro ⟨a,_,ha⟩
      have e : a .rv = q₀ := uniq _
      change G.paradigm (a .rv) = w .rv 0 at ha
      rw [e] at ha
      exact ha.symm
  obtain ⟨w₀,hw₀,hwS⟩ := rv_base_witness 𝓜 S S (fun _ => subset_rfl) subset_rfl elementary defT
    ⟨fun _ => t,rfl⟩
  obtain ⟨t₀,ht₀⟩ : ∃ t₀ : S.carrier .rv, t₀.val = t := ⟨⟨w₀ 0,hwS 0⟩,hw₀⟩
  -- a named slope
  let P := RVVariables Empty
  let Gr : Set (SortedAssignment Z (SumVariables (SumVariables P U₁) U₁)) :=
    {a | a .vf (.inl (.inr 0)) ∈ D ∧ f₀ (a .vf (.inl (.inr 0))) = a .vf (.inr 0)}
  have defGr : SortedDefinableOver 𝓜 S.carrier Gr := by
    have h₁ := defD.pullback_relabel (fun _ => (Sum.inl ∘ Sum.inr : U₁ _ → SumVariables (SumVariables P U₁) U₁ _))
    have h₂ : SortedDefinableOver 𝓜 S.carrier {a : SortedAssignment Z (SumVariables U₁ U₁) |
        f₀ ((fun s => a s ∘ Sum.inl) .vf 0) = (fun s => a s ∘ Sum.inr) .vf 0} := defF
    have h₃ := h₂.pullback_relabel (fun _ => (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr :
      SumVariables U₁ U₁ _ → SumVariables (SumVariables P U₁) U₁ _))
    exact h₁.inter h₃
  have slopes := affinePositioningSlope_definable O hO power S head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize defGr
  let p₀ : SortedAssignment Z P := fun s i => by cases s <;> exact i.elim
  have defW : isRVSet 𝓜 S {w : Fin 1 → RV0 O | w 0 ≠ 0 ∧ affinePositioningSlope O Gr p₀ (w 0)} := by
    let ren : (s : TCsort) → SumVariables P (RVVariables (Fin 1)) s → RVVariables (Fin 1) s
      | .vf => Sum.elim PEmpty.elim id
      | .rv => Sum.elim Empty.elim id
    have nz := (SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier)
      (Var := RVVariables (Fin 1)) .rv 0 rvZeroTerm).compl
    have sl : SortedDefinableOver 𝓜 S.carrier {w : SortedAssignment Z (RVVariables (Fin 1)) |
        affinePositioningSlope O Gr p₀ (w .rv 0)} := by
      convert slopes.pullback_relabel ren using 1
      ext w
      have e : (fun s => (fun s => w s ∘ ren s) s ∘ Sum.inl) = p₀ := by
        funext s i
        cases s <;> exact i.elim
      change affinePositioningSlope O Gr p₀ (w .rv 0) ↔
        affinePositioningSlope O Gr (fun s => (fun s => w s ∘ ren s) s ∘ Sum.inl) (w .rv 0)
      rw [e]
    unfold isRVSet
    convert nz.inter sl using 1
    ext w
    have ev : (rvZeroTerm : SortedTerm L E (WithBase S.carrier (RVVariables (Fin 1))) .rv).realize 𝓜
        (fun s => Sum.elim Subtype.val (w s)) = 0 := realize_rvZeroTerm O hO power _
    change (w .rv 0 ≠ 0 ∧ _) ↔ (¬ w .rv 0 = _ ∧ _)
    rw [ev]
    exact Iff.rfl
  have slopeAffine (v : RV0 O) (h : affinePositioningSlope O Gr p₀ v) :
      ∀ x ∈ D, ∀ y ∈ D, rv O (f₀ x - f₀ y) = v * rv O (x - y) := by
    intro x hx y hy
    exact h (fieldTupleAssignment (fun _ => x)) (fieldTupleAssignment (fun _ => f₀ x))
      (fieldTupleAssignment (fun _ => y)) (fieldTupleAssignment (fun _ => f₀ y)) ⟨hx,rfl⟩ ⟨hy,rfl⟩
  have affineD : RVAffineOn O D f₀ u := affine
  obtain ⟨v₀,⟨hv₀,slv₀⟩,hvS⟩ := rv_base_witness 𝓜 S S (fun _ => subset_rfl) subset_rfl elementary defW
    ⟨fun _ => (u : RV0 O),WithZero.coe_ne_zero,fun a b c' d' hab hcd => by
      have h₁ : f₀ (a .vf 0) = b .vf 0 := hab.2
      have h₂ : f₀ (c' .vf 0) = d' .vf 0 := hcd.2
      have h := affineD (a .vf 0) hab.1 (c' .vf 0) hcd.1
      rw [h₁,h₂] at h
      exact h⟩
  obtain ⟨u',hu'⟩ := WithZero.ne_zero_iff_exists.mp hv₀
  obtain ⟨u₀,hu⟩ : ∃ u₀ : S.carrier .rv, u₀.val = (u' : RV0 O) := ⟨⟨v₀ 0,hvS 0⟩,hu'.symm⟩
  have affine' : RVAffineOn O D f₀ u' := by
    intro x hx y hy
    rw [hu']
    exact slopeAffine (v₀ 0) slv₀ x hx y hy
  -- the opposite paradigm and the radius inequalities
  have ht₁ : t₁ = oppositeParadigm O t u' := by
    obtain ⟨z,hz⟩ := rv_surjective O t₁
    have m : c - z ∈ {x | rv O (c - x) = t₁} := by
      change rv O (c - (c - z)) = t₁
      rw [sub_sub_cancel,hz]
    rw [← preimg c hD] at m
    obtain ⟨hx,hf⟩ := m
    have h := (affine_fiber_iff O affine' hx hD t).1 hf
    rw [sub_sub_cancel,hz] at h
    exact h
  have hopp : unsignedValue O (oppositeParadigm O t u') < r := by
    obtain ⟨z,hz⟩ := rv_surjective O (oppositeParadigm O t u')
    have m : c - z ∈ {x | rv O (c - x) = t₁} := by
      change rv O (c - (c - z)) = t₁
      rw [sub_sub_cancel,hz,ht₁]
    rw [← preimg c hD] at m
    have hx : c - z ∈ openDisc O c r := m.1
    change O.valuation (c - z - c) < r at hx
    rw [sub_sub_cancel_left,O.valuation.map_neg,← unsignedValue_rv,hz] at hx
    exact hx
  have image : f₀ '' D = E' := dtd.1.image_eq
  have hk : unsignedValueUnit O u' ≠ 0 := ((Group.isUnit u').map (unsignedValueUnit O)).ne_zero
  have hsr : s = unsignedValueUnit O u' * r := radius_eq_shift_mul O hr hk image (affine'.toValAffine O)
  have small : unsignedValue O t₀.val < s := by
    have h := hopp
    rw [unsignedValue_oppositeParadigm,div_lt_iff₀ (pos_iff_ne_zero.mpr hk)] at h
    rw [ht₀,hsr,mul_comm]
    exact h
  -- the named opposite paradigm
  have neg : head.minusOne.realize (Empty.elim : Empty → K) ∈ vfReductOfSortedSubstructure O hO power S :=
    Term.realize_mem _ _ (fun i => i.elim)
  let m₁ : S.carrier .vf := ⟨_,neg⟩
  let opp : SortedTerm L E (WithBase S.carrier (RVVariables (Fin 1))) .rv :=
    rvMulTerm (rvOfVF (.var (.inl m₁))) (rvDivTerm (.var (.inl t₀)) (.var (.inl u₀)))
  have defOpp : isRVSet 𝓜 S {w : Fin 1 → RV0 O | w 0 = oppositeParadigm O t₀.val u'} := by
    have h := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier)
      (Var := RVVariables (Fin 1)) .rv 0 opp
    unfold isRVSet
    convert h using 1
    ext w
    have ev : opp.realize 𝓜 (fun s => Sum.elim Subtype.val (w s)) = oppositeParadigm O t₀.val u' := by
      rw [realize_rvMulTerm O hO power,realize_rvDivTerm O hO power,eval_rvOfVF O hO power]
      change rv O (head.minusOne.realize (Empty.elim : Empty → K)) * (t₀.val / u₀.val) = _
      rw [head.minusOne_realizes,hu]
      rfl
    change w .rv 0 = _ ↔ w .rv 0 = opp.realize 𝓜 (fun s => Sum.elim Subtype.val (w s))
    rw [ev]
  obtain ⟨o₀,ho₀,hoS⟩ := rv_base_witness 𝓜 S S (fun _ => subset_rfl) subset_rfl elementary defOpp
    ⟨fun _ => oppositeParadigm O t₀.val u',rfl⟩
  obtain ⟨t'₀,ht'⟩ : ∃ t'₀ : S.carrier .rv, t'₀.val = oppositeParadigm O t₀.val u' :=
    ⟨⟨o₀ 0,hoS 0⟩,ho₀⟩
  -- the inverse positioning map
  let g' := Function.invFunOn f₀ D
  have hDa : openDisc O a₀.val r = D := openDisc_change_center O ha₀
  have hEb : openDisc O b₀.val s = E' := by
    have h : b₀.val ∈ E' := center ▸ dtd.1.mapsTo ha₀
    exact openDisc_change_center O h
  have inv : Set.InvOn g' f₀ D E' := dtd.1.invOn_invFunOn
  have agree (y : K) (hy : y ∈ E') : g' y = g y := by
    have h₁ : g' y ∈ D := (dtd.1.symm inv.symm).mapsTo hy
    have h₂ : g y ∈ D := (dtd.1.symm dtd.2.1.symm).mapsTo hy
    exact dtd.1.injOn h₁ h₂ ((inv.2 hy).trans (dtd.2.1.2 hy).symm)
  have dtd' : DiscToDiscOn O (openDisc O a₀.val r) (openDisc O b₀.val s) f₀ g' := by
    rw [hDa,hEb]
    refine ⟨dtd.1,inv,dtd.2.2.1,?_⟩
    intro c' r' hr' sub
    obtain ⟨c'',r'',hr'',img⟩ := dtd.2.2.2 c' r' hr' sub
    refine ⟨c'',r'',hr'',?_⟩
    rw [← img]
    exact Set.image_congr (fun y hy => agree y (sub hy))
  have defF' : DefinableRelation 𝓜 S.carrier (fun (x y : fieldAssignment 1 Z) =>
      x .vf 0 ∈ openDisc O a₀.val r ∧ f₀ (x .vf 0) = y .vf 0) := by
    rw [hDa]
    exact (defF.inter_left defD).congr (fun x y => and_comm)
  have defG' : DefinableRelation 𝓜 S.carrier (fun (x y : fieldAssignment 1 Z) =>
      x .vf 0 ∈ openDisc O b₀.val s ∧ g' (x .vf 0) = y .vf 0) := by
    rw [hEb]
    apply ((defF.inter_left defD).transpose.inter_left defE).congr
    intro x y
    constructor
    · rintro ⟨⟨e,hy⟩,hx⟩
      refine ⟨hx,?_⟩
      rw [← e]
      exact inv.1 hy
    · rintro ⟨hx,e⟩
      have hy : y .vf 0 ∈ D := e ▸ (dtd.1.symm inv.symm).mapsTo hx
      exact ⟨⟨by rw [← e]; exact inv.2 hx,hy⟩,hx⟩
  have hC : C = positionedCell O (openDisc O a₀.val r) f₀ t₀.val := by
    rw [← pairC,shape,hDa,ht₀]
  have defC' : SortedDefinableOver 𝓜 S.carrier
      (fieldPairAssignment O ⁻¹' positionedCell O (openDisc O a₀.val r) f₀ t₀.val) := hC ▸ defC
  have famEq : RetainedFieldFamily.fieldPairSet hO power S C defC =
      RetainedFieldFamily.fieldPairSet hO power S _ defC' := by
    unfold RetainedFieldFamily.fieldPairSet
    congr 1
    rw [hC]
  rw [← hDa] at affine'
  obtain ⟨U,V,idx,idy,ru,rv',eq⟩ := balanced_cell_contraction_runs O hO power S head.fieldTerms head.minusOne
    head.minusOne_realizes head.fieldTerms_realize a₀ b₀ r s hr f₀ g' t₀ t'₀ u₀ u' hu ht' affine' dtd'
    center small defC' defF' defG' zero hz
  refine ⟨U,V,2,2,idx,idy,?_,?_,eq⟩
  · rw [famEq]
    exact ru
  · rw [famEq]
    exact rv'

end GeneralizedEuler.Section5
