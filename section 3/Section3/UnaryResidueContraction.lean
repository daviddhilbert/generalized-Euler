module

public import Section3.CanonicalContraction
public import Section3.CanonicalDerivativeFormulas
import all Section2.ResidueTopology
import all Section2.SortedStructure
import all Section2.FieldCellTransfer
import all Section2.RecoveredValuedField
import all Section3.DefinableBoundary

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

section ResidueLabels

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] {E : Type*} (power : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO power

private theorem finite_of_ominimal_empty_interior {A : Type*} [LinearOrder A]
    [TopologicalSpace A] [OrderTopology A] {J : Language} [J.Structure A]
    (omin : IsOMinimal (K := A) J) {D : Set A} (d : (univ : Set A).Definable₁ J D)
    (small : interior D = ∅) : D.Finite := by
  obtain ⟨C,cells,covers⟩ := omin D d
  rw [covers]
  apply C.finite_toSet.biUnion
  intro B hB
  have sub : B ⊆ D := fun x hx => covers.symm.subset (mem_iUnion₂.mpr ⟨B,hB,hx⟩)
  have empty (op : IsOpen B) : B = ∅ := eq_empty_of_subset_empty (small ▸ interior_maximal sub op)
  rcases cells B hB with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,b,rfl⟩
  · exact empty isOpen_univ ▸ finite_empty
  · exact finite_singleton _
  · exact empty isOpen_Iio ▸ finite_empty
  · exact empty isOpen_Ioi ▸ finite_empty
  · exact empty isOpen_Ioo ▸ finite_empty

/-- A unary exceptional RV set of dimension less than one excludes
only finitely many residue labels. -/
theorem finite_residue_labels_of_small_RV_set {V : TCsort → Type*}
    (names : ∀ s, V s → CanonicalSort O s) (D : Set (Fin 1 → RV0 O))
    (defD : BlockDefinable M names .rv D)
    (induced : HasInducedResidueDefinability O M) :
    letI := residueLinearOrder O hO
    letI := rvOrderTopology O hO
    IsOMinimal (K := Residue O) L →
    projectionDimensionWithBot D < (1 : WithBot ℕ) →
    {r : Residue O | (fun _ : Fin 1 => residueRV O r) ∈ D}.Finite := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := residueOrderTopology O hO
  letI := rvOrderTopology O hO
  letI : OrderTopology (Residue O) := ⟨rfl⟩
  intro omin dim
  let B : Set (Fin 1 → Residue O) := {a | residueRV O ∘ a ∈ D}
  let C : Set (Residue O) := {r | (fun _ : Fin 1 => residueRV O r) ∈ D}
  have dB : (univ : Set (Residue O)).Definable L B := by
    have h := definable_residue_preimage_of_scaled_rv_set O hO power induced
      D (defD.sortedDefinableOver_univ_rv M names) (fun _ => 1)
    convert h using 1
    ext a
    change (residueRV O ∘ a) ∈ D ↔ (fun i => (1 : RV0 O) * residueRV O (a i)) ∈ D
    rw [show (fun i => (1 : RV0 O) * residueRV O (a i)) = residueRV O ∘ a from
      funext fun i => one_mul (residueRV O (a i))]
  have eqC : {a : Fin 1 → Residue O | a 0 ∈ C} = B := by
    ext a
    change (fun _ : Fin 1 => residueRV O (a 0)) ∈ D ↔ _
    have same : (fun _ : Fin 1 => residueRV O (a 0)) = residueRV O ∘ a :=
      funext fun i => Fin.eq_zero i ▸ rfl
    rw [same]
    rfl
  have dC : (univ : Set (Residue O)).Definable₁ L C := by
    change (univ : Set (Residue O)).Definable L {a : Fin 1 → Residue O | a 0 ∈ C}
    rwa [eqC]
  apply finite_of_ominimal_empty_interior omin dC
  have sub : embeddedResidueSet O B ⊆ D := by
    rw [embeddedResidueSet_eq_image]
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  have emptyImg : interior (embeddedResidueSet O B) = ∅ :=
    eq_empty_of_subset_empty ((interior_mono sub).trans (dimensionWithBot_lt_arity_iff.mp dim).subset)
  have thin := dimensionWithBot_lt_arity_iff.mpr emptyImg
  have empB : interior B = ∅ := by
    apply dimensionWithBot_lt_arity_iff.mp
    rcases B.eq_empty_or_nonempty with he | hne
    · simp [he,projectionDimensionWithBot]
    · have hImg : (embeddedResidueSet O B).Nonempty := by
        rw [embeddedResidueSet_eq_image]; exact hne.image _
      have eq := embeddedResidueSet_projectionDimension O hO B
      rw [finiteTupleProjectionDimension_fin,finiteTupleProjectionDimension_fin] at eq
      change dimensionWithBot (embeddedResidueSet O B) (projectionDimension _) < _ at thin
      change dimensionWithBot B (projectionDimension B) < _
      rwa [dimensionWithBot_of_nonempty hne,←eq,←dimensionWithBot_of_nonempty hImg]
  have onto : B = (Homeomorph.funUnique (Fin 1) (Residue O)) ⁻¹' C := eqC.symm
  rw [onto,←(Homeomorph.funUnique (Fin 1) (Residue O)).preimage_interior] at empB
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  have mem : (Homeomorph.funUnique (Fin 1) (Residue O)).symm r ∈
      (Homeomorph.funUnique (Fin 1) (Residue O)) ⁻¹' interior C := by simpa
  rw [empB] at mem
  exact mem

end ResidueLabels

section Canonical

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {V : TCsort → Type u}

/-- The two maps in Remark 3.30 can be contracted simultaneously on
residue fibers after deleting a finite exceptional set. Each bad
leading-term locus is defined over the parameters of the input graphs. -/
theorem canonical_unary_residue_contractions [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F graph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    HasInducedResidueDefinability d.ring d.structureOn →
    (∀ k (R : Set (Fin k → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L R →
      interior R = ∅ → IsNowhereDense R) →
    ∀ (v : ∀ s, V s → CanonicalSort d.ring s) (f : K → K)
      (G : ScalarFunctionGraphFormula L E V .vf 1),
      (∀ b : Option (Fin 1) → K, G.realize d.structureOn
        (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f (b (some 0))) →
      ∃ U : Bool → Set (Fin 1 → RV0 d.ring), (∀ i, BlockDefinable d.structureOn v .rv (U i)) ∧
        let bad := {r : Residue d.ring | ∃ i, (fun _ : Fin 1 => residueRV d.ring r) ∈ U i}
        bad.Finite ∧
        ∃ g : Bool → Residue d.ring → RV0 d.ring,
          (∀ i, SortedDefinableOver d.structureOn (fun s => range (v s))
            {z : ∀ s, RVVariables (Fin 2) s → CanonicalSort d.ring s |
              ∃ r : Residue d.ring, r ≠ 0 ∧ r ∉ bad ∧ z .rv 0 = residueRV d.ring r ∧ z .rv 1 = g i r}) ∧
          ∀ (x : d.ring), IsLocalRing.residue d.ring x ≠ 0 →
            IsLocalRing.residue d.ring x ∉ bad →
            rv d.ring (f x) = g false (IsLocalRing.residue d.ring x) ∧
            ∀ e, HasOrderDerivativeAt f x e → rv d.ring e = g true (IsLocalRing.residue d.ring x) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI := residueLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := hd.1.residueModel
  intro induced tame v f G df
  classical
  let F₁ (a : Fin 1 → K) := f (a 0)
  obtain ⟨⟨G',dg'⟩,_⟩ := canonical_vf_orderPartial_formula d.ring d.convex d.rvPowers.pow v F d.orderedTerms
    F₁ G df 0
  let F₂ : Bool → K → K
    | false => f
    | true => fun x => orderPartial 0 F₁ (fun _ => x)
  let ren (s : TCsort) : V s ⊕ ScalarVariables .vf (Option (Fin 1)) s →
      AddSortedBlock (AddSortedBlock V .vf 1) .vf 1 s
    | .inl p => .inl (.inl p)
    | .inr ⟨none,h⟩ => .inr ⟨0,h⟩
    | .inr ⟨some i,h⟩ => .inl (.inr ⟨i,h⟩)
  let GF (i : Bool) := (if i then G' else G).relabel ren
  have defG (i) (a y : Fin 1 → K) :
      (GF i).realize d.structureOn (appendSortedBlock (appendSortedBlock v a) y) ↔ y 0 = F₂ i (a 0) := by
    rw [show GF i = _ from rfl,SortedFormula.realize_relabel]
    have ass : (fun s => appendSortedBlock (appendSortedBlock v a) y s ∘ ren s) =
        namedScalarAssignment v (Function.Embedding.refl K) (fun j => j.elim (y 0) a) := by
      funext s j
      rcases j with p | ⟨(_ | j),⟨rfl⟩⟩ <;> rfl
    have eq : a = fun _ => a 0 := funext fun i => Fin.eq_zero i ▸ rfl
    rw [ass]
    cases i
    · exact df _
    · refine (dg' _).trans ?_
      change (y 0 = orderPartial 0 F₁ a) ↔ y 0 = orderPartial 0 F₁ (fun _ => a 0)
      exact (congrArg (fun x => y 0 = orderPartial 0 F₁ x) eq).to_iff
  choose U dU dim h using fun i : Bool => canonical_almost_contraction d hd hQE hQEv hOM presentation
    pair residueModel powers pullback wilkie exchange tyne induced tame v
    (fun a : Fin 1 → K => F₂ i (a 0)) (GF i) (defG i)
  let B := {r : Residue d.ring | ∃ i, (fun _ : Fin 1 => residueRV d.ring r) ∈ U i}
  have fin : B.Finite := by
    have eq : B = ⋃ i, {r : Residue d.ring | (fun _ : Fin 1 => residueRV d.ring r) ∈ U i} := by
      ext r; simp [B]
    rw [eq]
    exact finite_iUnion fun i => finite_residue_labels_of_small_RV_set d.ring d.convex d.rvPowers.pow
      v (U i) (dU i) induced (hOM (Residue d.ring) _ (d.residueOrderedTerms hd)) (dim i)
  have nonzero (x : d.ring) (hx : IsLocalRing.residue d.ring x ≠ 0) :
      d.structureOn.rvMap x = residueRV d.ring (IsLocalRing.residue d.ring x) := by
    change (canonicalStructure (L := L) d.ring d.convex d.rvPowers.pow).rvMap x = _
    rw [canonicalStructure_rvMap]
    exact (residueRV_residue_of_ne_zero d.ring x hx).symm
  let a (r : Residue d.ring) : d.ring := Classical.choose (IsLocalRing.residue_surjective r)
  have ha (r : Residue d.ring) : IsLocalRing.residue d.ring (a r) = r :=
    Classical.choose_spec (IsLocalRing.residue_surjective r)
  let R (i : Bool) (r : Residue d.ring) := rv d.ring (F₂ i (a r))
  have contractions (i : Bool) (x : d.ring) (nz : IsLocalRing.residue d.ring x ≠ 0)
      (good : IsLocalRing.residue d.ring x ∉ B) :
      rv d.ring (F₂ i x) = R i (IsLocalRing.residue d.ring x) := by
    let r := IsLocalRing.residue d.ring x
    have hx : d.structureOn.rvMap ∘ (fun _ : Fin 1 => (x : K)) = fun _ => residueRV d.ring r :=
      funext (fun _ => nonzero x nz)
    have hy : d.structureOn.rvMap ∘ (fun _ : Fin 1 => (a r : K)) = fun _ => residueRV d.ring r := by
      funext j
      change d.structureOn.rvMap (a r) = _
      have nz' : IsLocalRing.residue d.ring (a r) ≠ 0 := fun he => nz ((ha r).symm.trans he)
      rw [nonzero _ nz',ha]
    have notBad : (fun _ : Fin 1 => residueRV d.ring r) ∉ U i := fun he => good ⟨i,he⟩
    have eq := h i ⟨fun _ => (x : K),hx.symm ▸ notBad⟩ ⟨fun _ => (a r : K),hy.symm ▸ notBad⟩
      (hx.trans hy.symm)
    have rv_eq : d.structureOn.rvMap = rv d.ring :=
      funext (canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow)
    change d.structureOn.rvMap (F₂ i x) = d.structureOn.rvMap (F₂ i (a r)) at eq
    rwa [rv_eq] at eq
  refine ⟨U,dU,fin,R,?_,fun x nz good => ⟨contractions false x nz good,fun e he => ?_⟩⟩
  · intro i
    let Z := CanonicalSort d.ring
    let S := fun s => range (v s)
    let M := d.structureOn
    let test (s : TCsort) : RVVariables (Fin 1) s → RVVariables (Fin 2) s :=
      match s with
      | .vf => id
      | .rv => Fin.castSucc
    have safe (j : Bool) := (BlockDefinable.sortedDefinableOver_rv M v (dU j)
      (S := S) (fun s a => ⟨a,rfl⟩)).compl.pullback_relabel test
    have unit : SortedDefinableOver M S {z : ∀ s, RVVariables (Fin 2) s → Z s |
        unsignedValue d.ring (z .rv 0) = 1} := by
      let t : SortedTerm L E (fun s => S s ⊕ RVVariables (Fin 2) s) .rv := .var (.inr 0)
      exact ⟨residueUnit t,fun _ => Iff.rfl⟩
    have graph := blockDefinable_leading_term_graph M v (fun a : Fin 1 → K => F₂ i (a 0)) (GF i) (defG i)
    have lab := BlockDefinable.sortedDefinableOver_rv M v graph (S := S) (fun s a => ⟨a,rfl⟩)
    convert (unit.inter (SortedDefinableOver.iInter safe)).inter lab using 1
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
    change (∃ r : Residue d.ring, r ≠ 0 ∧ r ∉ B ∧ z .rv 0 = residueRV d.ring r ∧ z .rv 1 = R i r) ↔
      (unsignedValue d.ring (z .rv 0) = 1 ∧ ∀ j, z .rv ∘ Fin.castSucc ∉ U j) ∧
      ∃ b : Fin 1 → K, d.structureOn.rvMap ∘ b = z .rv ∘ Fin.castSucc ∧
        d.structureOn.rvMap (F₂ i (b 0)) = z .rv 1
    have leading (x : K) : d.structureOn.rvMap x = rv d.ring x :=
      canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow x
    constructor
    · rintro ⟨r,nz,ok,in₀,in₁⟩
      have zx : z .rv ∘ Fin.castSucc = fun _ => residueRV d.ring r :=
        funext fun k => Fin.eq_zero k ▸ in₀
      refine ⟨⟨in₀.symm ▸ unsignedValue_residueRV_of_ne_zero d.ring nz,fun j hy => ok ⟨j,zx ▸ hy⟩⟩,
        fun _ => (a r : K),?_ ,?_⟩
      · rw [zx]
        funext k
        change d.structureOn.rvMap (a r) = residueRV d.ring r
        have nz' : IsLocalRing.residue d.ring (a r) ≠ 0 := fun he => nz ((ha r).symm.trans he)
        rw [nonzero _ nz',ha]
      · exact (leading _).trans in₁.symm
    · rintro ⟨⟨unit,ok⟩,b,bi,bo⟩
      have inRange : z .rv 0 ∈ range (residueRV d.ring) := by
        rw [range_residueRV]
        exact Or.inr unit
      obtain ⟨r,hr⟩ := inRange
      have nz : r ≠ 0 := by
        intro he
        rw [←hr,he,residueRV_zero,map_zero] at unit
        exact zero_ne_one unit
      have zx : z .rv ∘ Fin.castSucc = fun _ => residueRV d.ring r :=
        funext fun k => Fin.eq_zero k ▸ hr.symm
      have good : r ∉ B := fun ⟨j,hj⟩ => ok j (zx.symm ▸ hj)
      have rvb : rv d.ring (b 0) = residueRV d.ring r :=
        (leading _).symm.trans ((congrFun bi 0).trans hr.symm)
      have mem := mem_ring_of_rv_mem_residue d.ring ⟨r,rvb.symm⟩
      let y : d.ring := ⟨b 0,mem⟩
      have ry : IsLocalRing.residue d.ring y = r := by
        have e := congrArg (rvResidue d.ring) rvb
        rwa [rvResidue_rv,totalResidue_of_mem _ mem,rvResidue_residueRV] at e
      refine ⟨r,nz,good,hr.symm,?_⟩
      have same := contractions i y (fun e => nz (ry.symm.trans e)) (fun e => good (ry ▸ e))
      rw [ry] at same
      exact bo.symm.trans ((leading _).trans same)
  · have he' : HasOrderDerivativeAt (fun y => F₁ (Function.update (fun _ => (x : K)) 0 y)) (x : K) e := by
      simpa [F₁] using he
    have eq : F₂ true x = e := orderPartial_eq_of_derivative (f := F₁) he'
    rw [←eq]
    exact contractions true x nz good

end Canonical

end GeneralizedEuler.Section3
