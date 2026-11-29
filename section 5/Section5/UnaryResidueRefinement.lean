module

public import Section5.UnaryCalculusPreparation
public import Section3.UnaryOpenRefinement
public import Section3.UnaryResidueContraction
public import Section3.DefinableJetValueCharts
public import Section3.CollapsedResidueBranch
import all Section3.DefinableBoundary
import all Section3.SliceExceptions
import all Section3.AdjacentCharts
import all Section3.NormalizedSlice
import all Section2.ResidueTopology
import all Section2.SortedStructure
import all Section2.ContinuousDefinitions
import all Section2.Residue
import all Section3.CriticalFamilies
import all Section5.CanonicalPreparation
import all Section5.CanonicalTensorPresentation
import all Section2.NativeCoordinateGraphs
import all Section2.RVCoordinatePrimitives
import all Section2.RecoveredValuedField
import all Section2.ResiduePowerGraph

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K)
  (hO : IsOrderConvex O) [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "M₀" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
local notation "k" => Residue O
local notation "p" => IsLocalRing.residue O

/-- Residue labels attained on a field set. -/
def unaryResidueLabels (A : Set K) : Set (Residue O) :=
  IsLocalRing.residue O '' ((Subtype.val : O → K) ⁻¹' A)

omit [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [L.Structure (Residue O)] in
private theorem unary_labels_mono {A B : Set K} (h : A ⊆ B) :
    unaryResidueLabels O A ⊆ unaryResidueLabels O B :=
  image_mono (preimage_mono h)

private theorem unary_labels_definable (S : SortedSubstructure M₀)
    (induced : HasInducedResidueDefinability O M₀) (A : Set K)
    (dA : SortedDefinableOver M₀ S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ A})
    (unit : ∀ x ∈ A, O.valuation x = 1) :
    (univ : Set k).Definable₁ L (unaryResidueLabels O A) := by
  let V : TCsort → Type u := fun s => S.carrier s
  let names : ∀ s, V s → Z s := fun _ => Subtype.val
  let D := {x : Fin 1 → K | x 0 ∈ A}
  have df : BlockDefinable M₀ names .vf D := by
    obtain ⟨φ,hφ⟩ := dA
    let ren (s) : V s ⊕ MixedVariables 1 Empty s → AddSortedBlock V .vf 1 s
      | .inl x => .inl x
      | .inr i => match s with
        | .vf => .inr ⟨i,⟨rfl⟩⟩
        | .rv => i.elim
    refine ⟨φ.relabel ren,fun x => ?_⟩
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => appendSortedBlock names x s ∘ ren s) =
        fun s => Sum.elim Subtype.val (fieldTupleAssignment x s) := by
      funext s j
      cases s <;> rcases j with a | b <;> first | rfl | exact b.elim
    rw [eq]
    exact (hφ (fieldTupleAssignment x)).symm
  have dI := blockDefinable_rv_image M₀ names df
  have eq : (fun a : Fin 1 → K => (M₀).rvMap ∘ a) '' D =
      embeddedResidueSet O {a : Fin 1 → k | a 0 ∈ unaryResidueLabels O A} := by
    rw [embeddedResidueSet_eq_image]
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      have v : O.valuation (x 0) = 1 := unit _ hx
      let a : O := ⟨x 0,(O.valuation_le_one_iff _).mp v.le⟩
      refine ⟨fun _ => p a,⟨a,hx,rfl⟩,funext fun i => ?_⟩
      rw [Fin.eq_zero i]
      simp only [Function.comp_apply,canonicalStructure_rvMap]
      rw [residueRV_residue,v,ite_eq_left rfl]
    · rintro ⟨r,⟨a,ha,eq⟩,rfl⟩
      refine ⟨fun _ => (a : K),ha,funext fun i => ?_⟩
      rw [Fin.eq_zero i]
      simp only [Function.comp_apply,canonicalStructure_rvMap]
      change rv O (a : K) = residueRV O (r 0)
      rw [←eq,residueRV_residue,unit _ ha,ite_eq_left rfl]
  exact (induced _).mpr (eq ▸ dI.sortedDefinableOver_univ_rv M₀ names)

private theorem finite_definable_unary {A : Type*} {J : Language} [J.Structure A]
    {D : Set A} (fin : D.Finite) : (univ : Set A).Definable₁ J D := by
  classical
  letI : Finite D := fin.to_subtype
  have dx (x : D) : (univ : Set A).Definable₁ J {x.val} :=
    (Set.DefinableFun.proj (i := (0 : Fin 1)) J).ofPred_eq_const (mem_univ x.val)
  change (univ : Set A).Definable J {f : Fin 1 → A | f 0 ∈ D}
  convert Set.definable_iUnion_of_finite dx using 1
  ext f
  simp only [mem_ofPred_eq,mem_iUnion,mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f 0,h⟩,rfl⟩,fun ⟨x,h⟩ => h.symm ▸ x.property⟩

private theorem definable_unary_interior {A : Type*} [Field A] [LinearOrder A]
    [IsStrictOrderedRing A] [TopologicalSpace A] [OrderTopology A] {J : Language} [J.Structure A]
    (F : OrderedFieldTerms J) (hF : InterpretsOrderedFieldTerms (A := A) F) {D : Set A}
    (dD : (univ : Set A).Definable₁ J D) : (univ : Set A).Definable₁ J (interior D) := by
  let e := Homeomorph.funUnique (Fin 1) A
  have d := definable_fiber_interior F hF (fun _ (y : Fin 1 → A) => y 0 ∈ D)
    (dD.preimage_comp Sum.inr)
  change (univ : Set A).Definable J (e ⁻¹' interior D)
  rw [e.preimage_interior]
  exact d

section ResidueOrder

variable [convexRing : Fact (IsOrderConvex O)]
local notation "convexity" => convexRing.out

noncomputable local instance : LinearOrder k := residueLinearOrder O convexity
local instance : IsOrderedRing k := residue_isOrderedRing O convexity
noncomputable local instance : TopologicalSpace k := residueOrderTopology O convexity
local instance : OrderTopology k := ⟨rfl⟩

private theorem twoSidedLabels_eq_interior
    {A : Set O} (cv : A.OrdConnected) :
    twoSidedLabels p A = interior (p '' A) := by
  ext r
  constructor
  · rintro ⟨⟨x,hx,hr⟩,y,hy,hs⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Ioo_mem_nhds hr hs)
    intro t ht
    obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective t
    exact ⟨z,preimage_twoSidedLabels_subset (residue_monotone O convexity) cv
      ⟨⟨x,hx,hz.symm ▸ ht.1⟩,y,hy,hz.symm ▸ ht.2⟩,hz⟩
  · intro hr
    obtain ⟨l,u,⟨hl,hu⟩,hs⟩ :=
      (mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hr))
    obtain ⟨a,ha,ar⟩ := exists_between hl
    obtain ⟨b,rb,hb⟩ := exists_between hu
    obtain ⟨x,hx,ex⟩ := hs (show a ∈ Ioo l u from ⟨ha,ar.trans hu⟩)
    obtain ⟨y,hy,ey⟩ := hs (show b ∈ Ioo l u from ⟨hl.trans rb,hb⟩)
    exact ⟨⟨x,hx,ex.symm ▸ ar⟩,y,hy,ey.symm ▸ rb⟩

private theorem finite_uncovered_residue_labels {m : ℕ} (A B : Set K) (D : Fin m → Set K)
    (fin : B.Finite) (cover : ∀ x ∈ A \ B, ∃ i, x ∈ D i) (bad : Set k) (fbad : bad.Finite) :
    (unaryResidueLabels O A \ ({r | r ≠ 0 ∧ r ∉ bad} ∩
      ⋃ i, twoSidedLabels p ((Subtype.val : O → K) ⁻¹' D i))).Finite := by
  classical
  have fB : (unaryResidueLabels O B).Finite :=
    (fin.preimage Subtype.val_injective.injOn).image _
  have fi := finite_labels_outside_branches p (fun i => (Subtype.val : O → K) ⁻¹' D i)
    (A := (Subtype.val : O → K) ⁻¹' (A \ B))
    (fun x hx => let ⟨i,hi⟩ := cover x hx; mem_iUnion_of_mem i hi)
  apply (((fbad.insert 0).union fB).union fi).subset
  rintro r ⟨⟨x,hx,rfl⟩,hn⟩
  by_cases good : p x ≠ 0 ∧ p x ∉ bad
  · by_cases hB : (x : K) ∈ B
    · exact Or.inl (Or.inr ⟨x,hB,rfl⟩)
    · exact Or.inr ⟨⟨x,⟨hx,hB⟩,rfl⟩,fun h => hn ⟨good,h⟩⟩
  · apply Or.inl ∘ Or.inl
    by_cases zero : p x = 0
    · exact mem_insert_iff.mpr (Or.inl zero)
    · exact mem_insert_of_mem 0 (Classical.not_not.mp (fun h => good ⟨zero,h⟩))

/-- The ordinary monotonicity theorem, applied to totalized residue
charts. The chart is definable with residue-field parameters. -/
def UnaryResidueMonotonicity : Prop :=
  ∀ g : k → k, (univ : Set k).DefinableFun L (fun a : Fin 1 → k => g (a 0)) →
    ∃ (n : ℕ) (C : Fin n → Set k), (⋃ j, C j) = univ ∧ ∀ j,
      (univ : Set k).Definable₁ L (C j) ∧ ContinuousOn g (C j) ∧ MonotonePiece g (C j)

/-- A common residue chart selects one field branch and two output
values, and controls all the normalizations used in Remark 3.30. -/
structure UnaryResidueChart {m : ℕ} (D : Fin m → Set K)
    (R : Bool → k → RV0 O) (U : Set k) where
  branch : Fin m
  pullback : ∀ x : O, p x ∈ U → (x : K) ∈ D branch
  value : Bool → O.ValueGroup
  scale : Bool → K
  positive : ∀ b, 0 < scale b
  scale_value : ∀ b, value b ≠ 0 → O.valuation (scale b) = value b
  constant_value : ∀ b r, r ∈ U → unsignedValue O (R b r) = value b
  constant_sign : ∀ b r s, r ∈ U → s ∈ U →
    ((0 < scaledResidue O (R b r) (scale b)) ↔ (0 < scaledResidue O (R b s) (scale b)))
  normalized : ∀ a b, ContinuousOn (fun r => scaledResidue O (R a r) (scale b)) U ∧
    MonotonePiece (fun r => scaledResidue O (R a r) (scale b)) U

/-- The finite residue refinement covers the whole original label set
outside a finite exception, including labels lost at the field cuts. -/
theorem unary_residue_refinement_of_contractions
    (S : SortedSubstructure (canonicalStructure (L := L) O convexity power)) (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := k) F)
    (omin : IsOMinimal (K := k) L) (monotonicity : UnaryResidueMonotonicity (L := L) O)
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O convexity power))
    (A B : Set K) {m : ℕ} (D : Fin m → Set K) (fin : B.Finite)
    (cover : ∀ x ∈ A \ B, ∃ i, x ∈ D i)
    (branches : ∀ i, D i ⊆ A ∧ (D i).OrdConnected ∧
      SortedDefinableOver (canonicalStructure (L := L) O convexity power) S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ D i})
    (unit : ∀ x ∈ A, O.valuation x = 1)
    (bad : Set k) (fbad : bad.Finite) (R : Bool → k → RV0 O)
    (graph : ∀ b, SortedDefinableOver (canonicalStructure (L := L) O convexity power) S.carrier
      {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
        ∃ a : k, (a ≠ 0 ∧ a ∉ bad) ∧ w .rv (.inl 0) = residueRV O a ∧
          w .rv (.inr ()) = R b a})
    (finiteValues : ∀ b, ((unsignedValue O ∘ R b) '' {r | r ≠ 0 ∧ r ∉ bad}).Finite) :
    ∃ (X : Set k) (n : ℕ) (U : Fin n → Set k),
      X ⊆ unaryResidueLabels O A ∧ X.Finite ∧ (univ : Set k).Definable₁ L X ∧
      (∀ r ∈ unaryResidueLabels O A \ X, ∃! j, r ∈ U j) ∧
      ∀ j, (U j).Nonempty ∧ U j ⊆ unaryResidueLabels O A \ X ∧
        IsOpen (U j) ∧ (U j).OrdConnected ∧ (univ : Set k).Definable₁ L (U j) ∧
        U j ⊆ {r | r ≠ 0 ∧ r ∉ bad} ∧ Nonempty (UnaryResidueChart O D R (U j)) := by
  classical
  let Safe : Set k := {r | r ≠ 0 ∧ r ∉ bad}
  have dSafe : (univ : Set k).Definable₁ L Safe := by
    have eq : {a : Fin 1 → k | a 0 ∈ Safe} = {a : Fin 1 → k | a 0 ∈ insert 0 bad}ᶜ := by
      ext a
      change (a 0 ≠ 0 ∧ a 0 ∉ bad) ↔ a 0 ∉ insert 0 bad
      rw [mem_insert_iff,not_or]
    change (univ : Set k).Definable L {a : Fin 1 → k | a 0 ∈ Safe}
    rw [eq]
    exact (finite_definable_unary (J := L) (fbad.insert 0)).compl
  let P (i : Fin m) := twoSidedLabels p ((Subtype.val : O → K) ⁻¹' D i)
  have convex (i : Fin m) : ((Subtype.val : O → K) ⁻¹' D i).OrdConnected :=
    (branches i).2.1.preimage_mono fun _ _ h => h
  have dP (i : Fin m) : (univ : Set k).Definable₁ L (P i) := by
    rw [show P i = interior (unaryResidueLabels O (D i)) from
      twoSidedLabels_eq_interior O (convex i)]
    exact definable_unary_interior F hF
      (unary_labels_definable O convexity power S induced _ (branches i).2.2
        (fun x hx => unit x ((branches i).1 hx)))
  let W := Safe ∩ ⋃ i, P i
  have dW : (univ : Set k).Definable₁ L W := by
    apply dSafe.inter
    change (univ : Set k).Definable L ((fun a : Fin 1 → k => a 0) ⁻¹' ⋃ i, P i)
    rw [preimage_iUnion]
    exact definable_iUnion_of_finite dP
  have wA : W ⊆ unaryResidueLabels O A := by
    intro r hr
    obtain ⟨i,hi⟩ := mem_iUnion.mp hr.2
    apply unary_labels_mono O (branches i).1
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective r
    exact ⟨x,preimage_twoSidedLabels_subset (residue_monotone O convexity) (convex i)
      (show p x ∈ P i from hx.symm ▸ hi),hx⟩
  have fw := finite_uncovered_residue_labels O A B D fin cover bad fbad
  let V := insert (0 : O.ValueGroup) (⋃ b : Bool, (unsignedValue O ∘ R b) '' Safe)
  letI : Finite V := ((finite_iUnion finiteValues).insert 0).to_subtype
  have takeScale (v : V) : ∃ c : K, 0 < c ∧ (v.val ≠ 0 → O.valuation c = v.val) := by
    by_cases hv : v.val = 0
    · exact ⟨1,zero_lt_one,fun h => (h hv).elim⟩
    · obtain ⟨x,hx⟩ := O.valuation_surjective v.val
      exact ⟨|x|,abs_pos.mpr (fun h => hv (by simpa [h] using hx.symm)),
        fun _ => (valuation_abs O x).trans hx⟩
  choose c cPos cVal using takeScale
  let J := Bool × V
  let N (j : J) (r : k) := if r ∈ Safe then scaledResidue O (R j.1 r) (c j.2) else 0
  have dN (j : J) : (univ : Set k).DefinableFun L (fun a : Fin 1 → k => N j (a 0)) :=
    definable_scaled_unary_function O convexity power induced Safe dSafe (R j.1) (c j.2) (graph j.1)
  choose n C covers data using (fun j => monotonicity (N j) (dN j))
  let Locus (j : J) : Set k := {r ∈ Safe | unsignedValue O (R j.1 r) = j.2.val}
  let NZ (j : J) : Set k := {r | N j r ≠ 0}
  have dNZ (j : J) : (univ : Set k).Definable₁ L (NZ j) :=
    (DefinableFun.ofPred_eq_const (dN j) (mem_univ 0)).compl
  have norm_ne (j : J) (hn : j.2.val ≠ 0) (r : k) :
      r ∈ NZ j ↔ r ∈ Locus j := by
    by_cases hr : r ∈ Safe
    · simpa only [NZ,Locus,mem_ofPred_eq,N,ite_eq_left hr,true_and,hr,ite_true,cVal _ hn] using
        scaledResidue_ne_zero_iff_value O (R j.1 r) (cPos j.2).ne'
    · simp [NZ,Locus,N,hr]
  have dL (j : J) : (univ : Set k).Definable₁ L (Locus j) := by
    by_cases h : j.2.val = 0
    · have eq : Locus j = Safe \ ⋃ v : {v : V // v.val ≠ 0}, NZ (j.1,v.val) := by
        ext r
        change (r ∈ Safe ∧ unsignedValue O (R j.1 r) = j.2.val) ↔
          (r ∈ Safe ∧ r ∉ ⋃ v : {v : V // v.val ≠ 0}, NZ (j.1,v.val))
        rw [h]
        refine and_congr_right fun hr => ?_
        simp only [mem_iUnion,not_exists]
        constructor
        · intro hz v hv
          exact v.property (((norm_ne _ v.property _).mp hv).2.symm.trans hz)
        · intro he
          by_contra hn
          let v : V := ⟨unsignedValue O (R j.1 r),
            mem_insert_of_mem 0 (mem_iUnion_of_mem j.1 ⟨r,hr,rfl⟩)⟩
          exact he ⟨v,hn⟩ ((norm_ne (j.1,v) hn r).mpr ⟨hr,rfl⟩)
      rw [eq]
      apply dSafe.inter
      change (univ : Set k).Definable L ((fun a : Fin 1 → k => a 0) ⁻¹' (⋃ v : {v : V // v.val ≠ 0}, NZ (j.1,v.val))ᶜ)
      rw [preimage_compl,preimage_iUnion]
      exact (definable_iUnion_of_finite (fun v : {v : V // v.val ≠ 0} => dNZ (j.1,v.val))).compl
    · convert dNZ j using 1
      exact Set.ext fun r => (norm_ne j h r).symm
  let Pos (j : J) : Set k := {r | 0 < N j r}
  have dPos (j : J) : (univ : Set k).Definable₁ L (Pos j) :=
    definable_lt_of_definableFunctions F hF (L.definableFun_const (Fin 1) (mem_univ 0)) (dN j)
  let I := Fin m ⊕ (J ⊕ (J ⊕ ((j : J) × Fin (n j))))
  let tests : I → Set k := Sum.elim P (Sum.elim Locus (Sum.elim Pos (fun j => C j.1 j.2)))
  have defs (i : I) : (univ : Set k).Definable₁ L (tests i) := by
    rcases i with i | (j | (j | ⟨j,l⟩))
    · exact dP i
    · exact dL j
    · exact dPos j
    · exact (data j l).1
  obtain ⟨X,n',U,xW,fX,partition,parts⟩ :=
    finite_compatible_open_intervals F hF omin W tests dW defs
  let E := (unaryResidueLabels O A \ W) ∪ X
  have fe : E.Finite := fw.union fX
  have difference : unaryResidueLabels O A \ E = W \ X := by
    ext r
    have : r ∈ W → r ∈ unaryResidueLabels O A := fun h => wA h
    simp only [E,mem_sdiff,mem_union]
    tauto
  refine ⟨E,n',U,union_subset sdiff_subset (xW.trans wA),fe,
    finite_definable_unary fe,?_,?_⟩
  · rw [difference]
    exact partition
  · intro i
    obtain ⟨nonempty,sub,op,cv,defU,compat⟩ := parts i
    have us : U i ⊆ Safe := fun _ hr => (sub hr).1.1
    refine ⟨nonempty,difference.symm ▸ sub,op,cv,defU,us,?_⟩
    obtain ⟨r,hr⟩ := nonempty
    have select (j : I) (hj : r ∈ tests j) : U i ⊆ tests j :=
      (compat j).resolve_right (fun h => Set.disjoint_left.mp h hr hj)
    obtain ⟨h,hh⟩ := mem_iUnion.mp (sub hr).1.2
    let v (b : Bool) : V := ⟨unsignedValue O (R b r),
      mem_insert_of_mem 0 (mem_iUnion_of_mem b ⟨r,us hr,rfl⟩)⟩
    have norm_eq (a b : Bool) : EqOn (N (a,v b))
        (fun s => scaledResidue O (R a s) (c (v b))) (U i) :=
      fun s hs => ite_eq_left (us hs)
    have pointwise (a b : Bool) {s : k} (hs : s ∈ U i) :
        N (a,v b) s = scaledResidue O (R a s) (c (v b)) := norm_eq a b hs
    refine ⟨⟨h,fun x hx => preimage_twoSidedLabels_subset (residue_monotone O convexity) (convex h)
      (select (.inl h) hh hx),fun b => (v b).val,fun b => c (v b),fun b => cPos (v b),
      fun b => cVal (v b),fun b s hs => (select (.inr (.inl (b,v b))) ⟨us hr,rfl⟩ hs).2,
      ?_,?_⟩⟩
    · intro b s t hs ht
      rw [← pointwise b b hs,← pointwise b b ht]
      change s ∈ Pos (b,v b) ↔ t ∈ Pos (b,v b)
      rcases compat (.inr (.inr (.inl (b,v b)))) with yes | no
      · exact iff_of_true (yes hs) (yes ht)
      · exact iff_of_false (fun h => Set.disjoint_left.mp no hs h)
          (fun h => Set.disjoint_left.mp no ht h)
    · intro a b
      let j : J := (a,v b)
      have hr' : r ∈ ⋃ l, C j l := (covers j).symm ▸ mem_univ r
      obtain ⟨l,hl⟩ := mem_iUnion.mp hr'
      have inside : U i ⊆ C j l := select (.inr (.inr (.inr ⟨j,l⟩))) hl
      obtain ⟨_,co,mo⟩ := data j l
      refine ⟨(co.mono inside).congr (norm_eq a b).symm,?_⟩
      cases mo with
      | const hc =>
        exact .const (fun x hx y hy => by
          rw [← pointwise a b hx,← pointwise a b hy]
          exact hc x (inside hx) y (inside hy))
      | increasing hu =>
        exact .increasing (fun x hx y hy xy => by
          rw [← pointwise a b hx,← pointwise a b hy]
          exact hu (inside hx) (inside hy) xy)
      | decreasing hd =>
        exact .decreasing (fun x hx y hy xy => by
          rw [← pointwise a b hx,← pointwise a b hy]
          exact hd (inside hx) (inside hy) xy)


private theorem interval_inside_open_convex {U : Set k} (op : IsOpen U) (cv : U.OrdConnected)
    {r s : k} (hr : r ∈ U) (hs : s ∈ U) :
    ∃ l u, r ∈ Ioo l u ∧ s ∈ Ioo l u ∧ Ioo l u ⊆ U := by
  have hlo : min r s ∈ U := min_rec' (· ∈ U) hr hs
  have hhi : max r s ∈ U := max_rec' (· ∈ U) hr hs
  obtain ⟨a,b,hab,sub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hlo)
  obtain ⟨c,d,hcd,sub₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hhi)
  obtain ⟨l,hl,hlo'⟩ := exists_between hab.1
  obtain ⟨u,hhi',hu⟩ := exists_between hcd.2
  have hlU : l ∈ U := sub₁ ⟨hl,hlo'.trans hab.2⟩
  have huU : u ∈ U := sub₂ ⟨hcd.1.trans hhi',hu⟩
  exact ⟨l,u,⟨hlo'.trans_le (min_le_left ..),(le_max_left ..).trans_lt hhi'⟩,
    ⟨hlo'.trans_le (min_le_right ..),(le_max_right ..).trans_lt hhi'⟩,
    fun _ ht => cv.out hlU huU (Ioo_subset_Icc_self ht)⟩

private theorem scaledResidue_pos_of_value {x c : K} (hc : 0 < c)
    (v : O.valuation x = O.valuation c) :
    0 < scaledResidue O (rv O x) c ↔ 0 < x := by
  have vc : O.valuation (x/c) = 1 := by
    rw [map_div₀,v,div_self ((map_ne_zero O.valuation).mpr hc.ne')]
  have mem : x/c ∈ O := (O.valuation_le_one_iff _).mp vc.le
  let a : O := ⟨x/c,mem⟩
  have nz : p a ≠ 0 := (residue_ne_zero_iff_value_one O a).mpr vc
  rw [scaledResidue_of_rv,totalResidue_of_mem O mem]
  change 0 < p a ↔ 0 < x
  rw [← (IsLocalRing.residue O).map_zero,residue_lt_residue_iff O convexity]
  change (0 < x/c ∧ p 0 ≠ p a) ↔ 0 < x
  rw [map_zero,and_iff_left nz.symm,div_pos_iff_of_pos_right hc]

variable [TopologicalSpace K] [OrderTopology K]

/-- The actual field calculations represented on each chart. Values
use the multiplicative valuation convention. -/
structure UnaryResidueComparison (f d : K → K) (R : Bool → k → RV0 O) (U : Set k)
    (value : Bool → O.ValueGroup) (c : K) : Prop where
  contracts : ∀ x : O, p x ∈ U → rv O (f x) = R false (p x) ∧ rv O (d x) = R true (p x)
  signed : ∀ b r s, r ∈ U → s ∈ U → signedValue O convexity (R b r) = signedValue O convexity (R b s)
  zero_branch : value false = 0 →
    (∀ x : O, p x ∈ U → f x = 0 ∧ d x = 0) ∧ (∀ r ∈ U, R false r = 0 ∧ R true r = 0)
  value_le : value true ≤ value false
  derivative : ∀ r ∈ U, HasOrderDerivativeAt (fun s => scaledResidue O (R false s) c) r
    (scaledResidue O (R true r) c)
  strict : value true < value false →
    (∀ r ∈ U, scaledResidue O (R true r) c = 0) ∧
    (∀ r ∈ U, ∀ s ∈ U, scaledResidue O (R false r) c = scaledResidue O (R false s) c)
  equal : value false ≠ 0 → value true = value false →
    ∀ r ∈ U, scaledResidue O (R true r) c ≠ 0 ∧
      R true r = rv O c * residueRV O (scaledResidue O (R true r) c)

omit [L.Structure k] in
private theorem UnaryResidueChart.comparison {m : ℕ} {D : Fin m → Set K}
    {R : Bool → k → RV0 O} {U : Set k} (H : UnaryResidueChart O D R U)
    (nonempty : U.Nonempty) (op : IsOpen U) (cv : U.OrdConnected)
    (pure : HasPureUnaryCalculus (K := K) L) (f d b : K → K)
    (db : (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b (a 0)))
    (agree : EqOn b f (D H.branch))
    (derivative : ∀ x ∈ D H.branch, HasOrderDerivativeAt f x (d x))
    (contracts : ∀ x : O, p x ∈ U → rv O (f x) = R false (p x) ∧ rv O (d x) = R true (p x)) :
    UnaryResidueComparison O f d R U H.value (H.scale false) := by
  letI := rvLinearOrder O convexity
  let g : Bool → K → K := fun e => if e then d else f
  have rwRV (e : Bool) (x : O) (hx : p x ∈ U) : rv O (g e x) = R e (p x) := by
    cases e
    · exact (contracts x hx).1
    · exact (contracts x hx).2
  have val (e : Bool) (x : O) (hx : p x ∈ U) : O.valuation (g e x) = H.value e := by
    rw [← unsignedValue_rv, rwRV e x hx, H.constant_value e _ hx]
  have liftLabel {r : k} (hr : r ∈ U) : ∃ x : O, p x ∈ U ∧ p x = r := by
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective r
    exact ⟨x,hx.symm ▸ hr,hx⟩
  have signed (e : Bool) (r s : k) (hr : r ∈ U) (hs : s ∈ U) :
      signedValue O convexity (R e r) = signedValue O convexity (R e s) := by
    obtain ⟨x,hx,ex⟩ := liftLabel hr
    obtain ⟨y,hy,ey⟩ := liftLabel hs
    rw [← ex,← ey,← rwRV e x hx,← rwRV e y hy]
    rw [signedValue_eq_iff O convexity,unsignedValue_rv,unsignedValue_rv,val e x hx,val e y hy,
      rv_lt_zero_iff O convexity,rv_lt_zero_iff O convexity]
    refine ⟨rfl,?_⟩
    by_cases zero : H.value e = 0
    · rw [(map_eq_zero O.valuation).mp ((val e x hx).trans zero),
        (map_eq_zero O.valuation).mp ((val e y hy).trans zero)]
    · have nx := (map_ne_zero O.valuation).mp (fun h => zero ((val e x hx).symm.trans h))
      have ny := (map_ne_zero O.valuation).mp (fun h => zero ((val e y hy).symm.trans h))
      have px := scaledResidue_pos_of_value O (H.positive e) ((val e x hx).trans (H.scale_value e zero).symm)
      have py := scaledResidue_pos_of_value O (H.positive e) ((val e y hy).trans (H.scale_value e zero).symm)
      rw [rwRV e x hx] at px
      rw [rwRV e y hy] at py
      have same := px.symm.trans ((H.constant_sign e _ _ hx hy).trans py)
      constructor
      · intro neg
        exact lt_of_le_of_ne (le_of_not_gt (fun h => not_lt_of_gt neg (same.mpr h))) ny
      · intro neg
        exact lt_of_le_of_ne (le_of_not_gt (fun h => not_lt_of_gt neg (same.mp h))) nx
  have zeroCase (zero : H.value false = 0) :
      (∀ x : O, p x ∈ U → f x = 0 ∧ d x = 0) ∧ (∀ r ∈ U, R false r = 0 ∧ R true r = 0) := by
    have fz (x : O) (hx : p x ∈ U) : f x = 0 :=
      (map_eq_zero O.valuation).mp ((val false x hx).trans zero)
    have dz (x : O) (hx : p x ∈ U) : d x = 0 := by
      obtain ⟨l,u,hr,_,sub⟩ := interval_inside_open_convex O op cv hx hx
      let W := (Subtype.val : O → K) '' (p ⁻¹' Ioo l u)
      have eq : EqOn f (fun _ : K => 0) W := by
        rintro _ ⟨y,hy,rfl⟩
        exact fz y (sub hy)
      have hz := derivative_of_eqOn_open (field_preimage_residue_Ioo_open O convexity l u)
        (show (x : K) ∈ W from ⟨x,hr,rfl⟩) eq (derivative x (H.pullback x hx))
      have constant : HasOrderDerivativeAt (fun _ : K => 0) (x : K) 0 := by
        intro ε hε
        exact ⟨1,zero_lt_one,fun z _ _ => by simpa only [sub_self,zero_div,sub_zero,abs_zero]⟩
      exact hz.unique constant
    refine ⟨fun x hx => ⟨fz x hx,dz x hx⟩,fun r hr => ?_⟩
    obtain ⟨x,hx,he⟩ := liftLabel hr
    rw [←he,←(contracts x hx).1,←(contracts x hx).2,fz x hx,dz x hx,map_zero]
    exact ⟨rfl,rfl⟩
  have compare (nonzero : H.value false ≠ 0) {l u : k} (lt : l < u) (sub : Ioo l u ⊆ U) :=
    normalized_unary_chart_of_pure_branch O convexity pure f d b db l u lt
      (fun x hx => agree (H.pullback x (sub hx)))
      (fun x hx => derivative x (H.pullback x (sub hx)))
      (R false) (R true) (H.scale false) (H.positive false).ne'
      (fun x hx => (val false x (sub hx)).trans (H.scale_value false nonzero).symm)
      (fun x y hx hy => (val true x (sub hx)).trans (val true y (sub hy)).symm)
      (fun x hx => (contracts x (sub hx)).1)
      (fun x hx => (contracts x (sub hx)).2)
      (fun r hr ε he => by
        have hco := ((H.normalized true false).1 r (sub hr)).continuousAt (op.mem_nhds (sub hr))
        obtain ⟨δ,hδ,est⟩ := (eventually_order_ball r _).mp
          ((continuousAt_order_ball _ _).mp hco ε he)
        exact ⟨δ,hδ,fun s _ => est s⟩)
  refine ⟨contracts,signed,zeroCase,?_,?_,?_,?_⟩
  · obtain ⟨r,hr⟩ := nonempty
    obtain ⟨x,hx,_⟩ := liftLabel hr
    by_cases zero : H.value false = 0
    · rw [zero,←val true x hx]
      change O.valuation (d x) ≤ 0
      rw [(zeroCase zero).1 x hx |>.2,map_zero]
    · obtain ⟨l,u,hi,_,sub⟩ := interval_inside_open_convex O op cv hx hx
      exact (val true x hx).symm.trans_le
        (((compare zero (hi.1.trans hi.2) sub).1 x hi).trans_eq (H.scale_value false zero))
  · intro r hr
    by_cases zero : H.value false = 0
    · have localZero : EqOn (fun _ : k => 0) (fun s => scaledResidue O (R false s) (H.scale false)) U := by
        intro s hs
        change 0 = scaledResidue O (R false s) (H.scale false)
        rw [(zeroCase zero).2 s hs |>.1,← map_zero (rv O),scaledResidue_of_rv,zero_div,totalResidue_of_mem O (zero_mem O)]
        exact (map_zero (IsLocalRing.residue O)).symm
      have constant : HasOrderDerivativeAt (fun _ : k => 0) r 0 := by
        intro ε hε
        exact ⟨1,zero_lt_one,fun z _ _ => by simpa only [sub_self,zero_div,sub_zero,abs_zero]⟩
      have hz := derivative_of_eqOn_open op hr localZero constant
      have normZero : scaledResidue O (R true r) (H.scale false) = 0 := by
        rw [(zeroCase zero).2 r hr |>.2,← map_zero (rv O),scaledResidue_of_rv,zero_div,totalResidue_of_mem O (zero_mem O)]
        exact map_zero (IsLocalRing.residue O)
      rwa [normZero]
    · obtain ⟨l,u,hi,_,sub⟩ := interval_inside_open_convex O op cv hr hr
      exact (compare zero (hi.1.trans hi.2) sub).2.1 r hi
  · intro strict
    have nz : H.value false ≠ 0 := ne_of_gt ((zero_le : 0 ≤ H.value true).trans_lt strict)
    refine ⟨?_,?_⟩
    · intro r hr
      by_contra ne
      have he := (scaledResidue_ne_zero_iff_value O (R true r) (H.positive false).ne').mp ne
      rw [H.constant_value true r hr,H.scale_value false nz] at he
      exact strict.ne he
    · intro r hr s hs
      obtain ⟨l,u,hi,hj,sub⟩ := interval_inside_open_convex O op cv hr hs
      exact (compare nz (hi.1.trans hi.2) sub).2.2.2
        (fun x hx => (val true x (sub hx)).trans_lt (strict.trans_eq (H.scale_value false nz).symm)) r hi s hj
  · intro nz eq r hr
    obtain ⟨x,hx,he⟩ := liftLabel hr
    obtain ⟨l,u,hi,_,sub⟩ := interval_inside_open_convex O op cv hx hx
    have result := (compare nz (hi.1.trans hi.2) sub).2.2.1 x hi
      ((val true x hx).trans (eq.trans (H.scale_value false nz).symm))
    rw [(contracts x hx).2,he] at result
    exact result


/-- The signed RV graphs have finite unsigned image by the coordinate
separation theorem. The splitting can use all ambient parameters. -/
private theorem finite_unary_contraction_values [Field E]
    {graph : E → L.Formula (Fin 2)} {F : OrderedFieldTerms L}
    (fieldTerms : InterpretsOrderedFieldTerms (A := K) F)
    (residueTerms : InterpretsOrderedFieldTerms (A := k) F)
    (g : NamedFieldPowers K graph) (P : NamedRVPowers O g.pow)
    (q : NamedFieldPowers k graph)
    (continuous : ∀ e, Continuous (fun x : PositiveField K => (g.pow e x : K)))
    (matching : MatchesContinuousFunctions L O)
    (qe : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, ψ.realize (canonicalStructure (L := L) O convexity P.pow) v ↔
        φ.realize (canonicalStructure (L := L) O convexity P.pow) v)
    (S : SortedSubstructure (canonicalStructure (L := L) O convexity P.pow))
    (A : Set k) (R : k → RV0 O)
    (dR : SortedDefinableOver (canonicalStructure (L := L) O convexity P.pow) S.carrier
      {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
        ∃ a : k, a ∈ A ∧ w .rv (.inl 0) = residueRV O a ∧ w .rv (.inr ()) = R a}) :
    ((unsignedValue O ∘ R) '' A).Finite := by
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  obtain ⟨σ,_,commutes⟩ := exists_rvValueSection_preserving_base_and_powers O g.pow P.pow
    P.agrees g.zero g.one g.add g.mul P.units (⊥ : Submodule E (Additive (PositiveRV O)))
  have dpow (e : E) (r : Fin 2 → k) :
      (graph e).Realize r ↔ rvResidue O (P.pow e (residueRV O (r 0))) = r 1 := by
    rw [namedRVPower_residue_eq O convexity fieldTerms g P continuous matching q residueTerms]
    exact q.defines e r
  let defCoords := nativeRVCoordinateDefinability O convexity univ univ (mem_univ _)
    (mem_univ _) (mem_univ _) P.pow graph residueTerms dpow
  let coords := σ.canonicalCoordinatePresentation defCoords g.pow P.agrees P.offPositive P.units commutes
  let A' : Set (Fin 1 → k) := {a | a 0 ∈ A}
  let R' (a : Fin 1 → k) := R (a 0)
  have dR' := definable_unary_RV_graph_as_tuple O convexity P.pow A R dR
  apply (finite_jet_value_image_of_RV_graph O convexity P.pow S coords σ (fun _ _ => rfl)
    (fun φ => qe φ) (fun _ => ⟨mem_univ _,mem_univ _⟩)
    (fun i => by
      change SplitDefinable (orderedValueLanguage E) L univ univ
        (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ k (Fin 1 ⊕ Unit) =>
          σ.encode (σ.join (x.1 i) (x.2 i))))
      exact σ.separated_decoded_coordinate_graph defCoords i) A' R' dR').subset
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨fun _ => r,hr,rfl⟩

/-- Remark 3.30 on the full original domain. The exceptional field set
is kept alongside the common open refinement of the residue labels. -/
def HasUnaryResidueRefinement (S : SortedSubstructure (canonicalStructure (L := L) O convexity power))
    (A : Set K) (f : K → K) : Prop :=
  let d := fun x => orderPartial 0 (fun a : Fin 1 → K => f (a 0)) (fun _ => x)
  let M := canonicalStructure (L := L) O convexity power
  ∃ (B : Set K) (m : ℕ) (D : Fin m → Set K),
    B ⊆ A ∧ B.Finite ∧ SortedDefinableOver M S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ B} ∧
    (∀ x ∈ A \ B, ∃! i, x ∈ D i) ∧
    (∀ i, D i ⊆ A \ B ∧ (D i).Infinite ∧ IsValuativeInterval O (D i) ∧
      SortedDefinableOver M S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ D i} ∧
      (∀ x ∈ D i, HasOrderDerivativeAt f x (d x)) ∧
      ∀ h ∈ ({f,d} : Set (K → K)), ContinuousOn h (D i) ∧ MonotonePiece h (D i) ∧
        ∃ b : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => b (v ())) ∧ EqOn b h (D i)) ∧
    ∃ (bad : Set k) (R : Bool → k → RV0 O) (X : Set k) (n : ℕ) (U : Fin n → Set k),
      bad.Finite ∧
      (∀ b, SortedDefinableOver M S.carrier
        {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
          ∃ a : k, (a ≠ 0 ∧ a ∉ bad) ∧ w .rv (.inl 0) = residueRV O a ∧
            w .rv (.inr ()) = R b a}) ∧
      X ⊆ unaryResidueLabels O A ∧ X.Finite ∧ (univ : Set k).Definable₁ L X ∧
      (∀ r ∈ unaryResidueLabels O A \ X, ∃! j, r ∈ U j) ∧
      ∀ j, (U j).Nonempty ∧ U j ⊆ unaryResidueLabels O A \ X ∧
        IsOpen (U j) ∧ (U j).OrdConnected ∧ (univ : Set k).Definable₁ L (U j) ∧
        U j ⊆ {r | r ≠ 0 ∧ r ∉ bad} ∧
        ∃ C : UnaryResidueChart O D R (U j), UnaryResidueComparison O f d R (U j) C.value (C.scale false)

/-- Extend a partial field function by zero outside its given domain. -/
noncomputable def extendUnaryByZero (A : Set K) (f : K → K) (x : K) : K := by
  classical
  exact if x ∈ A then f x else 0

/-- The field pullback of a set of residue labels. -/
def unaryFieldSlice (U : Set k) : Set K :=
  (Subtype.val : O → K) '' (p ⁻¹' U)

omit [LinearOrder K] [IsStrictOrderedRing K] convexRing [TopologicalSpace K] [OrderTopology K] in
theorem unaryResidueLabels_fieldSlice (U : Set k) :
    unaryResidueLabels O (unaryFieldSlice O U) = U := by
  ext r
  constructor
  · rintro ⟨x,⟨y,hy,eq⟩,rfl⟩
    exact (Subtype.ext eq : y = x) ▸ hy
  · intro hr
    obtain ⟨x,eq⟩ := IsLocalRing.residue_surjective r
    exact ⟨x,⟨x,show p x ∈ U from eq.symm ▸ hr,rfl⟩,eq⟩

private theorem isOpen_unaryFieldSlice {U : Set k} (op : IsOpen U) :
    IsOpen (unaryFieldSlice O U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,u,inside,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hx)
  exact Filter.mem_of_superset ((field_preimage_residue_Ioo_open O convexity l u).mem_nhds ⟨x,inside,rfl⟩)
    (image_mono (preimage_mono sub))

/-- Apply the actual residue intervals from Remark 3.30 to the
adjacent-partial test of Lemma 3.31. The given contractions agree
with the charts on the cofinite set because they contract the same
field functions. -/
theorem HasUnaryResidueRefinement.slice_comparison
    {S : SortedSubstructure (canonicalStructure (L := L) O convexity power)}
    {U : Set k} (f d : K → K) (G H : k → RV0 O)
    (refined : HasUnaryResidueRefinement O power S (unaryFieldSlice O U)
      (extendUnaryByZero (unaryFieldSlice O U) f))
    (op : IsOpen U)
    (actual : ∀ x : O, p x ∈ U → HasOrderDerivativeAt f x (d x))
    (cg : ∀ x : O, p x ∈ U → rv O (f x) = G (p x))
    (cd : ∀ x : O, p x ∈ U → rv O (d x) = H (p x))
    (vg : SingleSliceValue O U (fun x => f x)) (vd : SingleSliceValue O U (fun x => d x))
    (smoothG : SmoothSliceChart O convexity U (fun x => f x) G)
    (smoothH : SmoothSliceChart O convexity U (fun x => d x) H) :
    ∀ x : O, p x ∈ U → AdjacentComparison O convexity (fun y => f y) (fun y => d y) G x := by
  classical
  let A := unaryFieldSlice O U
  let f₀ := extendUnaryByZero A f
  let d₀ := fun x => orderPartial 0 (fun a : Fin 1 → K => f₀ (a 0)) (fun _ => x)
  obtain ⟨B,m,D,_,_,_,_,parts,bad,R,X,n,V,_,_,_,fin,_,cover,charts⟩ := refined
  apply adjacent_comparison_on_slice_of_cofinite O convexity (fun x => f x) (fun x => d x) G H
    cg cd vg vd fin smoothG smoothH op
  intro x hx
  obtain ⟨i,hi,_⟩ := cover (p x) ((unaryResidueLabels_fieldSlice O U).symm ▸ hx)
  obtain ⟨_,sub,openV,_,_,_,C,test⟩ := charts i
  have vU : V i ⊆ U := fun s hs => (unaryResidueLabels_fieldSlice O U) ▸ (sub hs).1
  have f_eq : EqOn f f₀ A := by
    intro y hy
    exact (show f₀ y = f y by simp [f₀,extendUnaryByZero,hy]).symm
  have agree (y : O) (hy : p y ∈ V i) : f y = f₀ y ∧ d y = d₀ y := by
    have hit : (y : K) ∈ A := ⟨y,vU hy,rfl⟩
    have dy := derivative_of_eqOn_open (isOpen_unaryFieldSlice O op) hit f_eq (actual y (vU hy))
    exact ⟨f_eq hit,dy.unique ((parts C.branch).2.2.2.2.1 y (C.pullback y hy))⟩
  have value (y : O) (hy : p y ∈ V i) :
      O.valuation (f y) = C.value false ∧ O.valuation (d y) = C.value true := by
    obtain ⟨ef,ed⟩ := agree y hy
    obtain ⟨cf,cd⟩ := test.contracts y hy
    rw [← unsignedValue_rv O (f y),← unsignedValue_rv O (d y),ef,ed,cf,cd,
      C.constant_value false _ hy,C.constant_value true _ hy]
    exact ⟨rfl,rfl⟩
  refine ⟨(value x hi).2.trans_le (test.value_le.trans_eq (value x hi).1.symm),?_⟩
  intro c cn eq
  let c₀ := C.scale false
  have scaleEq : O.valuation c₀ = C.value false := by
    apply C.scale_value
    rw [← (value x hi).1,← eq]
    exact (map_ne_zero O.valuation).mpr cn
  have integral (y : O) (hy : p y ∈ V i) :
      f y / c₀ ∈ O ∧ d y / c₀ ∈ O := by
    have cp : 0 < O.valuation c₀ := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr (C.positive false).ne')
    constructor <;> rw [← O.valuation_le_one_iff,map_div₀,div_le_one₀ cp,scaleEq]
    · exact (value y hy).1.le
    · exact (value y hy).2.trans_le test.value_le
  have rwG (y : O) (hy : p y ∈ V i) : R false (p y) = rv O (f y) := by
    rw [← (test.contracts y hy).1]
    exact congrArg (rv O) (agree y hy).1.symm
  have rwH (y : O) (hy : p y ∈ V i) : R true (p y) = rv O (d y) := by
    rw [← (test.contracts y hy).2]
    exact congrArg (rv O) (agree y hy).2.symm
  have normalized : NormalizedSliceAt O convexity (p ⁻¹' V i) (fun y => f y) (fun y => d y) c₀ (p x) := by
    refine ⟨fun s => scaledResidue O (R false s) c₀,?_,?_⟩
    · intro y hy
      refine ⟨⟨f y / c₀,(integral y hy).1⟩,rfl,?_⟩
      change p _ = scaledResidue O (R false (p y)) c₀
      rw [rwG y hy,scaledResidue_of_rv,totalResidue_of_mem O (integral y hy).1]
    · intro y hy he
      refine ⟨⟨d y / c₀,(integral y hy).2⟩,rfl,?_⟩
      have deriv := test.derivative (p x) hi
      rw [← he,rwH y hy,scaledResidue_of_rv,totalResidue_of_mem O (integral y hy).2] at deriv
      rwa [←he]
  obtain ⟨J,jval,jder⟩ := (normalizedSliceAt_iff_of_same_value O convexity (C.positive false).ne'
    (scaleEq.trans ((value x hi).1.symm.trans eq.symm))).mp normalized
  obtain ⟨w,hw,der⟩ := jder x hi rfl
  have target : scaledResidue O (H (p x)) c = p w := by
    rw [← cd x hx.1,scaledResidue_of_rv,←hw,totalResidue_of_mem O w.property]
  rw [target]
  apply derivative_of_eqOn_open openV hi (f := J)
  · intro s hs
    obtain ⟨y,he⟩ := IsLocalRing.residue_surjective s
    have hy : p y ∈ V i := he.symm ▸ hs
    obtain ⟨z,hz,red⟩ := jval y hy
    change J s = scaledResidue O (G s) c
    rw [←he,←red,←cg y (vU hy),scaledResidue_of_rv,←hz,totalResidue_of_mem O z.property]
  · exact der

end ResidueOrder

section Canonical

variable {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} [Field E]

set_option maxHeartbeats 1000000 in
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] in
/-- The common finite residue refinement in Remark 3.30. The
contraction graphs and field partition use the same original base.
The ordinary residue charts use parameters as in Convention 2.1. -/
theorem canonical_unary_residue_refinement [T.IsUniversal]
    (d : CanonicalQEModel T Tv F powerGraph K) (hd : d.satisfiesTCVF)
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
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N powerGraph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F powerGraph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F powerGraph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
    letI := residueOrderTopology d.ring d.convex
    let M := d.structureOn
    HasInducedResidueDefinability d.ring M →
    (∀ n (A : Set (Fin n → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L A →
      interior A = ∅ → IsNowhereDense A) →
    (∀ (B : SortedSubstructure M) (U : Set K),
      SortedDefinableOver M B.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ U} →
      UnaryValuativeSet d.ring U) →
    (∀ (B : SortedSubstructure M) (g : K → K),
      (B.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition B g) →
    HasPureUnaryCalculus (K := K) L →
    (∀ {I : Type u} (C : (I → K) → Finset K),
      (∅ : Set K).Definable L {v : Option I → K | v none ∈ C (v ∘ some)} →
      ∃ N, ∀ v, (C v).card ≤ N) →
    UnaryResidueMonotonicity (L := L) d.ring →
    ∀ (S : SortedSubstructure M) (A : Set K) (f : K → K),
      (∀ x ∈ A, d.ring.valuation x = 1) →
      SortedDefinableOver M S.carrier {v : fieldAssignment 1 (CanonicalSort d.ring) | v .vf 0 ∈ A} →
      ∀ G : ScalarFunctionGraphFormula L E (fun s => S.carrier s) .vf 1,
        (∀ a : Option (Fin 1) → K, G.realize M
          (namedScalarAssignment (fun _ => Subtype.val) (Function.Embedding.refl K) a) ↔
          a (some 0) ∈ A ∧ a none = f (a (some 0))) →
        HasUnaryResidueRefinement d.ring d.rvPowers.pow S A (extendUnaryByZero A f) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := residueOrderTopology d.ring d.convex
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI : Residue d.ring ⊨ T := hd.1.residueModel
  intro M induced tame holly calculus pure uniform monotonicity S A f₀ units defA G₀ defG₀
  classical
  let O := d.ring
  let v : ∀ s, S.carrier s → CanonicalSort O s := fun _ => Subtype.val
  let f := extendUnaryByZero A f₀
  let V := fun s => S.carrier s ⊕ ScalarVariables .vf (Option (Fin 1)) s
  let renA : ∀ s, S.carrier s ⊕ MixedVariables 1 Empty s → V s
    | .vf => Sum.map id (fun i => ⟨some i,⟨rfl⟩⟩)
    | .rv => Sum.map id Empty.elim
  obtain ⟨φ,defφ⟩ := defA
  have domain (a : Option (Fin 1) → K) :
      (φ.relabel renA).realize M (namedScalarAssignment v (Function.Embedding.refl K) a) ↔
      a (some 0) ∈ A := by
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => namedScalarAssignment v (Function.Embedding.refl K) a s ∘ renA s) =
        fun s => Sum.elim Subtype.val (fieldTupleAssignment (a ∘ some) s) := by
      funext s i
      cases s <;> rcases i with b | j <;> first | rfl | exact j.elim
    rw [eq]
    exact (defφ (fieldTupleAssignment (a ∘ some))).symm
  let z : SortedTerm L E V .vf := liftValuedTerm Empty.elim F.valued.zero
  let out : SortedTerm L E V .vf := .var (.inr ⟨none,⟨rfl⟩⟩)
  let G : ScalarFunctionGraphFormula L E (fun s => S.carrier s) .vf 1 :=
    G₀.disjunction ((φ.relabel renA).neg.conjunction (.equal out z))
  have defG (a : Option (Fin 1) → K) :
      G.realize M (namedScalarAssignment v (Function.Embedding.refl K) a) ↔
        a none = f (a (some 0)) := by
    let b := namedScalarAssignment (s := .vf) v (Function.Embedding.refl K) a
    have zero : z.realize M b = 0 := by
      have h := realize_liftValuedTerm M (recoveredRing M F.minusOne)
        (Empty.elim : Empty → SortedTerm L E V .vf) F.valued.zero b
      rw [show M = canonicalStructure O d.convex d.rvPowers.pow from rfl,
        recoveredValuedStructure_canonical_eq O d.convex d.rvPowers.pow F.minusOne d.orderedTerms.realize_minusOne] at h
      change (liftValuedTerm Empty.elim F.valued.zero : SortedTerm L E V .vf).realize
        (canonicalStructure O d.convex d.rvPowers.pow) b = 0
      rw [h]
      convert (d.orderedTerms.valued O).zero using 2
    have outEq : (SortedFormula.equal out z).realize M b ↔ a none = 0 := by
      change a none = z.realize M b ↔ a none = 0
      rw [zero]
    change G.realize M b ↔ _
    simp only [G,SortedFormula.realize_disjunction,SortedFormula.realize_conjunction,
      SortedFormula.realize_neg,outEq]
    rw [defG₀ a,domain a]
    change _ ↔ a none = (if a (some 0) ∈ A then f₀ (a (some 0)) else 0)
    by_cases ha : a (some 0) ∈ A <;> simp [ha]
  let I := presentation.interpretation powerGraph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ,q,eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ,q,fun v => (eq (⟨_,M,v,fun s => by cases s <;> exact ⟨0⟩,models⟩ : Tc.PointedModel W)).symm⟩
  obtain ⟨ε,ne,small⟩ := (Valuation.isNontrivial_iff_exists_lt_one d.ring.valuation).mp hd.1.nontrivial
  have small' : d.ring.valuation |ε| < 1 := by rwa [valuation_abs]
  have critical (terms : Finset (L.Term (Option ((S.carrier .vf : Type u) ⊕ Unit)))) :=
    critical_family_of_ominimality F d.orderedTerms terms (hOM K _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus) uniform
  obtain ⟨B,m,D,bSub,bFin,bDef,cover,parts⟩ :=
    fixed_base_unary_calculus_partition S F d.orderedTerms only qe (abs_pos.mpr ne) small'
      critical (holly S) (calculus S) pure A f ⟨φ,defφ⟩ G defG
  obtain ⟨U₀,_,fin,R,graphs,contracts⟩ :=
    canonical_unary_residue_contractions d hd hQE hQEv hOM presentation pair residueModel powers
      pullback wilkie exchange tyne induced tame v f G defG
  let bad := {r : Residue O | ∃ i, (fun _ : Fin 1 => residueRV O r) ∈ U₀ i}
  let ren : ∀ s, RVVariables (Fin 2) s → RVVariables (Fin 1 ⊕ Unit) s
    | .vf => id
    | .rv => fun i => if i = 0 then .inl 0 else .inr ()
  have graph' (b : Bool) : SortedDefinableOver M S.carrier
      {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → CanonicalSort O s |
        ∃ a : Residue O, (a ≠ 0 ∧ a ∉ bad) ∧ w .rv (.inl 0) = residueRV O a ∧
          w .rv (.inr ()) = R b a} := by
    have h := (graphs b).pullback_relabel ren
    have ranges : (fun s => range (v s)) = S.carrier := by
      funext s
      exact Subtype.range_coe
    rw [ranges] at h
    have zero : ren .rv 0 = .inl 0 := rfl
    have one : ren .rv 1 = .inr () := rfl
    convert h using 1
    ext w
    change (∃ a : Residue O, (a ≠ 0 ∧ a ∉ bad) ∧ _ ∧ _) ↔
      (∃ a : Residue O, a ≠ 0 ∧ a ∉ bad ∧
        w .rv (ren .rv 0) = residueRV O a ∧ w .rv (ren .rv 1) = R b a)
    simp only [zero,one,and_assoc]
  have branch (i : Fin m) : D i ⊆ A ∧ (D i).OrdConnected ∧
      SortedDefinableOver M S.carrier {w : fieldAssignment 1 (CanonicalSort O) | w .vf 0 ∈ D i} := by
    obtain ⟨sub,_,⟨_,lo,hi,_,_,eq⟩,defD,_,_⟩ := parts i
    exact ⟨sub.trans sdiff_subset,eq ▸ valuativeInterval_ordConnected lo hi,defD⟩
  have resTerms := d.residueOrderedTerms hd
  obtain ⟨q,_⟩ := powers (Residue O) resTerms hd.1.residueModel
  have finiteValues (i : Bool) :=
    finite_unary_contraction_values O d.orderedTerms resTerms d.powers d.rvPowers q
      (canonical_powers_continuous d powers) hd.1.matching qe S
      {r | r ≠ 0 ∧ r ∉ bad} (R i) (graph' i)
  obtain ⟨X,n,U,xSub,xFin,xDef,labels,charts⟩ :=
    unary_residue_refinement_of_contractions O d.rvPowers.pow S F resTerms (hOM (Residue O) _ resTerms)
      monotonicity induced A B D bFin (fun x hx => (cover x hx).exists)
      branch units bad fin R graph' finiteValues
  refine ⟨B,m,D,bSub,bFin,bDef,cover,parts,bad,R,X,n,U,fin,graph',xSub,xFin,xDef,labels,?_⟩
  intro j
  obtain ⟨nonempty,sub,op,cv,defU,safe,⟨C⟩⟩ := charts j
  let der : K → K := fun x => orderPartial 0 (fun a : Fin 1 → K => f (a 0)) (fun _ => x)
  obtain ⟨_,_,_,_,derivative,properties⟩ := parts C.branch
  obtain ⟨_,_,b,db,agree⟩ := properties f (Or.inl rfl)
  have defb : (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b (a 0)) :=
    (db.mono (subset_univ _)).comp (g := fun a : Fin 1 → K => fun _ : Unit => a 0)
      (fun _ => DefinableFun.proj L)
  refine ⟨nonempty,sub,op,cv,defU,safe,C,C.comparison O nonempty op cv pure f der b defb agree derivative ?_⟩
  intro x hx
  obtain ⟨h,h'⟩ := contracts x (safe hx).1 (safe hx).2
  exact ⟨h,h' _ (derivative x (C.pullback x hx))⟩

end Canonical

end GeneralizedEuler.Section5
