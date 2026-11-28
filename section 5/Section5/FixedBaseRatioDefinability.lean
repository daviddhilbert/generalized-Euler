module

public import Section5.ResidueRatioCharts
public import Section5.FixedBaseResidueCalculus
import all Section5.UnaryResidueRefinement
import all Section2.SortedStructure
import all Section3.SliceExceptions

/-! The scale-free test of Remark 3.30 is definable over the original
base. Its only nonlogical inputs are the contraction graphs, which are
definable over the base, and residue-field relations without
parameters. -/

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe u

section ResidueOrder

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K)
  [convexRing : Fact (IsOrderConvex O)] [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "convexity" => convexRing.out
local notation "M₀" => canonicalStructure (L := L) O convexity power
local notation "Z" => CanonicalSort O
local notation "k" => Residue O
local notation "p" => IsLocalRing.residue O

noncomputable local instance fixedBaseRatioDefinabilityLinearOrder1 : LinearOrder k := residueLinearOrder O convexity
local instance fixedBaseRatioDefinabilityIsOrderedRing2 : IsOrderedRing k := residue_isOrderedRing O convexity

variable {O power}
variable {S : SortedSubstructure (canonicalStructure (L := L) O convexRing.out power)}

/-- The parameter-free atoms used by the scale-free test. -/
structure ResidueAtoms (S : SortedSubstructure (canonicalStructure (L := L) O convexRing.out power)) :
    Prop where
  atom : ∀ {I : Type} [Finite I] (Q : (I → Residue O) → Prop),
    (∅ : Set (Residue O)).Definable L {v | Q v} → ResidueDefinableOver O convexRing.out power S Q
  lt : ResidueDefinableOver O convexRing.out power S (fun v : Fin 2 → Residue O => v 0 < v 1)
  pos : ResidueDefinableOver O convexRing.out power S (fun v : Fin 1 → Residue O => 0 < v 0)
  ne_zero : ResidueDefinableOver O convexRing.out power S (fun v : Fin 1 → Residue O => v 0 ≠ 0)
  type : ∀ τ, ResidueDefinableOver O convexRing.out power S
    (fun v : Fin 1 → Residue O => v 0 ∈ ratioType O τ)
  dist : ResidueDefinableOver O convexRing.out power S
    (fun v : Fin 3 → Residue O => |v 0 - v 1| < v 2)
  dist_one : ResidueDefinableOver O convexRing.out power S
    (fun v : Fin 2 → Residue O => |v 0 - 1| < v 1)

/-- Quantifier elimination in the residue theory provides the atoms. -/
theorem residueAtoms_of_qe {T : L.Theory} [Residue O ⊨ T] (qe : EliminatesQuantifiers T)
    {F : OrderedFieldTerms L} (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)
    (hF : InterpretsOrderedFieldTerms (A := Residue O) F) : ResidueAtoms (O := O) S := by
  have atom {I : Type} [Finite I] (Q : (I → k) → Prop)
      (d : (∅ : Set k).Definable L {v | Q v}) : ResidueDefinableOver O convexity power S Q :=
    ResidueDefinableOver.of_empty qe only hF d
  refine ⟨@atom,atom _ (empty_definable_lt F hF 0 1),
    atom _ (empty_definable_const_lt F hF 0 (Or.inl rfl) 0),
    (atom _ (empty_definable_eq_const F hF 0 (Or.inl rfl) 0)).not,?_,
    atom _ (empty_definable_dist F hF 0 1 2),atom _ (empty_definable_dist_one F hF 0 1)⟩
  intro τ
  fin_cases τ
  · exact atom _ (empty_definable_const_lt F hF 1 (Or.inr rfl) 0)
  · exact (atom _ (empty_definable_const_lt F hF 0 (Or.inl rfl) 0)).and
      (atom _ (empty_definable_lt_const F hF 1 (Or.inr rfl) 0))
  · exact atom _ (empty_definable_eq_const F hF 1 (Or.inr rfl) 0)

namespace ResidueAtoms

variable (atm : ResidueAtoms (O := O) S)
include atm

theorem le : ResidueDefinableOver O convexity power S (fun v : Fin 2 → k => v 0 ≤ v 1) :=
  (atm.lt.comp ![(1 : Fin 2),0]).not.of_iff fun _ => not_lt

/-- A universal quantifier over an open interval with named ends. -/
theorem forall_between {I : Type} [Finite I] (il iu : I) (P : (I → k) → k → Prop)
    (h : ResidueDefinableOver O convexity power S (fun w : Option I → k => P (w ∘ some) (w none))) :
    ResidueDefinableOver O convexity power S (fun v : I → k => ∀ s, v il < s → s < v iu → P v s) :=
  ResidueDefinableOver.all (Q := fun v s => v il < s → s < v iu → P v s)
    ((atm.lt.comp ![some il,none]).imp ((atm.lt.comp ![none,some iu]).imp h))

/-- An open interval around the given point satisfying a definable
condition on its ends. -/
theorem exists_interval (P : k → k → Prop)
    (h : ResidueDefinableOver O convexity power S (fun v : Fin 2 → k => P (v 0) (v 1))) :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 1 → k => ∃ l u, l < v 0 ∧ v 0 < u ∧ P l u) := by
  have inner : ResidueDefinableOver O convexity power S
      (fun w : Option (Option (Fin 1)) → k =>
        w (some none) < w (some (some 0)) ∧ w (some (some 0)) < w none ∧ P (w (some none)) (w none)) :=
    (atm.lt.comp ![some none,some (some 0)]).and ((atm.lt.comp ![some (some 0),none]).and
      (h.comp ![some none,none]))
  have mid := ResidueDefinableOver.ex (Q := fun (w : Option (Fin 1) → k) u =>
    w none < w (some 0) ∧ w (some 0) < u ∧ P (w none) u) inner
  exact ResidueDefinableOver.ex (Q := fun (v : Fin 1 → k) l => ∃ u, l < v 0 ∧ v 0 < u ∧ P l u) mid

end ResidueAtoms

section Ratio

variable (atm : ResidueAtoms (O := O) S) {Safe : Set (Residue O)} {g : Residue O → RV0 O}
  (dRatio : ResidueDefinableOver O convexRing.out power S
    (fun v : Fin 3 → Residue O => labelRatio O Safe g (v 0) (v 1) (v 2)))
include atm dRatio

theorem positiveRatio_definable :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 2 → k => ∃ z, 0 < z ∧ labelRatio O Safe g (v 0) (v 1) z) :=
  ResidueDefinableOver.ex (Q := fun v z => 0 < z ∧ labelRatio O Safe g (v 0) (v 1) z)
    ((atm.pos.comp fun _ => none).and (dRatio.comp ![some 0,some 1,none]))

theorem typedRatio_definable (τ : Fin 3) :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 2 → k => ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g (v 0) (v 1) z) :=
  ResidueDefinableOver.ex (Q := fun v z => z ∈ ratioType O τ ∧ labelRatio O Safe g (v 0) (v 1) z)
    (((atm.type τ).comp fun _ => none).and (dRatio.comp ![some 0,some 1,none]))

theorem nearRatio_definable :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 3 → k => ∃ z, |z - 1| < v 2 ∧ labelRatio O Safe g (v 0) (v 1) z) :=
  ResidueDefinableOver.ex (Q := fun v z => |z - 1| < v 2 ∧ labelRatio O Safe g (v 0) (v 1) z)
    ((atm.dist_one.comp ![none,some 2]).and (dRatio.comp ![some 0,some 1,none]))

theorem typedBetween_definable (τ : Fin 3) :
    ResidueDefinableOver O convexity power S (fun v : Fin 2 → k =>
      ∀ s, v 0 < s → s < v 1 → ∀ t, v 0 < t → t < v 1 → s < t →
        ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z) := by
  have inner : ResidueDefinableOver O convexity power S (fun w : Option (Option (Fin 2)) → k =>
      w (some none) < w none → ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g (w (some none)) (w none) z) :=
    (atm.lt.comp ![some none,none]).imp ((typedRatio_definable atm dRatio τ).comp ![some none,none])
  have mid := atm.forall_between (some (0 : Fin 2)) (some 1)
    (fun w t => w none < t → ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g (w none) t z) inner
  exact atm.forall_between (0 : Fin 2) 1 (fun v s => ∀ t, v 0 < t → t < v 1 → s < t →
    ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z) mid

theorem localRatioType_definable (τ : Fin 3) :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 1 → k => v 0 ∈ localRatioType O Safe g τ) :=
  atm.exists_interval (fun l u => ∀ s, l < s → s < u → ∀ t, l < t → t < u → s < t →
    ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z) (typedBetween_definable atm dRatio τ)

theorem ratioMonotone_definable (τ : Fin 3) :
    ResidueDefinableOver O convexity power S (fun v : Fin 2 → k =>
      ∀ y, v 0 < y → y ≤ v 1 → ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g (v 0) y z) := by
  have inner : ResidueDefinableOver O convexity power S (fun w : Option (Fin 2) → k =>
      w (some 0) < w none → w none ≤ w (some 1) →
        ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g (w (some 0)) (w none) z) :=
    (atm.lt.comp ![some 0,none]).imp ((atm.le.comp ![none,some 1]).imp
      ((typedRatio_definable atm dRatio τ).comp ![some 0,none]))
  exact ResidueDefinableOver.all (Q := fun v y => v 0 < y → y ≤ v 1 →
    ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g (v 0) y z) inner

theorem ratioGoodOn_definable :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 2 → k => RatioGoodOn O Safe g (v 0) (v 1)) := by
  have first : ResidueDefinableOver O convexity power S (fun v : Fin 2 → k =>
      ∀ s, v 0 < s → s < v 1 → ∀ t, v 0 < t → t < v 1 → ∃ z, 0 < z ∧ labelRatio O Safe g s t z) :=
    atm.forall_between (0 : Fin 2) 1 _ (atm.forall_between (some (0 : Fin 2)) (some 1)
      (fun w t => ∃ z, 0 < z ∧ labelRatio O Safe g (w none) t z)
      ((positiveRatio_definable atm dRatio).comp ![some none,none]))
  have second : ResidueDefinableOver O convexity power S (fun v : Fin 2 → k =>
      ∃ τ : Fin 3, ∀ s, v 0 < s → s < v 1 → ∀ t, v 0 < t → t < v 1 → s < t →
        ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe g s t z) :=
    ResidueDefinableOver.exists_fin fun τ => typedBetween_definable atm dRatio τ
  -- Contexts: l, u; then s; then ε; then δ; then t.
  have near : ResidueDefinableOver O convexity power S
      (fun w : Option (Option (Option (Option (Fin 2)))) → k =>
        |w none - w (some (some (some none)))| < w (some none) →
          ∃ z, |z - 1| < w (some (some none)) ∧
            labelRatio O Safe g (w (some (some (some none)))) (w none) z) :=
    (atm.dist.comp ![none,some (some (some none)),some none]).imp
      ((nearRatio_definable atm dRatio).comp ![some (some (some none)),none,some (some none)])
  have forT := atm.forall_between (some (some (some (0 : Fin 2)))) (some (some (some 1)))
    (fun w t => |t - w (some (some none))| < w none →
      ∃ z, |z - 1| < w (some none) ∧ labelRatio O Safe g (w (some (some none))) t z) near
  have forD := ResidueDefinableOver.ex (Q := fun (w : Option (Option (Fin 2)) → k) δ =>
      0 < δ ∧ ∀ t, w (some (some 0)) < t → t < w (some (some 1)) →
        |t - w (some none)| < δ →
          ∃ z, |z - 1| < w none ∧ labelRatio O Safe g (w (some none)) t z)
    ((atm.pos.comp fun _ => none).and forT)
  have forE := ResidueDefinableOver.all (Q := fun (w : Option (Fin 2) → k) ε =>
      0 < ε → ∃ δ, 0 < δ ∧ ∀ t, w (some 0) < t → t < w (some 1) →
        |t - w none| < δ → ∃ z, |z - 1| < ε ∧ labelRatio O Safe g (w none) t z)
    ((atm.pos.comp fun _ => none).imp forD)
  have third := atm.forall_between (0 : Fin 2) 1 (fun v s => ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
      ∀ t, v 0 < t → t < v 1 → |t - s| < δ → ∃ z, |z - 1| < ε ∧ labelRatio O Safe g s t z) forE
  exact first.and (second.and third)

end Ratio

/-- The canonical good labels are definable over the base. -/
theorem ratioGood_definable (atm : ResidueAtoms (O := O) S) {Safe W : Set k} {R : Bool → k → RV0 O}
    (dW : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ W))
    (dRatio : ∀ a, ResidueDefinableOver O convexity power S
      (fun v : Fin 3 → k => labelRatio O Safe (R a) (v 0) (v 1) (v 2))) :
    ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => RatioGood O Safe W R (v 0)) := by
  have inside : ResidueDefinableOver O convexity power S
      (fun v : Fin 2 → k => ∀ t, v 0 < t → t < v 1 → t ∈ W) :=
    atm.forall_between (0 : Fin 2) 1 (fun _ t => t ∈ W) (dW.comp fun _ => none)
  have goodOn : ResidueDefinableOver O convexity power S
      (fun v : Fin 2 → k => ∀ a, RatioGoodOn O Safe (R a) (v 0) (v 1)) :=
    ResidueDefinableOver.forall_fin fun a => ratioGoodOn_definable atm (dRatio a)
  exact atm.exists_interval (fun l u => (∀ t, l < t → t < u → t ∈ W) ∧
    ∀ a, RatioGoodOn O Safe (R a) l u) (inside.and goodOn)

/-- The contraction ratio relation from its RV graph over the base. -/
theorem labelRatio_definable (Safe : Set k) (g : k → RV0 O)
    (graph : SortedDefinableOver M₀ S.carrier
      {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
        ∃ a : k, a ∈ Safe ∧ w .rv (.inl 0) = residueRV O a ∧ w .rv (.inr ()) = g a}) :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 3 → k => labelRatio O Safe g (v 0) (v 1) (v 2)) := by
  unfold ResidueDefinableOver
  let V3 := RVVariables (Fin 3)
  let W := AddRVCoordinates V3 (Fin 2)
  let f (i : Fin 3) (j : Fin 2) : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → W s
    | .vf => PEmpty.elim
    | .rv => Sum.elim (fun _ => .inl i) (fun _ => .inr j)
  have gr (i : Fin 3) (j : Fin 2) := graph.pullback_relabel (f i j)
  let h2 : ∀ s, RVVariables (Fin 1) s → W s
    | .vf => PEmpty.elim
    | .rv => fun _ => .inl 2
  have guard := (residue_guard_definable (L := L) O convexity power S.carrier (I := Fin 1)).pullback_relabel h2
  let t (i : W .rv) : SortedTerm L E (fun s => (S.carrier s) ⊕ W s) .rv := .var (.inr i)
  let args : SortedArgs (SortedTerm L E (fun s => (S.carrier s) ⊕ W s)) [.rv,.rv] :=
    Fin.cases (t (.inl 2)) (Fin.cases (t (.inr 0)) (fun i => i.elim0))
  have mult := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier) .rv
    (Var := W) (.inr 1) (.app .rvMul args)
  have proj := (((gr 0 0).inter (gr 1 1)).inter (guard.inter mult)).project_rv_coordinates
  convert proj using 1
  ext w
  simp only [mem_ofPred_eq,mem_inter_iff,mem_embeddedResidueSet_iff]
  change (∃ v, labelRatio O Safe g (v 0) (v 1) (v 2) ∧ residueRV O ∘ v = w .rv) ↔
    ∃ y : Fin 2 → RV0 O,
      ((∃ a, a ∈ Safe ∧ w .rv 0 = residueRV O a ∧ y 0 = g a) ∧
        (∃ a, a ∈ Safe ∧ w .rv 1 = residueRV O a ∧ y 1 = g a)) ∧
      ((∀ _ : Fin 1, w .rv 2 ∈ range (residueRV O)) ∧ y 1 = w .rv 2 * y 0)
  constructor
  · rintro ⟨v,⟨h0,h1,eq⟩,hv⟩
    refine ⟨![g (v 0),g (v 1)],⟨⟨v 0,h0,(congrFun hv 0).symm,rfl⟩,⟨v 1,h1,(congrFun hv 1).symm,rfl⟩⟩,
      fun _ => ⟨v 2,congrFun hv 2⟩,?_⟩
    change g (v 1) = w .rv 2 * g (v 0)
    rw [←congrFun hv 2]
    exact eq
  · rintro ⟨y,⟨⟨a₀,h₀,e₀,e₀'⟩,⟨a₁,h₁,e₁,e₁'⟩⟩,hg,hm⟩
    obtain ⟨z,hz⟩ := hg 0
    refine ⟨![a₀,a₁,z],⟨h₀,h₁,?_⟩,funext fun i => ?_⟩
    · change g a₁ = residueRV O z * g a₀
      rw [←e₁',hm,←e₀',←hz]
    · fin_cases i
      · exact e₀.symm
      · exact e₁.symm
      · exact hz

/-- Residue labels of a definable field set of units are definable over
the same base. -/
theorem unaryResidueLabels_definable (A : Set K)
    (dA : SortedDefinableOver M₀ S.carrier {w : fieldAssignment 1 Z | w .vf 0 ∈ A})
    (unit : ∀ x ∈ A, O.valuation x = 1) :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 1 → k => v 0 ∈ unaryResidueLabels O A) := by
  unfold ResidueDefinableOver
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
  exact eq ▸ dI.sortedDefinableOver_rv M₀ names (fun _ i => i.property)

/-- The projected interval of a definable branch is definable over the
same base. -/
theorem twoSidedLabels_definable (atm : ResidueAtoms (O := O) S) (D : Set K)
    (dD : ResidueDefinableOver O convexity power S
      (fun v : Fin 1 → k => v 0 ∈ unaryResidueLabels O D)) :
    ResidueDefinableOver O convexity power S
      (fun v : Fin 1 → k => v 0 ∈ twoSidedLabels p ((Subtype.val : O → K) ⁻¹' D)) := by
  have below := ResidueDefinableOver.ex (Q := fun (v : Fin 1 → k) z => z ∈ unaryResidueLabels O D ∧ z < v 0)
    ((dD.comp fun _ => none).and (atm.lt.comp ![none,some 0]))
  have above := ResidueDefinableOver.ex (Q := fun (v : Fin 1 → k) z => z ∈ unaryResidueLabels O D ∧ v 0 < z)
    ((dD.comp fun _ => none).and (atm.lt.comp ![some 0,none]))
  refine (below.and above).of_iff fun v => ?_
  change ((∃ z, z ∈ p '' _ ∧ z < v 0) ∧ ∃ z, z ∈ p '' _ ∧ v 0 < z) ↔ _
  constructor
  · rintro ⟨⟨_,⟨x,hx,rfl⟩,lo⟩,⟨_,⟨y,hy,rfl⟩,hi⟩⟩
    exact ⟨⟨x,hx,lo⟩,y,hy,hi⟩
  · rintro ⟨⟨x,hx,lo⟩,y,hy,hi⟩
    exact ⟨⟨_,⟨x,hx,rfl⟩,lo⟩,⟨_,⟨y,hy,rfl⟩,hi⟩⟩

/-- The labels with atm least `j` points of `Y` below them. -/
@[expose] def rankAtLeast (Y : Set k) : ℕ → Set k
  | 0 => univ
  | j+1 => {x | ∃ y, y ∈ Y ∧ y < x ∧ y ∈ rankAtLeast Y j}

theorem rankAtLeast_definable (atm : ResidueAtoms (O := O) S) {Y : Set k}
    (dY : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ Y)) (j : ℕ) :
    ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ rankAtLeast Y j) := by
  induction j with
  | zero => exact (ResidueDefinableOver.true (I := Fin 1)).of_iff fun _ => (iff_true_intro trivial).symm
  | succ j ih =>
    exact ResidueDefinableOver.ex (Q := fun (v : Fin 1 → k) y => y ∈ Y ∧ y < v 0 ∧ y ∈ rankAtLeast Y j)
      ((dY.comp fun _ => none).and ((atm.lt.comp ![none,some 0]).and (ih.comp fun _ => none)))

end ResidueOrder

end GeneralizedEuler.Section5
