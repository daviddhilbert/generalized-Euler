module

public import Section3.FixedHolly
public import Section3.Monotonicity
public import Section3.PureResidueLifts
public import Mathlib.Topology.Order.Basic
import all Section2.ValuativeInterval
public import Section3.FieldCalculusDefinability
import all Section3.DefinablePartitions

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

variable {K : Type*} [Field K] [LinearOrder K] (O : ValuationSubring K)
    {L J : Language} [L.Structure K] [J.Structure K] {P : Set K}

omit [Field K] [LinearOrder K] in
private theorem definable_unary_image {g : K → K}
    (dg : P.DefinableFun J (fun v : Fin 1 → K => g (v 0))) {A : Set K} (da : P.Definable₁ J A) :
    P.Definable₁ J (g '' A) := by
  let ρ : Option (Fin 1) → Fin 1 ⊕ Unit := fun t => t.elim (.inl 0) (fun _ => .inr ())
  have gr := (show P.Definable J _ from dg).preimage_comp ρ
  have dom := (show P.Definable J _ from da).preimage_comp (fun _ : Fin 1 => (Sum.inr () : Fin 1 ⊕ Unit))
  change P.Definable J {w : Fin 1 → K | w 0 ∈ g '' A}
  convert (dom.inter gr).exists_of_finite using 1
  ext w
  change (∃ x ∈ A, g x = w 0) ↔ ∃ z : Unit → K, z () ∈ A ∧ g (z ()) = w 0
  exact ⟨fun ⟨x,h,he⟩ => ⟨fun _ => x,h,he⟩,fun ⟨z,h,he⟩ => ⟨z (),h,he⟩⟩

theorem valuativeInterval_of_convex_hnf {A : Set K} (conv : A.OrdConnected) (hne : A.Nonempty)
    {D : Finset (Set K)} (hnf : IsHollyDecomposition O A D) : IsValuativeInterval O A := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨C,hc,hxC⟩ := mem_iUnion₂.mp (hnf.2.1 ▸ hx)
  have eqn := hnf.piece_eq_component O hc hxC
  have he : C = A := eqn.trans (ordConnectedComponent_subset.antisymm
    (subset_ordConnectedComponent hx Subset.rfl))
  exact he ▸ hnf.1 C hc

variable [TopologicalSpace K]

/-- Corollary 3.4 from 3.3, pure-field monotonicity and HNF. Intersect
the two original partitions, then take their intrinsic Holly components.
Each restriction retains a pure branch over the same base, and the
definable intermediate value property gives one interval as its image. -/
theorem holly_monotonicity (embed : L →ᴸ J) [embed.IsExpansionOn K]
    (leSym : J.Relations 2) (hLE : ∀ v : Fin 2 → K, Structure.RelMap leSym v ↔ v 0 ≤ v 1)
    (holly : ∀ U, P.Definable₁ J U → ∃ H, IsHollyDecomposition O U H)
    (A : Set K) (f : K → K) {m : ℕ} (B : Fin m → Set K) (g : Fin m → K → K)
    (pieces : ∀ i, P.Definable₁ J (B i) ∧ B i ⊆ A ∧ EqOn (g i) f (B i))
    (uniqueB : ∀ x ∈ A, ∃! i, x ∈ B i)
    (pure : ∀ i, P.DefinableFun L (fun v : Fin 1 → K => g i (v 0)))
    (omin : ∀ i, ∃ (k : ℕ) (D : Fin k → Set K), (∀ x, ∃! j, x ∈ D j) ∧
      ∀ j, P.Definable₁ L (D j) ∧ ContinuousOn (g i) (D j) ∧ MonotonePiece (g i) (D j) ∧
        ∀ x ∈ D j, ∀ y ∈ D j, ∀ w ∈ uIcc (g i x) (g i y), ∃ z ∈ uIcc x y, g i z = w) :
    ∃ (n : ℕ) (C : Fin n → Set K), (∀ x ∈ A, ∃! j, x ∈ C j) ∧ ∀ j,
      C j ⊆ A ∧ P.Definable₁ J (C j) ∧ IsValuativeInterval O (C j) ∧ ContinuousOn f (C j) ∧
      MonotonePiece f (C j) ∧ IsValuativeInterval O (f '' C j) ∧
        ∃ h : K → K, P.DefinableFun L (fun v : Fin 1 → K => h (v 0)) ∧ EqOn h f (C j) := by
  classical
  choose k D one data using omin
  let part (i : Fin m) (j : Fin (k i)) := B i ∩ D i j
  have defPart i j : P.Definable₁ J (part i j) := (pieces i).1.inter ((data i j).1.map_expansion embed)
  choose cells covers using fun i j => holly (part i j) (defPart i j)
  let Ind := (i : Fin m) × (j : Fin (k i)) × (cells i j)
  let e := Fintype.equivFin Ind
  let C (z : Ind) := z.2.2.val
  have sub (i j) (t : cells i j) : t.val ⊆ part i j :=
    fun x hx => (covers i j).2.1.symm.subset (mem_iUnion₂.mpr ⟨t.val,t.property,hx⟩)
  have oneCell (i j) (x : K) (hx : x ∈ part i j) : ∃! t : cells i j, x ∈ t.val := by
    obtain ⟨T,hT,hxT⟩ := mem_iUnion₂.mp ((covers i j).2.1 ▸ hx)
    exact ⟨⟨T,hT⟩,hxT,fun t ht => Subtype.ext
      (((covers i j).piece_eq_component O t.property ht).trans ((covers i j).piece_eq_component O hT hxT).symm)⟩
  refine ⟨_,fun j => C (e.symm j),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,ui⟩ := uniqueB x hx
    obtain ⟨j,hj,uj⟩ := one i x
    obtain ⟨t,ht,ut⟩ := oneCell i j x ⟨hi,hj⟩
    refine ⟨e ⟨i,j,t⟩,by simpa [C] using ht,?_⟩
    intro v hv
    obtain ⟨⟨i',j',t'⟩,rfl⟩ := e.surjective v
    change (C (e.symm (e ⟨i',j',t'⟩))) x at hv
    rw [e.symm_apply_apply] at hv
    obtain rfl := ui i' (sub i' j' t' hv).1
    obtain rfl := uj j' (sub _ j' t' hv).2
    rw [ut t' hv]
  · intro v
    obtain ⟨⟨i,j,t⟩,rfl⟩ := e.surjective v
    simp only [Equiv.symm_apply_apply,C]
    let T := t.val
    have st : T ⊆ B i := (sub i j t).trans inter_subset_left
    have sd : T ⊆ D i j := (sub i j t).trans inter_subset_right
    have eqn : EqOn (g i) f T := (pieces i).2.2.mono st
    have hT : IsValuativeInterval O T := (covers i j).1 t.val t.property
    obtain ⟨lo,hi,_,_,he⟩ := hT.2
    have cv : T.OrdConnected := he ▸ valuativeInterval_ordConnected lo hi
    have dt := fixed_base_holly_components O leSym hLE (defPart i j) (covers i j) t.val t.property
    have dim : P.Definable₁ J (g i '' T) := definable_unary_image ((pure i).map_expansion embed) dt
    obtain ⟨ims,him⟩ := holly _ dim
    have ci := image_ordConnected_of_intermediate_values cv (fun x hx y hy =>
      (data i j).2.2.2 x (sd hx) y (sd hy))
    have hval := valuativeInterval_of_convex_hnf O ci (hT.1.image _) him
    refine ⟨st.trans (pieces i).2.1,dt,hT,((data i j).2.1.mono sd).congr eqn.symm,?_,
      (image_congr eqn) ▸ hval,_,pure i,eqn⟩
    cases (data i j).2.2.1.restrict sd with
    | const same => exact .const (fun x hx y hy => (eqn hx).symm.trans ((same x hx y hy).trans (eqn hy)))
    | increasing up => exact .increasing (fun x hx y hy lt => eqn hx ▸ eqn hy ▸ up hx hy lt)
    | decreasing down => exact .decreasing (fun x hx y hy lt => eqn hx ▸ eqn hy ▸ down hx hy lt)

omit [Field K] [LinearOrder K] [TopologicalSpace K] in
/-- Choosing the first agreeing candidate gives a genuine same-base
partition, even when several pure candidates coincide. -/
theorem definable_first_choice_on {A : Set K} (dA : P.Definable₁ J A) (f : K → K)
    {m : ℕ} (g : Fin m → K → K)
    (df : P.DefinableFun J (fun a : Fin 1 → K => f (a 0)))
    (dg : ∀ i, P.DefinableFun J (fun a : Fin 1 → K => g i (a 0)))
    (covers : ∀ x, ∃ i, f x = g i x) :
    (∀ i, P.Definable₁ J (A ∩ firstChoicePiece f g i)) ∧
    ∀ x ∈ A, ∃! i, x ∈ A ∩ firstChoicePiece f g i := by
  have same (i : Fin m) : P.Definable₁ J {x | f x = g i x} := df.ofPred_eq (dg i)
  refine ⟨fun i => ?_,fun x hx => ?_⟩
  · have earlier := Set.definable_iInter_of_finite
      (fun j : {j : Fin m // j < i} => (same j.val).compl)
    change P.Definable J {a : Fin 1 → K | a 0 ∈ A ∩ firstChoicePiece f g i}
    convert (dA.inter ((same i).inter earlier)) using 1
    ext a
    simp [firstChoicePiece]
  · obtain ⟨i,hi,unique⟩ := firstChoice_partition f g covers x
    exact ⟨i,⟨hx,hi⟩,fun j hj => unique j hj.2⟩

/-- The pure-field candidates of Lemma 3.3 supply the branch choices
for Corollary 3.4 over the same parameters. -/
theorem holly_monotonicity_of_total_branches (embed : L →ᴸ J) [embed.IsExpansionOn K]
    (leSym : J.Relations 2) (hLE : ∀ v : Fin 2 → K, Structure.RelMap leSym v ↔ v 0 ≤ v 1)
    (holly : ∀ U, P.Definable₁ J U → ∃ H, IsHollyDecomposition O U H)
    (omin : ∀ g : K → K, P.DefinableFun L (fun a : Fin 1 → K => g (a 0)) →
      ∃ (k : ℕ) (D : Fin k → Set K), (∀ x, ∃! i, x ∈ D i) ∧
        ∀ i, P.Definable₁ L (D i) ∧ ContinuousOn g (D i) ∧ MonotonePiece g (D i) ∧
          ∀ x ∈ D i, ∀ y ∈ D i, ∀ w ∈ uIcc (g x) (g y), ∃ z ∈ uIcc x y, g z = w)
    (A : Set K) (f : K → K) (dA : P.Definable₁ J A)
    (df : P.DefinableFun J (fun a : Fin 1 → K => f (a 0)))
    {m : ℕ} (g : Fin m → K → K) (dg : ∀ i, P.DefinableFun L (fun a : Fin 1 → K => g i (a 0)))
    (covers : ∀ x, ∃ i, f x = g i x) :
    ∃ (n : ℕ) (C : Fin n → Set K), (∀ x ∈ A, ∃! i, x ∈ C i) ∧
      ∀ i, C i ⊆ A ∧ P.Definable₁ J (C i) ∧ IsValuativeInterval O (C i) ∧
        ContinuousOn f (C i) ∧ MonotonePiece f (C i) ∧
        ∃ b : K → K, P.DefinableFun L (fun a : Fin 1 → K => b (a 0)) ∧ EqOn b f (C i) := by
  obtain ⟨defB,one⟩ := definable_first_choice_on dA f g df
    (fun i => (dg i).map_expansion embed) covers
  obtain ⟨n,C,oneC,data⟩ := holly_monotonicity O embed leSym hLE holly A f
    (fun i => A ∩ firstChoicePiece f g i) g
    (fun i => ⟨defB i,inter_subset_left,fun _ x => x.2.1.symm⟩) one dg (fun i => omin _ (dg i))
  exact ⟨n,C,oneC,fun i => ⟨(data i).1,(data i).2.1,(data i).2.2.1,(data i).2.2.2.1,
    (data i).2.2.2.2.1,(data i).2.2.2.2.2.2⟩⟩

variable [IsStrictOrderedRing K]

/-- The field partition in Remark 3.30 over the original names.
Intersect the monotonicity partitions of the map and its intrinsic
derivative, discarding the finite pieces and the singular points. -/
theorem common_holly_partition_of_function_and_derivative
    (F : OrderedFieldTerms J) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (A : Set K) (f : K → K) (df : P.DefinableFun J (fun a : Fin 1 → K => f (a 0)))
    (singular : {x | ¬ ∃ d, HasOrderDerivativeAt f x d}.Finite)
    (split : ∀ h : K → K, P.DefinableFun J (fun a : Fin 1 → K => h (a 0)) →
      ∀ B : Set K, P.Definable₁ J B →
      ∃ (n : ℕ) (C : Fin n → Set K), (∀ x ∈ B, ∃! i, x ∈ C i) ∧
        ∀ i, C i ⊆ B ∧ P.Definable₁ J (C i) ∧ IsValuativeInterval O (C i) ∧
          ContinuousOn h (C i) ∧ MonotonePiece h (C i) ∧
          ∃ b : K → K, P.DefinableFun L (fun a : Fin 1 → K => b (a 0)) ∧ EqOn b h (C i))
    (dA : P.Definable₁ J A) :
    ∃ (B : Set K) (n : ℕ) (C : Fin n → Set K),
      B ⊆ A ∧ B.Finite ∧ P.Definable₁ J B ∧ (∀ x ∈ A \ B, ∃! i, x ∈ C i) ∧
      ∀ i, C i ⊆ A \ B ∧ P.Definable₁ J (C i) ∧ (C i).Infinite ∧ IsValuativeInterval O (C i) ∧
        (∀ x ∈ C i, HasOrderDerivativeAt f x (orderPartial 0 (fun a : Fin 1 → K => f (a 0)) (fun _ => x))) ∧
        ∀ h ∈ ({f, fun x => orderPartial 0 (fun a : Fin 1 → K => f (a 0)) (fun _ => x)} : Set (K → K)),
          ContinuousOn h (C i) ∧ MonotonePiece h (C i) ∧
          ∃ b : K → K, P.DefinableFun L (fun a : Fin 1 → K => b (a 0)) ∧ EqOn b h (C i) := by
  classical
  let f₁ (a : Fin 1 → K) := f (a 0)
  let d (x : K) := orderPartial 0 f₁ (fun _ => x)
  have same (x : K) : (fun y => f₁ (Function.update (fun _ => x) 0 y)) = f := by
    funext y
    simp [f₁]
  have de : P.Definable₁ J {x | ∃ y, HasOrderDerivativeAt f x y} := by
    change P.Definable J {a : Fin 1 → K | ∃ y, HasOrderDerivativeAt f (a 0) y}
    convert definable_exists_orderPartial F hF f₁ df 0 using 1
    ext a
    rw [Set.mem_ofPred_eq]
    change (∃ y, HasOrderDerivativeAt f (a 0) y) ↔
      ∃ y, HasOrderDerivativeAt (fun t => f₁ (Function.update a 0 t)) (a 0) y
    simp [f₁]
  have dd : P.DefinableFun J (fun a : Fin 1 → K => d (a 0)) := by
    convert definable_orderPartial F hF f₁ df 0 using 1
    funext a
    exact congrArg (orderPartial 0 f₁) (funext fun i => Fin.eq_zero i ▸ rfl)
  let U := A ∩ {x | ∃ y, HasOrderDerivativeAt f x y}
  have dU : P.Definable₁ J U := dA.inter de
  obtain ⟨m,D,coverD,dataD⟩ := split f df U dU
  obtain ⟨k,R,coverR,dataR⟩ := split d dd U dU
  let part (i : Fin m × Fin k) := D i.1 ∩ R i.2
  have sub (i) : part i ⊆ U := inter_subset_left.trans (dataD i.1).1
  have dp (i) : P.Definable₁ J (part i) := (dataD i.1).2.1.inter (dataR i.2).2.1
  have one (x) (hx : x ∈ U) : ∃! i, x ∈ part i := by
    obtain ⟨i,hi,ui⟩ := coverD x hx
    obtain ⟨j,hj,uj⟩ := coverR x hx
    exact ⟨(i,j),⟨hi,hj⟩,fun z hz => Prod.ext (ui z.1 hz.1) (uj z.2 hz.2)⟩
  let Bad := {i : Fin m × Fin k // (part i).Finite}
  let Good := {i : Fin m × Fin k // (part i).Infinite}
  let B := (A \ U) ∪ ⋃ i : Bad, part i.val
  have small : B.Finite :=
    (singular.subset (fun x hx h => hx.2 ⟨hx.1,h⟩)).union (finite_iUnion fun i : Bad => i.property)
  have dBad : P.Definable₁ J (⋃ i : Bad, part i.val) := by
    change P.Definable J {a : Fin 1 → K | a 0 ∈ ⋃ i : Bad, part i.val}
    convert Set.definable_iUnion_of_finite (fun i : Bad => dp i.val) using 1
    ext a
    simp
  have dB : P.Definable₁ J B := (dA.sdiff dU).union dBad
  have subB : B ⊆ A := union_subset sdiff_subset (iUnion_subset fun _ => (sub _).trans inter_subset_left)
  let e := Fintype.equivFin Good
  have goodSub (i : Good) : part i.val ⊆ A \ B := by
    intro x hx
    have hu := sub i.val hx
    refine ⟨hu.1,fun hb => hb.elim (fun h => h.2 hu) (fun h => ?_)⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨t,_,uniq⟩ := one x hu
    exact i.property ((uniq i.val hx).trans (uniq j.val hj).symm ▸ j.property)
  refine ⟨B,_,fun i => part (e.symm i).val,subB,small,dB,?_,?_⟩
  · intro x hx
    have hu : x ∈ U := by
      by_contra h
      exact hx.2 (Or.inl ⟨hx.1,h⟩)
    obtain ⟨i,hi,unique⟩ := one x hu
    have infinite : (part i).Infinite := fun h => hx.2 (Or.inr (mem_iUnion_of_mem (⟨i,h⟩ : Bad) hi))
    let j : Good := ⟨i,infinite⟩
    refine ⟨e j,by simpa [j] using hi,fun t ht => ?_⟩
    rw [←e.apply_symm_apply t]
    exact congrArg e (Subtype.ext (unique (e.symm t).val ht))
  · intro i
    let j := e.symm i
    have h := dataD j.val.1
    have h' := dataR j.val.2
    refine ⟨goodSub j,dp _,j.property,h.2.2.1.inter O h'.2.2.1 j.property.nonempty,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ := (sub j.val hx).2
      have der : HasOrderDerivativeAt (fun t => f₁ (Function.update (fun _ => x) 0 t)) x y :=
        (same x).symm ▸ hy
      have value := orderPartial_eq_of_derivative der
      exact value.symm ▸ hy
    · intro g hg
      rcases hg with hg | hg
      · obtain rfl : g = f := hg
        obtain ⟨b,db,agree⟩ := h.2.2.2.2.2
        exact ⟨h.2.2.2.1.mono inter_subset_left,h.2.2.2.2.1.restrict inter_subset_left,
          b,db,agree.mono inter_subset_left⟩
      · obtain rfl : g = d := hg
        obtain ⟨b,db,agree⟩ := h'.2.2.2.2.2
        exact ⟨h'.2.2.2.1.mono inter_subset_right,h'.2.2.2.2.1.restrict inter_subset_right,
          b,db,agree.mono inter_subset_right⟩

end GeneralizedEuler.Section3
