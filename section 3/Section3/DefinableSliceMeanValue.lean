module

public import Section3.CanonicalHigherDerivatives
public import Section3.ContractedJets
public import Section3.IteratedRV
import all Section3.ContractedJets
import all Section3.AdjacentCharts
import all Section3.FieldCalculusDefinability

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {L : Language} [L.Structure K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)

/-- The mean-value comparison on a mixed slice uses the pure mean
value theorem on finitely many convex agreement pieces. Isolated
points where the pure branch is singular contribute singleton pieces. -/
theorem piecewise_slice_meanValue_of_pure_branches
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
    (f d : K → K) {N : ℕ} (b : Fin N → K → K)
    (db : ∀ j, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b j (a 0)))
    (cover : ∀ x, ∃ j, b j x = f x) :
    letI := convexStructure O L
    letI := residueLinearOrder O hO
    (univ : Set K).DefinableFun (convexLanguage L) (fun a : Fin 1 → K => f (a 0)) →
    ∀ l u : Residue O,
      (∀ x : O, IsLocalRing.residue O x ∈ Ioo l u → HasOrderDerivativeAt f x (d x)) →
    PiecewiseSliceMVT O (Ioo l u) (fun x => f x) (fun x => d x) := by
  letI := convexStructure O L
  letI := residueLinearOrder O hO
  let J := convexLanguage L
  let incl : L →ᴸ J := LHom.sumInl
  letI : incl.IsExpansionOn K := convexStructure_expansion O
  intro df l u actual
  classical
  let U := (IsLocalRing.residue O) ⁻¹' Ioo l u
  let agree (j : Fin N) : Set K := {x | b j x = f x}
  have defAgree (j : Fin N) : (univ : Set K).Definable₁ J (agree j) :=
    Set.DefinableFun.ofPred_eq (Set.Definable.map_expansion (db j) incl) df
  choose m C conv union using fun j => weak (agree j) (defAgree j)
  let E (j : Fin N) := {x : K | ¬ ∃ d, HasOrderDerivativeAt (b j) x d}
  letI (j : Fin N) : Finite (E j) := (pure (b j) (db j)).1.to_subtype
  let code (j : Fin N) (x : K) (a : E j) : Bool × Bool := (decide (x < a.val), decide (x ≤ a.val))
  let M := (j : Fin N) × (Fin (m j) × (E j → Bool × Bool))
  letI : Fintype M := Fintype.ofFinite M
  let e := Fintype.equivFin M
  let B (i : M) : Set O := {x ∈ U | x.val ∈ C i.1 i.2.1 ∧ code i.1 x.val = i.2.2}
  have sub (i : M) (x : O) (hx : x ∈ B i) : b i.1 x.val = f x.val := by
    change x.val ∈ agree i.1
    rw [union]
    exact mem_iUnion_of_mem i.2.1 hx.2.1
  have betweenCode (i : M) {x y z : K} (hx : code i.1 x = i.2.2) (hy : code i.1 y = i.2.2)
      (lo : x ≤ z) (hi : z ≤ y) : code i.1 z = i.2.2 := by
    funext a
    rw [← hx]
    have h : code i.1 x a = code i.1 y a := congrFun (hx.trans hy.symm) a
    have e₀ : decide (x < a.val) = decide (y < a.val) := congrArg Prod.fst h
    have e₁ : decide (x ≤ a.val) = decide (y ≤ a.val) := congrArg Prod.snd h
    have h₀ : x < a.val ↔ y < a.val := by simpa only [decide_eq_decide] using e₀
    have h₁ : x ≤ a.val ↔ y ≤ a.val := by simpa only [decide_eq_decide] using e₁
    apply Prod.ext
    · exact decide_eq_decide.mpr ⟨fun hz => lo.trans_lt hz,fun hx => hi.trans_lt (h₀.mp hx)⟩
    · exact decide_eq_decide.mpr ⟨fun hz => lo.trans hz,fun hx => hi.trans (h₁.mp hx)⟩
  have convex (i : M) : (B i).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have inU : z ∈ U := ((ordConnected_Ioo (a := l) (b := u)).preimage_mono (residue_monotone O hO)).out
      hx.1 hy.1 hz
    exact ⟨inU,(conv i.1 i.2.1).out hx.2.1 hy.2.1 hz,betweenCode i hx.2.2 hy.2.2 hz.1 hz.2⟩
  refine ⟨Fintype.card M, B ∘ e.symm, ?_,fun i => convex (e.symm i),?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := cover x.val
      obtain ⟨k,hk⟩ := mem_iUnion.mp (union j ▸ (show x.val ∈ agree j from hj))
      exact mem_iUnion.mpr ⟨e ⟨j,k,code j x.val⟩,by simpa only [Function.comp_apply,Equiv.symm_apply_apply]
        using (show x ∈ B ⟨j,k,code j x.val⟩ from ⟨hx,hk,rfl⟩)⟩
    · rintro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1
  · intro i x hx y hy different
    let j := e.symm i
    have sep : x ≠ y := fun eq => different (congrArg (IsLocalRing.residue O) eq)
    have mean (a b' : O) (ha : a ∈ B j) (hb : b' ∈ B j) (lt : a < b') :
        ∃ z ∈ uIcc a b', f b' - f a = ((b' : K) - a) * d z := by
      have mem (v : K) (hv : v ∈ Icc (a : K) b') : v ∈ O :=
        (hO.out a.property b'.property) hv
      let lift (v : K) (hv : v ∈ Icc (a : K) b') : O := ⟨v,mem v hv⟩
      have liftIn (v : K) (hv : v ∈ Icc (a : K) b') : lift v hv ∈ B j :=
        (convex j).out ha hb hv
      have diff (v : K) (hv : v ∈ Icc (a : K) b') : ∃ w, HasOrderDerivativeAt (b j.1) v w := by
        by_contra no
        let v' : E j.1 := ⟨v,no⟩
        have ac := congrFun (ha.2.2.trans (liftIn v hv).2.2.symm) v'
        have bc := congrFun (hb.2.2.trans (liftIn v hv).2.2.symm) v'
        have aNot : ¬ (a : K) < v := by
          have h := congrArg Prod.fst ac
          change decide ((a : K) < v) = decide (v < v) at h
          simpa using h
        have bLe : (b' : K) ≤ v := by
          have h := congrArg Prod.snd bc
          change decide ((b' : K) ≤ v) = decide (v ≤ v) at h
          simpa using h
        exact lt.not_ge (bLe.trans (le_of_not_gt aNot))
      obtain ⟨v,hv,w,hw,eq⟩ := (pure (b j.1) (db j.1)).2 a b' lt diff
      have hv' : v ∈ Icc (a : K) b' := ⟨hv.1.le,hv.2.le⟩
      let z := lift v hv'
      have actual' := actual z (liftIn v hv').1
      have dbAt := derivative_of_eqOn_open (f := f) (g := b j.1) isOpen_Ioo hv
        (fun y hy => (sub j _ (liftIn y ⟨hy.1.le,hy.2.le⟩)).symm) actual'
      have equal := hw.unique dbAt
      refine ⟨z,by rw [uIcc_of_le lt.le]; exact hv',?_⟩
      rw [← sub j a ha,← sub j b' hb,← equal]
      exact eq
    rcases lt_or_gt_of_ne sep with lt | gt
    · exact mean x y hx hy lt
    · obtain ⟨z,hz,h⟩ := mean y x hy hx gt
      exact ⟨z,uIcc_comm y x ▸ hz,by linear_combination -h⟩

variable {n : ℕ} [L.Structure (Residue O)] (F : OrderedFieldTerms L)

/-- Lemma 3.31 for a definable family of actual partial derivatives.
The field mean-value condition is derived from the pure branches, so
the data on the contractions concern just their own residue charts. -/
theorem contracted_definable_order_jets
    (p : Fin n → ℕ) (A : Set (Fin n → Residue O))
    (f : (Fin n → ℕ) → (Fin n → K) → K) (R : (Fin n → ℕ) → (Fin n → Residue O) → RV0 O)
    (dA : (univ : Set (Residue O)).Definable L A)
    (contract : ∀ q ≤ p, ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ A →
      rv O (f q (Subtype.val ∘ a)) = R q (IsLocalRing.residue O ∘ a))
    (base : ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ A → f 0 (Subtype.val ∘ a) ∈ O)
    (fin : ∀ q ≤ p, ((unsignedValue O) ∘ R q '' A).Finite)
    (defEq : ∀ q ≤ p, (univ : Set (Residue O)).Definable L {w : Fin n ⊕ Fin n → Residue O |
      unsignedValue O (R q (w ∘ Sum.inl)) = unsignedValue O (R q (w ∘ Sum.inr))})
    (derivative : ∀ q ≤ p, ∀ i, q i ≠ 0 → ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ A →
      HasOrderDerivativeAt
        (fun y => f (Function.update q i (q i-1)) (Function.update (Subtype.val ∘ a) i y)) (a i : K)
        (f q (Subtype.val ∘ a)))
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L) :
    letI := convexStructure O L
    letI := residueLinearOrder O hO
    letI := residueOrderTopology O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    (∀ D : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L D → IsNowhereDense (frontier D)) →
    (∀ g : K → K, (univ : Set K).DefinableFun (convexLanguage L) (fun a : Fin 1 → K => g (a 0)) →
      ∃ (N : ℕ) (b : Fin N → K → K),
        (∀ j, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b j (a 0))) ∧ ∀ x, ∃ j, b j x = g x) →
    (∀ q ≤ p, (univ : Set K).DefinableFun (convexLanguage L) (f q)) →
    (∀ q ≤ p, ∀ (a : Fin n → O) i l u,
      MapsTo (Function.update (IsLocalRing.residue O ∘ a) i) (Ioo l u) A →
      SmoothSliceChart O hO (Ioo l u)
        (fun y => f q (Subtype.val ∘ Function.update a i y))
        (fun s => R q (Function.update (IsLocalRing.residue O ∘ a) i s))) →
    ∃ W ⊆ A, (univ : Set (Residue O)).Definable L W ∧ IsOpen W ∧
      projectionDimensionWithBot (A \ W) < (n : WithBot ℕ) ∧
      (∀ t, t ∈ W ↔ t ∈ interior A ∧ ∀ q ≤ p,
        t ∈ interior {u | u ∈ A ∧ unsignedValue O (R q t) = unsignedValue O (R q u)}) ∧
      (∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W →
        (∀ q ≤ p, f q (Subtype.val ∘ a) ∈ O) ∧
        ∀ q ≤ p, ∀ i, q i ≠ 0 →
          let j := Function.update q i (q i-1)
          let t := IsLocalRing.residue O ∘ a
          AdjacentComparison O hO (fun y => f j (Subtype.val ∘ Function.update a i y))
            (fun y => f q (Subtype.val ∘ Function.update a i y))
            (fun s => R j (Function.update t i s)) (a i) ∧
          HasOrderDerivativeAt (fun s => rvResidue O (R j (Function.update t i s))) (t i) (rvResidue O (R q t))) ∧
      (∀ t ∈ W, ∀ w, wordIndex w ≤ p →
        rvResidue O (R (wordIndex w) t) = iteratedOrderPartial (fun u => rvResidue O (R 0 u)) w t) ∧
      ((∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W → ∀ q ≤ p, ∀ i, q i ≠ 0 →
        ¬ (f q (Subtype.val ∘ a) = 0 ∨ O.valuation (f q (Subtype.val ∘ a)) <
          O.valuation (f (Function.update q i (q i-1)) (Subtype.val ∘ a)))) →
        ∀ t ∈ W, ∀ c : K, c ≠ 0 → unsignedValue O (R 0 t) = O.valuation c →
        ∀ w, wordIndex w ≤ p → R (wordIndex w) t = rv O c * residueRV O
          (iteratedOrderPartial (fun u => scaledResidue O (R 0 u) c) w t)) := by
  letI := convexStructure O L
  letI := residueLinearOrder O hO
  letI := residueOrderTopology O hO
  intro hFR front branches defF smooth
  have mono (q : Fin n → ℕ) (i : Fin n) : Function.update q i (q i-1) ≤ q := by
    intro j
    by_cases eq : j = i
    · subst j; simp
    · simp [Function.update_of_ne eq]
  have update {B : Type u} (r : O → B) (a : Fin n → O) (i : Fin n) (x : O) :
      r ∘ Function.update a i x = Function.update (r ∘ a) i (r x) := by
    funext j
    by_cases eq : j = i
    · subst j; simp
    · simp [Function.update_of_ne eq]
  have mvt (q : Fin n → ℕ) (hq : q ≤ p) (i : Fin n) (hi : q i ≠ 0) (a : Fin n → O) (l u : Residue O)
      (inside : MapsTo (Function.update (IsLocalRing.residue O ∘ a) i) (Ioo l u) A) :
      PiecewiseSliceMVT O (Ioo l u) (fun y => f (Function.update q i (q i-1))
        (Subtype.val ∘ Function.update a i y)) (fun y => f q (Subtype.val ∘ Function.update a i y)) := by
    let j := Function.update q i (q i-1)
    let up (y : K) := Function.update ((Subtype.val : O → K) ∘ a) i y
    let g (y : K) := f j (up y)
    let d (y : K) := f q (up y)
    have dg : (univ : Set K).DefinableFun (convexLanguage L) (fun a : Fin 1 → K => g (a 0)) :=
      (defF j ((mono q i).trans hq)).comp (definableMap_field_update _ i)
    obtain ⟨N,b,db,cover⟩ := branches g dg
    have h (y : O) (hy : IsLocalRing.residue O y ∈ Ioo l u) : HasOrderDerivativeAt g y (d y) := by
      have label : IsLocalRing.residue O ∘ Function.update a i y ∈ A := by
        rw [update (IsLocalRing.residue O) a i y]
        exact inside hy
      have dv := derivative q hq i hi (Function.update a i y) label
      rw [update (Subtype.val : O → K) a i y] at dv
      have eq (z : K) : Function.update (up y) i z = up z := by
        funext j
        by_cases hj : j = i
        · subst j; simp [up]
        · simp [up,Function.update_of_ne hj]
      change HasOrderDerivativeAt (fun z => f j (Function.update (up y) i z))
        ((Function.update a i y i : O) : K) (d y) at dv
      simpa only [eq,Function.update_self] using dv
    have eqg : (fun y : O => f j (Subtype.val ∘ Function.update a i y)) = fun y : O => g y := by
      funext y
      rw [update (Subtype.val : O → K) a i y]
    have eqd : (fun y : O => f q (Subtype.val ∘ Function.update a i y)) = fun y : O => d y := by
      funext y
      rw [update (Subtype.val : O → K) a i y]
    rw [eqg,eqd]
    exact piecewise_slice_meanValue_of_pure_branches O hO weak pure g d b db cover dg l u h
  obtain ⟨W,sub,dW,_,op,dim,exactW,values,good⟩ := contracted_jets_on_open_value_locus O hO F p A
    (fun q a => f q (Subtype.val ∘ a)) R dA contract base fin defEq hFR front mvt smooth
  refine ⟨W,sub,dW,op,dim,exactW,good,?_,?_⟩
  · have step (q : Fin n → ℕ) (hq : q ≤ p) (i : Fin n) (hi : q i ≠ 0) (t) (ht : t ∈ W) :
        HasOrderDerivativeAt (fun s => rvResidue O (R (Function.update q i (q i-1)) (Function.update t i s)))
          (t i) (rvResidue O (R q t)) := by
      choose a ha using fun j => IsLocalRing.residue_surjective (t j)
      have eq : IsLocalRing.residue O ∘ a = t := funext ha
      rw [←eq]
      exact ((good a (eq ▸ ht)).2 q hq i hi).2
    intro t ht w hw
    letI := residue_isOrderedRing O hO
    letI : OrderTopology (Residue O) := ⟨rfl⟩
    exact (iterated_of_adjacent op (fun q t => rvResidue O (R q t)) step w hw ht).symm
  · intro never t ht c cn hc
    letI : Fact (IsOrderConvex O) := ⟨hO⟩
    exact iterated_leading_terms_of_adjacent O p sub op (fun q a => f q (Subtype.val ∘ a)) R
      contract values (fun a ha q hq i hi => ((good a ha).2 q hq i hi).1) never t ht c cn hc

end GeneralizedEuler.Section3
