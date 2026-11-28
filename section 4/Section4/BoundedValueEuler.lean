module

public import Section4.ValueEulerTruncation
public import Section4.BoundedIntervalScissors
public import Section4.ValueGraphAffinePartition
import all Section4.ValueEulerTruncation
import all Section4.ValueScissors
import all Section4.AffineLifts
import all Section4.BoundedIntervalScissors
import all Section4.ValueGraphAffinePartition

/-! Construct the bounded Euler weights from the ordinary o-minimal
Euler characteristic. Invariance under affine maps follows by comparing
the ordinary box truncation with the pullback of a box truncation. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4.Polyhedral

open FirstOrder Set Filter ValueObject
open scoped Filter

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] {J : Language} [J.Structure V]
  (arith : ValueLanguage (J := J) (⊤ : Submodule F V))
  (order : (Set.univ : Set V).Definable J {x : Fin 2 → V | x 0 ≤ x 1})
  (Euler : ClosedIntervalEulerData (V := V) J)
  {G : Submodule F V}
  (semi : ∀ {n} (D : Set (Fin n → V)), (G : Set V).Definable J D → SemilinearOver G D)

local notation "All" => (Set.univ : Set V)
local notation "box" => ValueTruncation.box (F := F) (V := V)

private def boxWeight {n} (D : Set (Fin n → V)) (d : (G : Set V).Definable J D) (b : V) : ℤ :=
  Euler.measure.weight (D ∩ ((box).region b).carrier)
    ((d.mono (subset_univ _)).inter (((box).region b).definable arith order))

include semi in
private theorem exists_boundedValue {n} (D : Set (Fin n → V)) (d : (G : Set V).Definable J D) :
    ∃ c, ∀ᶠ b in atTop, boxWeight arith order Euler D d b = c := by
  obtain ⟨c,hc,_⟩ := sameTruncationEuler_semilinear arith order Euler box box (d.mono (subset_univ _)) (semi D d)
  exact ⟨c,hc⟩

/-- Eventual ordinary Euler characteristic of the intersection with
the symmetric closed box. -/
def boundedValue {n} (D : Set (Fin n → V)) (d : (G : Set V).Definable J D) : ℤ :=
  (exists_boundedValue arith order Euler @semi D d).choose

private theorem eventually_boundedValue {n} (D : Set (Fin n → V)) (d : (G : Set V).Definable J D) :
    ∀ᶠ b in atTop, boxWeight arith order Euler D d b = boundedValue arith order Euler @semi D d :=
  (exists_boundedValue arith order Euler @semi D d).choose_spec

private theorem boundedValue_eq {n} (D : Set (Fin n → V)) (d : (G : Set V).Definable J D) {c : ℤ}
    (h : ∀ᶠ b in atTop, boxWeight arith order Euler D d b = c) : boundedValue arith order Euler @semi D d = c := by
  obtain ⟨_,hc,hd⟩ := (h.and (eventually_boundedValue arith order Euler @semi D d)).exists
  exact hd.symm.trans hc

theorem boundedValue_empty (n : ℕ) : boundedValue arith order Euler @semi (∅ : Set (Fin n → V)) definable_empty = 0 := by
  apply boundedValue_eq
  apply Eventually.of_forall
  intro b
  unfold boxWeight
  convert Euler.measure.empty n using 2
  exact empty_inter _

theorem boundedValue_one : boundedValue arith order Euler @semi (univ : Set (Fin 0 → V)) definable_univ = 1 := by
  apply boundedValue_eq
  apply Eventually.of_forall
  intro b
  unfold boxWeight
  convert Euler.measure.one using 2
  ext x
  rw [Set.univ_inter]
  change x ∈ (ClosedValueRegion.truncation (F := F) b).carrier ↔ x ∈ (univ : Set (Fin 0 → V))
  simp [ClosedValueRegion.truncation_mem]

theorem boundedValue_cut {n} (D C : Set (Fin n → V)) (d : (G : Set V).Definable J D) (c : (G : Set V).Definable J C)
    (disj : Disjoint D C) : boundedValue arith order Euler @semi (D ∪ C) (d.union c) =
      boundedValue arith order Euler @semi D d + boundedValue arith order Euler @semi C c := by
  apply boundedValue_eq
  filter_upwards [eventually_boundedValue arith order Euler @semi D d, eventually_boundedValue arith order Euler @semi C c]
    with b hd hc
  rw [← hd,← hc]
  let Q := ((box).region b : ClosedValueRegion F V n).carrier
  have df := ((box).region b : ClosedValueRegion F V n).definable arith order
  let da := (d.mono (subset_univ _)).inter df
  let dc := (c.mono (subset_univ _)).inter df
  have law := Euler.measure.cut (D ∩ Q) (C ∩ Q) da dc (disj.mono inter_subset_left inter_subset_left)
  have same : Euler.measure.weight ((D ∪ C) ∩ Q) (((d.union c).mono (subset_univ _)).inter df) =
      Euler.measure.weight ((D ∩ Q) ∪ (C ∩ Q)) (da.union dc) := by
    congr 1
    exact union_inter_distrib_right _ _ _
  exact same.trans law

theorem boundedValue_prod {n m} (D : Set (Fin n → V)) (C : Set (Fin m → V))
    (d : (G : Set V).Definable J D) (c : (G : Set V).Definable J C) :
    boundedValue arith order Euler @semi (cartesian D C) (cartesian_definable d c) =
      boundedValue arith order Euler @semi D d * boundedValue arith order Euler @semi C c := by
  apply boundedValue_eq
  filter_upwards [eventually_boundedValue arith order Euler @semi D d, eventually_boundedValue arith order Euler @semi C c]
    with b hd hc
  rw [← hd,← hc]
  let Q (k : ℕ) := ((box).region b : ClosedValueRegion F V k).carrier
  have cut : cartesian D C ∩ Q (n+m) = cartesian (D ∩ Q n) (C ∩ Q m) := by
    ext x
    change (x ∘ finSumFinEquiv ∘ Sum.inl ∈ D ∧ x ∘ finSumFinEquiv ∘ Sum.inr ∈ C) ∧ x ∈ Q (n+m) ↔
      (x ∘ finSumFinEquiv ∘ Sum.inl ∈ D ∧ x ∘ finSumFinEquiv ∘ Sum.inl ∈ Q n) ∧
        (x ∘ finSumFinEquiv ∘ Sum.inr ∈ C ∧ x ∘ finSumFinEquiv ∘ Sum.inr ∈ Q m)
    have hb : x ∈ Q (n+m) ↔ (x ∘ finSumFinEquiv ∘ Sum.inl ∈ Q n ∧ x ∘ finSumFinEquiv ∘ Sum.inr ∈ Q m) := by
      change x ∈ (ClosedValueRegion.truncation (F := F) b).carrier ↔ _
      rw [ClosedValueRegion.truncation_mem, finSumFinEquiv.surjective.forall (p := fun i => |x i| ≤ b), Sum.forall]
      exact and_congr (ClosedValueRegion.truncation_mem b _).symm (ClosedValueRegion.truncation_mem b _).symm
    rw [hb]
    tauto
  have law := Euler.measure.prod (D ∩ Q n) (C ∩ Q m)
    ((d.mono (subset_univ _)).inter (((box).region b).definable arith order))
    ((c.mono (subset_univ _)).inter (((box).region b).definable arith order))
  unfold boxWeight
  convert law using 2

private def affineBox {n} (M : (Matrix (Fin n) (Fin n) F)ˣ) (u : Fin n → V) : ValueTruncation F V n := by
  let Q (b : V) := ((box).region b).exists_affine_preimage M.val u
  let f := affineLift M u
  have eq (b : V) : (Q b).choose.carrier = f ⁻¹' ((box).region b).carrier := (Q b).choose_spec
  refine ⟨fun b => (Q b).choose, ?_, fun x => ((box).exhaustive (f x)).mono fun b hx => (eq b).symm ▸ hx⟩
  filter_upwards [(box).bounded] with b hb
  rw [eq]
  rw [← Equiv.image_symm_eq_preimage]
  have inv (x : Fin n → V) : f.symm x = actRows M.inv x + (fun i => -actRows M.inv u i) := by
    funext i
    change (∑ j, M.inv i j • (x j - u j)) = (∑ j, M.inv i j • x j) + -(∑ j, M.inv i j • u j)
    rw [Finset.sum_congr rfl (fun j _ => smul_sub (M.inv i j) (x j) (u j)), Finset.sum_sub_distrib, sub_eq_add_neg]
  simp_rw [inv]
  exact hb.image_affine _ _

omit [NoMinOrder V] [NoMaxOrder V] in
private theorem affineBox_carrier {n} (M : (Matrix (Fin n) (Fin n) F)ˣ) (u : Fin n → V) (r : V) :
    ((affineBox M u).region r).carrier = affineLift M u ⁻¹' ((box).region r).carrier := by
  exact (((box).region r).exists_affine_preimage M.val u).choose_spec

/-- Bounded Euler is invariant under an invertible affine map wherever
both the domain and the image are definable over the fixed base. -/
theorem boundedValue_affine {n} (M : (Matrix (Fin n) (Fin n) F)ˣ) (u : Fin n → V)
    (D : Set (Fin n → V)) (d : (G : Set V).Definable J D)
    (c : (G : Set V).Definable J (affineLift M u '' D)) :
    boundedValue arith order Euler @semi D d = boundedValue arith order Euler @semi (affineLift M u '' D) c := by
  let f := affineLift M u
  let T := affineBox M u
  obtain ⟨i,boxStable,pullStable⟩ := sameTruncationEuler_semilinear arith order Euler box T
    (d.mono (subset_univ _)) (semi D d)
  refine (boundedValue_eq arith order Euler @semi D d boxStable).trans
    (boundedValue_eq arith order Euler @semi _ c ?_).symm
  filter_upwards [pullStable] with b hb
  let A := D ∩ (T.region b).carrier
  let C := f '' D ∩ ((box).region b).carrier
  have dd : (All).Definable J A := (d.mono (subset_univ _)).inter ((T.region b).definable arith order)
  have dc : (All).Definable J C := (c.mono (subset_univ _)).inter (((box).region b).definable arith order)
  have eq : f '' A = C := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,ht⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(affineBox_carrier M u b).subset ht⟩
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,(affineBox_carrier M u b).symm ▸ ht⟩,rfl⟩
  let e : A ≃ C := (f.image A).trans (Set.equivOfEq eq)
  have map : (All).DefinableMap J f := fun j => arith.addFun (arith.row (M.val j)) (J.definableFun_const _ (Set.mem_univ _))
  have graph : (All).Definable J {w : Fin n ⊕ Fin n → V | ∃ x : A,
      x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := by
    convert graph_of_map f map A dd using 1
    ext w
    exact ⟨fun ⟨x,hx,he⟩ => ⟨hx ▸ x.property, hx ▸ (show f x.val = _ from he)⟩,
      fun ⟨h,he⟩ => ⟨⟨_,h⟩,rfl,he⟩⟩
  exact (Euler.measure.iso A C dd dc e graph).symm.trans hb

omit [IsOrderedAddMonoid V] [NoMinOrder V] [NoMaxOrder V] in
theorem ordinaryValue_point (p : (All).Definable J ({0} : Set (Fin 1 → V))) :
    Euler.measure.weight _ p = 1 := by
  have eq : ({0} : Set (Fin 1 → V)) = {x | x 0 ∈ Icc (0 : V) 0} := by
    ext x
    simp only [mem_singleton_iff, mem_ofPred_eq, Icc_self]
    exact ⟨fun h => congrFun h 0,fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩
  have h := Euler.interval 0 0 le_rfl (eq ▸ p)
  convert h using 2

theorem boundedValue_point (p : (G : Set V).Definable J ({0} : Set (Fin 1 → V))) :
    boundedValue arith order Euler @semi _ p = 1 := by
  apply boundedValue_eq
  filter_upwards [eventually_ge_atTop (0 : V)] with b hb
  unfold boxWeight
  have sub : ({0} : Set (Fin 1 → V)) ⊆ ((box).region b).carrier := by
    rintro _ rfl
    apply (ClosedValueRegion.truncation_mem b _).mpr
    simpa using hb
  have same : ({0} : Set (Fin 1 → V)) ∩ ((box).region b).carrier = {0} := inter_eq_left.mpr sub
  convert ordinaryValue_point Euler (p.mono (subset_univ _)) using 2

theorem boundedValue_upperRay (r : (G : Set V).Definable J (upperRay (0 : V)))
    (p : (G : Set V).Definable J ({0} : Set (Fin 1 → V))) :
    boundedValue arith order Euler @semi _ r = 0 := by
  apply boundedValue_eq
  filter_upwards [eventually_ge_atTop (0 : V)] with b hb
  let Q := (upperRay (0 : V) ∩ ((box).region b).carrier)
  let point := ({0} : Set (Fin 1 → V))
  have dQ := (r.mono (subset_univ _)).inter (((box).region b).definable arith order)
  have dP := p.mono (subset_univ _)
  have disj : Disjoint Q point := by
    apply disjoint_left.mpr
    rintro _ h rfl
    exact (lt_irrefl (0 : V)) h.1
  have same : Q ∪ point = {x : Fin 1 → V | x 0 ∈ Icc 0 b} := by
    ext x
    have boxLaw : x ∈ ((box).region b).carrier ↔ |x 0| ≤ b := by
      change x ∈ (ClosedValueRegion.truncation (F := F) b).carrier ↔ |x 0| ≤ b
      rw [ClosedValueRegion.truncation_mem]
      exact ⟨fun h => h 0,fun h i => Subsingleton.elim i 0 ▸ h⟩
    have pointLaw : x ∈ point ↔ x 0 = 0 :=
      ⟨fun h => congrFun h 0,fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩
    change ((0 < x 0 ∧ x ∈ ((box).region b).carrier) ∨ x ∈ point) ↔ 0 ≤ x 0 ∧ x 0 ≤ b
    rw [boxLaw,pointLaw]
    constructor
    · rintro (⟨hp,habs⟩|eq)
      · exact ⟨hp.le,(le_abs_self _).trans habs⟩
      · exact eq.symm ▸ ⟨le_rfl,hb⟩
    · rintro ⟨hn,hb'⟩
      rcases eq_or_lt_of_le hn with eq|hp
      · exact Or.inr eq.symm
      · exact Or.inl ⟨hp,by simpa [abs_of_nonneg hn] using hb'⟩
  have whole := Euler.interval 0 b hb (same ▸ dQ.union dP)
  have one : Euler.measure.weight (Q ∪ point) (dQ.union dP) = 1 := by convert whole using 2
  have cut := Euler.measure.cut Q point dQ dP disj
  rw [one,ordinaryValue_point Euler dP] at cut
  change Euler.measure.weight Q dQ = 0
  omega

private theorem boundedValue_partition {I : Type} [Fintype I] {n}
    (D : Set (Fin n → V)) (d : (G : Set V).Definable J D) (C : I → Set (Fin n → V))
    (c : ∀ i, (G : Set V).Definable J (C i)) (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (cover : ⋃ i, C i = D) :
    boundedValue arith order Euler @semi D d = ∑ i, boundedValue arith order Euler @semi (C i) (c i) := by
  apply boundedValue_eq
  have stable : ∀ᶠ b in atTop, ∀ i, boxWeight arith order Euler (C i) (c i) b =
      boundedValue arith order Euler @semi (C i) (c i) :=
    Filter.eventually_all.mpr fun i => eventually_boundedValue arith order Euler @semi (C i) (c i)
  filter_upwards [stable] with b hs
  let Q : Set (Fin n → V) := ((box).region b).carrier
  have cover' : ⋃ i, C i ∩ Q = D ∩ Q := by rw [← cover,Set.iUnion_inter]
  let defQ := ((box).region b : ClosedValueRegion F V n).definable arith order
  have eq := Euler.measure.partition (D ∩ Q) ((d.mono (subset_univ _)).inter defQ)
    (fun i => C i ∩ Q) (fun i => ((c i).mono (subset_univ _)).inter defQ)
    (fun i j ne => (disj ne).mono inter_subset_left inter_subset_left) cover'
  exact eq.trans (Finset.sum_congr rfl fun i _ => hs i)

/-- The bounded weight is invariant under every definable bijection.
The graph partitions supply affine maps over the original base. -/
def boundedPieceMeasure (lang : ValueLanguage (J := J) G)
    (sat : RealizesAffineAvoidance G (fun _ D => (G : Set V).Definable J D)) : PieceMeasure J (G : Set V) ℤ where
  weight := boundedValue arith order Euler @semi
  empty := boundedValue_empty arith order Euler @semi
  one := boundedValue_one arith order Euler @semi
  cut := boundedValue_cut arith order Euler @semi
  prod := boundedValue_prod arith order Euler @semi
  iso {n} D C d c e g := by
    let T := {w : Fin n ⊕ Fin n → V | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}
    have iL : InjOn (fun w => w ∘ Sum.inl) T := by
      rintro x ⟨a,ha,ta⟩ y ⟨b,hb,tb⟩ eq
      have he : a = b := Subtype.ext (ha.trans (eq.trans hb.symm))
      subst b
      funext i
      cases i with
      | inl i => exact congrFun eq i
      | inr i => exact congrFun (ta.symm.trans tb) i
    have iR : InjOn (fun w => w ∘ Sum.inr) T := by
      rintro x ⟨a,ha,ta⟩ y ⟨b,hb,tb⟩ eq
      have he : a = b := e.injective (Subtype.ext (ta.trans (eq.trans tb.symm)))
      subst b
      funext i
      cases i with
      | inl i => exact congrFun (ha.symm.trans hb) i
      | inr i => exact congrFun eq i
    obtain ⟨p⟩ := valueGraph_affinePartition lang @semi sat T g iL iR
    let f i := affineLift (p.matrix i) (Subtype.val ∘ p.intercept i)
    let E i := f i '' p.domain i
    have dE i : (G : Set V).Definable J (E i) := image_of_map (f i)
      (fun j => lang.addFun (lang.row ((p.matrix i).val j)) (J.definableFun_const _ ((p.intercept i j).property))) _ (p.definable i)
    have arrow i x (hx : x ∈ p.domain i) : ∃ a : D, a.val = x ∧ (e a).val = f i x :=
      ((p.graph x _).mpr ⟨i,hx,rfl⟩ : Sum.elim x (f i x) ∈ T)
    have pD : ⋃ i, p.domain i = D := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨a,ha,_⟩ := arrow i x hi
        exact ha ▸ a.property
      · intro hx
        let a : D := ⟨x,hx⟩
        obtain ⟨i,hi,_⟩ := (p.graph x (e a).val).mp ⟨a,rfl,rfl⟩
        exact ⟨i,hi⟩
    have pC : ⋃ i, E i = C := by
      ext y
      rw [mem_iUnion]
      constructor
      · rintro ⟨i,x,hi,rfl⟩
        obtain ⟨a,_,ha⟩ := arrow i x hi
        exact ha ▸ (e a).property
      · intro hy
        let a := e.symm ⟨y,hy⟩
        have eq : (e a).val = y := congrArg Subtype.val (e.apply_symm_apply _)
        obtain ⟨i,hi,ei⟩ := (p.graph a.val y).mp ⟨a,rfl,eq⟩
        exact ⟨i,a.val,hi,ei⟩
    have disj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
      intro i j ne
      apply disjoint_left.mpr
      rintro y ⟨x,hx,ex⟩ ⟨z,hz,ez⟩
      obtain ⟨a,ha,ea⟩ := arrow i x hx
      obtain ⟨b,hb,eb⟩ := arrow j z hz
      have he : a = b := e.injective (Subtype.ext ((ea.trans ex).trans (eb.trans ez).symm))
      have eq : x = z := ha.symm.trans ((congrArg Subtype.val he).trans hb)
      exact disjoint_left.mp (p.disjoint ne) hx (eq.symm ▸ hz)
    rw [boundedValue_partition arith order Euler @semi D d p.domain p.definable p.disjoint pD,
      boundedValue_partition arith order Euler @semi C c E dE disj pC]
    exact Finset.sum_congr rfl fun i _ => boundedValue_affine arith order Euler @semi _ _ _ (p.definable i) (dE i)

end GeneralizedEuler.Section4.Polyhedral
