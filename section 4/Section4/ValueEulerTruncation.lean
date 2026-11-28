module

public import Section4.ClosedValueEuler
public import Section4.SemilinearBoxDecomposition
public import Mathlib.Order.Filter.Finite
import all Section4.LinearSignTransfer

/-! Two cofinal truncations by bounded closed polyhedra give the same
eventual geometric Euler characteristic on every semilinear set. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4.Polyhedral

open FirstOrder Set Filter ValueObject
open scoped Filter

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] {J : Language} [J.Structure V]
  (arithmetic : ValueLanguage (J := J) (⊤ : Submodule F V))
  (order : (Set.univ : Set V).Definable J {x : Fin 2 → V | x 0 ≤ x 1})
  (Euler : ClosedIntervalEulerData (V := V) J) {n : ℕ}

local notation "All" => (Set.univ : Set V)

/-- A family of bounded polyhedra eventually contains every point. -/
structure ValueTruncation (F V : Type*) [Field F] [AddCommGroup V] [LinearOrder V] [Module F V] (n : ℕ) where
  region : V → ClosedValueRegion F V n
  bounded : ∀ᶠ b in atTop, ValueTupleBounded (region b).carrier
  exhaustive : ∀ x : Fin n → V, ∀ᶠ b in atTop, x ∈ (region b).carrier

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F V] [NoMinOrder V] [NoMaxOrder V] in
def ValueTruncation.box : ValueTruncation F V n where
  region := ClosedValueRegion.truncation
  bounded := (eventually_ge_atTop 0).mono fun b hb =>
    ⟨b, hb, fun x hx => (ClosedValueRegion.truncation_mem b x).mp hx⟩
  exhaustive x := (eventually_ge_atTop (∑ i, |x i|)).mono fun b hb =>
    (ClosedValueRegion.truncation_mem b x).mpr fun i =>
      (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans hb

variable (A B : ValueTruncation F V n)

/-- The two clipped sets have eventually constant geometric Euler
characteristic and their eventual constants agree. -/
def SameTruncationEuler (D : Set (Fin n → V)) (d : (All).Definable J D) : Prop :=
  ∃ c : ℤ, (∀ᶠ b in atTop, Euler.measure.weight (D ∩ (A.region b).carrier)
      (d.inter ((A.region b).definable arithmetic order)) = c) ∧
    (∀ᶠ b in atTop, Euler.measure.weight (D ∩ (B.region b).carrier)
      (d.inter ((B.region b).definable arithmetic order)) = c)

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
private theorem sameTruncationEuler_congr {D C : Set (Fin n → V)}
    (d : (All).Definable J D) (c : (All).Definable J C) (eq : D = C)
    (hc : SameTruncationEuler arithmetic order Euler A B C c) :
    SameTruncationEuler arithmetic order Euler A B D d := by
  subst C
  exact hc

include arithmetic order in
theorem sameTruncationEuler_closed (P : ClosedValueRegion F V n) :
    SameTruncationEuler arithmetic order Euler A B P.carrier (P.definable arithmetic order) := by
  classical
  have weight (T : ValueTruncation F V n) : ∀ᶠ b in atTop, Euler.measure.weight (P.carrier ∩ (T.region b).carrier)
      ((P.definable arithmetic order).inter ((T.region b).definable arithmetic order)) =
        if P.carrier.Nonempty then 1 else 0 := by
    by_cases h : P.carrier.Nonempty
    · obtain ⟨x,hx⟩ := h
      filter_upwards [T.bounded, T.exhaustive x] with b hb ht
      obtain ⟨Q,eq⟩ := P.exists_intersection (T.region b)
      obtain ⟨c,hc,works⟩ := hb
      have bounded : ValueTupleBounded Q.carrier := ⟨c,hc,fun y hy => works y ((eq ▸ hy).2)⟩
      have point : Q.carrier.Nonempty := ⟨x, by rw [eq]; exact ⟨hx,ht⟩⟩
      have eqWeight := Q.geometric_of_nonempty arithmetic order Euler bounded point
      rw [ite_eq_left ⟨x,hx⟩]
      convert eqWeight using 2
      exact eq.symm
    · apply Eventually.of_forall
      intro b
      rw [ite_eq_right h]
      have eq : P.carrier ∩ (T.region b).carrier = ∅ := by rw [not_nonempty_iff_eq_empty.mp h, empty_inter]
      convert Euler.measure.empty n using 2
  exact ⟨_, weight A, weight B⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
private theorem sameTruncationEuler_diff {D C : Set (Fin n → V)}
    (d : (All).Definable J D) (c : (All).Definable J C) (sub : C ⊆ D)
    (hD : SameTruncationEuler arithmetic order Euler A B D d)
    (hC : SameTruncationEuler arithmetic order Euler A B C c) :
    SameTruncationEuler arithmetic order Euler A B (D \ C) (d.inter c.compl) := by
  obtain ⟨i,ia,ib⟩ := hD
  obtain ⟨j,ja,jb⟩ := hC
  have clipped (T : ValueTruncation F V n) (b : V)
      (hi : Euler.measure.weight (D ∩ (T.region b).carrier) (d.inter ((T.region b).definable arithmetic order)) = i)
      (hj : Euler.measure.weight (C ∩ (T.region b).carrier) (c.inter ((T.region b).definable arithmetic order)) = j) :
      Euler.measure.weight ((D \ C) ∩ (T.region b).carrier)
        ((d.inter c.compl).inter ((T.region b).definable arithmetic order)) = i-j := by
    let Q := (T.region b).carrier
    let dq := (T.region b).definable arithmetic order
    have cut := Euler.measure.cut ((D \ C) ∩ Q) (C ∩ Q) ((d.inter c.compl).inter dq) (c.inter dq)
      (disjoint_left.mpr fun _ hx hy => hx.1.2 hy.1)
    have equal : ((D \ C) ∩ Q) ∪ (C ∩ Q) = D ∩ Q := by
      ext x
      constructor
      · rintro (h|h)
        · exact ⟨h.1.1,h.2⟩
        · exact ⟨sub h.1,h.2⟩
      · intro h
        by_cases mem : x ∈ C
        · exact Or.inr ⟨mem,h.2⟩
        · exact Or.inl ⟨⟨h.1,mem⟩,h.2⟩
    have e : i = Euler.measure.weight _ ((d.inter c.compl).inter dq) + j := by
      rw [← hi,← hj]
      have eqWeight : Euler.measure.weight (D ∩ Q) (d.inter dq) =
          Euler.measure.weight (((D \ C) ∩ Q) ∪ (C ∩ Q)) (((d.inter c.compl).inter dq).union (c.inter dq)) := by
        congr 1
        exact equal.symm
      exact eqWeight.trans cut
    exact eq_sub_of_add_eq (Eq.symm e)
  exact ⟨i-j, (ia.and ja).mono fun b h => clipped A b h.1 h.2, (ib.and jb).mono fun b h => clipped B b h.1 h.2⟩

private def excludedIntersection (P : ClosedValueRegion F V n) (s : List (ClosedValueRegion F V n)) : Set (Fin n → V) :=
  s.foldr (fun Q D => D \ Q.carrier) P.carrier

include arithmetic order in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
private theorem excludedIntersection_definable (P : ClosedValueRegion F V n) (s : List (ClosedValueRegion F V n)) :
    (All).Definable J (excludedIntersection P s) := by
  induction s with
  | nil => exact P.definable arithmetic order
  | cons Q s ih => exact ih.inter (Q.definable arithmetic order).compl

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
private theorem excludedIntersection_inter (P Q R : ClosedValueRegion F V n) (h : R.carrier = P.carrier ∩ Q.carrier)
    (s : List (ClosedValueRegion F V n)) :
    excludedIntersection R s = excludedIntersection P s ∩ Q.carrier := by
  induction s with
  | nil => exact h
  | cons T s ih =>
    change excludedIntersection R s \ T.carrier = (excludedIntersection P s \ T.carrier) ∩ Q.carrier
    rw [ih]
    ext x
    exact ⟨fun ⟨⟨hp,hq⟩,ht⟩ => ⟨⟨hp,ht⟩,hq⟩, fun ⟨⟨hp,ht⟩,hq⟩ => ⟨⟨hp,hq⟩,ht⟩⟩

include arithmetic order in
private theorem sameTruncationEuler_excluded (P : ClosedValueRegion F V n) (s : List (ClosedValueRegion F V n)) :
    SameTruncationEuler arithmetic order Euler A B (excludedIntersection P s)
      (excludedIntersection_definable arithmetic order P s) := by
  induction s generalizing P with
  | nil => exact sameTruncationEuler_closed arithmetic order Euler A B P
  | cons Q s ih =>
    obtain ⟨R,eq⟩ := P.exists_intersection Q
    have er := excludedIntersection_inter P Q R eq s
    have sub : excludedIntersection R s ⊆ excludedIntersection P s := er ▸ Set.inter_subset_left
    have same := sameTruncationEuler_diff arithmetic order Euler A B _ _ sub (ih P) (ih R)
    have eqSet : excludedIntersection P (Q :: s) = excludedIntersection P s \ excludedIntersection R s := by
      rw [er]
      ext x
      change (x ∈ excludedIntersection P s ∧ x ∉ Q.carrier) ↔
        (x ∈ excludedIntersection P s ∧ ¬(x ∈ excludedIntersection P s ∧ x ∈ Q.carrier))
      tauto
    exact sameTruncationEuler_congr arithmetic order Euler A B _ _ eqSet same

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
private theorem excludedIntersection_mem (P : ClosedValueRegion F V n) (s : List (ClosedValueRegion F V n))
    (x : Fin n → V) : x ∈ excludedIntersection P s ↔ x ∈ P.carrier ∧ ∀ Q ∈ s, x ∉ Q.carrier := by
  induction s with
  | nil => simp [excludedIntersection]
  | cons Q s ih =>
    change (x ∈ excludedIntersection P s ∧ x ∉ Q.carrier) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    exact ⟨fun ⟨⟨hp,hs⟩,hq⟩ => ⟨hp,fun R hR => hR.elim (fun eq => eq.symm ▸ hq) (hs R)⟩,
      fun ⟨hp,h⟩ => ⟨⟨hp,fun R hR => h R (Or.inr hR)⟩, h Q (Or.inl rfl)⟩⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [IsOrderedAddMonoid V] [IsStrictOrderedModule F V]
  [NoMinOrder V] [NoMaxOrder V] in
private theorem closed_intersection_of_finset {I : Type*} (P : I → ClosedValueRegion F V n) (s : Finset I) :
    ∃ Q : ClosedValueRegion F V n, ∀ x, x ∈ Q.carrier ↔ ∀ i ∈ s, x ∈ (P i).carrier := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨0,Fin.elim0,Fin.elim0⟩,fun x => ?_⟩
    rw [ClosedValueRegion.mem_carrier]
    simp
  | insert i s notMem ih =>
    obtain ⟨Q,law⟩ := ih
    obtain ⟨R,eq⟩ := (P i).exists_intersection Q
    exact ⟨R,fun x => by rw [eq,mem_inter_iff,law]; simp⟩

attribute [local instance] Classical.propDecidable

include arithmetic order in
private theorem sameTruncationEuler_patterns {I : Type} [Fintype I]
    (P : I → ClosedValueRegion F V n) (D : Set (Fin n → V)) (d : (All).Definable J D)
    (accept : (I → Bool) → Prop) (h : ∀ x, x ∈ D ↔ accept (fun i => decide (x ∈ (P i).carrier))) :
    SameTruncationEuler arithmetic order Euler A B D d := by
  classical
  let K := {b : I → Bool // accept b}
  let piece (b : K) : Set (Fin n → V) := {x | (fun i => decide (x ∈ (P i).carrier)) = b.val}
  have description (b : K) : ∃ Q : ClosedValueRegion F V n, ∃ s, piece b = excludedIntersection Q s := by
    let pos := Finset.univ.filter (fun i => b.val i = true)
    let neg := Finset.univ.filter (fun i => b.val i = false)
    obtain ⟨Q,hQ⟩ := closed_intersection_of_finset P pos
    refine ⟨Q,neg.toList.map P,Set.ext fun x => ?_⟩
    rw [excludedIntersection_mem,hQ]
    change (fun i => decide (x ∈ (P i).carrier)) = b.val ↔ _
    constructor
    · intro e
      refine ⟨fun i hi => of_decide_eq_true ((congrFun e i).trans (Finset.mem_filter.mp hi).2), ?_⟩
      intro R hR
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hR
      exact of_decide_eq_false ((congrFun e i).trans (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2)
    · rintro ⟨posGood,negGood⟩
      funext i
      cases sign : b.val i with
      | true => exact decide_eq_true (posGood i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sign⟩))
      | false => exact decide_eq_false (negGood (P i) (List.mem_map_of_mem
          (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sign⟩))))
  have dp (b : K) : (All).Definable J (piece b) := by
    obtain ⟨Q,s,eq⟩ := description b
    exact eq ▸ excludedIntersection_definable arithmetic order Q s
  have stabilizes (b : K) : SameTruncationEuler arithmetic order Euler A B (piece b) (dp b) := by
    obtain ⟨Q,s,eq⟩ := description b
    exact sameTruncationEuler_congr arithmetic order Euler A B _ _ eq
      (sameTruncationEuler_excluded arithmetic order Euler A B Q s)
  have disj : Pairwise (fun i j => Disjoint (piece i) (piece j)) := fun _ _ ne =>
    disjoint_left.mpr fun _ hi hj => ne (Subtype.ext (hi.symm.trans hj))
  have cover (T : ValueTruncation F V n) (v : V) :
      ⋃ i, piece i ∩ (T.region v).carrier = D ∩ (T.region v).carrier := by
    ext x
    rw [mem_iUnion,mem_inter_iff,h]
    exact ⟨fun ⟨i,hi,hv⟩ => ⟨hi.symm ▸ i.property,hv⟩,fun ⟨hx,hv⟩ => ⟨⟨_,hx⟩,rfl,hv⟩⟩
  choose w hA hB using stabilizes
  have stable (T : ValueTruncation F V n) (ht : ∀ i : K, ∀ᶠ b in atTop,
      Euler.measure.weight (piece i ∩ (T.region b).carrier) ((dp i).inter ((T.region b).definable arithmetic order)) = w i) :
      ∀ᶠ b in atTop, Euler.measure.weight (D ∩ (T.region b).carrier)
        (d.inter ((T.region b).definable arithmetic order)) = ∑ i, w i := by
    have simultaneous : ∀ᶠ b in atTop, ∀ i : K,
        Euler.measure.weight (piece i ∩ (T.region b).carrier) ((dp i).inter ((T.region b).definable arithmetic order)) = w i :=
      Filter.eventually_all.mpr ht
    filter_upwards [simultaneous] with b all
    rw [Euler.measure.partition _ _ (fun i => piece i ∩ (T.region b).carrier)
      (fun i => (dp i).inter ((T.region b).definable arithmetic order))
      (fun i j ne => (disj ne).mono inter_subset_left inter_subset_left) (cover T b)]
    exact Finset.sum_congr rfl fun i _ => all i
  exact ⟨_,stable A hA,stable B hB⟩

include arithmetic order in
theorem sameTruncationEuler_semilinear {G : Submodule F V} {D : Set (Fin n → V)} (d : (All).Definable J D)
    (semi : SemilinearOver G D) : SameTruncationEuler arithmetic order Euler A B D d := by
  classical
  obtain ⟨k,a,b,accept,law⟩ := semi.affine_tests
  let P (i : Fin k) : ClosedValueRegion F V n := ⟨1,fun _ j => -a i j,fun _ => (b i : V)⟩
  apply sameTruncationEuler_patterns arithmetic order Euler A B P D d accept
  intro x
  rw [law]
  apply Iff.of_eq
  apply congrArg accept
  funext i
  apply Bool.decide_congr
  rw [ClosedValueRegion.mem_carrier]
  simp only [P, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, linearTest, neg_smul,
    Finset.sum_neg_distrib, neg_le_iff_add_nonneg, add_comm]

end GeneralizedEuler.Section4.Polyhedral
