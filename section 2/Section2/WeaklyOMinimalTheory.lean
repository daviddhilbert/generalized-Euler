module

public import Section2.WeakOminimal
public import Section2.DimensionWithBot
public import Section2.FieldDefinableClosure
public import Section2.SaturatedElementaryExtension
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
public import Mathlib.Data.Finset.Sort

/-! Weakly o-minimal theories in the sense of Macpherson, Marker and
Steinhorn, *Weakly o-minimal structures and real closed fields*, and the
three results of their §4 used for Lemma 2.26, Remark 2.27 and Lemma 4.2.

A definable family whose fibers alternate arbitrarily often contradicts
weak o-minimality in a saturated structure. The resulting alternation
bounds are first-order, so every structure elementarily equivalent to a
saturated weakly o-minimal structure is again weakly o-minimal. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language Set Cardinal

universe z

section Alternation

variable {X : Type*} [LinearOrder X]

/-- Strictly increasing points that lie in `D` exactly at the even
positions. -/
@[expose] def HasAlternation (D : Set X) (N : ℕ) : Prop :=
  ∃ x : Fin N → X, StrictMono x ∧ ∀ i, x i ∈ D ↔ Even i.val

theorem HasAlternation.mono {D : Set X} {N K : ℕ} (h : HasAlternation D N) (hKN : K ≤ N) :
    HasAlternation D K := by
  obtain ⟨x, mono, parity⟩ := h
  exact ⟨x ∘ Fin.castLE hKN, mono.comp (Fin.strictMono_castLE hKN), fun i => parity _⟩

/-- A union of `n` convex sets has no alternation of length `2n+1`. -/
theorem FiniteConvexUnion.exists_not_hasAlternation {D : Set X} (h : FiniteConvexUnion D) :
    ∃ N, ¬ HasAlternation D N := by
  obtain ⟨n, C, conn, rfl⟩ := h
  refine ⟨2 * n + 1, ?_⟩
  rintro ⟨x, mono, parity⟩
  let even (k : Fin (n + 1)) : Fin (2 * n + 1) := ⟨2 * k.val, by omega⟩
  have piece (k : Fin (n + 1)) : ∃ j, x (even k) ∈ C j :=
    mem_iUnion.mp ((parity (even k)).mpr (even_two_mul _))
  choose f hf using piece
  obtain ⟨a, b, hab, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have key (a b : Fin (n + 1)) (lt : a < b) (eq : f a = f b) : False := by
    have lt' : a.val < b.val := lt
    let odd : Fin (2 * n + 1) := ⟨2 * a.val + 1, by omega⟩
    have h1 : x (even a) < x odd := mono (Fin.mk_lt_mk.mpr (by omega))
    have h2 : x odd < x (even b) := mono (Fin.mk_lt_mk.mpr (by omega))
    have hb : x (even b) ∈ C (f a) := by rw [eq]; exact hf b
    have mem : x odd ∈ C (f a) := (conn (f a)).out (hf a) hb ⟨h1.le, h2.le⟩
    have ev := (parity odd).mp (mem_iUnion.mpr ⟨_, mem⟩)
    rw [Nat.even_iff] at ev
    simp only [odd] at ev
    omega
  rcases lt_or_gt_of_ne hab with lt | lt
  · exact key a b lt eq
  · exact key b a lt eq.symm

private theorem alternation_chain {D : Set X} {M : ℕ} (y : Fin (M + 1) → X)
    (z : Fin M → X) (yD : ∀ j, y j ∈ D) (zD : ∀ j, z j ∉ D)
    (left : ∀ j, y j.castSucc < z j) (right : ∀ j, z j < y j.succ) :
    HasAlternation D (2 * M + 1) := by
  classical
  let w : Fin (2 * M + 1) → X := fun k =>
    if h : Even k.val then y ⟨k.val / 2, by omega⟩ else z ⟨k.val / 2, by
      have := k.isLt
      rw [Nat.not_even_iff_odd] at h
      obtain ⟨r, hr⟩ := h
      omega⟩
  have wy (k : Fin (2 * M + 1)) (j : Fin (M + 1)) (hk : k.val = 2 * j.val) : w k = y j := by
    have ev : Even k.val := ⟨j.val, by omega⟩
    simp only [w, dif_pos ev]
    congr 1
    ext
    simp only
    omega
  have wz (k : Fin (2 * M + 1)) (j : Fin M) (hk : k.val = 2 * j.val + 1) : w k = z j := by
    have od : ¬ Even k.val := by rw [Nat.not_even_iff_odd]; exact ⟨j.val, hk⟩
    simp only [w, dif_neg od]
    congr 1
    ext
    simp only
    omega
  refine ⟨w, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro k
    have hk := k.isLt
    rcases Nat.even_or_odd k.val with ⟨r, hr⟩ | ⟨r, hr⟩
    · let j : Fin M := ⟨r, by omega⟩
      rw [wy k.castSucc j.castSucc (by simp [j]; omega), wz k.succ j (by simp [j]; omega)]
      exact left j
    · let j : Fin M := ⟨r, by omega⟩
      rw [wz k.castSucc j (by simp [j]; omega), wy k.succ j.succ (by simp [j]; omega)]
      exact right j
  · intro k
    by_cases hk : Even k.val
    · simp only [w, dif_pos hk]
      exact iff_of_true (yD _) hk
    · simp only [w, dif_neg hk]
      exact iff_of_false (zD _) hk

/-- Bounded alternation leaves finitely many order-connected components. -/
theorem finiteConvexUnion_of_not_hasAlternation {D : Set X} {N : ℕ}
    (h : ¬ HasAlternation D N) : FiniteConvexUnion D := by
  classical
  let comps := ordConnectedComponent D '' D
  have finite : comps.Finite := by
    by_contra inf
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
      rcases N with _ | M
      · exact absurd ⟨Fin.elim0, fun a => a.elim0, fun i => i.elim0⟩ h
      · exact ⟨M, rfl⟩
    obtain ⟨t, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf (M + 1)
    have rep (c : t) : ∃ y ∈ D, ordConnectedComponent D y = c.val := sub c.property
    choose r hrD hr using rep
    have inj : Function.Injective r := fun c c' e =>
      Subtype.ext ((hr c).symm.trans (e ▸ hr c'))
    let R := Finset.univ.image r
    have Rcard : R.card = M + 1 := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe, card]
    let y := R.orderEmbOfFin Rcard
    have yRep (j : Fin (M + 1)) : ∃ c, r c = y j := by
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (R.orderEmbOfFin_mem Rcard j)
      exact ⟨c, hc⟩
    have yD (j : Fin (M + 1)) : y j ∈ D := by
      obtain ⟨c, hc⟩ := yRep j
      exact hc ▸ hrD c
    have distinct (i j : Fin (M + 1)) (hij : i ≠ j) :
        ordConnectedComponent D (y i) ≠ ordConnectedComponent D (y j) := by
      obtain ⟨c, hc⟩ := yRep i
      obtain ⟨c', hc'⟩ := yRep j
      intro e
      apply hij
      apply y.injective
      rw [← hc, ← hc']
      congr 1
      apply Subtype.ext
      rw [← hr c, ← hr c', hc, hc', e]
    have gap (j : Fin M) : ∃ z, y j.castSucc < z ∧ z < y j.succ ∧ z ∉ D := by
      by_contra no
      simp only [not_exists, not_and, not_not] at no
      apply distinct j.castSucc j.succ (Fin.castSucc_lt_succ (i := j)).ne
      apply ordConnectedComponent_eq
      have lt : y j.castSucc < y j.succ := y.strictMono (Fin.castSucc_lt_succ (i := j))
      rw [uIcc_of_le lt.le]
      intro w hw
      rcases eq_or_lt_of_le hw.1 with e | h1
      · exact e ▸ yD _
      rcases eq_or_lt_of_le hw.2 with e | h2
      · exact e.symm ▸ yD _
      exact no w h1 h2
    choose z hz1 hz2 hzD using gap
    exact h ((alternation_chain y z yD hzD hz1 hz2).mono (by omega))
  have : Finite comps := finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin comps
  refine ⟨n, fun i => (e.symm i).val, fun i => ?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := (e.symm i).property
    show (e.symm i).val.OrdConnected
    rw [← hx]
    infer_instance
  · ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨e ⟨_, x, hx, rfl⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact self_mem_ordConnectedComponent.mpr hx
    · rintro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨y, -, hy⟩ := (e.symm i).property
      rw [← hy] at hi
      exact ordConnectedComponent_subset hi

end Alternation

section Structures

variable (L' : Language) (M : Type*) [L'.Structure M]

/-- Weak o-minimality of a linearly ordered structure: every subset of `M`
definable with parameters is a finite union of convex sets. -/
@[expose] def IsWeaklyOMinimalStructure [LinearOrder M] : Prop :=
  ∀ D : Set M, (Set.univ : Set M).Definable₁ L' D → FiniteConvexUnion D

/-- Independence of a set over `P` for definable closure. -/
@[expose] def DclIndependentOver (P C : Set M) : Prop :=
  ∀ c ∈ C, ¬ (P ∪ (C \ {c})).Definable₁ L' {c}

end Structures

/-- The order is defined by the parameter-free formula `le`, and every
structure elementarily equivalent to `M`, ordered by `le`, is weakly
o-minimal. This is weak o-minimality of the complete theory of `M`. -/
@[expose] def HasWeaklyOMinimalTheory (L' : Language) {M : Type z} [L'.Structure M] [LinearOrder M]
    (le : L'.Formula (Fin 2)) : Prop :=
  (∀ x y : M, x ≤ y ↔ le.Realize ![x, y]) ∧
  ∀ (N : Type z) [L'.Structure N] [LinearOrder N],
    (∀ x y : N, x ≤ y ↔ le.Realize ![x, y]) → M ≅[L'] N → IsWeaklyOMinimalStructure L' N

section Formulas

variable {L' : Language} {M : Type*} [L'.Structure M] [LinearOrder M]

/-- The strict order between two variables, from a formula defining `≤`. -/
def strictOrderFormula (le : L'.Formula (Fin 2)) {α : Type*} (a b : α) : L'.Formula α :=
  le.relabel ![a, b] ⊓ ∼(le.relabel ![b, a])

theorem realize_strictOrderFormula {le : L'.Formula (Fin 2)}
    (hle : ∀ x y : M, x ≤ y ↔ le.Realize ![x, y]) {α : Type*} (a b : α) (v : α → M) :
    (strictOrderFormula le a b).Realize v ↔ v a < v b := by
  have e (c d : α) : v ∘ ![c, d] = ![v c, v d] := by
    funext i
    fin_cases i <;> rfl
  simp only [strictOrderFormula, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
    e, ← hle, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The unary fiber of a formula at a parameter tuple. -/
@[expose] def formulaFiber {β : Type*} (φ : L'.Formula (Fin 1 ⊕ β)) (b : β → M) : Set M :=
  {y | φ.Realize (Sum.elim (fun _ => y) b)}

theorem formulaFiber_definable {β : Type*} (φ : L'.Formula (Fin 1 ⊕ β)) (b : β → M) :
    (univ : Set M).Definable₁ L' (formulaFiber φ b) := by
  refine Set.definable_iff_exists_formula_sum.mpr
    ⟨φ.relabel (Sum.elim Sum.inr (fun i => Sum.inl ⟨b i, mem_univ _⟩)), ?_⟩
  ext x
  simp only [formulaFiber, mem_ofPred_eq, Formula.realize_relabel]
  apply Eq.to_iff
  congr 1
  funext i
  rcases i with i | i
  · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    exact congrArg x (Subsingleton.elim _ _)
  · rfl

private theorem comp_point {β : Type*} {N : ℕ} (b : β → M) (x : Fin N → M) (i : Fin N) :
    Sum.elim b x ∘ (Sum.elim (fun _ : Fin 1 => (Sum.inr i : β ⊕ Fin N)) Sum.inl) =
      Sum.elim (fun _ => x i) b := by
  funext j
  rcases j with j | j <;> rfl

/-- The formula asserting an alternation of length `N` of the fiber. -/
def alternationFormula (le : L'.Formula (Fin 2)) {β : Type*} (φ : L'.Formula (Fin 1 ⊕ β))
    (N : ℕ) : L'.Formula β :=
  Formula.iExs (Fin N)
    ((Formula.iInf fun p : {p : Fin N × Fin N // p.1 < p.2} =>
        strictOrderFormula le (Sum.inr p.val.1) (Sum.inr p.val.2)) ⊓
      ((Formula.iInf fun i : {i : Fin N // Even i.val} =>
          φ.relabel (Sum.elim (fun _ => Sum.inr i.val) Sum.inl)) ⊓
        Formula.iInf fun i : {i : Fin N // ¬ Even i.val} =>
          ∼(φ.relabel (Sum.elim (fun _ => Sum.inr i.val) Sum.inl))))

theorem realize_alternationFormula {le : L'.Formula (Fin 2)}
    (hle : ∀ x y : M, x ≤ y ↔ le.Realize ![x, y]) {β : Type*} (φ : L'.Formula (Fin 1 ⊕ β))
    (N : ℕ) (b : β → M) :
    (alternationFormula le φ N).Realize b ↔ HasAlternation (formulaFiber φ b) N := by
  simp only [alternationFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    realize_strictOrderFormula hle, Formula.realize_relabel, Formula.realize_not, comp_point]
  constructor
  · rintro ⟨x, mono, ev, od⟩
    refine ⟨x, fun i j hij => mono ⟨(i, j), hij⟩, fun i => ?_⟩
    by_cases hi : Even i.val
    · exact iff_of_true (ev ⟨i, hi⟩) hi
    · exact iff_of_false (od ⟨i, hi⟩) hi
  · rintro ⟨x, mono, parity⟩
    exact ⟨x, fun p => mono p.property, fun i => (parity i.val).mpr i.property,
      fun i h => i.property ((parity i.val).mp h)⟩

/-- The sentence asserting that no fiber alternates `N` times. -/
def alternationBoundSentence (le : L'.Formula (Fin 2)) {m : ℕ} (φ : L'.Formula (Fin 1 ⊕ Fin m))
    (N : ℕ) : L'.Sentence :=
  Formula.iAlls (Fin m) (Formula.relabel (Sum.inr : Fin m → Empty ⊕ Fin m)
    (∼(alternationFormula le φ N)))

theorem realize_alternationBoundSentence {le : L'.Formula (Fin 2)}
    (hle : ∀ x y : M, x ≤ y ↔ le.Realize ![x, y]) {m : ℕ} (φ : L'.Formula (Fin 1 ⊕ Fin m))
    (N : ℕ) : M ⊨ alternationBoundSentence le φ N ↔
      ∀ b : Fin m → M, ¬ HasAlternation (formulaFiber φ b) N := by
  rw [Sentence.Realize, alternationBoundSentence, Formula.realize_iAlls]
  refine forall_congr' fun b => ?_
  rw [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_not,
    realize_alternationFormula hle]

/-- First-order alternation bounds give weak o-minimality of every
structure elementarily equivalent to `M`. -/
theorem isWeaklyOMinimalStructure_of_alternation_bounds {N : Type*} [L'.Structure N]
    [LinearOrder N] {le : L'.Formula (Fin 2)} (hM : ∀ x y : M, x ≤ y ↔ le.Realize ![x, y])
    (hN : ∀ x y : N, x ≤ y ↔ le.Realize ![x, y])
    (bound : ∀ {m : ℕ} (φ : L'.Formula (Fin 1 ⊕ Fin m)),
      ∃ K, ∀ b : Fin m → M, ¬ HasAlternation (formulaFiber φ b) K)
    (equiv : M ≅[L'] N) : IsWeaklyOMinimalStructure L' N := by
  classical
  intro D hD
  obtain ⟨A0, -, hA0⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hA0
  let e := Fintype.equivFin (A0 : Set N)
  let φ : L'.Formula (Fin 1 ⊕ Fin (Fintype.card (A0 : Set N))) :=
    ψ.relabel (Sum.elim (Sum.inr ∘ e) Sum.inl)
  let b : Fin (Fintype.card (A0 : Set N)) → N := Subtype.val ∘ e.symm
  have hD' : D = formulaFiber φ b := by
    ext y
    have h := congrArg (fun S : Set (Fin 1 → N) => (fun _ => y) ∈ S) hψ
    simp only [mem_ofPred_eq, eq_iff_iff] at h
    rw [h, formulaFiber, mem_ofPred_eq, Formula.realize_relabel]
    apply Eq.to_iff
    congr 1
    funext i
    rcases i with i | i
    · simp [b]
    · rfl
  obtain ⟨K, hK⟩ := bound φ
  have hσ : M ⊨ alternationBoundSentence le φ K := (realize_alternationBoundSentence hM φ K).mpr hK
  have hσN : N ⊨ alternationBoundSentence le φ K := (elementarilyEquivalent_iff.mp equiv _).mp hσ
  rw [hD']
  exact finiteConvexUnion_of_not_hasAlternation ((realize_alternationBoundSentence hN φ K).mp hσN b)

end Formulas

section Saturation

universe u

variable {L' : Language.{u, u}} {M : Type u} [L'.Structure M] [LinearOrder M]

/-- In a saturated weakly o-minimal structure each formula has a uniform
alternation bound on its fibers. -/
theorem exists_alternation_bound_of_isSat (weak : IsWeaklyOMinimalStructure L' M)
    {le : L'.Formula (Fin 2)} (hM : ∀ x y : M, x ≤ y ↔ le.Realize ![x, y])
    {κ : Cardinal.{u}} (sat : SaturatedExtension.IsSat (L := L') M κ) (hκ : 0 < κ)
    {m : ℕ} (φ : L'.Formula (Fin 1 ⊕ Fin m)) :
    ∃ K, ∀ b : Fin m → M, ¬ HasAlternation (formulaFiber φ b) K := by
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  let code (K : ℕ) : L'.BoundedFormula PEmpty m :=
    BoundedFormula.relabel (Sum.inr : Fin m → PEmpty ⊕ Fin m) (alternationFormula le φ K)
  have eval (K : ℕ) (xs : Fin m → M) :
      (code K).Realize (PEmpty.elim : PEmpty → M) xs ↔ (alternationFormula le φ K).Realize xs := by
    simp only [code, BoundedFormula.realize_relabel]
    rw [Formula.Realize]
    have h1 : (Sum.elim (PEmpty.elim : PEmpty → M) (xs ∘ Fin.castAdd 0) ∘ Sum.inr) = xs := by
      funext i
      rfl
    have h2 : (xs ∘ Fin.natAdd m) = (default : Fin 0 → M) := funext fun i => i.elim0
    rw [h1, h2]
  have finsat : SaturatedExtension.FinSat (PEmpty.elim : PEmpty → M) (Set.range code) := by
    intro l hl
    have big : ∃ B, ∀ ψ ∈ l, ∃ K ≤ B, ψ = code K := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons ψ l ih =>
        obtain ⟨B, hB⟩ := ih (fun ψ' h => hl ψ' (List.mem_cons_of_mem _ h))
        obtain ⟨K, hK⟩ := hl ψ List.mem_cons_self
        refine ⟨max B K, fun ψ' h => ?_⟩
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨K, le_max_right _ _, hK.symm⟩
        · obtain ⟨K', hK', e⟩ := hB ψ' h
          exact ⟨K', hK'.trans (le_max_left _ _), e⟩
    obtain ⟨B, hB⟩ := big
    obtain ⟨b, hb⟩ := hcon B
    refine ⟨b, fun ψ hψ => ?_⟩
    obtain ⟨K, hK, rfl⟩ := hB ψ hψ
    exact (eval K b).mpr ((realize_alternationFormula hM φ K b).mpr (hb.mono hK))
  have small : #PEmpty.{u + 1} < κ := by simpa using hκ
  obtain ⟨b, hb⟩ := sat PEmpty PEmpty.elim small (Set.range code) finsat
  have all (K : ℕ) : HasAlternation (formulaFiber φ b) K :=
    (realize_alternationFormula hM φ K b).mp ((eval K b).mp (hb _ ⟨K, rfl⟩))
  obtain ⟨K, hK⟩ := (weak _ (formulaFiber_definable φ b)).exists_not_hasAlternation
  exact hK (all K)

/-- A saturated weakly o-minimal structure whose order is parameter-free
definable has a weakly o-minimal theory. -/
theorem hasWeaklyOMinimalTheory_of_isSat (weak : IsWeaklyOMinimalStructure L' M)
    {le : L'.Formula (Fin 2)} (hM : ∀ x y : M, x ≤ y ↔ le.Realize ![x, y])
    {κ : Cardinal.{u}} (sat : SaturatedExtension.IsSat (L := L') M κ) (hκ : 0 < κ) :
    HasWeaklyOMinimalTheory L' (M := M) le :=
  ⟨hM, fun _ _ _ hN equiv => isWeaklyOMinimalStructure_of_alternation_bounds hM hN
    (fun φ => exists_alternation_bound_of_isSat weak hM sat hκ φ) equiv⟩

end Saturation

section Literature

/-- Macpherson–Marker–Steinhorn, Corollary 4.4: in a densely ordered
structure without endpoints with weakly o-minimal theory, the topological dimension of a
union of two definable sets is the larger of their dimensions. The
dimension of a set is the largest `k` such that some coordinate
projection to `M^k` has interior in the order topology, and the empty set
has dimension `-∞`. Exchange for definable closure is assumed in addition. The order must be
dense without endpoints: in a discrete order every nonempty
set has full dimension, and `not_MMSBijectionDimension_of_discrete` shows that the bijection
statement below then fails. -/
@[expose] def MMSFiniteUnionDimension : Prop :=
  ∀ (L' : Language.{z, z}) (M : Type z) [L'.Structure M] [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] (le : L'.Formula (Fin 2)),
    HasWeaklyOMinimalTheory L' (M := M) le → HasDefinableClosureExchange L' M →
    ∀ {n : ℕ} (X Y : Set (Fin n → M)), (univ : Set M).Definable L' X →
      (univ : Set M).Definable L' Y →
      projectionDimensionWithBot (X ∪ Y) =
        max (projectionDimensionWithBot X) (projectionDimensionWithBot Y)

/-- Macpherson–Marker–Steinhorn, Theorem 4.7: under the same hypotheses,
topological dimension is invariant under definable bijections. -/
@[expose] def MMSBijectionDimension : Prop :=
  ∀ (L' : Language.{z, z}) (M : Type z) [L'.Structure M] [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] (le : L'.Formula (Fin 2)),
    HasWeaklyOMinimalTheory L' (M := M) le → HasDefinableClosureExchange L' M →
    ∀ {m n : ℕ} (X : Set (Fin m → M)) (Y : Set (Fin n → M)) (f : X ≃ Y),
      (univ : Set M).Definable L' X → (univ : Set M).Definable L' Y →
      (univ : Set M).Definable L'
        {v : Fin m ⊕ Fin n → M | ∃ x : X, x.val = v ∘ Sum.inl ∧ (f x).val = v ∘ Sum.inr} →
      projectionDimensionWithBot X = projectionDimensionWithBot Y

/-- The rank half of Macpherson–Marker–Steinhorn, Theorem 4.12: under the
same hypotheses, in a structure saturated over the parameters `P`, a
tuple in a `P`-definable set has definable-closure rank over `P` at most
the topological dimension of the set. The rank is the size of a subset
of the coordinates that is independent over `P`. -/
@[expose] def MMSRankDimension : Prop :=
  ∀ (L' : Language.{z, z}) (M : Type z) [L'.Structure M] [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] (le : L'.Formula (Fin 2)),
    HasWeaklyOMinimalTheory L' (M := M) le → HasDefinableClosureExchange L' M →
    ∀ (κ : Cardinal.{z}), SaturatedExtension.IsSat (L := L') M κ →
    ∀ (P : Set M), #P < κ → ∀ {n : ℕ} (X : Set (Fin n → M)), P.Definable L' X →
      ∀ x ∈ X, ∀ C ⊆ Set.range x, DclIndependentOver L' M P C → C.ncard ≤ projectionDimension X

/-- Without density the bijection statement fails: a one-point order satisfies every premise
of `MMSBijectionDimension` except density and the absence of endpoints, and the unique bijection
from `M¹` onto `M²` relates sets of dimensions 1 and 2. Up to v1.0.3 the statement had no density
premise and was therefore false. -/
theorem not_MMSBijectionDimension_of_discrete :
    ¬ ∀ (L' : Language.{z, z}) (M : Type z) [L'.Structure M] [LinearOrder M] [TopologicalSpace M]
      [OrderTopology M] (le : L'.Formula (Fin 2)),
      HasWeaklyOMinimalTheory L' (M := M) le → HasDefinableClosureExchange L' M →
      ∀ {m n : ℕ} (X : Set (Fin m → M)) (Y : Set (Fin n → M)) (f : X ≃ Y),
        (univ : Set M).Definable L' X → (univ : Set M).Definable L' Y →
        (univ : Set M).Definable L'
          {v : Fin m ⊕ Fin n → M | ∃ x : X, x.val = v ∘ Sum.inl ∧ (f x).val = v ∘ Sum.inr} →
        projectionDimensionWithBot X = projectionDimensionWithBot Y := by
  intro h
  let E0 : Language.{z, z} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩
  letI : E0.Structure PUnit.{z+1} := ⟨fun f => PEmpty.elim f, fun r => PEmpty.elim r⟩
  letI : TopologicalSpace PUnit.{z+1} := Preorder.topology _
  haveI : OrderTopology PUnit.{z+1} := ⟨rfl⟩
  have hW : HasWeaklyOMinimalTheory E0 (M := PUnit.{z+1}) ⊤ := by
    refine ⟨fun x y => by simp, ?_⟩
    intro N _ _ hN _ D _
    have sub : ∀ a b : N, a = b := fun a b =>
      le_antisymm ((hN a b).2 (by simp)) ((hN b a).2 (by simp))
    refine ⟨1, fun _ => D, fun _ => ⟨fun a _ b _ t _ => ?_⟩, (Set.iUnion_const D).symm⟩
    rwa [sub t a]
  have hX : HasDefinableClosureExchange E0 PUnit.{z+1} := by
    intro A r q hq _
    exact absurd (by
      have : {x : Fin 1 → PUnit.{z+1} | x 0 ∈ ({q} : Set PUnit)} = Set.univ := by
        ext x; simp
      unfold Set.Definable₁; rw [this]; exact Set.definable_univ) hq
  let X : Set (Fin 1 → PUnit.{z+1}) := Set.univ
  let Y : Set (Fin 2 → PUnit.{z+1}) := Set.univ
  let f : X ≃ Y := ⟨fun _ => ⟨fun _ => PUnit.unit, trivial⟩, fun _ => ⟨fun _ => PUnit.unit, trivial⟩,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  have key := h E0 PUnit.{z+1} ⊤ hW hX X Y f Set.definable_univ Set.definable_univ
    (by
      have : {v : Fin 1 ⊕ Fin 2 → PUnit.{z+1} |
          ∃ x : X, x.val = v ∘ Sum.inl ∧ (f x).val = v ∘ Sum.inr} = Set.univ := by
        ext v; simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨⟨v ∘ Sum.inl, trivial⟩, rfl, Subsingleton.elim _ _⟩
      rw [this]; exact Set.definable_univ)
  have h1 : projectionDimensionWithBot X = ((1 : ℕ) : WithBot ℕ) :=
    projectionDimensionWithBot_eq_coe_iff.mpr (by
      constructor
      · exact ⟨Function.Embedding.refl _, by
          simp only [coordinateProjection, X, image_univ]
          exact ⟨fun _ => PUnit.unit, mem_interior_iff_mem_nhds.mpr
            (Filter.univ_mem' (fun x => ⟨x, Subsingleton.elim _ _⟩))⟩⟩
      · exact projectionDimension_le_iff.mpr (fun m p hm => absurd m.isLt (by omega)))
  have h2 : projectionDimensionWithBot Y = ((2 : ℕ) : WithBot ℕ) :=
    projectionDimensionWithBot_eq_coe_iff.mpr (by
      constructor
      · exact ⟨Function.Embedding.refl _, by
          simp only [coordinateProjection, Y, image_univ]
          exact ⟨fun _ => PUnit.unit, mem_interior_iff_mem_nhds.mpr
            (Filter.univ_mem' (fun x => ⟨x, Subsingleton.elim _ _⟩))⟩⟩
      · exact projectionDimension_le_iff.mpr (fun m p hm => absurd m.isLt (by omega)))
  rw [h1, h2] at key
  exact absurd (WithBot.coe_inj.mp key) (by decide)

end Literature

end GeneralizedEuler.Section2
