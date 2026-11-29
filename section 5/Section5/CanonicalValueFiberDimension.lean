module

public import Section5.CanonicalRVProjectionLaws
public import Section5.CanonicalHollyGeometry
public import Section5.RVCellTransfer
public import Section5.CanonicalPreparation
public import Section2.ValueFiberTopology
public import Section2.RVMonomials
public import Section2.CanonicalImmediateExtension
import all Section5.RVCellTransfer
import all Section5.CanonicalPreparation
import all Section2.ValueFiberTopology
import all Section5.FixedBaseRVFiberDimension

/-! Lemma 2.28 for a canonical model of TCVF, without a chart hypothesis.

For a definable `U ⊆ RVⁿ` with nonzero coordinates and `dim_RV(U) = k`, some
signed-value fiber `U_γ`, `γ ∈ vrv(U)`, again has dimension `k`. The earlier
form `signedValue_fiber_dimension` needs a continuous chart from an open
subset of `RVᵏ` into the set. Here no chart is used.

* `exists_signedValue_fiber_projectionDimension_eq`: the lemma in a canonical
  structure whose RV projection dimension is invariant under definable
  bijections. Multiplying the points of `U` coordinatewise by tuples of
  signed value one is a definable bijection from `U × (K⁺)ⁿ` onto the set of
  pairs `(x, z)` with `x ∈ U` and `vrv(z) = vrv(x)`. The source has dimension
  `k + n`, so some projection of the target to `k + n` coordinates has
  interior. Since `dim_RV(U) = k`, that projection retains every coordinate
  of `z` and `k` coordinates of `x`, and fixing `z` fixes the signed values.
* `canonical_value_fiber_dimension`: the lemma for every set definable over a
  base of a canonical model `d` of TCVF. The invariance holds in a saturated
  canonical elementary extension of `d` by Macpherson–Marker–Steinhorn,
  Theorem 4.7, applied to the RV sort as in Remark 2.27. Interior of a
  coordinate projection is first-order, so the conclusion descends to `d`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder Set

universe u v w

section SignedUnits

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (O : ValuationSubring F)
  (hO : IsOrderConvex O)

set_option linter.style.haveILetI false in
/-- The leading terms of signed value one form an open set. -/
private theorem signedValue_eq_one_isOpen :
    letI := rvOrderTopology O hO
    IsOpen {t : RV0 O | signedValue O hO t = 1} := by
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  have h := signedValue_fiber_isOpen O hO (t := ((1 : RV O) : RV0 O)) WithZero.coe_ne_zero
  convert h using 1
  ext t
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, signedValueLabel, Prod.mk.injEq]
  rw [← map_one (signedValue O hO), signedValue_eq_iff]
  constructor
  · rintro ⟨hv, hs⟩
    exact ⟨decide_eq_decide.mpr hs, hv⟩
  · rintro ⟨hs, hv⟩
    exact ⟨hv, decide_eq_decide.mp hs⟩

private theorem signedValue_ne_zero' {t : RV0 O} (ht : t ≠ 0) : signedValue O hO t ≠ 0 := by
  obtain ⟨x, rfl⟩ := rv_surjective O t
  have hx : x ≠ 0 := fun h => ht (by rw [h, map_zero])
  rw [signedValue_rv_of_ne_zero O hO hx]
  exact WithZero.coe_ne_zero

end SignedUnits

section General

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (O : ValuationSubring F)
  (hO : IsOrderConvex O) {J : Language.{v,w}} [J.Structure F] {E : Type*}
  [J.Structure (Residue O)] {power : E → RV0 O → RV0 O} {n : ℕ}

local notation "M₀" => canonicalStructure (L := J) O hO power

/-- The first `n` coordinates of a `2n`-tuple. -/
private abbrev leftPart {α : Type*} (w : Fin (n + n) → α) : Fin n → α :=
  fun i => w (Fin.castAdd n i)

/-- The last `n` coordinates of a `2n`-tuple. -/
private abbrev rightPart {α : Type*} (w : Fin (n + n) → α) : Fin n → α :=
  fun i => w (Fin.natAdd n i)

/-- Points of `U` followed by tuples of signed value one. -/
private def unitPairs (U : Set (Fin n → RV0 O)) : Set (Fin (n + n) → RV0 O) :=
  {w | leftPart w ∈ U ∧ ∀ i, signedValue O hO (rightPart w i) = 1}

/-- Points of `U` followed by tuples of the same signed value. -/
private def valuePairs (U : Set (Fin n → RV0 O)) : Set (Fin (n + n) → RV0 O) :=
  {w | leftPart w ∈ U ∧
    ∀ i, signedValue O hO (rightPart w i) = signedValue O hO (leftPart w i)}

private theorem leftPart_append {α : Type*} (a b : Fin n → α) : leftPart (Fin.append a b) = a :=
  funext fun i => Fin.append_left a b i

private theorem rightPart_append {α : Type*} (a b : Fin n → α) :
    rightPart (Fin.append a b) = b :=
  funext fun i => Fin.append_right a b i

private theorem append_leftPart_rightPart {α : Type*} (w : Fin (n + n) → α) :
    Fin.append (leftPart w) (rightPart w) = w :=
  Fin.append_castAdd_natAdd

variable {O hO}

/-- Coordinatewise multiplication by the first block, a bijection between
the two sets of pairs when the coordinates of `U` are nonzero. -/
private def pairEquiv {U : Set (Fin n → RV0 O)} (hnz : ∀ x ∈ U, ∀ i, x i ≠ 0) :
    unitPairs O hO U ≃ valuePairs O hO U where
  toFun w := ⟨Fin.append (leftPart w.val) (rightPart w.val * leftPart w.val), by
    refine ⟨by rw [leftPart_append]; exact w.2.1, fun i => ?_⟩
    rw [leftPart_append, rightPart_append, Pi.mul_apply, map_mul, w.2.2 i, one_mul]⟩
  invFun w := ⟨Fin.append (leftPart w.val) (rightPart w.val * (leftPart w.val)⁻¹), by
    refine ⟨by rw [leftPart_append]; exact w.2.1, fun i => ?_⟩
    have hx : leftPart w.val i ≠ 0 := hnz _ w.2.1 i
    rw [rightPart_append, Pi.mul_apply, Pi.inv_apply]
    have hs : signedValue O hO (leftPart w.val i) ≠ 0 := signedValue_ne_zero' O hO hx
    have h1 : signedValue O hO (rightPart w.val i * (leftPart w.val i)⁻¹) *
        signedValue O hO (leftPart w.val i) = 1 * signedValue O hO (leftPart w.val i) := by
      rw [← map_mul, inv_mul_cancel_right₀ (G₀ := RV0 O) hx, w.2.2 i, one_mul]
    exact mul_right_cancel₀ hs h1⟩
  left_inv w := by
    apply Subtype.ext
    change Fin.append (leftPart (Fin.append _ _)) (rightPart (Fin.append _ _) * _) = w.val
    rw [leftPart_append, rightPart_append]
    conv_rhs => rw [← append_leftPart_rightPart w.val]
    congr 1
    funext i
    have hx : leftPart w.val i ≠ 0 := hnz _ w.2.1 i
    exact mul_inv_cancel_right₀ (G₀ := RV0 O) hx _
  right_inv w := by
    apply Subtype.ext
    change Fin.append (leftPart (Fin.append _ _)) (rightPart (Fin.append _ _) * _) = w.val
    rw [leftPart_append, rightPart_append]
    conv_rhs => rw [← append_leftPart_rightPart w.val]
    congr 1
    funext i
    have hx : leftPart w.val i ≠ 0 := hnz _ w.2.1 i
    exact inv_mul_cancel_right₀ (G₀ := RV0 O) hx _

/-- Equality of signed values of two RV coordinates is definable without
parameters. -/
private theorem definable_signedValue_eq {Var : TCsort → Type*}
    (A : ∀ s, Set (CanonicalSort O s))
    (i j : Var .rv) :
    SortedDefinableOver M₀ A {a : ∀ s, Var s → CanonicalSort O s |
      signedValue O hO (a .rv i) = signedValue O hO (a .rv j)} := by
  let W := fun s => (A s : Type _) ⊕ Var s
  let x : SortedTerm J E W .rv := .var (.inr i)
  let y : SortedTerm J E W .rv := .var (.inr j)
  exact ⟨rvSameSignedValueFormula x y, fun a =>
    (realize_rvSameSignedValueFormula (L := J) O hO power x y
      (fun s => Sum.elim Subtype.val (a s))).symm⟩

/-- Signed value one of an RV coordinate is definable without parameters. -/
private theorem definable_signedValue_eq_one {Var : TCsort → Type*}
    (A : ∀ s, Set (CanonicalSort O s))
    (i : Var .rv) :
    SortedDefinableOver M₀ A {a : ∀ s, Var s → CanonicalSort O s |
      signedValue O hO (a .rv i) = 1} := by
  let W := fun s => (A s : Type _) ⊕ Var s
  let x : SortedTerm J E W .rv := .var (.inr i)
  refine ⟨rvSameSignedValueFormula x rvOneTerm, fun a => ?_⟩
  refine Iff.trans ?_ (realize_rvSameSignedValueFormula (L := J) O hO power x
    rvOneTerm (fun s => Sum.elim Subtype.val (a s))).symm
  change _ ↔ signedValue O hO (a .rv i) = signedValue O hO 1
  rw [map_one]
  exact Iff.rfl

variable (power) in
/-- The graph of `pairEquiv` is definable, so the two sets of pairs are
definably equivalent. -/
private theorem pairs_definablyEquivalent {U : Set (Fin n → RV0 O)}
    (hnz : ∀ x ∈ U, ∀ i, x i ≠ 0)
    (hU : SortedDefinableOver M₀ (fun _ => Set.univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ U}) :
    RVDefinablyEquivalent M₀ (fun _ => Set.univ) (unitPairs O hO U) (valuePairs O hO U) := by
  refine ⟨pairEquiv hnz, ?_⟩
  let Var := RVVariables (Fin (n + n) ⊕ Fin (n + n))
  let src (i : Fin (n + n)) : Var .rv := Sum.inl i
  let dst (i : Fin (n + n)) : Var .rv := Sum.inr i
  let f : ∀ s, RVVariables (Fin n) s → Var s
    | .vf => PEmpty.elim
    | .rv => fun i => src (Fin.castAdd n i)
  have h₁ := hU.pullback_relabel f
  have h₂ := SortedDefinableOver.iInter (fun i : Fin n =>
    definable_signedValue_eq_one (J := J) (power := power) (O := O) (hO := hO) (Var := Var)
      (fun _ => Set.univ) (src (Fin.natAdd n i)))
  have h₃ := SortedDefinableOver.iInter (fun i : Fin n =>
    SortedDefinableOver.coordinate_eq (M := M₀) (A := fun _ => Set.univ) (Var := Var) .rv
      (dst (Fin.castAdd n i)) (src (Fin.castAdd n i)))
  have h₄ := SortedDefinableOver.iInter (fun i : Fin n =>
    SortedDefinableOver.coordinate_eq_term (M := M₀) (A := fun _ => Set.univ) (Var := Var) .rv
      (dst (Fin.natAdd n i)) (rvMulTerm (.var (.inr (src (Fin.natAdd n i))))
        (.var (.inr (src (Fin.castAdd n i))))))
  convert ((h₁.inter h₂).inter h₃).inter h₄ using 1
  ext a
  simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, realize_rvMulTerm]
  change (∃ x : unitPairs O hO U, x.val = a .rv ∘ Sum.inl ∧
      Fin.append (leftPart x.val) (rightPart x.val * leftPart x.val) = a .rv ∘ Sum.inr) ↔
    (((fun i => a .rv (src (Fin.castAdd n i))) ∈ U ∧
      ∀ i, signedValue O hO (a .rv (src (Fin.natAdd n i))) = 1) ∧
      ∀ i, a .rv (dst (Fin.castAdd n i)) = a .rv (src (Fin.castAdd n i))) ∧
      ∀ i, a .rv (dst (Fin.natAdd n i)) =
        a .rv (src (Fin.natAdd n i)) * a .rv (src (Fin.castAdd n i))
  constructor
  · rintro ⟨x, hx, hfx⟩
    have hl (i : Fin n) : leftPart x.val i = a .rv (src (Fin.castAdd n i)) := congrFun hx _
    have hr (i : Fin n) : rightPart x.val i = a .rv (src (Fin.natAdd n i)) := congrFun hx _
    refine ⟨⟨⟨?_, fun i => ?_⟩, fun i => ?_⟩, fun i => ?_⟩
    · have h := x.2.1
      rwa [show leftPart x.val = fun i => a .rv (src (Fin.castAdd n i)) from funext hl] at h
    · rw [← hr i]
      exact x.2.2 i
    · have h := congrFun hfx (Fin.castAdd n i)
      rw [Fin.append_left] at h
      exact h.symm.trans (hl i)
    · have h := congrFun hfx (Fin.natAdd n i)
      rw [Fin.append_right, Pi.mul_apply, hl i, hr i] at h
      exact h.symm
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    refine ⟨⟨a .rv ∘ Sum.inl, h₁, h₂⟩, rfl, ?_⟩
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact (h₃ i).symm
    · rw [Fin.append_right]
      exact (h₄ i).symm

omit [LinearOrder F] [IsStrictOrderedRing F] [J.Structure F] [J.Structure (Residue O)] in
/-- Selected coordinates of the first block followed by the whole second block. -/
private def blockEmbedding {k : ℕ} (q : Fin k ↪ Fin n) : Fin (k + n) ↪ Fin (n + n) :=
  ⟨Fin.addCases (fun i => Fin.castAdd n (q i)) (fun j => Fin.natAdd n j), by
    intro a b hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, Fin.ext_iff, Fin.val_castAdd] at hab ⊢
        exact congrArg Fin.val (q.injective (Fin.ext hab))
      | right b =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd] at hab
        have := (q a).isLt
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd] at hab
        have := (q b).isLt
        omega
      | right b =>
        simp only [Fin.addCases_right, Fin.ext_iff, Fin.val_natAdd] at hab ⊢
        omega⟩

set_option linter.style.haveILetI false in
/-- A set with an interior projection of arity `k`, paired with tuples of
signed value one, has an interior projection of arity `k + n`. -/
private theorem unitPairs_hasInteriorProjection {U : Set (Fin n → RV0 O)} {k : ℕ}
    (h : letI := rvOrderTopology O hO; HasInteriorProjection (k := k) U) :
    letI := rvOrderTopology O hO
    HasInteriorProjection (k := k + n) (unitPairs O hO U) := by
  letI := rvOrderTopology O hO
  obtain ⟨q, y₀, hy₀⟩ := h
  refine ⟨blockEmbedding q, ?_⟩
  let N : Set (Fin (k + n) → RV0 O) :=
    (fun v i => v (Fin.castAdd n i)) ⁻¹' interior (coordinateProjection q '' U) ∩
      ⋂ j : Fin n, (fun v => v (Fin.natAdd k j)) ⁻¹' {t | signedValue O hO t = 1}
  have hN : IsOpen N := by
    refine (isOpen_interior.preimage (continuous_pi fun i => continuous_apply _)).inter
      (isOpen_iInter_of_finite fun j => (signedValue_eq_one_isOpen O hO).preimage
        (continuous_apply _))
  have hv₀ : Fin.append y₀ (fun _ => (1 : RV0 O)) ∈ N := by
    refine ⟨?_, mem_iInter.mpr fun j => ?_⟩
    · change (fun i => Fin.append y₀ (fun _ => (1 : RV0 O)) (Fin.castAdd n i)) ∈
        interior (coordinateProjection q '' U)
      simpa only [Fin.append_left] using hy₀
    · change signedValue O hO (Fin.append y₀ (fun _ => (1 : RV0 O)) (Fin.natAdd k j)) = 1
      rw [Fin.append_right, map_one]
  refine ⟨_, interior_maximal ?_ hN hv₀⟩
  intro v hv
  obtain ⟨hv₁, hv₂⟩ := hv
  obtain ⟨x, hx, hxq⟩ := interior_subset hv₁
  refine ⟨Fin.append x (fun j => v (Fin.natAdd k j)), ⟨?_, fun j => ?_⟩, ?_⟩
  · rw [leftPart_append]
    exact hx
  · rw [rightPart_append]
    exact mem_iInter.mp hv₂ j
  · funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · have e : blockEmbedding q (Fin.castAdd n a) = Fin.castAdd n (q a) :=
        Fin.addCases_left (motive := fun _ => Fin (n + n)) (left := fun i => Fin.castAdd n (q i))
          (right := fun j => Fin.natAdd n j) a
      rw [coordinateProjection, Function.comp_apply, e, Fin.append_left]
      exact congrFun hxq a
    · have e : blockEmbedding q (Fin.natAdd k b) = Fin.natAdd n b :=
        Fin.addCases_right (motive := fun _ => Fin (n + n)) (left := fun i => Fin.castAdd n (q i))
          (right := fun j => Fin.natAdd n j) b
      rw [coordinateProjection, Function.comp_apply, e, Fin.append_right]

set_option linter.style.haveILetI false in
/-- If a coordinate projection of `valuePairs` has interior, then the
retained coordinates `I` of the first block give an interior projection of
a partial signed-value fiber of `U`, in which the signed values are fixed at
the coordinates `J` whose partners in the second block are retained. -/
private theorem valuePairs_fiber_interior {U : Set (Fin n → RV0 O)} {m : ℕ}
    (r : Fin m ↪ Fin (n + n))
    (hr : letI := rvOrderTopology O hO
      (interior (coordinateProjection r '' valuePairs O hO U)).Nonempty)
    (I J : Finset (Fin n)) (hI : ∀ i ∈ I, Fin.castAdd n i ∈ Set.range r)
    (hJ : ∀ j ∈ J, Fin.natAdd n j ∈ Set.range r) :
    letI := rvOrderTopology O hO
    ∃ x₀ ∈ U, HasInteriorProjection (k := I.card)
      (U ∩ {y | ∀ j ∈ J, signedValue O hO (y j) = signedValue O hO (x₀ j)}) := by
  letI := rvOrderTopology O hO
  classical
  obtain ⟨wstar, hwstar⟩ := hr
  obtain ⟨w₀, hw₀, hw₀r⟩ := interior_subset hwstar
  let x₀ := leftPart w₀
  let z₀ := rightPart w₀
  let iso := I.orderIsoOfFin rfl
  let eI : Fin I.card ↪ Fin n :=
    ⟨fun j => (iso j).val, fun a b h => iso.injective (Subtype.ext h)⟩
  let merge : (Fin I.card → RV0 O) → Fin n → RV0 O :=
    fun y i => if h : i ∈ I then y (iso.symm ⟨i, h⟩) else x₀ i
  let Ψ : (Fin I.card → RV0 O) → Fin m → RV0 O :=
    fun y => coordinateProjection r (Fin.append (merge y) z₀)
  have hcont : Continuous Ψ := by
    refine continuous_pi fun t => ?_
    change Continuous fun y => Fin.append (merge y) z₀ (r t)
    refine Fin.addCases (motive := fun p => Continuous fun y => Fin.append (merge y) z₀ p)
      (fun i => ?_) (fun j => ?_) (r t)
    · simp only [Fin.append_left]
      by_cases h : i ∈ I
      · simp only [merge, h, ↓reduceDIte]
        exact continuous_apply _
      · simp only [merge, h, ↓reduceDIte]
        exact continuous_const
    · simp only [Fin.append_right]
      exact continuous_const
  let y₀ : Fin I.card → RV0 O := fun j => x₀ (eI j)
  have hmerge : merge y₀ = x₀ := by
    funext i
    by_cases h : i ∈ I
    · simp only [merge, h, ↓reduceDIte, y₀]
      change x₀ (iso (iso.symm ⟨i, h⟩)).val = x₀ i
      rw [OrderIso.apply_symm_apply]
    · simp only [merge, h, ↓reduceDIte]
  have hy₀ : Ψ y₀ ∈ interior (coordinateProjection r '' valuePairs O hO U) := by
    change coordinateProjection r (Fin.append (merge y₀) z₀) ∈ _
    rw [hmerge, append_leftPart_rightPart, hw₀r]
    exact hwstar
  refine ⟨x₀, hw₀.1, eI, y₀, interior_maximal ?_ (isOpen_interior.preimage hcont) hy₀⟩
  intro y hy
  obtain ⟨w, hw, hwr⟩ := interior_subset hy
  have hval (t : Fin m) : w (r t) = Fin.append (merge y) z₀ (r t) := congrFun hwr t
  refine ⟨leftPart w, ⟨hw.1, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ := hJ j hj
    have h := hval t
    rw [ht, Fin.append_right] at h
    have h1 : signedValue O hO (w (Fin.natAdd n j)) = signedValue O hO (w (Fin.castAdd n j)) :=
      hw.2 j
    have h2 : signedValue O hO (z₀ j) = signedValue O hO (x₀ j) := hw₀.2 j
    change signedValue O hO (w (Fin.castAdd n j)) = signedValue O hO (x₀ j)
    rw [← h1, h, h2]
  · funext j
    have hj : eI j ∈ I := (iso j).2
    obtain ⟨t, ht⟩ := hI _ hj
    have h := hval t
    rw [ht, Fin.append_left] at h
    change w (Fin.castAdd n (eI j)) = y j
    rw [h]
    simp only [merge, hj, ↓reduceDIte]
    rw [show (⟨eI j, hj⟩ : {x // x ∈ I}) = iso j from Subtype.ext rfl,
      OrderIso.symm_apply_apply]

variable (power) in
set_option linter.style.haveILetI false in
/-- Lemma 2.28 in a canonical structure whose RV projection dimension is
invariant under definable bijections (Macpherson–Marker–Steinhorn,
Theorem 4.7; only the second clause of `OrdinaryRVProjectionLaws` is used).
The set `U` may be definable with arbitrary parameters. Multiplying the coordinates of `U` by tuples of signed value
one is a definable bijection onto the pairs of points of `U` and tuples of
the same signed value. The dimension of the source is the dimension of `U`
plus `n`, so a projection of the target of that dimension has interior; by
counting coordinates it retains all of the second block, and so fixes all
signed values. -/
theorem exists_signedValue_fiber_projectionDimension_eq
    (laws : letI := rvOrderTopology O hO; OrdinaryRVProjectionLaws M₀)
    {U : Set (Fin n → RV0 O)}
    (hU : SortedDefinableOver M₀ (fun _ => Set.univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | a .rv ∈ U})
    (hnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (hne : U.Nonempty) :
    letI := rvOrderTopology O hO
    ∃ x ∈ U, projectionDimension
      (U ∩ {y | ∀ i, signedValue O hO (y i) = signedValue O hO (x i)}) =
        projectionDimension U := by
  letI := rvOrderTopology O hO
  classical
  have hUk := hasInteriorProjection_projectionDimension hne
  have hG := unitPairs_hasInteriorProjection hUk
  have hGne : (unitPairs O hO U).Nonempty := by
    obtain ⟨_, z, hz⟩ := hG
    obtain ⟨w, hw, _⟩ := interior_subset hz
    exact ⟨w, hw⟩
  have hEne : (valuePairs O hO U).Nonempty := ⟨_, (pairEquiv hnz ⟨_, hGne.some_mem⟩).2⟩
  obtain ⟨-, bijection⟩ := laws
  have heq := bijection (pairs_definablyEquivalent power hnz hU)
  rw [projectionDimensionWithBot, projectionDimensionWithBot, dimensionWithBot_of_nonempty hGne,
    dimensionWithBot_of_nonempty hEne, WithBot.coe_inj] at heq
  have hkm : projectionDimension U + n ≤ projectionDimension (valuePairs O hO U) :=
    heq ▸ le_projectionDimension hG
  obtain ⟨r, hr⟩ := hasInteriorProjection_projectionDimension hEne
  let I := Finset.univ.filter (fun i : Fin n => Fin.castAdd n i ∈ Set.range r)
  let J' := Finset.univ.filter (fun j : Fin n => Fin.natAdd n j ∈ Set.range r)
  have hcard : I.card + J'.card = projectionDimension (valuePairs O hO U) := by
    have h1 : (Finset.univ.filter (fun p : Fin (n + n) => p ∈ Set.range r)).card =
        projectionDimension (valuePairs O hO U) := by
      have h : Finset.univ.filter (fun p : Fin (n + n) => p ∈ Set.range r) =
          Finset.univ.map r := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Set.mem_range]
      rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [← h1, Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  obtain ⟨x₀, hx₀, hfib⟩ := valuePairs_fiber_interior r hr I J'
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun j hj => (Finset.mem_filter.mp hj).2)
  have hIk : I.card ≤ projectionDimension U :=
    (le_projectionDimension hfib).trans (projectionDimension_mono inter_subset_left)
  have hJn : J'.card ≤ n := (Finset.card_le_univ J').trans_eq (Fintype.card_fin n)
  have hJ : J' = Finset.univ := Finset.eq_univ_of_card J' (by rw [Fintype.card_fin]; omega)
  have hI : I.card = projectionDimension U := by omega
  have hset : U ∩ {y | ∀ j ∈ J', signedValue O hO (y j) = signedValue O hO (x₀ j)} =
      U ∩ {y | ∀ i, signedValue O hO (y i) = signedValue O hO (x₀ i)} := by
    rw [hJ]
    simp only [Finset.mem_univ, true_imp_iff]
  refine ⟨x₀, hx₀, le_antisymm (projectionDimension_mono inter_subset_left) ?_⟩
  calc projectionDimension U = I.card := hI.symm
    _ ≤ _ := le_projectionDimension (hset ▸ hfib)

end General

section Transfer

/-! Formulas expressing the conclusion of Lemma 2.28 for a set defined by a
formula with parameters, so that it passes along elementary embeddings. -/

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (O : ValuationSubring F)
  (hO : IsOrderConvex O) {J : Language.{v,w}} [J.Structure F] {E : Type*}
  [J.Structure (Residue O)] (power : E → RV0 O → RV0 O) {V : TCsort → Type u} {n : ℕ}

local notation "M₀" => canonicalStructure (L := J) O hO power

/-- The set of RV tuples defined by a formula with parameters. -/
private abbrev formulaSet (v : ∀ s, V s → CanonicalSort O s)
    (φ : SortedFormula J E (RVBlock V n)) :
    Set (Fin n → RV0 O) :=
  {x | φ.realize M₀ (appendSortedBlock v x)}

set_option linter.style.haveILetI false in
/-- Interior of a coordinate projection of a formula set is expressed by
the box formula. -/
private theorem realize_boxFormula_canonical (v : ∀ s, V s → CanonicalSort O s)
    (φ : SortedFormula J E (RVBlock V n)) {k : ℕ} (p : Fin k ↪ Fin n) :
    letI := rvOrderTopology O hO
    (boxFormula φ p).realize M₀ v ↔
      (interior (coordinateProjection p '' formulaSet O hO power v φ)).Nonempty := by
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  haveI : OrderTopology (RV0 O) := ⟨rfl⟩
  haveI := rv_denselyOrdered O hO
  haveI := (rv_noEndpoints O hO).1
  haveI := (rv_noEndpoints O hO).2
  exact realize_boxFormula (M := M₀) (fun _ _ => Iff.rfl) v φ p

/-- A formula set is definable with the full parameter sets. -/
private theorem formulaSet_definable (v : ∀ s, V s → CanonicalSort O s)
    (φ : SortedFormula J E (RVBlock V n)) :
    SortedDefinableOver M₀ (fun _ => Set.univ)
      {a : ∀ s, RVVariables (Fin n) s → CanonicalSort O s |
        a .rv ∈ formulaSet O hO power v φ} :=
  piece_definable (M := M₀) ⟨fun _ => Set.univ, fun _ _ _ => mem_univ _⟩
    ⟨0, ⟨Fin.elim0, fun a => a.elim0⟩, φ⟩ (fun s c => ⟨v s c, mem_univ _⟩)

/-- Nonzero coordinates. -/
private def nonzeroFormula : SortedFormula J E (RVBlock V n) :=
  each fun i => (SortedFormula.equal (.var (rvVar i)) rvZeroTerm).neg

private theorem realize_nonzeroFormula (v : ∀ s, V s → CanonicalSort O s)
    (x : Fin n → RV0 O) :
    (nonzeroFormula (J := J) (E := E) (V := V) (n := n)).realize M₀ (appendSortedBlock v x) ↔
      ∀ i, x i ≠ 0 := by
  rw [nonzeroFormula, realize_each]
  refine forall_congr' fun i => ?_
  rw [SortedFormula.realize_neg]
  change ¬ (_ = (rvZeroTerm : SortedTerm J E (RVBlock V n) .rv).realize M₀
    (appendSortedBlock v x)) ↔ _
  rw [realize_rvZeroTerm]
  exact Iff.rfl

/-- The outer block satisfies `φ` and has the signed values of the inner block. -/
private def fiberFormula (φ : SortedFormula J E (RVBlock V n)) :
    SortedFormula J E (RVBlock (RVBlock V n) n) :=
  (atTuple φ (fun _ c => .inl (.inl c)) rvVar).conjunction
    (each fun i => rvSameSignedValueFormula (.var (rvVar i)) (.var (.inl (rvVar i))))

private theorem realize_fiberFormula (v : ∀ s, V s → CanonicalSort O s)
    (φ : SortedFormula J E (RVBlock V n)) (x z : Fin n → RV0 O) :
    (fiberFormula φ).realize M₀ (appendSortedBlock (appendSortedBlock v x) z) ↔
      z ∈ formulaSet O hO power v φ ∧
        ∀ i, signedValue O hO (z i) = signedValue O hO (x i) := by
  rw [fiberFormula, SortedFormula.realize_conjunction, realize_atTuple, realize_each]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  exact realize_rvSameSignedValueFormula (L := J) O hO power _ _ _

/-- Some point of the formula set has a signed-value fiber whose
`p`-projection has interior. -/
private def witnessFormula (φ : SortedFormula J E (RVBlock V n)) {k : ℕ} (p : Fin k ↪ Fin n) :
    SortedFormula J E V :=
  (φ.conjunction (boxFormula (fiberFormula φ) p)).exBlock .rv n

set_option linter.style.haveILetI false in
private theorem realize_witnessFormula (v : ∀ s, V s → CanonicalSort O s)
    (φ : SortedFormula J E (RVBlock V n)) {k : ℕ} (p : Fin k ↪ Fin n) :
    letI := rvOrderTopology O hO
    (witnessFormula φ p).realize M₀ v ↔ ∃ x ∈ formulaSet O hO power v φ,
      (interior (coordinateProjection p '' (formulaSet O hO power v φ ∩
        {z | ∀ i, signedValue O hO (z i) = signedValue O hO (x i)}))).Nonempty := by
  letI := rvOrderTopology O hO
  rw [witnessFormula, SortedFormula.realize_exBlock]
  refine exists_congr fun x => ?_
  rw [SortedFormula.realize_conjunction, realize_boxFormula_canonical]
  refine and_congr Iff.rfl ?_
  have h : formulaSet O hO power (appendSortedBlock v x) (fiberFormula φ) =
      formulaSet O hO power v φ ∩
        {z | ∀ i, signedValue O hO (z i) = signedValue O hO (x i)} := by
    ext z
    exact realize_fiberFormula O hO power v φ x z
  rw [h]

end Transfer

section Descent

variable {F₁ F₂ : Type u} [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
  [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
  {O₁ : ValuationSubring F₁} {O₂ : ValuationSubring F₂} {hO₁ : IsOrderConvex O₁}
  {hO₂ : IsOrderConvex O₂} {J : Language.{v,w}} [J.Structure F₁] [J.Structure F₂]
  {E : Type*}
  [J.Structure (Residue O₁)] [J.Structure (Residue O₂)] {power₁ : E → RV0 O₁ → RV0 O₁}
  {power₂ : E → RV0 O₂ → RV0 O₂} {V : TCsort → Type u} {n : ℕ}

local notation "M₁" => canonicalStructure (L := J) O₁ hO₁ power₁
local notation "M₂" => canonicalStructure (L := J) O₂ hO₂ power₂

set_option linter.style.haveILetI false in
/-- Lemma 2.28 for a set defined by a formula with parameters descends
along an elementary embedding into a canonical structure with the RV
projection laws. Interior of a coordinate projection, and the existence of
a point whose signed-value fiber has a projection with interior, are both
first-order in the parameters. -/
private theorem value_fiber_of_elementary (e : SortedEmbedding M₁ M₂)
    (v : ∀ s, V s → CanonicalSort O₁ s)
    (elem : ∀ φ : SortedFormula J E V, φ.realize M₂ (e.mapAssignment v) ↔ φ.realize M₁ v)
    (laws : letI := rvOrderTopology O₂ hO₂; OrdinaryRVProjectionLaws M₂)
    (φ : SortedFormula J E (RVBlock V n)) (hne : (formulaSet O₁ hO₁ power₁ v φ).Nonempty)
    (hnz : ∀ x ∈ formulaSet O₁ hO₁ power₁ v φ, ∀ i, x i ≠ 0) :
    letI := rvOrderTopology O₁ hO₁
    ∃ x ∈ formulaSet O₁ hO₁ power₁ v φ,
      projectionDimension (formulaSet O₁ hO₁ power₁ v φ ∩
        {y | ∀ i, signedValue O₁ hO₁ (y i) = signedValue O₁ hO₁ (x i)}) =
      projectionDimension (formulaSet O₁ hO₁ power₁ v φ) := by
  letI := rvOrderTopology O₁ hO₁
  letI := rvOrderTopology O₂ hO₂
  let ψ : SortedFormula J E (RVBlock V n) := φ.conjunction nonzeroFormula
  have hset₁ : formulaSet O₁ hO₁ power₁ v ψ = formulaSet O₁ hO₁ power₁ v φ := by
    ext x
    change ψ.realize M₁ _ ↔ _
    rw [SortedFormula.realize_conjunction, realize_nonzeroFormula]
    exact ⟨And.left, fun h => ⟨h, hnz x h⟩⟩
  let v₂ := e.mapAssignment v
  let U₂ := formulaSet O₂ hO₂ power₂ v₂ ψ
  have hnz₂ : ∀ y ∈ U₂, ∀ i, y i ≠ 0 := by
    intro y hy
    change ψ.realize M₂ _ at hy
    rw [SortedFormula.realize_conjunction, realize_nonzeroFormula] at hy
    exact hy.2
  have hhip (k : ℕ) : HasInteriorProjection (k := k) U₂ ↔
      HasInteriorProjection (k := k) (formulaSet O₁ hO₁ power₁ v φ) := by
    refine exists_congr fun p => ?_
    rw [← realize_boxFormula_canonical O₂ hO₂ power₂ v₂ ψ p, elem,
      realize_boxFormula_canonical O₁ hO₁ power₁ v ψ p, hset₁]
  have hne₂ : U₂.Nonempty := by
    obtain ⟨p, hp⟩ := (hhip 0).mpr (hasInteriorProjection_zero hne)
    obtain ⟨y, hy, -⟩ := interior_subset hp.some_mem
    exact ⟨y, hy⟩
  have hdim :
      projectionDimension U₂ = projectionDimension (formulaSet O₁ hO₁ power₁ v φ) :=
    le_antisymm
      (le_projectionDimension ((hhip _).mp (hasInteriorProjection_projectionDimension hne₂)))
      (le_projectionDimension ((hhip _).mpr (hasInteriorProjection_projectionDimension hne)))
  obtain ⟨y₀, hy₀, hfib⟩ := exists_signedValue_fiber_projectionDimension_eq power₂ laws
    (formulaSet_definable O₂ hO₂ power₂ v₂ ψ) hnz₂ hne₂
  obtain ⟨p, hp⟩ := hasInteriorProjection_projectionDimension
    (D := U₂ ∩ {y | ∀ i, signedValue O₂ hO₂ (y i) = signedValue O₂ hO₂ (y₀ i)})
    ⟨y₀, hy₀, fun _ => rfl⟩
  have hw : (witnessFormula ψ p).realize M₂ v₂ :=
    (realize_witnessFormula O₂ hO₂ power₂ v₂ ψ p).mpr ⟨y₀, hy₀, hp⟩
  obtain ⟨x₀, hx₀, hint₀⟩ :=
    (realize_witnessFormula O₁ hO₁ power₁ v ψ p).mp ((elem _).mp hw)
  rw [hset₁] at hx₀ hint₀
  refine ⟨x₀, hx₀, le_antisymm (projectionDimension_mono inter_subset_left) ?_⟩
  calc projectionDimension (formulaSet O₁ hO₁ power₁ v φ)
      = projectionDimension U₂ := hdim.symm
    _ = _ := hfib.symm
    _ ≤ _ := le_projectionDimension ⟨p, hint₀⟩

end Descent

section Canonical

universe z

variable {L : Language.{z,z}} {E : Type z} [Field E]
  {T : L.Theory} [T.IsUniversal] {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type z}

set_option linter.style.haveILetI false in
/-- **Lemma 2.28 over the fixed two-sorted base.** Let `d` be a canonical
model of TCVF and `S` a base of `d` (any substructure). Let `U ⊆ RVⁿ` be
definable over `S`, with nonzero coordinates, and let `dim_RV(U) = k`, the
projection dimension of Definition 2.25 in the order topology of RV
(`⊥` for the empty set). Then `dim_RV(U_γ) = k` for some `γ ∈ vrv(U)`:
here `vrv` is the signed value map `RV → Γ = RV/K⁺` applied coordinatewise,
and `U_γ` is the fiber of `U` over `γ`.

No chart into `U` is assumed. As in Remark 2.27, the RV sort of a saturated
canonical elementary extension `c` of `d` has a weakly o-minimal theory, so
its projection dimension is invariant under definable bijections
(Macpherson–Marker–Steinhorn, Theorem 4.7). The laws are discharged by
`ordinaryRVProjectionLaws_of_mms`, which also uses Corollary 4.4; only the
bijection law is needed here. In `c` the lemma follows from that invariance
(`exists_signedValue_fiber_projectionDimension_eq`), and it descends to `d`
by elementarity.

The hypotheses are literature inputs of `generalized_euler_main_canonical`:
those needed for the saturated canonical elementary extension, Tyne's and
van den Dries' results giving the weak o-minimality of the valued field,
and `mms44`, `mms47`. -/
theorem canonical_value_fiber_dimension {G : ℕ → Type z}
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{z,z,z} T)
    (presentation : ContinuousFieldPresentation.{z,z,z,z} T terms G)
    (pair : ∀ (A : Type z) (V : (convexLanguage L).Structure A),
      letI := V; A ⊨ Tv → Nonempty (ProperTConvexPair T terms A V))
    (residueModel : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A]
      [L.Structure A] (O : ValuationSubring A),
      letI := Preorder.topology A
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T terms O ho.isOrderConvex))
    (powers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) terms → A ⊨ T → ∃ g : NamedFieldPowers A graph,
        ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{z,z,z} T)
    (wilkie : OneGeneratorWilkieBounds.{z,z,z,z} hQE terms graph)
    (exchange : ∀ (A : Type z) [L.Structure A] [A ⊨ T], HasDefinableClosureExchange L A)
    (tyne : ∀ {A : Type z} (c : CanonicalQEModel T Tv terms graph A), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties terms c.orderedTerms c.ring)
    (vanDenDries : VanDenDries1997Proposition76.{z,z,z} T terms)
    (mms44 : MMSFiniteUnionDimension.{z}) (mms47 : MMSBijectionDimension.{z}) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := rvOrderTopology d.ring d.convex
    ∀ (S : SortedSubstructure d.structureOn) {n : ℕ} (U : Set (Fin n → RV0 d.ring)) (k : ℕ),
      SortedDefinableOver d.structureOn S.carrier
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ U} →
      (∀ x ∈ U, ∀ i, x i ≠ 0) →
      projectionDimensionWithBot U = k →
      ∃ γ ∈ (fun x : Fin n → RV0 d.ring => signedValue d.ring d.convex ∘ x) '' U,
        projectionDimensionWithBot
          (U ∩ (fun x : Fin n → RV0 d.ring => signedValue d.ring d.convex ∘ x) ⁻¹' {γ}) =
            k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := rvOrderTopology d.ring d.convex
  intro S n U k hU hnz hk
  -- a saturated canonical elementary extension
  obtain ⟨A, c, e, hc, -, hSat, elem⟩ := canonical_extension_with_small_immediate_automorphisms
    d hd (Order.succ Cardinal.aleph0) (Cardinal.isRegular_succ le_rfl) hQE hQEv hOM presentation
    pair residueModel powers pullback wilkie exchange
  letI := c.field
  letI := c.order
  letI := c.orderedRing
  letI := c.languageStructure
  letI := c.residueStructure
  letI := c.models
  -- the RV projection laws of `c`, from Macpherson–Marker–Steinhorn
  obtain ⟨R, -, repRV, -⟩ := c.realizes_interpretedTheory hc presentation
  have weak := canonical_weak_of_holly c
    (c.canonical_unaryValuativeSet hc presentation residueModel powers tyne vanDenDries)
  have laws : letI := rvOrderTopology c.ring c.convex; OrdinaryRVProjectionLaws c.structureOn :=
    ordinaryRVProjectionLaws_of_mms R repRV terms c.orderedTerms hSat
      (lt_of_lt_of_le Cardinal.aleph0_pos (Order.le_succ Cardinal.aleph0)) weak mms44 mms47
  -- `U` as the set defined by a formula with parameters in the base
  obtain ⟨φ₀, hφ₀⟩ := hU
  let V := fun s => (S.carrier s : Type z)
  let φ : SortedFormula L E (RVBlock V n) := φ₀.relabel (labelToBlock (fun _ => id))
  let v : ∀ s, V s → CanonicalSort d.ring s := fun _ c => c.val
  have hset : formulaSet d.ring d.convex d.rvPowers.pow v φ = U := by
    ext x
    exact (realize_labelToBlock d.structureOn v φ₀ (fun _ => id) x).trans
      (hφ₀ (rvTupleAssignment x)).symm
  have hne : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h | h
    · rw [h, projectionDimensionWithBot, dimensionWithBot_empty] at hk
      exact (WithBot.bot_ne_coe hk).elim
    · exact h
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hne] at hk
  have hk' : projectionDimension U = k := Option.some.inj hk
  obtain ⟨x₀, hx₀, hdim⟩ := value_fiber_of_elementary (O₁ := d.ring) (O₂ := c.ring)
    (power₁ := d.rvPowers.pow) (power₂ := c.rvPowers.pow) e v (fun ψ => elem ψ v) laws φ
    (hset ▸ hne) (hset ▸ hnz)
  rw [hset] at hx₀ hdim
  have hfib : U ∩ (fun x : Fin n → RV0 d.ring => signedValue d.ring d.convex ∘ x) ⁻¹'
      {signedValue d.ring d.convex ∘ x₀} =
      U ∩ {y | ∀ i, signedValue d.ring d.convex (y i) =
        signedValue d.ring d.convex (x₀ i)} := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Function.comp_apply,
      mem_ofPred_eq]
  refine ⟨_, ⟨x₀, hx₀, rfl⟩, ?_⟩
  have hfne : (U ∩ {y | ∀ i, signedValue d.ring d.convex (y i) =
      signedValue d.ring d.convex (x₀ i)}).Nonempty := ⟨x₀, hx₀, fun _ => rfl⟩
  rw [hfib, projectionDimensionWithBot, dimensionWithBot_of_nonempty hfne, hdim, hk']
  rfl

end Canonical

end GeneralizedEuler.Section5
