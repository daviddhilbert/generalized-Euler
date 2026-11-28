module

public import Section2.AffineValueSelection
public import Section2.DimensionWithBot

/-! Linear cell decomposition in the value group and the fixed-base affine
partitions of Lemma 2.29 in the dimension of the signed value set. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder

variable {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V]
  {J : Language} [J.Structure V]

/-- A linear cell over a value subspace `W`: the graph of an affine map with
coefficients in the exponent field and intercepts in `W`, over a set of
free coordinates. -/
structure LinearCell (W : Submodule E V) (n : ℕ) where
  dim : ℕ
  coords : Fin dim ⊕ Fin (n - dim) ≃ Fin n
  domain : Set (Fin dim → V)
  coefficients : Fin (n - dim) → Fin dim → E
  translation : Fin (n - dim) → V
  translation_mem : ∀ i, translation i ∈ W

/-- The points of a linear cell. -/
@[expose] def LinearCell.carrier {W : Submodule E V} {n : ℕ} (c : LinearCell W n) : Set (Fin n → V) :=
  reindexedAffineValueGraph c.coords c.domain c.coefficients c.translation

/-- Linear cell decomposition over `W` (van den Dries, *Tame topology and
o-minimal structures*, Ch. 1 §7 and Ch. 3 (2.11), for the o-minimal ordered
vector space over the field of exponents; in the value group this is the
form of Theorem B of van den Dries, *T-convexity and tame extensions II*,
used in Lemma 2.29). Every set definable over `W` in the value language is
a finite disjoint union of cells definable over `W`; each cell is the graph
of an affine map with intercepts in `W` over an open set of its free
coordinates that is definable over `W`. -/
@[expose] def HasLinearCellDecomposition [TopologicalSpace V] (W : Submodule E V) : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → V)), (W : Set V).Definable J X →
    ∃ (l : ℕ) (c : Fin l → LinearCell W n), X = ⋃ j, (c j).carrier ∧
      Pairwise (fun i j => Disjoint (c i).carrier (c j).carrier) ∧
      ∀ j, IsOpen (c j).domain ∧ (W : Set V).Definable J (c j).domain ∧
        (W : Set V).Definable J (c j).carrier

/-- The signed value set `D ⊆ Γⁿ` whose sign pattern `s` has unsigned
values `U s`. A true sign records a negative coordinate, as in
`signIndexedValuePullback`. The signed value group is the topological sum
of its two branches, each a copy of the unsigned value group. -/
@[expose] def signedValueSet {n : ℕ} (U : (Fin n → Bool) → Set (Fin n → V)) : Set (Fin n → Bool × V) :=
  {x | (fun i => (x i).2) ∈ U (fun i => (x i).1)}

section Cells

variable {W : Submodule E V} {n : ℕ}

/-- The free coordinates of a cell. -/
def LinearCell.free (c : LinearCell W n) : Fin c.dim ↪ Fin n :=
  ⟨fun j => c.coords (.inl j), fun _ _ h => Sum.inl_injective (c.coords.injective h)⟩

/-- The point of a cell over a point of its domain. -/
def LinearCell.lift (c : LinearCell W n) (y : Fin c.dim → V) : Fin n → V :=
  Sum.elim y (affineCoordinates c.coefficients c.translation y) ∘ c.coords.symm

theorem LinearCell.lift_mem (c : LinearCell W n) {y : Fin c.dim → V} (hy : y ∈ c.domain) :
    c.lift y ∈ c.carrier := by
  have hy' : c.lift y ∘ c.coords ∘ Sum.inl = y := by
    funext j
    simp [LinearCell.lift]
  refine ⟨by rw [hy']; exact hy, fun i => ?_⟩
  rw [hy']
  simp [LinearCell.lift]

theorem LinearCell.lift_free (c : LinearCell W n) (y : Fin c.dim → V) : c.lift y ∘ c.free = y := by
  funext j
  change Sum.elim y _ (c.coords.symm (c.coords (.inl j))) = y j
  rw [Equiv.symm_apply_apply]
  rfl

/-- A nonempty cell with open domain inside the sign piece `s` has dimension
at most the dimension of the signed value set. -/
theorem LinearCell.dim_le_projectionDimension [TopologicalSpace V] (c : LinearCell W n)
    (U : (Fin n → Bool) → Set (Fin n → V)) (s : Fin n → Bool) (hc : c.carrier ⊆ U s)
    (hopen : IsOpen c.domain) (hne : c.carrier.Nonempty) :
    c.dim ≤ projectionDimension (signedValueSet U) := by
  apply le_projectionDimension
  refine ⟨c.free, ?_⟩
  let S : Set (Fin c.dim → Bool × V) :=
    {z | (∀ j, (z j).1 = s (c.free j)) ∧ (fun j => (z j).2) ∈ c.domain}
  have hA : IsOpen (⋂ j, (fun z : Fin c.dim → Bool × V => (z j).1) ⁻¹' {s (c.free j)}) :=
    isOpen_iInter_of_finite fun j =>
      (isOpen_discrete _).preimage (continuous_fst.comp (continuous_apply j))
  have hA' : IsOpen {z : Fin c.dim → Bool × V | ∀ j, (z j).1 = s (c.free j)} := by
    convert hA using 1
    ext z
    simp
  have hB : IsOpen {z : Fin c.dim → Bool × V | (fun j => (z j).2) ∈ c.domain} :=
    hopen.preimage (continuous_pi fun j => continuous_snd.comp (continuous_apply j))
  have hS : IsOpen S := hA'.inter hB
  have hsub : S ⊆ coordinateProjection c.free '' signedValueSet U := by
    rintro z ⟨hzs, hzd⟩
    let y : Fin c.dim → V := fun j => (z j).2
    refine ⟨fun p => (s p, c.lift y p), ?_, ?_⟩
    · exact hc (c.lift_mem hzd)
    · funext j
      apply Prod.ext
      · exact (hzs j).symm
      · exact congrFun (c.lift_free y) j
  obtain ⟨x, hx⟩ := hne
  have hzS : (fun j => (s (c.free j), x (c.free j))) ∈ S := by
    refine ⟨fun j => rfl, ?_⟩
    exact hx.1
  exact ⟨_, interior_mono hsub (hS.interior_eq.symm ▸ hzS)⟩

private theorem sum_indicator_smul {k d : ℕ} (π : Fin d → Fin k) (a : Fin d → E) (y : Fin k → V) :
    ∑ l, (∑ j, if π j = l then a j else 0) • y l = ∑ j, a j • y (π j) := by
  simp_rw [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- A cell of dimension at most `k` is an affine graph over `k` of the
coordinates, with the same intercepts. -/
theorem LinearCell.exists_padded (c : LinearCell W n) {k : ℕ} (hk : k ≤ n)
    (hdim : c.carrier.Nonempty → c.dim ≤ k) (hdef : (W : Set V).Definable J c.carrier) :
    ∃ (coords : Fin k ⊕ Fin (n - k) ≃ Fin n) (D : Set (Fin k → V)) (coeff : Fin (n - k) → Fin k → E)
      (δ : Fin (n - k) → V), (∀ i, δ i ∈ W) ∧ (W : Set V).Definable J D ∧
        reindexedAffineValueGraph coords D coeff δ = c.carrier := by
  classical
  rcases c.carrier.eq_empty_or_nonempty with hempty | hne
  · let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
    refine ⟨e, ∅, 0, 0, fun _ => W.zero_mem, Set.definable_empty, ?_⟩
    rw [hempty]
    ext x
    simp [reindexedAffineValueGraph]
  have hd := hdim hne
  have hcard : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hk
  obtain ⟨coords₀, hrange⟩ := exists_coordinate_order_extending c.free hd hcard
  let coords : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) (finCongr (by rw [Fintype.card_fin]))).trans coords₀
  have hrange' (j : Fin c.dim) : ∃ l, coords (.inl l) = c.free j := by
    obtain ⟨l, hl⟩ := hrange (Set.mem_range_self j)
    exact ⟨l, hl⟩
  choose π hπ using hrange'
  -- affine description of every coordinate on the cell
  let row (p : Fin n) : Fin k → E := fun l =>
    match c.coords.symm p with
    | .inl j => if π j = l then 1 else 0
    | .inr m => ∑ j, if π j = l then c.coefficients m j else 0
  let shift (p : Fin n) : V :=
    match c.coords.symm p with
    | .inl _ => 0
    | .inr m => c.translation m
  have hshift (p : Fin n) : shift p ∈ W := by
    simp only [shift]
    split
    · exact W.zero_mem
    · exact c.translation_mem _
  have hrow (x : Fin n → V) (hx : x ∈ c.carrier) (p : Fin n) :
      x p = shift p + ∑ l, row p l • (x ∘ coords ∘ Sum.inl) l := by
    have hfree (j : Fin c.dim) : (x ∘ coords ∘ Sum.inl) (π j) = x (c.coords (.inl j)) := by
      simp only [Function.comp_apply, hπ]
      rfl
    obtain ⟨q, rfl⟩ := c.coords.surjective p
    simp only [row, shift, Equiv.symm_apply_apply]
    rcases q with j | m
    · simp only [zero_add]
      simp_rw [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      exact (hfree j).symm
    · rw [sum_indicator_smul π (c.coefficients m) (x ∘ coords ∘ Sum.inl)]
      simp_rw [hfree]
      exact hx.2 m
  let D : Set (Fin k → V) := (fun x : Fin n → V => x ∘ coords ∘ Sum.inl) '' c.carrier
  have hD : (W : Set V).Definable J D := hdef.image_comp (coords ∘ Sum.inl)
  refine ⟨coords, D, fun i => row (coords (.inr i)), fun i => shift (coords (.inr i)),
    fun i => hshift _, hD, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨x', hx', hxx'⟩, heq⟩
    have : x = x' := by
      funext p
      obtain ⟨q, rfl⟩ := coords.surjective p
      rcases q with l | i
      · exact (congrFun hxx' l).symm
      · have hxx'' : x' ∘ coords ∘ Sum.inl = x ∘ coords ∘ Sum.inl := hxx'
        rw [heq i, hrow x' hx' (coords (.inr i)), hxx'']
        rfl
    rw [this]
    exact hx'
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, fun i => (hrow x hx (coords (.inr i))).trans rfl⟩

end Cells

/-- The fixed-base affine partition of one sign piece, in the dimension
`k` of the signed value set. The cells come from linear cell
decomposition; a nonempty cell has dimension at most `k`, so it is padded
to an affine graph over `k` coordinates. -/
theorem exists_fixedBaseAffinePartition_of_cells [TopologicalSpace V] (W : Submodule E V)
    (cells : HasLinearCellDecomposition (J := J) W) {n : ℕ} (U : (Fin n → Bool) → Set (Fin n → V))
    (k : ℕ) (hk : projectionDimensionWithBot (signedValueSet U) = k) (s : Fin n → Bool)
    (hs : (W : Set V).Definable J (U s)) :
    Nonempty (FixedBaseAffinePartition (J := J) W (U s) k (n - k)) := by
  classical
  obtain ⟨hint, hle⟩ := projectionDimensionWithBot_eq_coe_iff.mp hk
  have hkn : k ≤ n := by
    obtain ⟨e, _⟩ := hint
    simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨l, c, hcover, hdisj, hprops⟩ := cells n (U s) hs
  have hdim (j : Fin l) : (c j).carrier.Nonempty → (c j).dim ≤ k := fun hne =>
    ((c j).dim_le_projectionDimension U s (hcover ▸ Set.subset_iUnion (fun j => (c j).carrier) j)
      (hprops j).1 hne).trans hle
  choose coords D coeff δ hδ hD hgraph using fun j =>
    (c j).exists_padded hkn (hdim j) (hprops j).2.2
  refine ⟨⟨l, coords, D, coeff, δ, hδ, ?_, ?_, hD, fun j => ?_⟩⟩
  · rw [hcover]
    exact Set.iUnion_congr fun j => (hgraph j).symm
  · intro i j hij
    rw [hgraph i, hgraph j]
    exact hdisj hij
  · rw [hgraph j]
    exact (hprops j).2.2

end GeneralizedEuler.Section2
