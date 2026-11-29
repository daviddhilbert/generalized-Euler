module

public import Section2.RVInvariants
public import Section2.CanonicalRecovery
public import Section2.ValueFiberTopology
public import Section2.DefinableResidueCharts
public import Section2.ValuedFieldFormulas
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Topology.Order.MonotoneContinuity
import all Section2.RVInvariants
import all Section2.ValueFiberTopology
import all Section2.ResidueClassification
import all Section2.ResidueTopology

/-! Remark 2.30: o-minimal cells and the Euler characteristic of a set
of leading terms with one signed value in each coordinate.

Cells in `M^n` are defined inductively as in van den Dries's book
*Tame topology and o-minimal structures*, Chapter 3, (2.3): graphs and
bands of definable continuous functions over cells, starting from the
one-point space `M^0`. A coordinatewise order isomorphism with
definable graphs carries cells to cells; in particular, multiplication
of each coordinate by a positive residue does. The multiplicative
translation `U / u` of Remark 2.30 changes by such a scaling when the
point `u ∈ U` changes, so the cell condition does not depend on `u`,
and `U / u` is a residue normal form of `U`, so its o-minimal Euler
characteristic is that of `U`. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z

section Cells

variable {M : Type*} [LinearOrder M] [TopologicalSpace M] (L : Language.{u, v}) [L.Structure M]

/-- The graph over `C` of a function, with the new coordinate last. -/
@[expose] def graphOver {n : ℕ} (C : Set (Fin n → M)) (f : (Fin n → M) → M) :
    Set (Fin (n + 1) → M) :=
  {x | Fin.init x ∈ C ∧ x (Fin.last n) = f (Fin.init x)}

/-- The band over `C` between two optional bounds. A missing bound is
`-∞` below or `+∞` above. -/
@[expose] def bandOver {n : ℕ} (C : Set (Fin n → M)) (lo hi : Option ((Fin n → M) → M)) :
    Set (Fin (n + 1) → M) :=
  {x | Fin.init x ∈ C ∧ (∀ f ∈ lo, f (Fin.init x) < x (Fin.last n)) ∧
    (∀ g ∈ hi, x (Fin.last n) < g (Fin.init x))}

/-- Cells of an ordered structure with parameters, as in van den Dries,
*Tame topology and o-minimal structures*, Chapter 3, (2.3): the
one-point space `M^0` is a cell; the graph of a definable continuous
function on a cell is a cell; and the band between two definable
continuous functions `f < g` on a cell, where `f` may be `-∞` and `g`
may be `+∞`, is a cell. Definability of a function means definability of
its graph. -/
inductive IsOMinimalCell : (n : ℕ) → Set (Fin n → M) → Prop where
  | zero : IsOMinimalCell 0 Set.univ
  | graph {n : ℕ} {C : Set (Fin n → M)} (f : (Fin n → M) → M) :
      IsOMinimalCell n C → ContinuousOn f C →
      (Set.univ : Set M).Definable L (graphOver C f) →
      IsOMinimalCell (n + 1) (graphOver C f)
  | band {n : ℕ} {C : Set (Fin n → M)} (lo hi : Option ((Fin n → M) → M)) :
      IsOMinimalCell n C →
      (∀ f ∈ lo, ContinuousOn f C ∧ (Set.univ : Set M).Definable L (graphOver C f)) →
      (∀ g ∈ hi, ContinuousOn g C ∧ (Set.univ : Set M).Definable L (graphOver C g)) →
      (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ C, f x < g x) →
      IsOMinimalCell (n + 1) (bandOver C lo hi)

/-- The coordinatewise map applying `φ k` to the coordinate with index `k`. -/
@[expose] def coordinateMap (φ : ℕ → M → M) {n : ℕ} (x : Fin n → M) : Fin n → M :=
  fun i => φ i (x i)

omit [LinearOrder M] [TopologicalSpace M] in
@[simp] theorem init_coordinateMap (φ : ℕ → M → M) {n : ℕ} (x : Fin (n + 1) → M) :
    Fin.init (coordinateMap φ x) = coordinateMap φ (Fin.init x) := rfl

omit [LinearOrder M] [TopologicalSpace M] in
@[simp] theorem coordinateMap_last (φ : ℕ → M → M) {n : ℕ} (x : Fin (n + 1) → M) :
    coordinateMap φ x (Fin.last n) = φ n (x (Fin.last n)) := rfl

omit [LinearOrder M] [TopologicalSpace M] in
/-- A coordinatewise map with definable graphs carries definable sets to
definable sets. -/
theorem definable_image_coordinateMap (φ : ℕ → M → M)
    (hφ : ∀ k, (Set.univ : Set M).Definable L {p : Fin 2 → M | p 1 = φ k (p 0)})
    {m : ℕ} {S : Set (Fin m → M)} (hS : (Set.univ : Set M).Definable L S) :
    (Set.univ : Set M).Definable L (coordinateMap φ '' S) := by
  let pair (i : Fin m) : Fin 2 → Fin m ⊕ Fin m := ![Sum.inl i, Sum.inr i]
  let W : Set (Fin m ⊕ Fin m → M) :=
    ((fun g => g ∘ Sum.inl) ⁻¹' S) ∩
      ⋂ i, (fun g => g ∘ pair i) ⁻¹' {p : Fin 2 → M | p 1 = φ i (p 0)}
  have hW : (Set.univ : Set M).Definable L W :=
    (hS.preimage_comp Sum.inl).inter
      (Set.definable_iInter_of_finite fun i => (hφ i).preimage_comp (pair i))
  have h := hW.image_comp (Sum.inr : Fin m → Fin m ⊕ Fin m)
  convert h using 1
  ext y
  simp only [Set.mem_image, W, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
    Set.mem_ofPred_eq, pair, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Sum.elim x (coordinateMap φ x), ⟨hx, fun i => rfl⟩, ?_⟩
    funext i
    rfl
  · rintro ⟨g, ⟨hg, hgφ⟩, rfl⟩
    refine ⟨g ∘ Sum.inl, hg, ?_⟩
    funext i
    exact (hgφ i).symm

variable {L}

section OrderIso

variable (φ : ℕ → M ≃o M)

/-- The inverse coordinatewise map. -/
private abbrev Φ {n : ℕ} := coordinateMap (n := n) (fun k => ⇑(φ k))
private abbrev Ψ {n : ℕ} := coordinateMap (n := n) (fun k => ⇑(φ k).symm)

omit [TopologicalSpace M] [L.Structure M] in
private theorem image_Φ {n : ℕ} (S : Set (Fin n → M)) : Φ φ '' S = Ψ φ ⁻¹' S := by
  refine congrFun (Set.image_eq_preimage_of_inverse (f := Φ φ) (g := Ψ φ) ?_ ?_) S
  · intro x
    funext i
    exact (φ i).symm_apply_apply (x i)
  · intro y
    funext i
    exact (φ i).apply_symm_apply (y i)

omit [TopologicalSpace M] [L.Structure M] in
private theorem image_Φ_graphOver {n : ℕ} (C : Set (Fin n → M)) (f : (Fin n → M) → M) :
    Φ φ '' graphOver C f = graphOver (Φ φ '' C) (fun y => φ n (f (Ψ φ y))) := by
  ext y
  rw [image_Φ, Set.mem_preimage]
  simp only [graphOver, Set.mem_ofPred_eq, image_Φ, Set.mem_preimage, init_coordinateMap,
    coordinateMap_last]
  exact and_congr_right fun _ => (φ n).symm_apply_eq

omit [TopologicalSpace M] [L.Structure M] in
private theorem image_Φ_bandOver {n : ℕ} (C : Set (Fin n → M)) (lo hi : Option ((Fin n → M) → M)) :
    Φ φ '' bandOver C lo hi =
      bandOver (Φ φ '' C) (lo.map fun f y => φ n (f (Ψ φ y)))
        (hi.map fun g y => φ n (g (Ψ φ y))) := by
  ext y
  rw [image_Φ, Set.mem_preimage]
  simp only [bandOver, Set.mem_ofPred_eq, image_Φ, Set.mem_preimage, init_coordinateMap,
    coordinateMap_last]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · cases lo with
    | none => simp
    | some f =>
      simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
      exact (φ n).lt_symm_apply
  · cases hi with
    | none => simp
    | some g =>
      simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some]
      exact (φ n).symm_apply_lt

variable [OrderTopology M]

omit [L.Structure M] in
private theorem continuous_Ψ {n : ℕ} : Continuous (Ψ φ (n := n)) :=
  continuous_pi fun i => (φ i).symm.continuous.comp (continuous_apply i)

omit [L.Structure M] in
private theorem continuousOn_transport {n : ℕ} {C : Set (Fin n → M)} {f : (Fin n → M) → M}
    (hf : ContinuousOn f C) : ContinuousOn (fun y => φ n (f (Ψ φ y))) (Φ φ '' C) := by
  refine (φ n).continuous.comp_continuousOn (hf.comp (continuous_Ψ φ).continuousOn ?_)
  intro y hy
  rw [image_Φ] at hy
  exact hy

/-- A coordinatewise order isomorphism whose coordinate maps have
definable graphs carries cells to cells. -/
theorem IsOMinimalCell.image_coordinateMap
    (hφ : ∀ k, (Set.univ : Set M).Definable L {p : Fin 2 → M | p 1 = φ k (p 0)})
    {n : ℕ} {C : Set (Fin n → M)} (hC : IsOMinimalCell L n C) :
    IsOMinimalCell L n (coordinateMap (fun k => ⇑(φ k)) '' C) := by
  have hdef {m : ℕ} {S : Set (Fin m → M)} (hS : (Set.univ : Set M).Definable L S) :
      (Set.univ : Set M).Definable L (Φ φ '' S) :=
    definable_image_coordinateMap L (fun k => ⇑(φ k)) hφ hS
  induction hC with
  | zero =>
    have h : Φ φ '' (Set.univ : Set (Fin 0 → M)) = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨Ψ φ y, Set.mem_univ _, funext fun i => i.elim0⟩
    change IsOMinimalCell L 0 (Φ φ '' Set.univ)
    rw [h]
    exact .zero
  | @graph n C f _ hf hgraph ih =>
    change IsOMinimalCell L _ (Φ φ '' graphOver C f)
    rw [image_Φ_graphOver]
    refine .graph _ ih (continuousOn_transport φ hf) ?_
    rw [← image_Φ_graphOver]
    exact hdef hgraph
  | @band n C lo hi _ hlo hhi hlt ih =>
    change IsOMinimalCell L _ (Φ φ '' bandOver C lo hi)
    rw [image_Φ_bandOver]
    have transport (b : Option ((Fin n → M) → M))
        (hb : ∀ f ∈ b, ContinuousOn f C ∧ (Set.univ : Set M).Definable L (graphOver C f)) :
        ∀ f ∈ b.map (fun f y => φ n (f (Ψ φ y))),
          ContinuousOn f (Φ φ '' C) ∧ (Set.univ : Set M).Definable L (graphOver (Φ φ '' C) f) := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := Option.mem_map.mp hf'
      refine ⟨continuousOn_transport φ (hb f hf).1, ?_⟩
      rw [← image_Φ_graphOver]
      exact hdef (hb f hf).2
    refine .band _ _ ih (transport lo hlo) (transport hi hhi) ?_
    intro f' hf' g' hg' y hy
    obtain ⟨f, hf, rfl⟩ := Option.mem_map.mp hf'
    obtain ⟨g, hg, rfl⟩ := Option.mem_map.mp hg'
    rw [image_Φ] at hy
    exact (φ n).strictMono (hlt f hf g hg _ hy)

end OrderIso

end Cells

section Residue

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (L : Language.{u, v}) (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O)

set_option linter.style.haveILetI false in
/-- Remark 2.30: an o-minimal cell in `(Residue O)^n`, for the ordered
residue field with its order topology and its `L`-structure. -/
@[expose] def IsResidueCell {n : ℕ} (C : Set (Fin n → Residue O)) : Prop :=
  letI := residueLinearOrder O hO
  letI := residueOrderTopology O hO
  IsOMinimalCell L n C

variable {L O hO}

set_option linter.style.haveILetI false in
/-- Multiplying each coordinate by a positive residue preserves the
cell condition. The residue structure interprets the field operations,
so each scaling is a definable order isomorphism. -/
theorem IsResidueCell.image_mul (F : OrderedFieldTerms L)
    (hF : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    {n : ℕ} {C : Set (Fin n → Residue O)} (hC : IsResidueCell L O hO C)
    {c : Fin n → Residue O} (hc : letI := residueLinearOrder O hO; ∀ i, 0 < c i) :
    IsResidueCell L O hO ((fun r i => c i * r i) '' C) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := residueOrderTopology O hO
  letI : OrderTopology (Residue O) := ⟨rfl⟩
  let φ (k : ℕ) : Residue O ≃o Residue O :=
    if h : k < n then OrderIso.mulLeft₀ (c ⟨k, h⟩) (hc ⟨k, h⟩) else OrderIso.refl _
  have hmul (a : Residue O) :
      (Set.univ : Set (Residue O)).Definable L {p : Fin 2 → Residue O | p 1 = a * p 0} := by
    refine ⟨(Term.var 1).equal (((L.lhomWithConstants _).onTerm F.mul).subst
      ![(L.con (⟨a, Set.mem_univ a⟩ : (Set.univ : Set (Residue O)))).term, Term.var 0]), ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var, Term.realize_subst,
      LHom.realize_onTerm]
    rw [hF.mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_con]
    rfl
  have hφ (k : ℕ) :
      (Set.univ : Set (Residue O)).Definable L {p : Fin 2 → Residue O | p 1 = φ k (p 0)} := by
    by_cases h : k < n
    · simpa only [φ, dite_eq_left h, OrderIso.mulLeft₀_apply] using hmul (c ⟨k, h⟩)
    · simpa only [φ, dite_eq_right h, OrderIso.refl_apply, one_mul] using hmul 1
  have hmap : (fun (r : Fin n → Residue O) i => c i * r i) = coordinateMap (fun k => ⇑(φ k)) := by
    funext r i
    simp only [coordinateMap, φ, dite_eq_left i.isLt, OrderIso.mulLeft₀_apply]
  rw [hmap]
  exact IsOMinimalCell.image_coordinateMap φ hφ hC

variable (O)

/-- The multiplicative translation `U / u` of Remark 2.30, coordinatewise
in residues. When all points of `U` have the signed value of `u` in each
coordinate, each quotient lies in the embedded residue field. -/
@[expose] def rvNormalize {n : ℕ} (U : Set (Fin n → RV0 O)) (u : Fin n → RV0 O) :
    Set (Fin n → Residue O) :=
  (fun t i => rvResidue O (t i / u i)) '' U

variable {O}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rvUnsignedValue_eq_zero_iff (t : RV0 O) : unsignedValue O t = 0 ↔ t = 0 :=
  map_eq_zero (unsignedValue O)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rvResidue_mul_of_mem {s t : RV0 O} (hs : s ∈ Set.range (residueRV O))
    (ht : t ∈ Set.range (residueRV O)) : rvResidue O (s * t) = rvResidue O s * rvResidue O t := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  rw [← residueRV_mul, rvResidue_residueRV, rvResidue_residueRV, rvResidue_residueRV]

set_option linter.style.haveILetI false in
/-- Changing the point `u ∈ U` used for normalization multiplies each
coordinate of `U / u` by a positive residue. -/
theorem rvNormalize_eq_image_mul {n : ℕ} {U : Set (Fin n → RV0 O)}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, signedValueLabel O hO (x i) = signedValueLabel O hO (y i))
    {u u' : Fin n → RV0 O} (hu : u ∈ U) (hu' : u' ∈ U) :
    ∃ c : Fin n → Residue O, (letI := residueLinearOrder O hO; ∀ i, 0 < c i) ∧
      rvNormalize O U u' = (fun r i => c i * r i) '' rvNormalize O U u := by
  classical
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := rvLinearOrder O hO
  have value (x y : Fin n → RV0 O) (hx : x ∈ U) (hy : y ∈ U) (i : Fin n) :
      unsignedValue O (x i) = unsignedValue O (y i) :=
    congrArg Prod.snd (hU x hx y hy i)
  have sign (x y : Fin n → RV0 O) (hx : x ∈ U) (hy : y ∈ U) (i : Fin n) :
      x i < 0 ↔ y i < 0 := by
    have h := congrArg Prod.fst (hU x hx y hy i)
    simp only [signedValueLabel] at h
    exact decide_eq_decide.mp h
  let c (i : Fin n) : Residue O := if u i = 0 then 1 else rvResidue O (u i / u' i)
  have zero_of (x : Fin n → RV0 O) (hx : x ∈ U) (i : Fin n) (h : u i = 0) : x i = 0 := by
    have hv := value x u hx hu i
    rw [h, map_zero] at hv
    exact (rvUnsignedValue_eq_zero_iff (x i)).mp hv
  have identity (t : Fin n → RV0 O) (ht : t ∈ U) (i : Fin n) :
      rvResidue O (t i / u' i) = c i * rvResidue O (t i / u i) := by
    by_cases h : u i = 0
    · simp only [c, h, ↓reduceIte, one_mul, zero_of t ht i h, zero_of u' hu' i h]
    · have hdiv : t i / u' i = (t i / u i) * (u i / u' i) := (div_mul_div_cancel₀ (G₀ := RV0 O) h).symm
      rw [hdiv, rvResidue_mul_of_mem (div_mem_residueRV_of_equal_unsignedValue O (value t u ht hu i))
        (div_mem_residueRV_of_equal_unsignedValue O (value u u' hu hu' i)), mul_comm]
      simp only [c, h, ↓reduceIte]
  refine ⟨c, ?_, ?_⟩
  · intro i
    by_cases h : u i = 0
    · simp only [c, h, ↓reduceIte]
      exact zero_lt_one
    · simp only [c, h, ↓reduceIte]
      have hmem := div_mem_residueRV_of_equal_unsignedValue O (value u u' hu hu' i)
      have hpos : (0 : RV0 O) < u i / u' i := by
        obtain ⟨x, hx⟩ := rv_surjective O (u i)
        obtain ⟨y, hy⟩ := rv_surjective O (u' i)
        have hx0 : x ≠ 0 := fun h0 => h (hx ▸ h0 ▸ map_zero (rv O))
        have hy0 : y ≠ 0 := by
          intro h0
          have := zero_of u' hu' i
          have hv := value u' u hu' hu i
          rw [← hy, h0, map_zero, map_zero] at hv
          exact h ((rvUnsignedValue_eq_zero_iff (u i)).mp hv.symm)
        have hs : x < 0 ↔ y < 0 := by
          have := sign u u' hu hu' i
          rwa [← hx, ← hy, rv_lt_zero_iff O hO, rv_lt_zero_iff O hO] at this
        rw [← hx, ← hy, ← map_div₀ (G₀ := K) (G₀' := RV0 O) (rv O), zero_lt_rv_iff O hO]
        rcases lt_or_gt_of_ne hx0 with hxn | hxp
        · exact div_pos_of_neg_of_neg hxn (hs.mp hxn)
        · exact div_pos hxp (lt_of_le_of_ne (not_lt.mp fun hyn => (hxp.not_gt (hs.mpr hyn)))
            hy0.symm)
      have hres := residueRV_rvResidue_of_mem_range O hmem
      have hmono := (residueRV_strictMono O hO).lt_iff_lt (a := 0) (b := rvResidue O (u i / u' i))
      rw [residueRV_zero, hres] at hmono
      exact hmono.mp hpos
  · unfold rvNormalize
    rw [Set.image_image]
    exact Set.image_congr fun t ht => funext fun i => identity t ht i

set_option linter.style.haveILetI false in
/-- Remark 2.30: when all points of `U` have the same signed value in
each coordinate, whether `U / u` is an o-minimal cell does not depend on
the choice of `u ∈ U`. -/
theorem isResidueCell_rvNormalize_iff (F : OrderedFieldTerms L)
    (hF : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    {n : ℕ} {U : Set (Fin n → RV0 O)}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, signedValueLabel O hO (x i) = signedValueLabel O hO (y i))
    {u u' : Fin n → RV0 O} (hu : u ∈ U) (hu' : u' ∈ U) :
    IsResidueCell L O hO (rvNormalize O U u) ↔ IsResidueCell L O hO (rvNormalize O U u') := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := rvNormalize_eq_image_mul hU hu hu'
    rw [he]
    exact h.image_mul F hF hc
  · intro h
    obtain ⟨c, hc, he⟩ := rvNormalize_eq_image_mul hU hu' hu
    rw [he]
    exact h.image_mul F hF hc

variable (L O hO)

/-- Remark 2.30: a set of leading-term tuples with one signed value in
each coordinate is a cell if `U / u` is an o-minimal cell for some
`u ∈ U`. -/
@[expose] def IsRVCell {n : ℕ} (U : Set (Fin n → RV0 O)) : Prop :=
  ∃ u ∈ U, IsResidueCell L O hO (rvNormalize O U u)

set_option linter.style.haveILetI false in
/-- The definition of an RV cell in Remark 2.30 does not depend on the
choice of `u`: if `U` is a cell then `U / u` is an o-minimal cell for
every `u ∈ U`. -/
theorem isRVCell_iff_forall (F : OrderedFieldTerms L)
    (hF : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    {n : ℕ} {U : Set (Fin n → RV0 O)}
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, signedValueLabel O hO (x i) = signedValueLabel O hO (y i)) :
    IsRVCell L O hO U ↔ (U.Nonempty ∧ ∀ u ∈ U, IsResidueCell L O hO (rvNormalize O U u)) := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, hu⟩, fun u' hu' => (isResidueCell_rvNormalize_iff F hF hU hu hu').mp h⟩
  · rintro ⟨⟨u, hu⟩, h⟩
    exact ⟨u, hu, h u hu⟩

end Residue

section Euler

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, v}} [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)]
  {E : Type w} (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)

/-- Remark 2.30: for a definable set `U` whose points have the signed
value of `u ∈ U` in each coordinate, the multiplicative translation
`U / u` is a residue normal form of `U`. -/
theorem isResidueNormalForm_rvNormalize {n : ℕ} {U : Set (Fin n → RV0 O)}
    (hA : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO power))
    (hUdef : SortedDefinableOver (canonicalStructure (L := L) O hO power) (fun _ => Set.univ)
      {x : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | x .rv ∈ U})
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, signedValueLabel O hO (x i) = signedValueLabel O hO (y i))
    {u : Fin n → RV0 O} (hu : u ∈ U) :
    IsResidueNormalForm (L := L) O hO power U (rvNormalize O U u) := by
  let M := canonicalStructure (L := L) O hO power
  have value (x y : Fin n → RV0 O) (hx : x ∈ U) (hy : y ∈ U) (i : Fin n) :
      unsignedValue O (x i) = unsignedValue O (y i) :=
    congrArg Prod.snd (hU x hx y hy i)
  let g (t : U) : Fin n → RV0 O := fun j => t.val j / u j
  have hres (t : U) : residueRV O ∘ (fun j => rvResidue O (t.val j / u j)) = g t :=
    funext fun j => residueRV_rvResidue_of_mem_range O
      (div_mem_residueRV_of_equal_unsignedValue O (value t.val u t.property hu j))
  have hrange : Set.range g = embeddedResidueSet O (rvNormalize O U u) := by
    rw [embeddedResidueSet_eq_image, rvNormalize, Set.image_image]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, hres t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (hres ⟨t, ht⟩).symm⟩
  have hinj : Function.Injective g := by
    intro s t h
    apply Subtype.ext
    funext j
    have hj := congrFun h j
    change s.val j / u j = t.val j / u j at hj
    by_cases hu0 : u j = 0
    · have zero (x : U) : x.val j = 0 := by
        have hv := value x.val u x.property hu j
        rw [hu0, map_zero] at hv
        exact (rvUnsignedValue_eq_zero_iff (x.val j)).mp hv
      rw [zero s, zero t]
    · rw [← div_mul_cancel₀ (s.val j) hu0, hj, div_mul_cancel₀ (t.val j) hu0]
  have hgraph : SortedDefinableOver M (fun _ => Set.univ) (rvGraph g) := by
    let Domain := ∀ s, RVVariables (Fin n ⊕ Fin n) s → CanonicalSort O s
    let In : Set Domain := {a | (fun j => a .rv (.inl j)) ∈ U}
    let Divide (j : Fin n) : Set Domain := {a | a .rv (.inr j) = a .rv (.inl j) / u j}
    have hIn : SortedDefinableOver M (fun _ => Set.univ) In :=
      hUdef.pullback_relabel (W := RVVariables (Fin n ⊕ Fin n)) (fun s => match s with
        | .vf => id
        | .rv => Sum.inl)
    have hDivide (j : Fin n) : SortedDefinableOver M (fun _ => Set.univ) (Divide j) :=
      definable_rv_division_coordinate (L := L) (Var := RVVariables (Fin n ⊕ Fin n)) O hO power
        (A := fun _ => Set.univ) ⟨u j, Set.mem_univ _⟩ (.inl j) (.inr j)
    have h := hIn.inter (SortedDefinableOver.iInter hDivide)
    convert h using 1
    ext a
    rw [Set.mem_inter_iff, Set.mem_iInter]
    change (∃ x : U, x.val = a .rv ∘ Sum.inl ∧ g x = a .rv ∘ Sum.inr) ↔
      ((fun j => a .rv (.inl j)) ∈ U ∧ ∀ j, a .rv (.inr j) = a .rv (.inl j) / u j)
    constructor
    · rintro ⟨x, hx, hgx⟩
      have hx' : (fun j => a .rv (.inl j)) = x.val := hx.symm
      refine ⟨hx' ▸ x.property, fun j => ?_⟩
      have h1 := congrFun hgx j
      have h2 := congrFun hx j
      change x.val j / u j = a .rv (.inr j) at h1
      change x.val j = a .rv (.inl j) at h2
      rw [← h1, h2]
    · rintro ⟨ha, hdiv⟩
      refine ⟨⟨_, ha⟩, rfl, ?_⟩
      funext j
      exact (hdiv j).symm
  let e : U ≃ embeddedResidueSet O (rvNormalize O U u) :=
    (Equiv.ofInjective g hinj).trans
      (Equiv.subtypeEquivProp (congrArg (fun S : Set (Fin n → RV0 O) => (· ∈ S)) hrange))
  refine ⟨(hA _).mpr ?_, e, hgraph⟩
  have h := definable_range_of_rvGraph (X := CanonicalSort O) (I := Fin n) (J := Fin n) g hgraph
  rwa [hrange] at h

/-- Remark 2.30: the Euler characteristic of `U` is the o-minimal Euler
characteristic of `U / u` for any `u ∈ U`. -/
theorem finiteValueRVEulerCharacteristic_eq_rvNormalize
    (χ : ∀ I : Type, Set (I → Residue O) → ℤ)
    (hχ : ∀ {I J : Type} [Finite I] [Finite J] {R : Set (I → Residue O)} {S : Set (J → Residue O)},
      (Set.univ : Set (Residue O)).Definable L R → (Set.univ : Set (Residue O)).Definable L S →
      ResidueDefinablyEquivalent (L := L) O R S → χ I R = χ J S)
    {n : ℕ} (U : Set (Fin n → RV0 O))
    [Finite (Set.range (fun x : U => unsignedValue O ∘ x.val))]
    (hA : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO power))
    (hUdef : SortedDefinableOver (canonicalStructure (L := L) O hO power) (fun _ => Set.univ)
      {x : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | x .rv ∈ U})
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, signedValueLabel O hO (x i) = signedValueLabel O hO (y i))
    {u : Fin n → RV0 O} (hu : u ∈ U) :
    finiteValueRVEulerCharacteristic O hO power χ U hA hUdef = χ (Fin n) (rvNormalize O U u) :=
  finiteValueRVEulerCharacteristic_eq_normalForm O hO power χ hχ U hA hUdef
    (isResidueNormalForm_rvNormalize O hO power hA hUdef hU hu)

end Euler

section Canonical

variable {L : Language.{u, v}} {E : Type w} [Field E] {T : L.Theory}
  {Tconvex : (convexLanguage L).Theory} {F : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)}

set_option linter.style.haveILetI false in
/-- Remark 2.30 in a canonical model: the cell condition on `U / u` does
not depend on the choice of `u ∈ U`. -/
theorem CanonicalQEModel.isResidueCell_rvNormalize_iff {K : Type z}
    (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.residueStructure
    ∀ {n : ℕ} {U : Set (Fin n → RV0 d.ring)},
      (∀ x ∈ U, ∀ y ∈ U, ∀ i,
        signedValueLabel d.ring d.convex (x i) = signedValueLabel d.ring d.convex (y i)) →
      ∀ {u u' : Fin n → RV0 d.ring}, u ∈ U → u' ∈ U →
        (IsResidueCell L d.ring d.convex (rvNormalize d.ring U u) ↔
          IsResidueCell L d.ring d.convex (rvNormalize d.ring U u')) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.residueStructure
  intro n U hU u u' hu hu'
  exact GeneralizedEuler.Section2.isResidueCell_rvNormalize_iff F (d.residueOrderedTerms hd)
    hU hu hu'

end Canonical

end GeneralizedEuler.Section2
