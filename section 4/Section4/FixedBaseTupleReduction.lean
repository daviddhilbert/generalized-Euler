module

public import Section4.TupleFibers
public import Section4.SignedShears
public import Section4.FixedBaseValueSection
public import Section4.FixedBaseFiberPartition
public import Section4.CanonicalChartMaps
public import Section2.RVMonomials
import all Section4.Objects
import all Section4.TupleFibers
import all Section4.SignedShears
import all Section4.SignedRectangleFactors
import all Section4.FixedBaseValueSection
import all Section4.FixedBaseFiberPartition
import all Section4.CanonicalChartMaps
import all Section2.RVSplitCoordinates
import all Section2.RVVectorSpace

/-! Lemma 4.18 over the fixed base. Let `U` be a nonempty subset of the full
fiber `γ♯` of a tuple of signed values, definable over another tuple `β` of
signed values: it is the common slice `Ũ_w` of one fixed-base definable family
for all `w ∈ β♯`. The signed shears of Section 4 preserve `U`, so the linear
algebra of `TupleFibers` applies to its positive normalization. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder

set_option backward.isDefEq.respectTransparency false

section Signs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (O : ValuationSubring K)
  (hO : IsOrderConvex O)

local notation "lab" => signedLabel O hO

/-- The full fiber `γ♯` of a tuple of signed values, for any index type. -/
def labelFiber {ι : Type*} (γ : ι → SignedValueGroup O) : Set (ι → RV0 O) :=
  {x | ∀ j, x j ≠ 0 ∧ lab (x j) = γ j}

theorem signTypeUnits_cases (ε : SignTypeˣ) : ε = 1 ∨ ε = -1 := by
  rcases h : ε.val with _ | _ | _
  · exact (ε.ne_zero h).elim
  · exact Or.inr (Units.ext h)
  · exact Or.inl (Units.ext h)

/-- A base representative of a sign: `1` or `rv(-1)`. -/
def signRep (ε : SignTypeˣ) : RV0 O := by
  classical
  exact if ε = 1 then 1 else rv O (-1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signRep_mul_self (ε : SignTypeˣ) : signRep O ε * signRep O ε = 1 := by
  unfold signRep
  split
  · exact one_mul (M := RV0 O) 1
  · rw [← map_mul,neg_one_mul,neg_neg,map_one]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signRep_ne_zero (ε : SignTypeˣ) : signRep O ε ≠ 0 := by
  intro h
  have := signRep_mul_self O ε
  rw [h,zero_mul (M₀ := RV0 O)] at this
  have one : rv O (1 : K) ≠ 0 := (rv_eq_zero_iff O).not.mpr one_ne_zero
  rw [map_one] at one
  exact one this.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signRep_one : signRep O 1 = 1 := by
  simp [signRep]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signRep_neg_one : signRep O (-1) = rv O (-1) := by
  have : (-1 : SignTypeˣ) ≠ 1 := by decide
  simp [signRep,this]

theorem signRep_label (ε : SignTypeˣ) : lab (signRep O ε) = (ε,1) := by
  rcases signTypeUnits_cases ε with rfl | rfl
  · rw [signRep_one]
    have := signedLabel_code O hO (1 : PositiveRV O)
    rw [positiveRVToRV0_one] at this
    rw [this]
    exact Prod.ext rfl (by simp [positiveValueLabel])
  · rw [signRep_neg_one]
    have nz : rv O (-1 : K) ≠ 0 := (rv_eq_zero_iff O).not.mpr (by norm_num)
    apply Prod.ext
    · rcases signTypeUnits_cases (lab (rv O (-1))).1 with h | h
      · have pos := (signedLabel_pos O hO nz).mp h
        rw [isPositiveRV_rv_iff O hO] at pos
        norm_num at pos
      · exact h
    · apply Units.ext
      change ((lab (rv O (-1))).2 : O.ValueGroup) = 1
      rw [← unsignedValue_of_signedLabel O hO _ nz,unsignedValue_rv,Valuation.map_neg,Valuation.map_one]

theorem signRep_mem {E : Type*} {J : Language} [J.Structure K] [J.Structure (Residue O)]
    {P : E → RV0 O → RV0 O} (S : SortedSubstructure (canonicalStructure (L := J) O hO P))
    (neg : rv O (-1) ∈ S.carrier .rv) (ε : SignTypeˣ) : signRep O ε ∈ S.carrier .rv := by
  classical
  unfold signRep
  split
  · exact S.closed .rvOne (fun i => i.elim0) (fun i => i.elim0)
  · exact neg

theorem label_positiveRV (x : PositiveRV O) : lab (positiveRVToRV0 O x) = (1,positiveValueMap O x) := by
  rw [signedLabel_code O hO]
  rfl

/-- A tuple of positive leading terms, with the signs of `γ` restored. -/
def signedPositive {ι : Type*} (γ : ι → SignedValueGroup O) (x : ι → Additive (PositiveRV O)) : ι → RV0 O :=
  fun j => signRep O (γ j).1 * positiveRVToRV0 O (x j).toMul

theorem signedPositive_mem {ι : Type*} (γ : ι → SignedValueGroup O) (x : ι → Additive (PositiveRV O)) :
    signedPositive O γ x ∈ labelFiber O hO γ ↔ ∀ j, positiveValueMap O (x j).toMul = (γ j).2 := by
  have nz (j) : signedPositive O γ x j ≠ 0 :=
    mul_ne_zero (signRep_ne_zero O _) (positiveRVToRV0_pos O _).ne_zero
  have lj (j) : lab (signedPositive O γ x j) = ((γ j).1,positiveValueMap O (x j).toMul) := by
    unfold signedPositive
    rw [signedLabel_mul O hO (signRep_ne_zero O _) (positiveRVToRV0_pos O _).ne_zero,signRep_label,
      label_positiveRV]
    exact Prod.ext (mul_one _) (one_mul _)
  constructor
  · intro h j
    have := (h j).2
    rw [lj] at this
    exact congrArg Prod.snd this
  · intro h j
    refine ⟨nz j,?_⟩
    rw [lj,h j]

theorem exists_signedPositive {ι : Type*} (γ : ι → SignedValueGroup O) {t : ι → RV0 O}
    (ht : t ∈ labelFiber O hO γ) :
    ∃ x : ι → Additive (PositiveRV O), signedPositive O γ x = t := by
  have pos (j) : IsPositiveRV O (signRep O (γ j).1 * t j) := by
    have nz := mul_ne_zero (signRep_ne_zero O (γ j).1) (ht j).1
    apply (signedLabel_pos O hO nz).mp
    rw [signedLabel_mul O hO (signRep_ne_zero O _) (ht j).1,signRep_label,(ht j).2]
    change (γ j).1 * (γ j).1 = 1
    rcases signTypeUnits_cases (γ j).1 with h | h <;> rw [h] <;> decide
  choose y hy using fun j => exists_positiveRV_of_positive O (pos j)
  refine ⟨fun j => Additive.ofMul (y j),funext fun j => ?_⟩
  change signRep O (γ j).1 * positiveRVToRV0 O (y j) = t j
  rw [hy,← mul_assoc (G := RV0 O),signRep_mul_self,one_mul (M := RV0 O)]

end Signs

section OldFiber

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {J : Language} [J.Structure K]
  (O : ValuationSubring K) [J.Structure (Residue O)] (hO : IsOrderConvex O) (P : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := J) O hO P))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO P) S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

local notation "N" => canonicalStructure (L := J) O hO P
local notation "lab" => signedLabel O hO

include witness in
/-- Each class of a definable equivalence relation with finitely many
classes contains a tuple of base points (Remark 4.1). -/
theorem key_class_base_point {n : ℕ} {ι : Type*} (key : (Fin n → RV0 O) → ι)
    (fin : (Set.range key).Finite)
    (classDef : ∀ x₀, (∀ i, x₀ i ∈ S.carrier .rv) → isRVSet N S {x | key x = key x₀})
    (x : Fin n → RV0 O) : ∃ x₀, (∀ i, x₀ i ∈ S.carrier .rv) ∧ key x₀ = key x := by
  classical
  let G := {c ∈ Set.range key | ∃ x₀, (∀ i, x₀ i ∈ S.carrier .rv) ∧ key x₀ = c}
  have hG : G.Finite := fin.subset fun _ h => h.1
  have := hG.to_subtype
  choose! x₀ old hx₀ using fun c (hc : c ∈ G) => hc.2
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin G
  let Z := (⋃ j : Fin m, {x | key x = key (x₀ (e.symm j).val)})ᶜ
  have hZ : isRVSet N S Z := (isRVSet_iUnion fun j => classDef _ (old _ (e.symm j).property)).compl
  have empty : Z = ∅ := by
    by_contra ne
    obtain ⟨x₁,hx₁,old₁⟩ := witness Z hZ (Set.nonempty_iff_ne_empty.mpr ne)
    have mem : key x₁ ∈ G := ⟨⟨x₁,rfl⟩,x₁,old₁,rfl⟩
    refine hx₁ (Set.mem_iUnion.mpr ⟨e ⟨key x₁,mem⟩,?_⟩)
    change key x₁ = key (x₀ (e.symm (e ⟨key x₁,mem⟩)).val)
    rw [Equiv.symm_apply_apply]
    exact (hx₀ _ mem).symm
  have notZ : x ∉ Z := empty ▸ Set.notMem_empty x
  have hx : x ∈ ⋃ j : Fin m, {x | key x = key (x₀ (e.symm j).val)} := by
    by_contra h
    exact notZ h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  exact ⟨_,old _ (e.symm j).property,hj.symm⟩

private theorem slice_left {p m : ℕ} {D : Set (Fin p ⊕ Fin m → RV0 O)} (hD : isRVSet N S D)
    (w : Fin p → RV0 O) (old : ∀ i, w i ∈ S.carrier .rv) : isRVSet N S {t | Sum.elim w t ∈ D} := by
  have h := rv_slice_at_base (isRVSet_precomp (Sum.swap : Fin p ⊕ Fin m → Fin m ⊕ Fin p) hD) w old
  convert h using 1
  ext t
  change _ ↔ Sum.elim t w ∘ Sum.swap ∈ D
  rw [show Sum.elim t w ∘ Sum.swap = Sum.elim w t from funext fun i => by cases i <;> rfl]
  rfl

/-- Fixed-base definability of the full fiber relation `x ∈ (lab ∘ y)♯`. -/
private theorem labelFiber_relation (p : ℕ) :
    isRVSet N S {q : Fin p ⊕ Fin p → RV0 O | q ∘ Sum.inr ∈ labelFiber O hO (lab ∘ q ∘ Sum.inl)} := by
  have h := signed_label_fiber_relation O hO P S p
  convert h using 1
  ext q
  change (∀ j, q (.inr j) ≠ 0 ∧ lab (q (.inr j)) = lab (q (.inl j))) ↔
    (∀ i, q (.inr i) ≠ 0) ∧ lab ∘ q ∘ Sum.inr = lab ∘ q ∘ Sum.inl
  rw [funext_iff]
  exact ⟨fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩,fun h j => ⟨h.1 j,h.2 j⟩⟩

private theorem iff_definable {I : Type} {A B : Set (I → RV0 O)} (ha : isRVSet N S A) (hb : isRVSet N S B) :
    isRVSet N S {x | x ∈ A ↔ x ∈ B} := by
  have h : isRVSet N S ((A ∩ B) ∪ (Aᶜ ∩ Bᶜ)) := (isRVSet_inter ha hb).union (isRVSet_inter ha.compl hb.compl)
  convert h using 1
  ext x
  change (_ ↔ _) ↔ (x ∈ A ∧ x ∈ B) ∨ (x ∉ A ∧ x ∉ B)
  tauto

private theorem imp_definable {I : Type} {A B : Set (I → RV0 O)} (ha : isRVSet N S A) (hb : isRVSet N S B) :
    isRVSet N S {x | x ∈ A → x ∈ B} := by
  have h : isRVSet N S (Aᶜ ∪ B) := ha.compl.union hb
  convert h using 1
  ext x
  change (_ → _) ↔ (x ∉ A ∨ x ∈ B)
  tauto

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})

include witness separate in
/-- The case of Lemma 4.18 with old values: a nonempty subset of `γ♯`
definable over `β`, where all of `γ` are values of base points, contains a
tuple of base points. The family is first made to depend on `w` only
through `β`; as `β` varies the slices inside `γ♯` take finitely many values
by residue--value separation, and Remark 4.1 names the class of `β`. -/
theorem family_old_fiber_point {p m : ℕ} (β : Fin p → SignedValueGroup O)
    (γ : Fin m → SignedValueGroup O) (old : ∀ i, ∃ u ∈ S.carrier .rv, u ≠ 0 ∧ lab u = γ i)
    (Ũ : Set (Fin p ⊕ Fin m → RV0 O)) (hŨ : isRVSet N S Ũ) (U : Set (Fin m → RV0 O))
    (family : ∀ w ∈ labelFiber O hO β, {t | Sum.elim w t ∈ Ũ} = U)
    (sub : U ⊆ labelFiber O hO γ) (ne : U.Nonempty) : ∃ x ∈ U, ∀ i, x i ∈ S.carrier .rv := by
  classical
  have finSigns : Finite SignTypeˣ := Finite.of_injective _ Units.val_injective
  choose u hu nu lu using old
  -- the full fiber of `γ`
  have hF : isRVSet N S (labelFiber O hO γ) := by
    have h := slice_left O hO P S (labelFiber_relation O hO P S m) u hu
    convert h using 1
    ext t
    change (∀ j, t j ≠ 0 ∧ lab (t j) = γ j) ↔ (∀ j, t j ≠ 0 ∧ lab (t j) = lab (u j))
    simp only [lu]
  -- the family depending only on the labels of `w`
  let V : Set (Fin p ⊕ Fin m → RV0 O) :=
    {z | ∀ w' : Fin p → RV0 O, w' ∈ labelFiber O hO (lab ∘ z ∘ Sum.inl) → Sum.elim w' (z ∘ Sum.inr) ∈ Ũ}
  have hV : isRVSet N S V := by
    let f1 : Fin p ⊕ Fin p → (Fin p ⊕ Fin m) ⊕ Fin p := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    let f2 : Fin p ⊕ Fin m → (Fin p ⊕ Fin m) ⊕ Fin p := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
    have h := isRVSet_forall (imp_definable O hO P S (isRVSet_precomp f1 (labelFiber_relation O hO P S p))
      (isRVSet_precomp f2 hŨ))
    convert h using 1
    ext z
    change (∀ w', _ → _) ↔ ∀ w', (Sum.elim z w' ∘ f1) ∘ Sum.inr ∈ labelFiber O hO (lab ∘ (Sum.elim z w' ∘ f1) ∘ Sum.inl) →
      Sum.elim z w' ∘ f2 ∈ Ũ
    have e2 (w' : Fin p → RV0 O) : Sum.elim z w' ∘ f2 = Sum.elim w' (z ∘ Sum.inr) :=
      funext fun i => by cases i <;> rfl
    simp only [e2]
    rfl
  have onBeta (w : Fin p → RV0 O) (hw : w ∈ labelFiber O hO β) : {t | Sum.elim w t ∈ V} = U := by
    have same : labelFiber O hO (lab ∘ w) = labelFiber O hO β := by
      rw [show lab ∘ w = β from funext fun j => (hw j).2]
    ext t
    change (∀ w', w' ∈ labelFiber O hO (lab ∘ w) → Sum.elim w' t ∈ Ũ) ↔ t ∈ U
    rw [same]
    constructor
    · intro h
      have := h w hw
      rw [← family w hw]
      exact this
    · intro h w' hw'
      rw [← family w' hw'] at h
      exact h
  -- the classes of `w`
  let key (w : Fin p → RV0 O) : Set (Fin m → RV0 O) := {t ∈ labelFiber O hO γ | Sum.elim w t ∈ V}
  obtain ⟨rb,hrb,hrep⟩ := exists_signed_representatives O hO T
  let rep (δ : Fin p → SignedValueGroup O) : Fin p → RV0 O := fun j => T.join (δ j).2 (rb (δ j).1)
  have keyRep (w : Fin p → RV0 O) : key w = key (rep (lab ∘ w)) := by
    have labels : lab ∘ rep (lab ∘ w) = lab ∘ w := funext fun j => (hrep _).2
    ext t
    change (t ∈ labelFiber O hO γ ∧ ∀ w', w' ∈ labelFiber O hO (lab ∘ w) → _) ↔
      (t ∈ labelFiber O hO γ ∧ ∀ w', w' ∈ labelFiber O hO (lab ∘ rep (lab ∘ w)) → _)
    rw [labels]
    rfl
  let W := {q : (Fin p ⊕ Fin m → O.ValueGroupˣ) × (Fin p ⊕ Fin m → Residue O) |
    (fun i => T.join (q.1 i) (q.2 i)) ∈ V}
  have hW : SeparatedSets (fun _ => True) (fun _ => True) W := separate _ hV
  let c₀ : Fin m → O.ValueGroupˣ := fun i => (γ i).2
  let fib (g : Fin p → O.ValueGroupˣ) (ε : Fin p → SignTypeˣ) : Set (Fin m → Residue O) :=
    {r | (Sum.elim g c₀,Sum.elim (rb ∘ ε) r) ∈ W}
  have fibFinite (ε) : (Set.range fun g => fib g ε).Finite := by
    have h := SeparatedSets.preimage (left' := fun _ => True) (right' := fun _ => True)
      (fun g : Fin p → O.ValueGroupˣ => Sum.elim g c₀)
      (fun r : Fin m → Residue O => Sum.elim (rb ∘ ε) r) (fun _ => trivial) (fun _ => trivial) hW
    exact finite_value_fibers h
  have keyFib (δ : Fin p → SignedValueGroup O) : key (rep δ) =
      labelFiber O hO γ ∩ {t | T.residueCoordinate ∘ t ∈ fib (fun j => (δ j).2) (fun j => (δ j).1)} := by
    ext t
    change (t ∈ labelFiber O hO γ ∧ Sum.elim (rep δ) t ∈ V) ↔ (t ∈ labelFiber O hO γ ∧ _)
    apply and_congr_right
    intro ht
    have codes : RVValueSection.valueCoordinate ∘ t = c₀ := funext fun i =>
      (valueCoordinate_eq_signedLabel O hO (t i)).trans (congrArg Prod.snd (ht i).2)
    change _ ↔ (fun i => T.join (Sum.elim (fun j => (δ j).2) c₀ i)
      (Sum.elim (rb ∘ fun j => (δ j).1) (T.residueCoordinate ∘ t) i)) ∈ V
    have split : (fun i => T.join (Sum.elim (fun j => (δ j).2) c₀ i)
        (Sum.elim (rb ∘ fun j => (δ j).1) (T.residueCoordinate ∘ t) i)) = Sum.elim (rep δ) t := by
      funext i
      cases i with
      | inl j => rfl
      | inr i =>
        change T.join (c₀ i) (T.residueCoordinate (t i)) = t i
        rw [← congrFun codes i]
        exact T.join_coordinates (t i)
    rw [split]
  have keyFinite : (Set.range key).Finite := by
    apply ((Set.finite_iUnion fibFinite).image
      (fun X => labelFiber O hO γ ∩ {t | T.residueCoordinate ∘ t ∈ X})).subset
    rintro _ ⟨w,rfl⟩
    refine ⟨fib (fun j => (lab (w j)).2) (fun j => (lab (w j)).1),
      Set.mem_iUnion.mpr ⟨_,⟨_,rfl⟩⟩,?_⟩
    rw [keyRep w,keyFib]
    rfl
  have classDef (w₀ : Fin p → RV0 O) (old₀ : ∀ i, w₀ i ∈ S.carrier .rv) :
      isRVSet N S {w | key w = key w₀} := by
    have slice := slice_left O hO P S hV w₀ old₀
    have h := isRVSet_forall (imp_definable O hO P S (isRVSet_precomp (Sum.inr : Fin m → Fin p ⊕ Fin m) hF)
      (iff_definable O hO P S hV (isRVSet_precomp (Sum.inr : Fin m → Fin p ⊕ Fin m) slice)))
    convert h using 1
    ext w
    change key w = key w₀ ↔ ∀ t, Sum.elim w t ∘ Sum.inr ∈ labelFiber O hO γ →
      (Sum.elim w t ∈ V ↔ Sum.elim w₀ (Sum.elim w t ∘ Sum.inr) ∈ V)
    simp only [Sum.elim_comp_inr]
    constructor
    · intro h t ht
      have := Set.ext_iff.mp h t
      exact (and_congr_right_iff.mp this) ht
    · intro h
      ext t
      exact and_congr_right (h t)
  obtain ⟨b,nb,hb⟩ : ∃ w : Fin p → RV0 O, (∀ j, w j ≠ 0) ∧ lab ∘ w = β := by
    choose w nw hw using fun j => signedLabel_rep O hO (β j)
    exact ⟨w,nw,funext hw⟩
  have hbβ : b ∈ labelFiber O hO β := fun j => ⟨nb j,congrFun hb j⟩
  obtain ⟨w₀,old₀,hw₀⟩ := key_class_base_point O hO P S @witness key keyFinite classDef b
  have keyU : key b = U := by
    ext t
    change (t ∈ labelFiber O hO γ ∧ t ∈ {t | Sum.elim b t ∈ V}) ↔ t ∈ U
    rw [onBeta b hbβ]
    exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  have hU : isRVSet N S U := by
    rw [← keyU,← hw₀]
    exact isRVSet_inter hF (slice_left O hO P S hV w₀ old₀)
  obtain ⟨x,hx,oldx⟩ := witness U hU ne
  exact ⟨x,hx,oldx⟩

end OldFiber

section Generic

variable {F T V : Type*} [Field F] [AddCommGroup T] [Module F T] [AddCommGroup V] [Module F V]
  (v : T →ₗ[F] V) (G : Submodule F V)

/-- `TupleFibers.dependent_coordinate` with the old values as a submodule
`G` of the value space; the conclusion records the dependence of the value
tuple modulo `G`. -/
theorem dependent_coordinate_mod {n : ℕ} (α : Fin n → V) (U : Set (Fin n → T))
    (invariant : ∀ L x, x ∈ U → shear v G L ∘ x ∈ U)
    (x y : Fin n → T) (hx : x ∈ fullFiber v α) (hy : y ∈ fullFiber v α)
    (hin : x ∈ U) (hout : y ∉ U) :
    ∃ i : Fin n, ∃ c : {j : Fin n // j ≠ i} → F, α i - ∑ j, c j • α j.val ∈ G := by
  classical
  change v ∘ x = α at hx
  change v ∘ y = α at hy
  have dep : ¬ LinearIndependent F (G.mkQ ∘ α) := by
    intro hi
    obtain ⟨L,hL⟩ := transitive_independent_fiber v G x y (hx.symm ▸ hi) (hx.trans hy.symm)
    exact hout (hL ▸ invariant L x hin)
  rw [linearIndependent_iff_notMem_span] at dep
  push Not at dep
  obtain ⟨i,hi⟩ := dep
  let other (j : {j : Fin n // j ≠ i}) := G.mkQ (α j.val)
  have eq : (G.mkQ ∘ α) '' (Set.univ \ {i}) = Set.range other := by
    ext t
    exact ⟨fun ⟨j,hj,he⟩ => ⟨⟨j,hj.2⟩,he⟩,
      fun ⟨j,he⟩ => ⟨j.val,⟨Set.mem_univ _,j.property⟩,he⟩⟩
  rw [eq] at hi
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hi
  have hz : G.mkQ (α i - ∑ j, c j • α j.val) = 0 := by
    rw [map_sub,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hc.symm
  exact ⟨i,c,(Submodule.Quotient.mk_eq_zero G).mp hz⟩

open scoped Classical in
/-- `TupleFibers.independent_coordinate_projection` with the old values as
a submodule `G` of the value space. -/
theorem independent_projection_mod {n : ℕ} (α : Fin n → V)
    (U : Set (Fin n → T)) (sub : U ⊆ fullFiber v α) (hne : U.Nonempty)
    (invariant : ∀ L x, x ∈ U → shear v G L ∘ x ∈ U) :
    ∃ I : Set (Fin n),
      (fun x : Fin n → T => fun j : I => x j) '' U = fullFiber v (fun j : I => α j) ∧
      ∀ i : Fin n, ∃ c : I → F, α i - ∑ j : I, c j • α j ∈ G := by
  classical
  let a := G.mkQ ∘ α
  obtain ⟨I,_,_,spans,indep⟩ := exists_linearIndepOn_extension
    (v := a) (linearIndepOn_empty F a) (Set.empty_subset (Set.univ : Set (Fin n)))
  refine ⟨I,?_,?_⟩
  · ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact funext fun j => congrFun (sub hx) j.val
    · intro ht
      obtain ⟨x,hx⟩ := hne
      let xI (j : I) := x j
      have hav : v ∘ xI = fun j : I => α j := funext fun j => congrFun (sub hx) j.val
      have hin : LinearIndependent F (G.mkQ ∘ v ∘ xI) := by
        rw [hav]; exact indep
      obtain ⟨L,hL⟩ := transitive_independent_fiber v G xI t hin (hav.trans (Eq.symm ht))
      exact ⟨_,invariant L x hx,hL⟩
  · intro i
    have hi := spans (Set.mem_image_of_mem a (Set.mem_univ i))
    rw [Set.image_eq_range] at hi
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hi
    have hz : G.mkQ (α i - ∑ j : I, c j • α j) = 0 := by
      rw [map_sub,map_sum]; simp only [map_smul]
      exact sub_eq_zero.mpr hc.symm
    exact ⟨c,(Submodule.Quotient.mk_eq_zero G).mp hz⟩

end Generic

section Shears

variable {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)) (hs : v.comp s = LinearMap.id)
  {J : Language} [J.Structure K] [J.Structure (Residue O)] (hO : IsOrderConvex O)
  (P : F → RV0 O → RV0 O) (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)),
    positiveRVToRV0 O (e • x).toMul = P e (positiveRVToRV0 O x.toMul))
  (S : SortedSubstructure (canonicalStructure (L := J) O hO P)) (neg : rv O (-1) ∈ S.carrier .rv)
  (qe : ∀ {I : Type} (φ : SortedFormula J F (FullRVVariables S I)),
    ∃ q : SortedFormula J F (FullRVVariables S I), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO P) x ↔ φ.realize (canonicalStructure (L := J) O hO P) x)

local notation "N" => canonicalStructure (L := J) O hO P
local notation "lab" => signedLabel O hO
local notation "Gb" => fixedBaseValueSubmodule O S v powers
local notation "Wb" => positiveRVBase O S powers

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
private theorem rv_mul_mem {a b : RV0 O} (ha : a ∈ S.carrier .rv) (hb : b ∈ S.carrier .rv) :
    a * b ∈ S.carrier .rv := by
  let args : SortedArgs (CanonicalSort O) [.rv, .rv] := Fin.cases a (Fin.cases b (fun i => i.elim0))
  exact S.closed .rvMul args (fun i => Fin.cases ha (Fin.cases hb (fun j => j.elim0)) i)

omit [J.Structure K] [J.Structure (Residue O)] in
/-- A signed shear preserves zero and signed values. -/
theorem signedShear_label (G : Submodule F (Additive O.ValueGroupˣ))
    (L : (Additive O.ValueGroupˣ ⧸ G) →ₗ[F] v.ker) (t : RV0 O) :
    lab (signedShear v hv s hs G L t) = lab t ∧ (signedShear v hv s hs G L t ≠ 0 ↔ t ≠ 0) := by
  let old := linearValueSection v hv s hs
  let new := linearValueSection v hv _ (shearedSection_rightInverse v s hs G L)
  have e (x : RV0 O) : signedShear v hv s hs G L x = changeSection old new x := rfl
  let _ := rvLinearOrder O hO
  have z : changeSection old new 0 = 0 := map_zero (changeSectionEquiv old new)
  have lt : changeSection old new t < 0 ↔ t < 0 := by
    have h1 := changeSection_order old new hO t 0
    have h2 := changeSection_order old new hO 0 t
    rw [z] at h1 h2
    rw [lt_iff_le_not_ge,lt_iff_le_not_ge]
    exact and_congr h1 (not_congr h2)
  have sv : signedValue O hO (changeSection old new t) = signedValue O hO t :=
    (signedValue_eq_iff O hO _ _).mpr ⟨changeSection_value old new t,lt⟩
  refine ⟨?_,?_⟩
  · rw [e]
    unfold signedLabel
    rw [sv]
  · rw [e]
    constructor
    · intro h ht
      exact h (ht ▸ z)
    · intro ht h
      exact ht ((changeSectionEquiv old new).injective (h.trans z.symm))

include neg in
theorem signedShear_fixes_base (L : (Additive O.ValueGroupˣ ⧸ Gb) →ₗ[F] v.ker) (a : S.carrier .rv) :
    signedShear v hv s hs Gb L a.val = a.val :=
  signedShear_base v hv s hs Gb L _ (valueCoordinate_mem_fixedBaseValueSubmodule O S v hv powers neg a)

include neg qe g agrees units clamp in
/-- A set definable over the signed value tuple `β` is preserved by every
signed shear over the base: the shear fixes the family and `β♯`. -/
theorem family_shear_invariant {p m : ℕ} (β : Fin p → SignedValueGroup O)
    (Ũ : Set (Fin p ⊕ Fin m → RV0 O)) (hŨ : isRVSet N S Ũ) (U : Set (Fin m → RV0 O))
    (family : ∀ w ∈ labelFiber O hO β, {t | Sum.elim w t ∈ Ũ} = U)
    (L : (Additive O.ValueGroupˣ ⧸ Gb) →ₗ[F] v.ker) {x : Fin m → RV0 O} (hx : x ∈ U) :
    signedShear v hv s hs Gb L ∘ x ∈ U := by
  obtain ⟨b,hb⟩ : ∃ w : Fin p → RV0 O, w ∈ labelFiber O hO β := by
    choose w nw hw using fun j => signedLabel_rep O hO (β j)
    exact ⟨w,fun j => ⟨nw j,hw j⟩⟩
  let σ := signedShear v hv s hs Gb L
  have fixed (a : S.carrier .rv) : σ.toEquiv a.val = a.val := signedShear_fixes_base v hv s hs hO P powers S neg L a
  have hbx : Sum.elim b x ∈ Ũ := by
    rw [← family b hb] at hx
    exact hx
  have h := ((signedShear_reduct (J := J) v hv s hs Gb L hO g P agrees units clamp powers).setInvariant
    S fixed qe hŨ (Sum.elim b x)).mpr hbx
  have hσb : σ ∘ b ∈ labelFiber O hO β := fun j =>
    ⟨(signedShear_label v hv s hs hO Gb L (b j)).2.mpr (hb j).1,
      (signedShear_label v hv s hs hO Gb L (b j)).1.trans (hb j).2⟩
  rw [← family _ hσb]
  change Sum.elim (σ ∘ b) (σ ∘ x) ∈ Ũ
  convert h using 1
  funext i
  cases i <;> rfl

include neg in
theorem signedShear_signedPositive {ι : Type*} (γ : ι → SignedValueGroup O)
    (L : (Additive O.ValueGroupˣ ⧸ Gb) →ₗ[F] v.ker) (x : ι → Additive (PositiveRV O)) :
    signedShear v hv s hs Gb L ∘ signedPositive O γ x = signedPositive O γ (shear v Gb L ∘ x) := by
  funext j
  change signedShear v hv s hs Gb L (signRep O (γ j).1 * positiveRVToRV0 O (x j).toMul) = _
  rw [map_mul,signedShear_positive]
  congr 1
  exact signedShear_fixes_base v hv s hs hO P powers S neg L ⟨_,signRep_mem O hO S neg _⟩

omit [J.Structure K] [J.Structure (Residue O)] in
include hv in
theorem signedPositive_label {ι : Type*} (γ : ι → SignedValueGroup O) (x : ι → Additive (PositiveRV O)) :
    signedPositive O γ x ∈ labelFiber O hO γ ↔ v ∘ x = fun j => Additive.ofMul (γ j).2 := by
  rw [signedPositive_mem,funext_iff]
  refine forall_congr' fun j => ?_
  change _ ↔ v (x j) = _
  rw [hv]
  exact ⟨fun h => congrArg Additive.ofMul h,fun h => Additive.ofMul.injective h⟩

include powers in
omit [J.Structure K] [J.Structure (Residue O)] [Module F (Additive O.ValueGroupˣ)] in
theorem positiveRV_affine {X : Type*} [Fintype X] (u : Additive (PositiveRV O)) (c : X → F)
    (x : X → Additive (PositiveRV O)) :
    positiveRVToRV0 O (u + ∑ j, c j • x j).toMul =
      positiveRVToRV0 O u.toMul * ∏ j, P (c j) (positiveRVToRV0 O (x j).toMul) := by
  change positiveCode O (u + ∑ j, c j • x j).toMul = _
  rw [toMul_add,map_mul,toMul_sum,map_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ => powers (c j) (x j)

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- Graphs of signed monomial maps with base coefficients are definable
over the base. -/
theorem signed_monomial_graph_definable {X Y : Type} [Fintype X] [Finite Y]
    (a : Y → RV0 O) (ha : ∀ y, a y ∈ S.carrier .rv) (b : X → RV0 O) (hb : ∀ x, b x ∈ S.carrier .rv)
    (c : Y → X → F) :
    isRVSet N S {w : X ⊕ Y → RV0 O | ∀ y, w (.inr y) = a y * ∏ x, P (c y x) (b x * w (.inl x))} := by
  let V := RVVariables (X ⊕ Y)
  let rows (y : Y) : Set (∀ s, V s → CanonicalSort O s) :=
    {w | w .rv (.inr y) = a y * ∏ x, P (c y x) (b x * w .rv (.inl x))}
  have hr (y : Y) : SortedDefinableOver N S.carrier (rows y) := by
    let Var := fun s => (S.carrier s : Type _) ⊕ V s
    let intercept : SortedTerm J F Var .rv := .var (.inl ⟨a y,ha y⟩)
    let vars (x : X) : SortedTerm J F Var .rv := rvMulTerm (.var (.inl ⟨b x,hb x⟩)) (.var (.inr (.inl x)))
    let row := rvMonomialTerm intercept (c y) vars (Finset.univ : Finset X).toList
    let out : SortedTerm J F Var .rv := .var (.inr (.inr y))
    refine ⟨.equal out row,fun w => ?_⟩
    change w .rv (.inr y) = _ ↔ w .rv (.inr y) = row.realize N (fun s => Sum.elim Subtype.val (w s))
    rw [realize_rvMonomialTerm]
    simp only [vars,realize_rvMulTerm]
    change _ ↔ w .rv (.inr y) = a y * ((Finset.univ : Finset X).toList.map
      (fun x => P (c y x) (b x * w .rv (.inl x)))).prod
    rw [Finset.prod_map_toList (M := RV0 O)]
  have h := SortedDefinableOver.iInter hr
  unfold isRVSet
  convert h using 1
  ext w
  simp only [Set.mem_iInter]
  rfl

include hv s hs neg qe g agrees units clamp in
/-- The positive normalization of a set definable over `β` inside `γ♯`
is preserved by all the linear shears over the base. -/
theorem positive_normalization_invariant {p m : ℕ} (β : Fin p → SignedValueGroup O)
    (γ : Fin m → SignedValueGroup O)
    (Ũ : Set (Fin p ⊕ Fin m → RV0 O)) (hŨ : isRVSet N S Ũ) (U : Set (Fin m → RV0 O))
    (family : ∀ w ∈ labelFiber O hO β, {t | Sum.elim w t ∈ Ũ} = U) :
    ∀ L x, x ∈ {x | signedPositive O γ x ∈ U} →
      shear v Gb L ∘ x ∈ {x | signedPositive O γ x ∈ U} := by
  intro L x hx
  have h := family_shear_invariant v hv s hs hO P g agrees units clamp powers S neg qe β Ũ hŨ U family L hx
  rw [signedShear_signedPositive v hv s hs hO P powers S neg γ L x] at h
  exact h

include hv powers in
/-- A signed monomial with a base coefficient sends a full fiber into the
full fiber of the value it attains. -/
theorem signed_monomial_mem {X : Type} [Fintype X] (δ : X → SignedValueGroup O) (ε : SignedValueGroup O)
    (u : Additive (PositiveRV O)) (c : X → F)
    (spec : ∀ t : X → Additive (PositiveRV O), (∀ j, v (t j) = Additive.ofMul (δ j).2) →
      v (u + ∑ j, c j • t j) = Additive.ofMul ε.2)
    (t : X → RV0 O) (ht : t ∈ labelFiber O hO δ) :
    signRep O ε.1 * positiveRVToRV0 O u.toMul * ∏ j, P (c j) (signRep O (δ j).1 * t j) ≠ 0 ∧
      lab (signRep O ε.1 * positiveRVToRV0 O u.toMul * ∏ j, P (c j) (signRep O (δ j).1 * t j)) = ε := by
  obtain ⟨x,rfl⟩ := exists_signedPositive O hO δ ht
  have hx := congrFun ((signedPositive_label v hv hO δ x).mp ht)
  have eq : signRep O ε.1 * positiveRVToRV0 O u.toMul * ∏ j, P (c j) (signRep O (δ j).1 * signedPositive O δ x j) =
      signedPositive O (fun _ : Unit => ε) (fun _ => u + ∑ j, c j • x j) () := by
    change _ = signRep O ε.1 * positiveRVToRV0 O (u + ∑ j, c j • x j).toMul
    rw [positiveRV_affine P powers,mul_assoc (G := RV0 O)]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    change P (c j) (signRep O (δ j).1 * (signRep O (δ j).1 * positiveRVToRV0 O (x j).toMul)) = _
    rw [← mul_assoc (G := RV0 O),signRep_mul_self,one_mul (M := RV0 O)]
  rw [eq]
  exact (signedPositive_label v hv hO (fun _ : Unit => ε) (fun _ => u + ∑ j, c j • x j)).mpr
    (funext fun _ => spec x hx) ()

include v hv s hs powers neg qe g agrees units clamp in
/-- The first assertion of Lemma 4.18 over the fixed base. If `U ⊆ γ♯` is
nonempty, proper and definable over `β`, then for some coordinate `i`
there is a fixed-base definable map `h` (a signed monomial with a base
coefficient) with `h t ∈ γᵢ♯` for every `t` in the full fiber of the
other coordinates; thus `γᵢ♯` contains a `t`-definable point. -/
theorem fixed_base_dependent_coordinate {p m : ℕ} (β : Fin p → SignedValueGroup O)
    (γ : Fin m → SignedValueGroup O)
    (Ũ : Set (Fin p ⊕ Fin m → RV0 O)) (hŨ : isRVSet N S Ũ) (U : Set (Fin m → RV0 O))
    (family : ∀ w ∈ labelFiber O hO β, {t | Sum.elim w t ∈ Ũ} = U)
    (sub : U ⊆ labelFiber O hO γ) (ne : U.Nonempty) (proper : U ≠ labelFiber O hO γ) :
    ∃ (i : Fin m) (h : ({j // j ≠ i} → RV0 O) → RV0 O),
      isRVSet N S {w : {j // j ≠ i} ⊕ Unit → RV0 O | w (.inr ()) = h (w ∘ Sum.inl)} ∧
      ∀ t ∈ labelFiber O hO (fun j : {j // j ≠ i} => γ j), h t ≠ 0 ∧ lab (h t) = γ i := by
  classical
  let α : Fin m → Additive O.ValueGroupˣ := fun j => Additive.ofMul (γ j).2
  let Up : Set (Fin m → Additive (PositiveRV O)) := {x | signedPositive O γ x ∈ U}
  have invP := positive_normalization_invariant v hv s hs hO P g agrees units clamp powers S neg qe β γ
    Ũ hŨ U family
  obtain ⟨x₀,hx₀⟩ := ne
  obtain ⟨t₀,ht₀,hout⟩ : ∃ t ∈ labelFiber O hO γ, t ∉ U := by
    by_contra h
    push Not at h
    exact proper (Set.Subset.antisymm sub h)
  obtain ⟨x,rfl⟩ := exists_signedPositive O hO γ (sub hx₀)
  obtain ⟨y,rfl⟩ := exists_signedPositive O hO γ ht₀
  have hxF : x ∈ fullFiber v α := (signedPositive_label v hv hO γ x).mp (sub hx₀)
  have hyF : y ∈ fullFiber v α := (signedPositive_label v hv hO γ y).mp ht₀
  obtain ⟨i,c,hc⟩ := dependent_coordinate_mod v Gb α Up invP x y hxF hyF hx₀ hout
  obtain ⟨u,hu,hvu⟩ := Submodule.mem_map.mp hc
  have spec (t : {j // j ≠ i} → Additive (PositiveRV O)) (ht : ∀ j, v (t j) = Additive.ofMul (γ j.val).2) :
      v (u + ∑ j, c j • t j) = Additive.ofMul (γ i).2 := by
    rw [map_add,map_sum,hvu]
    simp only [map_smul,ht]
    exact sub_add_cancel _ _
  let a := signRep O (γ i).1 * positiveRVToRV0 O u.toMul
  have ha : a ∈ S.carrier .rv := rv_mul_mem hO P S (signRep_mem O hO S neg _) hu
  let h (t : {j // j ≠ i} → RV0 O) : RV0 O := a * ∏ j, P (c j) (signRep O (γ j.val).1 * t j)
  refine ⟨i,h,?_,fun t ht => signed_monomial_mem v hv hO P powers (fun j : {j // j ≠ i} => γ j) (γ i)
    u c spec t ht⟩
  have graph := signed_monomial_graph_definable hO P S (X := {j // j ≠ i}) (Y := Unit) (fun _ => a)
    (fun _ => ha) (fun j => signRep O (γ j.val).1) (fun j => signRep_mem O hO S neg _) (fun _ => c)
  convert graph using 1
  ext w
  exact ⟨fun hw _ => hw,fun hw => hw ()⟩

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO P) S D → D.Nonempty → ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include v hv s hs powers neg qe g agrees units clamp separate witness in
/-- The consequence in Lemma 4.18 over the fixed base. A nonempty subset
`U ⊆ γ♯` definable over `β` either contains a tuple of base points, or
there is a nonempty subtuple `γ_*` of `γ` such that `U` projects onto
`γ_*♯` and a fixed-base definable map (signed monomials with base
coefficients) sends `γ_*♯` into `(γ ∖ γ_*)♯`. -/
theorem fixed_base_tuple_reduction {p m : ℕ} (β : Fin p → SignedValueGroup O)
    (γ : Fin m → SignedValueGroup O)
    (Ũ : Set (Fin p ⊕ Fin m → RV0 O)) (hŨ : isRVSet N S Ũ) (U : Set (Fin m → RV0 O))
    (family : ∀ w ∈ labelFiber O hO β, {t | Sum.elim w t ∈ Ũ} = U)
    (sub : U ⊆ labelFiber O hO γ) (ne : U.Nonempty) :
    (∃ x ∈ U, ∀ i, x i ∈ S.carrier .rv) ∨
    ∃ I : Set (Fin m), I.Nonempty ∧
      (fun x : Fin m → RV0 O => fun j : I => x j) '' U = labelFiber O hO (fun j : I => γ j) ∧
      ∃ f : (I → RV0 O) → ({j // j ∉ I} → RV0 O),
        isRVSet N S {w : I ⊕ {j // j ∉ I} → RV0 O | w ∘ Sum.inr = f (w ∘ Sum.inl)} ∧
        Set.MapsTo f (labelFiber O hO (fun j : I => γ j)) (labelFiber O hO (fun j : {j // j ∉ I} => γ j)) := by
  classical
  let α : Fin m → Additive O.ValueGroupˣ := fun j => Additive.ofMul (γ j).2
  let Up : Set (Fin m → Additive (PositiveRV O)) := {x | signedPositive O γ x ∈ U}
  have invP := positive_normalization_invariant v hv s hs hO P g agrees units clamp powers S neg qe β γ
    Ũ hŨ U family
  have subP : Up ⊆ fullFiber v α := fun x hx => (signedPositive_label v hv hO γ x).mp (sub hx)
  have neP : Up.Nonempty := by
    obtain ⟨x₀,hx₀⟩ := ne
    obtain ⟨x,rfl⟩ := exists_signedPositive O hO γ (sub hx₀)
    exact ⟨x,hx₀⟩
  obtain ⟨I,proj,mono⟩ := independent_projection_mod v Gb α Up subP neP invP
  choose c hc using mono
  choose u hu hvu using fun i => Submodule.mem_map.mp (hc i)
  have spec (i : Fin m) (t : I → Additive (PositiveRV O)) (ht : ∀ j : I, v (t j) = Additive.ofMul (γ j.val).2) :
      v (u i + ∑ j, c i j • t j) = Additive.ofMul (γ i).2 := by
    rw [map_add,map_sum,hvu]
    simp only [map_smul,ht]
    exact sub_add_cancel _ _
  rcases I.eq_empty_or_nonempty with hI | hI
  · left
    refine family_old_fiber_point O hO P S @witness T @separate β γ (fun i => ?_) Ũ hŨ U family sub ne
    have : IsEmpty I := Set.isEmpty_coe_sort.mpr hI
    have hu' := spec i isEmptyElim (fun j => isEmptyElim j)
    rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hu'
    refine ⟨signRep O (γ i).1 * positiveRVToRV0 O (u i).toMul,
      rv_mul_mem hO P S (signRep_mem O hO S neg _) (hu i),?_⟩
    exact (signedPositive_label v hv hO (fun _ : Unit => γ i) (fun _ => u i)).mpr (funext fun _ => hu') ()
  · right
    refine ⟨I,hI,?_,?_⟩
    · ext t
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact fun j => sub hx j.val
      · intro ht
        obtain ⟨x',rfl⟩ := exists_signedPositive O hO _ ht
        have hx' : x' ∈ fullFiber v (fun j : I => α j) := (signedPositive_label v hv hO _ x').mp ht
        rw [← proj] at hx'
        obtain ⟨xp,hxp,hxe⟩ := hx'
        refine ⟨signedPositive O γ xp,hxp,funext fun j => ?_⟩
        change signRep O (γ j.val).1 * positiveRVToRV0 O (xp j.val).toMul =
          signRep O (γ j.val).1 * positiveRVToRV0 O (x' j).toMul
        rw [← hxe]
    · let a (j : {j // j ∉ I}) := signRep O (γ j.val).1 * positiveRVToRV0 O (u j.val).toMul
      have ha (j) : a j ∈ S.carrier .rv := rv_mul_mem hO P S (signRep_mem O hO S neg _) (hu j.val)
      let f (t : I → RV0 O) (j : {j // j ∉ I}) : RV0 O :=
        a j * ∏ k : I, P (c j.val k) (signRep O (γ k.val).1 * t k)
      refine ⟨f,?_,fun t ht j => signed_monomial_mem v hv hO P powers (fun k : I => γ k) (γ j.val)
        (u j.val) (c j.val) (spec j.val) t ht⟩
      have graph := signed_monomial_graph_definable hO P S (X := I) (Y := {j // j ∉ I}) a ha
        (fun k => signRep O (γ k.val).1) (fun k => signRep_mem O hO S neg _) (fun j => c j.val)
      convert graph using 1
      ext w
      exact funext_iff

end Shears

end GeneralizedEuler.Section4
