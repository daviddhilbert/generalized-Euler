module

public import Section4.Objects
public import Section4.RVParameterSlices
public import Section4.WholeFiberRelation
public import Section4.SignedValueReflection
public import Section4.ResidueBaseValues
import all Section4.Objects
import all Section4.SignedRectangleFactors
import all Section2.RVSplitCoordinates

/-! Lemma 4.17 over the fixed base. A set in `RV₀ᵏ × Γˡ` is given by
its RV pullback. If its projection to `RV₀ᵏ` has finitely many values,
equality of the `Γ`-fibers is a definable equivalence relation with finitely
many classes, and every class is definable over the base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder

/-- Exchange the two factors of a finite union of rectangles. -/
theorem separatedSets_swap {A B : Type*} {P : Set A → Prop} {Q : Set B → Prop} {D : Set (A × B)}
    (h : SeparatedSets P Q D) : SeparatedSets Q P (Prod.swap ⁻¹' D) := by
  induction h with
  | empty => exact SeparatedSets.empty
  | @insert U V D hU hV _ ih =>
    rw [Set.preimage_union,Set.preimage_swap_prod]
    exact SeparatedSets.insert hV hU ih

variable {K : Type*} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "lab" => signedLabel O hO
local notation "code" => RVValueSection.valueCoordinate

/-- The RV pullback of a set in `RV₀ᵏ × Γˡ`; the `Γ` coordinates are
signed values, so their RV representatives are nonzero. -/
def mixedValuePullback {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O))) :
    Set (Fin k ⊕ Fin l → RV0 O) :=
  {w | (∀ j, w (.inr j) ≠ 0) ∧ (w ∘ Sum.inl, lab ∘ (w ∘ Sum.inr)) ∈ A}

omit [L.Structure K] [L.Structure (Residue O)] in
theorem valueCoordinate_eq_signedLabel (t : RV0 O) : code t = (lab t).2 := by
  by_cases ht : t = 0
  · subst ht
    rw [RVValueSection.valueCoordinate_zero]
    simp [signedLabel]
  · apply Units.ext
    rw [RVValueSection.coe_valueCoordinate ht,unsignedValue_of_signedLabel O hO t ht]

omit [L.Structure K] [L.Structure (Residue O)] in
/-- Representatives of signed values whose residue coordinates range over
one fixed nonzero residue for each sign. -/
theorem exists_signed_representatives (T : RVValueSection O) :
    ∃ rb : SignTypeˣ → Residue O, (∀ b, rb b ≠ 0) ∧
      ∀ γ : SignedValueGroup O, T.join γ.2 (rb γ.1) ≠ 0 ∧ lab (T.join γ.2 (rb γ.1)) = γ := by
  choose rb hrb hlab using residue_for_sign O hO
  refine ⟨rb,hrb,fun γ => ⟨T.join_ne_zero _ (hrb _),?_⟩⟩
  have nr : residueRV O (rb γ.1) ≠ 0 := fun h =>
    hrb γ.1 (residueRV_injective O (h.trans (residueRV_zero O).symm))
  unfold RVValueSection.join
  rw [signedLabel_mul O hO (T.representative_ne_zero _) nr,hlab]
  have hrep : lab (T.representative γ.2) = (1,γ.2) := by
    unfold RVValueSection.representative
    rw [signedLabel_code O hO]
    change ((1 : SignTypeˣ),positiveValueMap O (T.lift γ.2)) = _
    rw [T.value_lift]
  rw [hrep]
  exact Prod.ext (one_mul _) (mul_one _)

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO power) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := L) O hO power) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate in
/-- A definable set in `RV₀ᵏ × Γˡ` whose projection has finitely many
values has only finitely many `Γ`-fibers. -/
theorem finite_value_side_fibers {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet N S (mixedValuePullback O hO A))
    (values : (Set.range fun x : {x // ∃ γ, (x,γ) ∈ A} => lab ∘ x.val).Finite) :
    ((fun x => {γ | (x,γ) ∈ A}) '' {x | ∃ γ, (x,γ) ∈ A}).Finite := by
  classical
  have : Finite SignTypeˣ := Finite.of_injective _ Units.val_injective
  obtain ⟨rb,hrb,hrep⟩ := exists_signed_representatives O hO T
  let W := {w : (Fin k ⊕ Fin l → O.ValueGroupˣ) × (Fin k ⊕ Fin l → Residue O) |
    (fun i => T.join (w.1 i) (w.2 i)) ∈ mixedValuePullback O hO A}
  have hW : SeparatedSets (fun _ => True) (fun _ => True) W := separate _ hA
  let fib (c : Fin k → O.ValueGroupˣ) (ε : Fin l → SignTypeˣ) (r : Fin k → Residue O) :
      Set (Fin l → O.ValueGroupˣ) :=
    {g | (Sum.elim c g,Sum.elim r (rb ∘ ε)) ∈ W}
  have fibFinite (c ε) : (Set.range (fib c ε)).Finite := by
    have h := separatedSets_swap (SeparatedSets.preimage (left' := fun _ => True) (right' := fun _ => True)
      (fun g : Fin l → O.ValueGroupˣ => Sum.elim c g)
      (fun r : Fin k → Residue O => Sum.elim r (rb ∘ ε)) (fun _ => trivial) (fun _ => trivial) hW)
    exact finite_value_fibers h
  let rep (γ : Fin l → SignedValueGroup O) : Fin l → RV0 O := fun j => T.join (γ j).2 (rb (γ j).1)
  have member (x : Fin k → RV0 O) (γ : Fin l → SignedValueGroup O) :
      (x,γ) ∈ A ↔ (fun j => (γ j).2) ∈ fib (code ∘ x) (fun j => (γ j).1) (T.residueCoordinate ∘ x) := by
    have split : (fun i => T.join (Sum.elim (code ∘ x) (fun j => (γ j).2) i)
        (Sum.elim (T.residueCoordinate ∘ x) (rb ∘ fun j => (γ j).1) i)) = Sum.elim x (rep γ) := by
      funext i
      cases i with
      | inl i => exact T.join_coordinates (x i)
      | inr j => rfl
    change _ ↔ (fun i => T.join _ _) ∈ mixedValuePullback O hO A
    rw [split]
    change _ ↔ (∀ j, rep γ j ≠ 0) ∧ (x,lab ∘ rep γ) ∈ A
    have labels : lab ∘ rep γ = γ := funext fun j => (hrep (γ j)).2
    rw [labels]
    exact ⟨fun h => ⟨fun j => (hrep (γ j)).1,h⟩,fun h => h.2⟩
  let Ψ (p : (Fin k → O.ValueGroupˣ) × ((Fin l → SignTypeˣ) → Set (Fin l → O.ValueGroupˣ))) :
      Set (Fin l → SignedValueGroup O) :=
    {γ | (fun j => (γ j).2) ∈ p.2 (fun j => (γ j).1)}
  let C := (fun x : {x // ∃ γ, (x,γ) ∈ A} => code ∘ x.val) '' Set.univ
  have hC : C.Finite := by
    apply (values.image (fun c => fun i => (c i).2)).subset
    rintro _ ⟨x,-,rfl⟩
    exact ⟨_,⟨x,rfl⟩,funext fun i => (valueCoordinate_eq_signedLabel O hO (x.val i)).symm⟩
  let P := ⋃ c ∈ C, ({c} : Set _) ×ˢ Set.pi Set.univ (fun ε => Set.range (fib c ε))
  have hP : P.Finite := hC.biUnion fun c _ =>
    (Set.finite_singleton c).prod (Set.Finite.pi fun ε => fibFinite c ε)
  apply (hP.image Ψ).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(code ∘ x,fun ε => fib (code ∘ x) ε (T.residueCoordinate ∘ x)),?_,?_⟩
  · exact Set.mem_biUnion (x := code ∘ x) ⟨⟨x,hx⟩,trivial,rfl⟩
      ⟨rfl,fun ε _ => ⟨T.residueCoordinate ∘ x,rfl⟩⟩
  · ext γ
    exact (member x γ).symm

omit [L.Structure K] [L.Structure (Residue O)] in
theorem mem_mixedValuePullback {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (x : Fin k → RV0 O) (y : Fin l → RV0 O) :
    Sum.elim x y ∈ mixedValuePullback O hO A ↔ (∀ j, y j ≠ 0) ∧ (x,lab ∘ y) ∈ A := Iff.rfl

omit [L.Structure K] [L.Structure (Residue O)] in
/-- Equality of `Γ`-fibers is equality of the RV fibers of the pullback. -/
theorem sameFiber_iff_rv {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (x x' : Fin k → RV0 O) :
    (∀ γ, (x,γ) ∈ A ↔ (x',γ) ∈ A) ↔
      ∀ y, (Sum.elim x y ∈ mixedValuePullback O hO A ↔ Sum.elim x' y ∈ mixedValuePullback O hO A) := by
  simp only [mem_mixedValuePullback]
  constructor
  · intro h y
    exact and_congr_right fun _ => h (lab ∘ y)
  · intro h γ
    choose t nt ht using fun j => signedLabel_rep O hO (γ j)
    have labels : lab ∘ t = γ := funext ht
    have := h t
    rw [labels] at this
    exact (and_iff_right nt).symm.trans (this.trans (and_iff_right nt))

/-- The tuples with the same `Γ`-fiber as a given tuple. -/
def sameValueFiber {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (x₀ : Fin k → RV0 O) : Set (Fin k → RV0 O) :=
  {x | ∀ γ, (x,γ) ∈ A ↔ (x₀,γ) ∈ A}

/-- Fiber equality with a tuple of base points is definable over the base. -/
theorem sameValueFiber_definable {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet N S (mixedValuePullback O hO A)) (x₀ : Fin k → RV0 O) (old : ∀ i, x₀ i ∈ S.carrier .rv) :
    isRVSet N S (sameValueFiber O A x₀) := by
  let Pb := mixedValuePullback O hO A
  let R : Set ((Fin k ⊕ Fin k) ⊕ Fin l → RV0 O) := {v |
    Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) ∈ Pb ↔ Sum.elim (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr) ∈ Pb}
  have hR : isRVSet N S R := by
    have h1 := isRVSet_precomp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : Fin k ⊕ Fin l → (Fin k ⊕ Fin k) ⊕ Fin l) hA
    have h2 := isRVSet_precomp (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : Fin k ⊕ Fin l → (Fin k ⊕ Fin k) ⊕ Fin l) hA
    let f1 : Fin k ⊕ Fin l → (Fin k ⊕ Fin k) ⊕ Fin l := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
    let f2 : Fin k ⊕ Fin l → (Fin k ⊕ Fin k) ⊕ Fin l := Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr
    let X1 := {v : (Fin k ⊕ Fin k) ⊕ Fin l → RV0 O | v ∘ f1 ∈ Pb}
    let X2 := {v : (Fin k ⊕ Fin k) ⊕ Fin l → RV0 O | v ∘ f2 ∈ Pb}
    have h : isRVSet N S ((X1 ∩ X2) ∪ (X1ᶜ ∩ X2ᶜ)) :=
      (isRVSet_inter h1 h2).union (isRVSet_inter h1.compl h2.compl)
    have eq : R = (X1 ∩ X2) ∪ (X1ᶜ ∩ X2ᶜ) := by
      ext v
      have e1 : v ∘ f1 = Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) := funext fun i => by cases i <;> rfl
      have e2 : v ∘ f2 = Sum.elim (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr) := funext fun i => by cases i <;> rfl
      change (_ ↔ _) ↔ (v ∘ f1 ∈ Pb ∧ v ∘ f2 ∈ Pb) ∨ (v ∘ f1 ∉ Pb ∧ v ∘ f2 ∉ Pb)
      rw [e1,e2]
      tauto
    rw [eq]
    exact h
  have hS := rv_slice_at_base (isRVSet_forall hR) x₀ old
  convert hS using 1
  ext x
  change (∀ γ, (x,γ) ∈ A ↔ (x₀,γ) ∈ A) ↔ ∀ y, _
  rw [sameFiber_iff_rv O hO A x x₀]
  rfl

include separate witness in
/-- Lemma 4.17 over the fixed base. Let `A ⊆ RV₀ᵏ × Γˡ` have a definable
RV pullback and let its projection `U` have finitely many values. Then `U`
has a definable finite partition on whose pieces the fibers `A_t` are
constant. -/
theorem fixed_base_fiber_partition {k l : ℕ} (A : Set ((Fin k → RV0 O) × (Fin l → SignedValueGroup O)))
    (hA : isRVSet N S (mixedValuePullback O hO A))
    (values : (Set.range fun x : {x // ∃ γ, (x,γ) ∈ A} => lab ∘ x.val).Finite) :
    ∃ (n : ℕ) (U : Fin n → Set (Fin k → RV0 O)), (∀ i, isRVSet N S (U i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (⋃ i, U i) = {x | ∃ γ, (x,γ) ∈ A} ∧
      ∀ i, ∀ x ∈ U i, ∀ x' ∈ U i, ∀ γ, (x,γ) ∈ A ↔ (x',γ) ∈ A := by
  classical
  let Pr := {x : Fin k → RV0 O | ∃ γ, (x,γ) ∈ A}
  let Fib (x : Fin k → RV0 O) : Set (Fin l → SignedValueGroup O) := {γ | (x,γ) ∈ A}
  have hPr : isRVSet N S Pr := by
    have h := isRVSet_project hA
    convert h using 1
    ext x
    constructor
    · rintro ⟨γ,hγ⟩
      choose t nt ht using fun j => signedLabel_rep O hO (γ j)
      have labels : lab ∘ t = γ := funext ht
      exact ⟨t,(mem_mixedValuePullback O hO A x t).mpr ⟨nt,labels ▸ hγ⟩⟩
    · rintro ⟨y,hy⟩
      exact ⟨_,((mem_mixedValuePullback O hO A x y).mp hy).2⟩
  let R := Fib '' Pr
  have hR : R.Finite := finite_value_side_fibers O hO power S T @separate A hA values
  have same (x x₀ : Fin k → RV0 O) : x ∈ sameValueFiber O A x₀ ↔ Fib x = Fib x₀ :=
    ⟨fun h => Set.ext h,fun h γ => Set.ext_iff.mp h γ⟩
  let G := {F ∈ R | ∃ x₀ ∈ Pr, (∀ i, x₀ i ∈ S.carrier .rv) ∧ Fib x₀ = F}
  have hG : G.Finite := hR.subset fun _ h => h.1
  have := hG.to_subtype
  choose! x₀ hx₀ old hfx₀ using fun F (hF : F ∈ G) => hF.2
  obtain ⟨m,⟨eG⟩⟩ := Finite.exists_equiv_fin G
  let Z := Pr ∩ (⋃ j : Fin m, sameValueFiber O A (x₀ (eG.symm j).val))ᶜ
  have hUn : isRVSet N S (⋃ j : Fin m, sameValueFiber O A (x₀ (eG.symm j).val)) := isRVSet_iUnion fun j =>
    sameValueFiber_definable O hO power S A hA _ (old _ (eG.symm j).property)
  have hZ : isRVSet N S Z := isRVSet_inter hPr hUn.compl
  have empty : Z = ∅ := by
    by_contra ne
    obtain ⟨x₁,hx₁,old₁⟩ := witness Z hZ (Set.nonempty_iff_ne_empty.mpr ne)
    have mem : Fib x₁ ∈ G := ⟨⟨x₁,hx₁.1,rfl⟩,x₁,hx₁.1,old₁,rfl⟩
    refine hx₁.2 (Set.mem_iUnion.mpr ⟨eG ⟨Fib x₁,mem⟩,(same _ _).mpr ?_⟩)
    rw [Equiv.symm_apply_apply]
    exact (hfx₀ _ mem).symm
  have good : ∀ F ∈ R, F ∈ G := by
    rintro F ⟨x,hx,rfl⟩
    have notZ : x ∉ Z := empty ▸ Set.notMem_empty x
    have hx' : x ∈ ⋃ j : Fin m, sameValueFiber O A (x₀ (eG.symm j).val) := by
      by_contra h
      exact notZ ⟨hx,h⟩
    obtain ⟨j,hxF⟩ := Set.mem_iUnion.mp hx'
    have eq : Fib x = (eG.symm j).val := ((same _ _).mp hxF).trans (hfx₀ _ (eG.symm j).property)
    exact eq ▸ (eG.symm j).property
  have := hR.to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin R
  let U (i : Fin n) := {x | x ∈ Pr ∧ Fib x = (e.symm i).val}
  refine ⟨n,U,fun i => ?_,?_,?_,?_⟩
  · have hF := good _ (e.symm i).property
    have h := isRVSet_inter hPr (sameValueFiber_definable O hO power S A hA _ (old _ hF))
    have eq : U i = Pr ∩ sameValueFiber O A (x₀ (e.symm i).val) := by
      ext x
      change (x ∈ Pr ∧ Fib x = _) ↔ (x ∈ Pr ∧ x ∈ sameValueFiber O A _)
      rw [same,hfx₀ _ hF]
    rw [eq]
    exact h
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro x ⟨_,hi⟩ ⟨_,hj⟩
    exact ne (e.symm.injective (Subtype.ext (hi.symm.trans hj)))
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hx,_⟩
      exact hx
    · intro hx
      refine ⟨e ⟨Fib x,x,hx,rfl⟩,hx,?_⟩
      rw [Equiv.symm_apply_apply]
  · intro i x hx x' hx' γ
    exact Set.ext_iff.mp (hx.2.trans hx'.2.symm) γ

end GeneralizedEuler.Section4
