module

public import Section3.DiscAtomicSlices
public import Section2.FiniteFieldSaturation
public import Section2.SaturatedElementaryExtension
import all Section3.DiscAtomicSlices

/-! Homogeneity for finite tuples of imaginary parameters presented by
definable equivalence classes on field tuples. -/

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Cardinal

universe u

variable {J : Language.{u,u}} {K : Type u} [J.Structure K]

/-- A fixed representative gives an ambient field definition. -/
theorem definable_of_overRepresentativeClass {B : Set K} {I V : Type}
    {C : Set (I → K)} {D : Set (V → K)}
    (h : OverRepresentativeClass (L := J) B C D) (c : I → K) (hc : c ∈ C) :
    (Set.univ : Set K).Definable J D := by
  obtain ⟨φ, hφ⟩ := h
  let rename : B ⊕ (V ⊕ I) → (↑(Set.univ : Set K) : Type u) ⊕ V :=
    Sum.elim (fun b => .inl ⟨b.val, Set.mem_univ _⟩)
      (Sum.elim Sum.inr (fun i => .inl ⟨c i, Set.mem_univ _⟩))
  refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel rename, ?_⟩
  ext z
  change z ∈ D ↔ (φ.relabel rename).Realize (Sum.elim Subtype.val z)
  rw [Formula.realize_relabel]
  have assign : Sum.elim (Subtype.val : ↑(Set.univ : Set K) → K) z ∘ rename =
      Sum.elim Subtype.val (Sum.elim z c) := by
    funext i
    rcases i with i | i | i <;> rfl
  rw [assign]
  exact hφ z c hc

/-- Two points with the same type over field parameters and a named
representative class can be conjugated while preserving the class. -/
theorem exists_automorphism_of_same_represented_type {μ κ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (sat : SaturatedExtension.IsSat (L := J) K κ)
    (hom : SaturatedExtension.IsSH (L := J) K κ)
    {n : ℕ} (B : Set K) (small : #B ≤ μ) (C : Set (Fin n → K))
    (eqn : J.Formula (Fin n ⊕ Fin n)) (c : Fin n → K) (hc : c ∈ C)
    (sameClass : ∀ c ∈ C, ∀ d, eqn.Realize (Sum.elim c d) ↔ d ∈ C)
    {A : Set (Unit → K)}
    (atom : GeneratesType {D | OverRepresentativeClass (L := J) B C D} A)
    {x y : Unit → K} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ g : K ≃[J] K, (∀ b : B, g b.val = b.val) ∧ g ∘ x = y ∧
      (fun z : Fin n → K => g ∘ z) '' C = C := by
  classical
  let N := B ⊕ Unit
  let p (z : Unit → K) : N → K := Sum.elim Subtype.val z
  let M := N ⊕ Fin n
  let names (z : Unit → K) (d : Fin n → K) : M → K := Sum.elim (p z) d
  have mSmall : #M ≤ μ := by
    have nSmall : #N ≤ μ := by
      rw [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
      exact Cardinal.add_le_of_le hμ small (one_le_aleph0.trans hμ)
    rw [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_uzero, Cardinal.lift_natCast]
    exact Cardinal.add_le_of_le hμ nSmall ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans hμ)
  let codeMap : Fin n ⊕ Fin n → M ⊕ Fin n := Sum.elim (fun i => .inl (.inr i)) Sum.inr
  let moveMap : M → M ⊕ Fin n := Sum.map Sum.inl id
  let code := eqn.relabel codeMap
  let sourceType := {φ : J.Formula M | φ.Realize (names x c)}
  let move (φ : J.Formula M) := φ.relabel moveMap
  let Δ := insert code (move '' sourceType)
  have evalCode (z : Unit → K) (t d : Fin n → K) :
      code.Realize (Sum.elim (names z t) d) ↔ eqn.Realize (Sum.elim t d) := by
    rw [Formula.realize_relabel]
    have codeNames : Sum.elim (names z t) d ∘ codeMap = Sum.elim t d := by
      funext i
      cases i <;> rfl
    rw [codeNames]
  have evalMove (φ : J.Formula M) (z : Unit → K) (t d : Fin n → K) :
      (move φ).Realize (Sum.elim (names z t) d) ↔ φ.Realize (names z d) := by
    rw [Formula.realize_relabel]
    have moveNames : Sum.elim (names z t) d ∘ moveMap = names z d := by
      funext i
      cases i <;> rfl
    rw [moveNames]
  have finite : ∀ U : Finset (J.Formula (M ⊕ Fin n)), (U : Set _) ⊆ Δ →
      ∃ d : Fin n → K, ∀ φ ∈ U, φ.Realize (Sum.elim (names y c) d) := by
    intro U hU
    have hErase : (↑(U.erase code) : Set _) ⊆ move '' sourceType := by
      intro φ hφ
      have h := Finset.mem_erase.mp hφ
      exact (hU h.2).resolve_left h.1
    obtain ⟨W, hW, moved⟩ := Finset.subset_set_image_iff.mp hErase
    let D : Set (Unit → K) := {z | ∃ d ∈ C, ∀ φ ∈ W, φ.Realize (names z d)}
    have defD : OverRepresentativeClass (L := J) B C D := by
      let regroup : M ⊕ Fin n → (B ⊕ (Unit ⊕ Fin n)) ⊕ Fin n :=
        Sum.map (Equiv.sumAssoc B Unit (Fin n)) id
      let pred := (code.relabel regroup ⊓ Formula.iInf fun φ : W => (move φ.val).relabel regroup).iExs (Fin n)
      refine ⟨pred, fun z t ht => ?_⟩
      have regrouped (d : Fin n → K) :
          Sum.elim (Sum.elim Subtype.val (Sum.elim z t)) d ∘ regroup = Sum.elim (names z t) d := by
        funext i
        rcases i with (i | i) | i
        · cases i <;> rfl
        · rfl
        · rfl
      simp only [pred, D, Set.mem_ofPred_eq, Formula.realize_iExs, Formula.realize_inf,
        Formula.realize_iInf, Formula.realize_relabel, regrouped, evalCode, evalMove, sameClass t ht,
        Subtype.forall]
    obtain ⟨d, hd, hWd⟩ := (atom.uniform D defD x hx y hy).mp ⟨c, hc, fun φ hφ => hW hφ⟩
    refine ⟨d, fun φ hφ => ?_⟩
    by_cases he : φ = code
    · subst φ
      exact (evalCode y c d).mpr ((sameClass c hc d).mpr hd)
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp (moved.symm ▸ Finset.mem_erase.mpr ⟨he,hφ⟩)
      exact (evalMove ψ y c d).mpr (hWd ψ hψ)
  obtain ⟨d, hd⟩ := realize_finitely_satisfiable_field_tuple hμ
    (fun _ h => sat.realizesFieldTypes (h.trans_lt hκ)) n mSmall (names y c) Δ finite
  have dC : d ∈ C := (sameClass c hc d).mp ((evalCode y c d).mp (hd code (Set.mem_insert _ _)))
  have transfer (φ : J.Formula M) (h : φ.Realize (names x c)) : φ.Realize (names y d) :=
    (evalMove φ y c d).mp (hd (move φ) (Set.mem_insert_of_mem _ ⟨φ, h, rfl⟩))
  have agree (φ : J.Formula M) : φ.Realize (names x c) ↔ φ.Realize (names y d) := by
    refine ⟨transfer φ, fun h => ?_⟩
    by_contra no
    exact (Formula.realize_not.mp (transfer φ.not (Formula.realize_not.mpr no))) h
  have elementary : SaturatedExtension.PartElem (L := J) (names x c) (names y d) := by
    intro k φ a
    have eval (v : M → K) : (φ.toFormula.relabel (Sum.elim id a)).Realize v ↔ φ.Realize v (v ∘ a) := by
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      rfl
    exact (eval _).symm.trans ((agree _).trans (eval _))
  obtain ⟨g, hg⟩ := hom M (names x c) (names y d) (mSmall.trans_lt hκ) elementary
  have img : g ∘ c = d := funext fun i => hg (.inr i)
  have preserves (z : Fin n → K) : z ∈ C ↔ g ∘ z ∈ C := by
    have h := g.toElementaryEmbedding.map_formula eqn (Sum.elim c z)
    change eqn.Realize (g ∘ Sum.elim c z) ↔ eqn.Realize (Sum.elim c z) at h
    have assigns : g ∘ Sum.elim c z = Sum.elim d (g ∘ z) := by
      funext i
      cases i with
      | inl i => exact congrFun img i
      | inr i => rfl
    rw [assigns, sameClass d dC, sameClass c hc] at h
    exact h.symm
  refine ⟨g, fun b => hg (.inl (.inl b)), funext fun i => hg (.inl (.inr i)), ?_⟩
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (preserves z).mp hz
  · intro hz
    let w := g.symm ∘ z
    have hw : g ∘ w = z := funext fun i => g.apply_symm_apply (z i)
    exact ⟨w, (preserves w).mpr (hw.symm ▸ hz), hw⟩

/-- Reindexing the representatives allows any finite presentation of
the code, including a tuple of centers and radii. -/
theorem exists_automorphism_of_same_finite_represented_type {μ κ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (sat : SaturatedExtension.IsSat (L := J) K κ)
    (hom : SaturatedExtension.IsSH (L := J) K κ)
    {I : Type} [Fintype I] (B : Set K) (small : #B ≤ μ) (C : Set (I → K))
    (eqn : J.Formula (I ⊕ I)) (c : I → K) (hc : c ∈ C)
    (sameClass : ∀ c ∈ C, ∀ d, eqn.Realize (Sum.elim c d) ↔ d ∈ C)
    {A : Set (Unit → K)}
    (atom : GeneratesType {D | OverRepresentativeClass (L := J) B C D} A)
    {x y : Unit → K} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ g : K ≃[J] K, (∀ b : B, g b.val = b.val) ∧ g ∘ x = y ∧
      (fun z : I → K => g ∘ z) '' C = C := by
  let e := Fintype.equivFin I
  let C' := {d : Fin (Fintype.card I) → K | d ∘ e ∈ C}
  have inC : c ∘ e.symm ∈ C' := by simpa [C',Function.comp_assoc] using hc
  have test (z : Fin (Fintype.card I) → K) (hz : z ∈ C') (d : Fin (Fintype.card I) → K) :
      (eqn.relabel (Sum.map e e)).Realize (Sum.elim z d) ↔ d ∈ C' := by
    rw [Formula.realize_relabel]
    have assigns : Sum.elim z d ∘ Sum.map e e = Sum.elim (z ∘ e) (d ∘ e) := by
      funext i
      cases i <;> rfl
    rw [assigns]
    exact sameClass _ hz _
  have atom' : GeneratesType {D | OverRepresentativeClass (L := J) B C' D} A := by
    refine ⟨atom.nonempty, fun D hD => atom.uniform D ?_⟩
    obtain ⟨φ, hφ⟩ := hD
    let rename : B ⊕ (Unit ⊕ Fin (Fintype.card I)) → B ⊕ (Unit ⊕ I) :=
      Sum.map id (Sum.map id e.symm)
    refine ⟨φ.relabel rename, fun v z hz => ?_⟩
    rw [Formula.realize_relabel]
    have assigns : Sum.elim (Subtype.val : B → K) (Sum.elim v z) ∘ rename =
        Sum.elim Subtype.val (Sum.elim v (z ∘ e.symm)) := by
      funext i
      rcases i with i | i | i <;> rfl
    rw [assigns]
    exact hφ v _ (by simpa [C',Function.comp_assoc] using hz)
  obtain ⟨g, fix, move, img⟩ := exists_automorphism_of_same_represented_type
    hμ hκ sat hom B small C' _ _ inC test atom' hx hy
  refine ⟨g, fix, move, ?_⟩
  have names : (fun d : Fin (Fintype.card I) → K => d ∘ e) '' C' = C := by
    ext z
    exact ⟨fun ⟨d, hd, h⟩ => h ▸ hd,
      fun hz => ⟨z ∘ e.symm, by simpa [C',Function.comp_assoc] using hz, by simp [Function.comp_assoc]⟩⟩
  rw [← names, Set.image_image, ← congrArg (Set.image (fun d : Fin (Fintype.card I) → K => d ∘ e)) img,
    Set.image_image]
  rfl

end GeneralizedEuler.Section3
