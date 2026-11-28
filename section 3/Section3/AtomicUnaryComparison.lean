module

public import Section3.AtomicFieldSymmetries
public import Section3.DiscMapPartitions
public import Section3.HollyMonotonicity
public import Section3.ValueChoice
import all Section2.PowerBounded
import all Section2.FieldOperations

/-! Compose the fixed-base unary partition and classification results
with the form comparison. -/

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set Cardinal

universe u

variable {K : Type*} {J : Language} [J.Structure K] {B A : Set K} {f : K → K}

private theorem graphImage_definable (graph : B.Definable₂ J (fieldGraph A f))
    {D : Set K} (defD : B.Definable₁ J D) : B.Definable₁ J (f '' (A ∩ D)) := by
  let ρ : Fin 2 → Fin 1 ⊕ Unit := ![.inr (), .inl 0]
  have raw := (show B.Definable J _ from graph).preimage_comp ρ
  have cut := (show B.Definable J _ from defD).preimage_comp (fun _ : Fin 1 => (Sum.inr () : Fin 1 ⊕ Unit))
  change B.Definable J {y : Fin 1 → K | y 0 ∈ f '' (A ∩ D)}
  convert (raw.inter cut).exists_of_finite using 1
  ext y
  change (∃ x ∈ A ∩ D, f x = y 0) ↔ ∃ z : Unit → K, ((z () ∈ A ∧ y 0 = f (z ())) ∧ z () ∈ D)
  exact ⟨fun ⟨x, h, he⟩ => ⟨fun _ => x, ⟨h.1, he.symm⟩, h.2⟩,
    fun ⟨z, ⟨h, he⟩, hD⟩ => ⟨z (), ⟨h, hD⟩, he.symm⟩⟩

/-- The image of an atom under a same-base definable function is an
atom over the same parameters. -/
theorem atomic_image_of_definable_graph (atom : AtomicOver {D | B.Definable₁ J D} A)
    (graph : B.Definable₂ J (fieldGraph A f)) : AtomicOver {D | B.Definable₁ J D} (f '' A) := by
  refine ⟨?_, ⟨atom.2.nonempty.image _, ?_⟩⟩
  · change B.Definable₁ J (f '' A)
    simpa only [inter_univ] using graphImage_definable graph
      (show B.Definable₁ J (univ : Set K) from by simp [Set.Definable₁])
  · rintro D (defD : B.Definable₁ J D) _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have preimage : B.Definable₁ J (A ∩ f ⁻¹' D) := by
      let ρ : Fin 2 → Fin 1 ⊕ Unit := ![.inl 0, .inr ()]
      have raw := (show B.Definable J _ from graph).preimage_comp ρ
      have cut := (show B.Definable J _ from defD).preimage_comp (fun _ : Fin 1 => (Sum.inr () : Fin 1 ⊕ Unit))
      change B.Definable J {x : Fin 1 → K | x 0 ∈ A ∩ f ⁻¹' D}
      convert (raw.inter cut).exists_of_finite using 1
      ext x
      change (x 0 ∈ A ∧ f (x 0) ∈ D) ↔ ∃ z : Unit → K, (x 0 ∈ A ∧ z () = f (x 0)) ∧ z () ∈ D
      exact ⟨fun h => ⟨fun _ => f (x 0), ⟨h.1,rfl⟩, h.2⟩, fun ⟨z, h, hD⟩ => ⟨h.1, h.2 ▸ hD⟩⟩
    have h := atom.2.uniform _ preimage x hx y hy
    exact ⟨fun dx => (h.mp ⟨hx,dx⟩).2, fun dy => (h.mpr ⟨hy,dy⟩).2⟩

/-- A definable partition of an injective map on an atom has one branch
on the entire atom. The constant branch forces the atom to be a point. -/
theorem atomic_strict_monotone_of_partition [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {I : Type*} (atom : GeneratesType {D | B.Definable₁ J D} A) (inj : InjOn f A)
    (C : I → Set K) (cover : A ⊆ ⋃ i, C i)
    (data : ∀ i, C i ⊆ A ∧ B.Definable₁ J (C i) ∧ MonotonePiece f (C i)) :
    StrictMonoOn f A ∨ StrictAntiOn f A := by
  obtain ⟨x, hx⟩ := atom.nonempty
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover hx)
  have eq : C i = A := (data i).1.antisymm (fun y hy => (atom.uniform _ (data i).2.1 x hx y hy).mp hi)
  have mono : MonotonePiece f A := eq ▸ (data i).2.2
  cases mono with
  | const h => exact Or.inl (fun _ hx _ hy lt => (lt.ne (inj hx hy (h _ hx _ hy))).elim)
  | increasing h => exact Or.inl h
  | decreasing h => exact Or.inr h

omit [J.Structure K] in
private theorem exists_full_piece {P : Set (Set K)} {U : Set K} {I : Type*}
    (atom : GeneratesType P U) (C : I → Set K) (sub : ∀ i, C i ⊆ U)
    (cover : U ⊆ ⋃ i, C i) (defC : ∀ i, C i ∈ P) : ∃ i, C i = U := by
  obtain ⟨x,hx⟩ := atom.nonempty
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover hx)
  exact ⟨i, (sub i).antisymm (fun y hy => (atom.uniform _ (defC i) x hx y hy).mp hi)⟩

omit [J.Structure K] in
/-- Apply the common refinement from Corollary 3.24 to the forward
and inverse pieces that contain their entire atoms. -/
theorem atomic_discToDisc_of_image_partitions [Field K] (O : ValuationSubring K)
    [DenselyOrdered O.ValueGroup] {P : Set (Set K)} {g : K → K} {I H : Type*}
    (bij : BijOn f A (f '' A)) (inv : InvOn g f A (f '' A))
    (src : GeneratesType P A) (dst : GeneratesType P (f '' A))
    (C : I → Set K) (D : H → Set K)
    (subC : ∀ i, C i ⊆ A) (subD : ∀ j, D j ⊆ f '' A)
    (coverC : A ⊆ ⋃ i, C i) (coverD : f '' A ⊆ ⋃ j, D j)
    (defC : ∀ i, C i ∈ P) (defD : ∀ j, D j ∈ P)
    (forward : ∀ i c r, r ≠ 0 → openDisc O c r ⊆ C i → IsPointOrOpen O (f '' openDisc O c r))
    (back : ∀ j c r, r ≠ 0 → openDisc O c r ⊆ D j → IsPointOrOpen O (g '' openDisc O c r)) :
    DiscToDiscOn O A (f '' A) f g := by
  obtain ⟨i, hi⟩ := exists_full_piece src C subC coverC defC
  obtain ⟨j, hj⟩ := exists_full_piece dst D subD coverD defD
  have result := discToDisc_refine O bij inv (S := Set.univ) (T := Set.univ)
    (fun c r hr h => forward i c r hr (h.trans (by rw [hi, Set.inter_univ])))
    (fun c r hr h => back j c r hr (h.trans (by rw [hj, Set.inter_univ])))
  simpa only [Set.preimage_univ, Set.inter_univ] using result

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {powerGraph : E → L.Formula (Fin 2)} {VF : Type u}

set_option linter.style.haveILetI false in
/-- Use the unary value cells and Holly normal form for both atoms,
Corollary 3.4 on the source, and the forward and inverse disc image
partitions of Corollary 3.24. All cuts use the parameters of the graph. -/
theorem atomic_injection_preserves_form_from_fixed_base_partitions
    (d : CanonicalQEModel T Tv terms powerGraph VF) (hd : d.satisfiesTCVF)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    ∀ (_ : TopologicalSpace VF),
    IsRealClosed VF → DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSH (L := convexLanguage L) VF κ →
    HasInducedResidueDefinability (L := L) d.ring d.structureOn →
    ∀ (B : Set VF) (A : Set VF) (f g : VF → VF), #B < κ →
    (∀ D, B.Definable₁ (convexLanguage L) D → UnaryValuativeSet d.ring D) →
    (∀ D, ValueDefinable (L := L) d.ring B D → ∃ C : Finset (Set d.ring.ValueGroup),
      (∀ U ∈ C, IsUnaryCell U) ∧ D = ⋃ U ∈ C, U) →
    (∃ step : d.ring.ValueGroup, 1 < step ∧ ValueDefinable (L := L) d.ring B {step}) →
    AtomicOver {D | B.Definable₁ (convexLanguage L) D} A →
    B.Definable₂ (convexLanguage L) (fieldGraph A f) →
    InjOn f A → InvOn g f A (f '' A) →
    (∃ (n : ℕ) (C : Fin n → Set VF) (b : Fin n → VF → VF),
      (∀ x ∈ A, ∃! i, x ∈ C i) ∧
      ∀ i, B.Definable₁ (convexLanguage L) (C i) ∧ C i ⊆ A ∧ EqOn (b i) f (C i) ∧
        B.DefinableFun L (fun v : Fin 1 → VF => b i (v 0))) →
    (∀ h : VF → VF, B.DefinableFun L (fun v : Fin 1 → VF => h (v 0)) →
      ∃ (n : ℕ) (C : Fin n → Set VF), (∀ x, ∃! i, x ∈ C i) ∧
        ∀ i, B.Definable₁ L (C i) ∧ ContinuousOn h (C i) ∧ MonotonePiece h (C i) ∧
          ∀ x ∈ C i, ∀ y ∈ C i, ∀ w ∈ uIcc (h x) (h y), ∃ z ∈ uIcc x y, h z = w) →
    (∃ (n : ℕ) (C : Fin n → Set VF), A ⊆ ⋃ i, C i ∧
      ∀ i, C i ⊆ A ∧ B.Definable₁ (convexLanguage L) (C i) ∧
        ∀ c r, r ≠ 0 → openDisc d.ring c r ⊆ C i → IsPointOrOpen d.ring (f '' openDisc d.ring c r)) →
    (∃ (n : ℕ) (D : Fin n → Set VF), f '' A ⊆ ⋃ j, D j ∧
      ∀ j, D j ⊆ f '' A ∧ B.Definable₁ (convexLanguage L) (D j) ∧
        ∀ c r, r ≠ 0 → openDisc d.ring c r ⊆ D j → IsPointOrOpen d.ring (g '' openDisc d.ring c r)) →
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    IsOMinimal (K := Residue d.ring) L → IsPowerBounded (K := Residue d.ring) L →
    InterpretsOrderedFieldTerms (A := Residue d.ring) terms →
    ∃ k, HasUnaryForm d.ring A k ∧ HasUnaryForm d.ring (f '' A) k := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro top closed density noMax hom induced B A f g small hnf cells step atom defGraph inj inv
    branches ordinaryMonotonicity forward back
  letI := top
  letI := closed
  letI := density
  letI := noMax
  have imageAtom := atomic_image_of_definable_graph atom defGraph
  obtain ⟨v, hv, dv⟩ := step
  have shape {D : Set VF} (hD : AtomicOver {U | B.Definable₁ (convexLanguage L) U} D) :
      IsAtomicShape d.ring D := atomic_shape_of_value_cells d.ring B d.convex
    (d.orderedTerms.valued d.ring) cells hv dv hD (hnf D hD.1)
  obtain ⟨_, P, branch, unique, data⟩ := branches
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn VF := convexStructure_expansion d.ring
  obtain ⟨_, M, mcover, mdata⟩ := holly_monotonicity d.ring LHom.sumInl terms.valued.le
    (d.orderedTerms.valued d.ring).le (fun U dU => (existsUnique_hollyDecomposition d.ring d.convex (hnf U dU)).exists)
    A f P branch
    (fun i => ⟨(data i).1,(data i).2.1,(data i).2.2.1⟩) unique (fun i => (data i).2.2.2)
    (fun i => ordinaryMonotonicity (branch i) (data i).2.2.2)
  obtain ⟨_, C, ccover, cdata⟩ := forward
  obtain ⟨_, D, dcover, ddata⟩ := back
  have bij : BijOn f A (f '' A) := ⟨mapsTo_image _ _, inj, fun _ h => h⟩
  have disc := atomic_discToDisc_of_image_partitions d.ring bij inv atom.2 imageAtom.2 C D
    (fun i => (cdata i).1) (fun j => (ddata j).1) ccover dcover
    (fun i => (cdata i).2.1) (fun j => (ddata j).2.1) (fun i => (cdata i).2.2) (fun j => (ddata j).2.2)
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  intro omin bounded residueTerms
  exact atomic_injection_preserves_form_over_field_base d hd hκ density hom induced B A (f '' A) f g small
    atom.2 defGraph (shape atom) (shape imageAtom) disc (atomic_strict_monotone_of_partition atom.2 inj M
      (fun x hx => mem_iUnion.mpr (mcover x hx).exists) (fun i => ⟨(mdata i).1,(mdata i).2.1,(mdata i).2.2.2.2.1⟩))
    omin bounded residueTerms

end Canonical

end GeneralizedEuler.Section3
