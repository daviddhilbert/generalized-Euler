module

public import Section4.ResidueCoordinateFamilies
public import Section4.ResidueScissors
public import Section4.RVProducts
public import Section4.DistinguishedResiduePoint
public import Section2.ResidueClassification
import all Section4.ResidueCoordinateFamilies
import all Section4.ResidueEulerMeasure
import all Section4.Factors
import all Section4.Scissors
import all Section4.Objects
import all Section2.RVDefinableEquivalence
import all Section4.ValuePullback
import all Section4.DistinguishedResiduePoint
import all Section4.FiniteFiberEuler
import all Section4.SignedRectangleFactors

/-! The ordinary Euler characteristic of the finite family of
normalized residue pieces is independent of the RV representative. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder GeneralizedEuler.Section2 Set ResidueCoordinateFamily

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

universe u

/-- A semiring-valued invariant of ordinary definable sets and finite
tagged sets. -/
structure OrdinaryResidueMeasure (W : Type*) [CommSemiring W] {R : Type*} (J : Language) [J.Structure R] (B : Set R) where
  weight : ∀ {I : Type} [Finite I] (D : Set (I → R)), B.Definable J D → W
  empty : ∀ (I : Type) [Finite I], weight (∅ : Set (I → R)) Set.definable_empty = 0
  singleton : ∀ {I : Type} [Finite I] (r : I → R) (hr : B.Definable J ({r} : Set (I → R))), weight _ hr = 1
  cut : ∀ {I : Type} [Finite I] (D C : Set (I → R)) (d : B.Definable J D) (c : B.Definable J C),
    Disjoint D C → weight (D ∪ C) (d.union c) = weight D d + weight C c
  prod : ∀ {I H : Type} [Finite I] [Finite H] (D : Set (I → R)) (C : Set (H → R))
    (d : B.Definable J D) (c : B.Definable J C),
    weight {w : I ⊕ H → R | w ∘ Sum.inl ∈ D ∧ w ∘ Sum.inr ∈ C}
      ((d.preimage_comp Sum.inl).inter (c.preimage_comp Sum.inr)) = weight D d * weight C c
  iso : ∀ {I H : Type} [Finite I] [Finite H] {A C : Type u} [Fintype A] [Fintype C]
    (D : A → Set (I → R)) (E : C → Set (H → R)) (d : ∀ a, B.Definable J (D a)) (e : ∀ c, B.Definable J (E c))
    (f : (Σ a, D a) ≃ (Σ c, E c)),
    (∀ a c, B.Definable J {w : I ⊕ H → R | ∃ x : D a, ∃ y : E c,
      x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ f ⟨a,x⟩ = ⟨c,y⟩}) →
    (∑ a, weight _ (d a)) = ∑ c, weight _ (e c)

/-- Ordinary geometric Euler characteristic as in van den Dries,
*Tame Topology*, Chapter 4. -/
abbrev OrdinaryResidueEuler {R : Type*} (J : Language) [J.Structure R] (B : Set R) :=
  OrdinaryResidueMeasure.{u} ℤ J B

section Measure

variable {K : Type u} {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) {L J : Language} [L.Structure K] [L.Structure (Residue O)] [J.Structure (Residue O)]
  (hO : IsOrderConvex O) (P : F → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO P))
  (T : RVValueSection O) {B : Set (Residue O)} {W : Type*} [CommSemiring W]
  (chi : OrdinaryResidueMeasure.{u} W J B)

local notation "M" => canonicalStructure (L := L) O hO P
local notation "code" => RVValueSection.valueCoordinate

variable (defSlice : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
  isRVSet (canonicalStructure (L := L) O hO P) S D →
  ∀ γ, B.Definable J (residueCoordinateSlice O T γ D))

/-- Sum the ordinary weights over the actual unsigned labels. -/
def residueFamilyWeight {I : Type} [Finite I] (D : Set (I → RV0 O)) (d : isRVSet M S D)
    (fin : (Labels O D).Finite) : W :=
  letI := fin.fintype
  ∑ γ : Labels O D, chi.weight _ (defSlice D d γ.val)

theorem residueFamilyWeight_congr {I : Type} [Finite I]
    {D C : Set (I → RV0 O)} (d : isRVSet M S D) (c : isRVSet M S C)
    (fd : (Labels O D).Finite) (fc : (Labels O C).Finite) (eq : D = C) :
    residueFamilyWeight O hO P S T chi @defSlice D d fd = residueFamilyWeight O hO P S T chi @defSlice C c fc := by
  subst C
  rfl

theorem residueFamilyWeight_iso {I H : Type} [Finite I] [Finite H]
    {D : Set (I → RV0 O)} {C : Set (H → RV0 O)} (d : isRVSet M S D) (c : isRVSet M S C)
    (fd : (Labels O D).Finite) (fc : (Labels O C).Finite)
    (h : RVDefinablyEquivalent M S.carrier D C) :
    residueFamilyWeight O hO P S T chi @defSlice D d fd = residueFamilyWeight O hO P S T chi @defSlice C c fc := by
  obtain ⟨e,graph⟩ := h
  letI := fd.fintype
  letI := fc.fintype
  let f := (tupleEquiv O T D).symm.trans (e.trans (tupleEquiv O T C))
  apply chi.iso (Piece O T D) (Piece O T C) (fun γ => defSlice D d γ.val) (fun δ => defSlice C c δ.val) f
  intro γ δ
  rw [slice_graph O T D C e γ δ]
  have graph' : isRVSet M S {w : I ⊕ H → RV0 O | ∃ x : D,
      x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := graph
  exact defSlice _ graph' _

theorem residueFamilyWeight_empty {I : Type} [Finite I] (D : Set (I → RV0 O)) (d : isRVSet M S D)
    (fd : (Labels O D).Finite) (h : D = ∅) : residueFamilyWeight O hO P S T chi @defSlice D d fd = 0 := by
  letI : IsEmpty (Labels O D) := ⟨fun x => by
    obtain ⟨t,ht,_⟩ := x.property
    exact Set.notMem_empty t (h ▸ ht)⟩
  exact Finset.sum_of_isEmpty _

theorem residueFamilyWeight_singleton {I : Type} [Finite I] (D : Set (I → RV0 O)) (d : isRVSet M S D)
    (fd : (Labels O D).Finite) (x : I → RV0 O) (eq : D = {x}) :
    residueFamilyWeight O hO P S T chi @defSlice D d fd = 1 := by
  classical
  let γ : Labels O D := ⟨code ∘ x,x,eq.symm ▸ Set.mem_singleton x,rfl⟩
  have uniq (r : Labels O D) : r = γ := by
    obtain ⟨y,hy,ey⟩ := r.property
    have h : y = x := Set.mem_singleton_iff.mp (eq ▸ hy)
    exact Subtype.ext (ey.symm.trans (congrArg (code ∘ ·) h))
  letI := fd.fintype
  change (∑ r : Labels O D, chi.weight _ (defSlice D d r.val)) = 1
  rw [Finset.sum_eq_single γ]
  · have slice : (Piece O T D γ) = {T.residueCoordinate ∘ x} := by
      ext r
      constructor
      · intro h
        have he : (fun i => T.join (code (x i)) (r i)) = x := Set.mem_singleton_iff.mp (eq ▸ h.2)
        exact funext fun i => (T.residueCoordinate_join _ _).symm.trans (congrArg T.residueCoordinate (congrFun he i))
      · rintro rfl
        refine ⟨fun i h => ?_, (funext fun i => T.join_coordinates (x i)).symm ▸ (eq.symm ▸ Set.mem_singleton x)⟩
        change T.residueCoordinate (x i) = 0 at h
        rw [T.residueCoordinate_eq_zero] at h
        change code (x i) = 1
        simp [h]
    have norm := chi.singleton (T.residueCoordinate ∘ x) (slice ▸ defSlice D d γ.val)
    convert norm using 2
  · exact fun r _ no => (no (uniq r)).elim
  · simp

theorem residueFamilyWeight_one_label {I : Type} [Finite I] (D : Set (I → RV0 O)) (d : isRVSet M S D)
    (fd : (Labels O D).Finite) (γ : I → O.ValueGroupˣ) (mem : γ ∈ Labels O D)
    (all : ∀ x ∈ D, code ∘ x = γ) :
    residueFamilyWeight O hO P S T chi @defSlice D d fd = chi.weight _ (defSlice D d γ) := by
  classical
  letI := fd.fintype
  let label : Labels O D := ⟨γ,mem⟩
  change (∑ r : Labels O D, chi.weight _ (defSlice D d r.val)) = chi.weight _ (defSlice D d label.val)
  rw [Finset.sum_eq_single label]
  · intro r _ different
    obtain ⟨x,hx,eq⟩ := r.property
    exact (different (Subtype.ext (eq.symm.trans (all x hx)))).elim
  · simp

theorem residueFamilyWeight_embedded {I : Type} [Finite I] (A : Set (I → Residue O)) (a : B.Definable J A)
    (d : isRVSet M S (embeddedResidueSet O A)) (fin : (Labels O (embeddedResidueSet O A)).Finite) :
    residueFamilyWeight O hO P S T chi @defSlice (embeddedResidueSet O A) d fin = chi.weight A a := by
  have only (x : I → RV0 O) (hx : x ∈ embeddedResidueSet O A) : code ∘ x = 1 := by
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨y,_,rfl⟩ := hx
    funext i
    exact RVValueSection.valueCoordinate_residueRV _
  by_cases hn : A.Nonempty
  · obtain ⟨y,hy⟩ := hn
    have mem : (residueRV O ∘ y) ∈ embeddedResidueSet O A := by
      rw [embeddedResidueSet_eq_image]
      exact ⟨y,hy,rfl⟩
    rw [residueFamilyWeight_one_label O hO P S T chi @defSlice _ d fin 1 ⟨_,mem,only _ mem⟩ only]
    have eq : residueCoordinateSlice O T (1 : I → O.ValueGroupˣ) (embeddedResidueSet O A) = A := by
      rw [embeddedResidueSet_eq_image]
      ext r
      change (∀ i, r i = 0 → (1 : O.ValueGroupˣ) = 1) ∧
        (fun i => T.join 1 (r i)) ∈ (fun y => residueRV O ∘ y) '' A ↔ r ∈ A
      simp only [implies_true, true_and, T.join_one]
      exact ⟨fun ⟨z,hz,h⟩ => (funext (fun i => residueRV_injective O (congrFun h i))) ▸ hz, fun h => ⟨r,h,rfl⟩⟩
    congr 1
  · have ea := not_nonempty_iff_eq_empty.mp hn
    have ed : embeddedResidueSet O A = ∅ := by rw [embeddedResidueSet_eq_image,ea,image_empty]
    rw [residueFamilyWeight_empty O hO P S T chi @defSlice _ d fin ed]
    exact (show chi.weight A a = 0 from by convert chi.empty I using 2).symm

private theorem residueFamilyWeight_finset {I : Type} [Finite I] (D : Set (I → RV0 O)) (d : isRVSet M S D)
    (f : (Labels O D).Finite) : residueFamilyWeight O hO P S T chi @defSlice D d f =
      ∑ γ ∈ f.toFinset, chi.weight _ (defSlice D d γ) := by
  letI := f.fintype
  exact (Finset.sum_subtype f.toFinset (fun _ => Set.Finite.mem_toFinset _) (fun γ => chi.weight _ (defSlice D d γ))).symm

private theorem residueFamilyWeight_larger_support {I : Type} [Finite I]
    (D : Set (I → RV0 O)) (d : isRVSet M S D) (f : (Labels O D).Finite)
    (C : Set (I → O.ValueGroupˣ)) (g : C.Finite) (sub : (Labels O D) ⊆ C) :
    residueFamilyWeight O hO P S T chi @defSlice D d f = ∑ γ ∈ g.toFinset, chi.weight _ (defSlice D d γ) := by
  rw [residueFamilyWeight_finset]
  apply Finset.sum_subset (fun x hx => (Set.Finite.mem_toFinset g).mpr (sub ((Set.Finite.mem_toFinset f).mp hx)))
  intro γ _ hn
  have eq : residueCoordinateSlice O T γ D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr => by
    apply hn
    apply (Set.Finite.mem_toFinset f).mpr
    exact ⟨_,hr.2,funext fun i => T.valueCoordinate_join_of_valid _ _ (hr.1 i)⟩
  convert chi.empty I using 2

theorem residueFamilyWeight_cut {I : Type} [Finite I]
    (D C : Set (I → RV0 O)) (d : isRVSet M S D) (c : isRVSet M S C)
    (f : (Labels O D).Finite) (g : (Labels O C).Finite) (h : (Labels O (D ∪ C)).Finite)
    (disj : Disjoint D C) : residueFamilyWeight O hO P S T chi @defSlice (D ∪ C) (d.union c) h =
      residueFamilyWeight O hO P S T chi @defSlice D d f + residueFamilyWeight O hO P S T chi @defSlice C c g := by
  rw [residueFamilyWeight_finset O hO P S T chi @defSlice (D ∪ C) (d.union c) h,
    residueFamilyWeight_larger_support O hO P S T chi @defSlice D d f _ h
    (Set.image_mono Set.subset_union_left), residueFamilyWeight_larger_support O hO P S T chi @defSlice C c g _ h
    (Set.image_mono Set.subset_union_right), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  let A := residueCoordinateSlice O T γ D
  let E := residueCoordinateSlice O T γ C
  have disjoint : Disjoint A E := Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp disj hx.2 hy.2
  have law := chi.cut A E (defSlice D d γ) (defSlice C c γ) disjoint
  have eq : residueCoordinateSlice O T γ (D ∪ C) = A ∪ E := by
    ext x
    change ((_ ∧ (_ ∨ _)) ↔ (_ ∧ _) ∨ (_ ∧ _))
    exact and_or_left
  convert law using 2

theorem residueFamilyWeight_prod {I H : Type} [Finite I] [Finite H]
    (D : Set (I → RV0 O)) (C : Set (H → RV0 O)) (d : isRVSet M S D) (c : isRVSet M S C)
    (f : (Labels O D).Finite) (g : (Labels O C).Finite) (h : (Labels O (productSet D C)).Finite)
    (hd : isRVSet M S (productSet D C)) :
    residueFamilyWeight O hO P S T chi @defSlice (productSet D C) hd h =
      residueFamilyWeight O hO P S T chi @defSlice D d f * residueFamilyWeight O hO P S T chi @defSlice C c g := by
  letI := f.fintype
  letI := g.fintype
  letI := h.fintype
  let e : ↥(Labels O (productSet D C)) ≃ ↥(Labels O D) × ↥(Labels O C) := {
    toFun := fun x => (⟨x.val ∘ Sum.inl, by
      obtain ⟨u,hu,eu⟩ := x.property
      exact ⟨u ∘ Sum.inl,hu.1,congrArg (· ∘ Sum.inl) eu⟩⟩,
      ⟨x.val ∘ Sum.inr, by
        obtain ⟨u,hu,eu⟩ := x.property
        exact ⟨u ∘ Sum.inr,hu.2,congrArg (· ∘ Sum.inr) eu⟩⟩)
    invFun := fun p => ⟨Sum.elim p.1.val p.2.val, by
      obtain ⟨x,hx,ex⟩ := p.1.property
      obtain ⟨y,hy,ey⟩ := p.2.property
      refine ⟨Sum.elim x y,⟨hx,hy⟩,?_⟩
      funext i
      cases i with
      | inl i => exact congrFun ex i
      | inr i => exact congrFun ey i⟩
    left_inv := fun x => Subtype.ext (funext fun i => by cases i <;> rfl)
    right_inv := fun p => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  change (∑ γ : Labels O (productSet D C), chi.weight _ (defSlice _ hd γ.val)) =
    (∑ i : Labels O D, chi.weight _ (defSlice _ d i.val)) * (∑ i : Labels O C, chi.weight _ (defSlice _ c i.val))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Fintype.sum_equiv e
  intro γ
  let A := residueCoordinateSlice O T (e γ).1.val D
  let E := residueCoordinateSlice O T (e γ).2.val C
  have law := chi.prod A E (defSlice D d (e γ).1.val) (defSlice C c (e γ).2.val)
  have eq : residueCoordinateSlice O T γ.val (productSet D C) = productSet A E := by
    ext x
    change ((∀ i, x i = 0 → γ.val i = 1) ∧ _) ↔ _
    rw [Sum.forall]
    change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  convert law using 2
  exact eq

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem residueCoordinateLabels_product_finite {I H : Type} (D : Set (I → RV0 O)) (C : Set (H → RV0 O))
    (f : (Labels O D).Finite) (g : (Labels O C).Finite) : (Labels O (productSet D C)).Finite := by
  apply ((f.prod g).image (fun p => Sum.elim p.1 p.2)).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(code ∘ x ∘ Sum.inl,code ∘ x ∘ Sum.inr), ⟨⟨_,hx.1,rfl⟩,⟨_,hx.2,rfl⟩⟩,?_⟩
  funext i
  cases i <;> rfl

section Descent

open MvPolynomial

local notation "lab" => signedLabel O hO
local notation "Obj" => GradedObject M S
local notation "Res" => ResidueObject M S lab

/-- The weight of a residue object, computed on its finite normalized family. -/
def residueWeight (x : Res) : W :=
  residueFamilyWeight O hO P S T chi @defSlice x.val.2.carrier x.val.2.definable
    (residueCoordinateLabels_finite O hO _ x.property)

private def extendWeight (x : Obj) : W := by
  classical
  exact if h : x.2.IsResidue M S lab then residueWeight O hO P S T chi @defSlice ⟨x,h⟩ else 0

private theorem extendWeight_residue (x : Obj) (h : x.2.IsResidue M S lab) :
    extendWeight O hO P S T chi @defSlice x = residueWeight O hO P S T chi @defSlice ⟨x,h⟩ := by
  classical
  rw [extendWeight, dite_eq_left h]

/-- Both sides of a residue relation have only residue generators. A
test evaluation taking value two on all other generators detects them. -/
private theorem residueWeight_respects (a b : MvPolynomial Res ℕ) (rel : residueRelation M S lab a b) :
    MvPolynomial.eval₂ (Nat.castRingHom W) (residueWeight O hO P S T chi @defSlice) a =
      MvPolynomial.eval₂ (Nat.castRingHom W) (residueWeight O hO P S T chi @defSlice) b := by
  classical
  let probe (x : Obj) : ℕ := if x.2.IsResidue M S lab then 1 else 2
  have positive (x : Obj) : 1 ≤ probe x := by unfold probe; split <;> omega
  have detects (x : Obj) (h : probe x = 1) : x.2.IsResidue M S lab := by
    by_contra no
    simp only [probe,ite_eq_right no] at h
    omega
  let embed : Res → Obj := Subtype.val
  have probeEq (r : MvPolynomial Res ℕ) : MvPolynomial.eval₂ (RingHom.id ℕ) probe (rename embed r) =
      MvPolynomial.eval₂ (RingHom.id ℕ) (fun _ : Obj => 1) (rename embed r) := by
    rw [eval₂_rename,eval₂_rename]
    congr 1
    funext x
    exact ite_eq_left x.property
  have pa := probeEq a
  have pb := probeEq b
  let weight := extendWeight O hO P S T chi @defSlice
  have lift (r : MvPolynomial Res ℕ) : MvPolynomial.eval₂ (Nat.castRingHom W) weight (rename embed r) =
      MvPolynomial.eval₂ (Nat.castRingHom W) (residueWeight O hO P S T chi @defSlice) r := by
    rw [eval₂_rename]
    congr 1
    funext x
    exact extendWeight_residue O hO P S T chi @defSlice x.val x.property
  refine (lift a).symm.trans (Eq.trans ?_ (lift b))
  change RVRelation M S (rename embed a) (rename embed b) at rel
  generalize rename embed a = p at pa rel ⊢
  generalize rename embed b = q at pb rel ⊢
  cases rel with
  | iso U C eq =>
    have hu := detects ⟨_,U⟩ (by simpa [eval₂_X] using pa)
    have hc := detects ⟨_,C⟩ (by simpa [eval₂_X] using pb)
    simp only [eval₂_X, weight, extendWeight_residue _ _ _ _ _ _ _ _ hu,
      extendWeight_residue _ _ _ _ _ _ _ _ hc, residueWeight]
    exact residueFamilyWeight_iso O hO P S T chi @defSlice _ _ _ _ eq
  | zero U eq =>
    have hu := detects ⟨_,U⟩ (by simpa [eval₂_X] using pa)
    simp only [eval₂_X, eval₂_zero, weight, extendWeight_residue _ _ _ _ _ _ _ _ hu, residueWeight]
    exact residueFamilyWeight_empty O hO P S T chi @defSlice _ _ _ eq
  | one U eq =>
    have hu := detects ⟨_,U⟩ (by simpa [eval₂_X] using pa)
    obtain ⟨x,hx⟩ := eq
    simp only [eval₂_X, eval₂_one, weight, extendWeight_residue _ _ _ _ _ _ _ _ hu, residueWeight]
    exact residueFamilyWeight_singleton O hO P S T chi @defSlice _ _ _ x hx
  | cut U V W A C hd hc disj cover ed ec =>
    have hu := detects ⟨_,U⟩ (by simpa [eval₂_X] using pa)
    have pb' : probe ⟨_,V⟩ + probe ⟨_,W⟩ = 2 := by simpa [eval₂_X,eval₂_add] using pb
    have hpv : 1 ≤ probe ⟨_,V⟩ := positive ⟨_,V⟩
    have hpw : 1 ≤ probe ⟨_,W⟩ := positive ⟨_,W⟩
    have h1 : probe ⟨_,V⟩ = 1 := by omega
    have h2 : probe ⟨_,W⟩ = 1 := by omega
    have hv := detects ⟨_,V⟩ h1
    have hw := detects ⟨_,W⟩ h2
    have fU := residueCoordinateLabels_finite O hO _ hu
    have fV := residueCoordinateLabels_finite O hO _ hv
    have fW := residueCoordinateLabels_finite O hO _ hw
    have fA := fU.subset (Set.image_mono (cover ▸ Set.subset_union_left))
    have fC := fU.subset (Set.image_mono (cover ▸ Set.subset_union_right))
    have fUnion : (Labels O (A ∪ C)).Finite := cover.symm ▸ fU
    simp only [eval₂_X, eval₂_add, weight, extendWeight_residue _ _ _ _ _ _ _ _ hu,
      extendWeight_residue _ _ _ _ _ _ _ _ hv, extendWeight_residue _ _ _ _ _ _ _ _ hw, residueWeight]
    have cut := residueFamilyWeight_cut O hO P S T chi @defSlice A C hd hc fA fC fUnion disj
    have eq : residueFamilyWeight O hO P S T chi @defSlice U.carrier U.definable fU =
        residueFamilyWeight O hO P S T chi @defSlice (A ∪ C) (hd.union hc) fUnion :=
      residueFamilyWeight_congr O hO P S T chi @defSlice _ _ _ _ cover.symm
    exact eq.trans (cut.trans (congrArg₂ (·+·)
      (residueFamilyWeight_iso O hO P S T chi @defSlice hd V.definable fA fV ed)
      (residueFamilyWeight_iso O hO P S T chi @defSlice hc W.definable fC fW ec)))
  | prod U V W eq =>
    have hw := detects ⟨_,W⟩ (by simpa [eval₂_X] using pa)
    have pb' : probe ⟨_,U⟩ * probe ⟨_,V⟩ = 1 := by simpa [eval₂_X,eval₂_mul] using pb
    have hU : probe ⟨_,U⟩ = 1 := by
      have bound : probe ⟨_,U⟩ ≤ probe ⟨_,U⟩ * probe ⟨_,V⟩ := by
        simpa only [mul_one] using Nat.mul_le_mul_left (probe ⟨_,U⟩) (positive ⟨_,V⟩)
      exact le_antisymm (pb' ▸ bound) (positive ⟨_,U⟩)
    have hV : probe ⟨_,V⟩ = 1 := by simpa only [hU,one_mul] using pb'
    have hu := detects ⟨_,U⟩ hU
    have hv := detects ⟨_,V⟩ hV
    have fU := residueCoordinateLabels_finite O hO _ hu
    have fV := residueCoordinateLabels_finite O hO _ hv
    have fW := residueCoordinateLabels_finite O hO _ hw
    have fProd := residueCoordinateLabels_product_finite O _ _ fU fV
    have dp := rv_product_definable U.definable V.definable
    simp only [eval₂_X, eval₂_mul, weight, extendWeight_residue _ _ _ _ _ _ _ _ hu,
      extendWeight_residue _ _ _ _ _ _ _ _ hv, extendWeight_residue _ _ _ _ _ _ _ _ hw, residueWeight]
    exact (residueFamilyWeight_iso O hO P S T chi @defSlice dp W.definable fProd fW eq).symm.trans
      (residueFamilyWeight_prod O hO P S T chi @defSlice _ _ U.definable V.definable fU fV fProd dp)

/-- Descend an ordinary measure to the residue semiring. -/
def residueFamilyEuler : ResidueSemiring M S lab →+* W :=
  (ringConGen (residueRelation M S lab)).lift (MvPolynomial.eval₂Hom (Nat.castRingHom W)
    (residueWeight O hO P S T chi @defSlice))
    (RingCon.ringConGen_le.mpr (residueWeight_respects O hO P S T chi @defSlice))

theorem residueFamilyEuler_class {k} (D : RVObject M S k) (h : D.IsResidue M S lab) :
    residueFamilyEuler O hO P S T chi @defSlice (residueClass D h) =
      residueWeight O hO P S T chi @defSlice ⟨⟨k,D⟩,h⟩ := by
  exact MvPolynomial.eval₂_X ..

theorem residueFamilyEuler_point :
    residueFamilyEuler O hO P S T chi @defSlice
      (residueClass (residuePointObject O hO P S) (residuePoint_finite O hO P S lab)) = 1 := by
  rw [residueFamilyEuler_class, residueWeight]
  exact residueFamilyWeight_singleton O hO P S T chi @defSlice _ _ _ 1 rfl

end Descent

end Measure

variable {K : Type u} {F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) {L J : Language} [L.Structure K] [L.Structure (Residue O)] [J.Structure (Residue O)]
  (hO : IsOrderConvex O) (P : F → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO P))
  (T : RVValueSection O) {B : Set (Residue O)} (chi : OrdinaryResidueEuler.{u} J B)

local notation "M" => canonicalStructure (L := L) O hO P
local notation "code" => RVValueSection.valueCoordinate

variable (defSlice : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
  isRVSet (canonicalStructure (L := L) O hO P) S D →
  ∀ γ, B.Definable J (residueCoordinateSlice O T γ D))

local notation "lab" => signedLabel O hO

theorem residueFamilyWeight_unitLine (D : Set (Fin 1 → RV0 O)) (d : isRVSet M S D) (fin : (Labels O D).Finite)
    (eq : D = positiveUnitLine (J := L) O hO P)
    (ray : ∀ d : B.Definable J (residuePositiveRay O hO), chi.weight _ d = -1) :
    residueFamilyWeight O hO P S T chi @defSlice D d fin = -1 := by
  have labels (x : Fin 1 → RV0 O) (hx : x ∈ D) : code ∘ x = 1 := by
    have ht : (∀ i, x i ≠ 0) ∧ lab ∘ x ∈ ({1} : Set (Fin 1 → SignedValueGroup O)) := eq.subset hx
    funext i
    have hi := congrFun (Set.mem_singleton_iff.mp ht.2) i
    apply Units.ext
    change (code (x i) : O.ValueGroup) = 1
    change lab (x i) = 1 at hi
    rw [RVValueSection.coe_valueCoordinate (ht.1 i), unsignedValue_of_signedLabel O hO _ (ht.1 i), hi]
    rfl
  have one : (1 : Fin 1 → RV0 O) ∈ D := by
    rw [eq]
    refine ⟨fun _ => ?_, Set.mem_singleton_iff.mpr ?_⟩
    · change (1 : RV0 O) ≠ 0
      simpa only [map_one] using (rv_eq_zero_iff O).not.mpr (one_ne_zero : (1 : K) ≠ 0)
    · funext i
      change lab 1 = 1
      rw [show (1 : SignedValueGroup O) = (1,1) from rfl]
      simpa only [positiveRVToRV0_one, map_one, positiveValueLabel, toMul_ofMul] using signedLabel_code O hO (1 : PositiveRV O)
  rw [residueFamilyWeight_one_label O hO P S T chi @defSlice _ _ _ 1 ⟨1,one,labels 1 one⟩ labels]
  have slice : residueCoordinateSlice O T (1 : Fin 1 → O.ValueGroupˣ) D = residuePositiveRay O hO := by
    rw [← show residueTrace O (positiveUnitLine (J := L) O hO P) = residuePositiveRay O hO from positiveUnitLine_trace O hO P]
    ext r
    simp [residueCoordinateSlice,residueTrace,eq,T.join_one,Function.comp_def]
  have norm := ray (slice ▸ defSlice D d 1)
  convert norm using 2


end GeneralizedEuler.Section4
