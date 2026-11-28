module

public import Section4.PositiveResidueClassification
import all Section4.PositiveResidueClassification
import all Section4.ResidueFamilyEuler
import all Section4.ResidueCoordinateFamilies
import all Section4.ResidueClasses
import all Section4.ResidueScissors
import all Section4.FiniteScissors
import all Section4.Objects

/-! Bound the positive residue dimension by the degree using the
actual finite-to-one RV labels. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder Set ResidueCoordinateFamily
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

universe u

variable {K : Type u} {E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (power : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (T : RVValueSection O)

local notation "N" => canonicalStructure (L := L) O hO power
local notation "B" => (residueRV O ⁻¹' S.carrier TCsort.rv)
local notation "lab" => signedLabel O hO
local notation "code" => RVValueSection.valueCoordinate

variable {k : ℕ} (U : RVObject (canonicalStructure (L := L) O hO power) S k)

@[expose] def residueLabelGraph : Set (Fin U.arity ⊕ Fin k → RV0 O) :=
  {w | ∃ x : U.carrier, x.val = w ∘ Sum.inl ∧ U.label x = w ∘ Sum.inr}

theorem residueLabelGraph_definable : isRVSet N S (residueLabelGraph O hO power S U) := U.graph

private theorem labelGraph_iso : RVDefinablyEquivalent N S.carrier U.carrier (residueLabelGraph O hO power S U) := by
  let G := residueLabelGraph O hO power S U
  let toGraph (x : U.carrier) : G := ⟨Sum.elim x.val (U.label x),⟨x,rfl,rfl⟩⟩
  let fromGraph (w : G) : U.carrier := ⟨w.val ∘ Sum.inl,by
    obtain ⟨x,hx,_⟩ := w.property
    rw [← hx]; exact x.property⟩
  let e : U.carrier ≃ G := ⟨toGraph,fromGraph,fun _ => rfl,fun w => by
    obtain ⟨x,hx,hy⟩ := w.property
    have eq : fromGraph w = x := Subtype.ext hx.symm
    apply Subtype.ext
    change Sum.elim (fromGraph w).val (U.label (fromGraph w)) = w.val
    rw [eq,hx,hy]
    funext i
    cases i <;> rfl⟩
  suffices graphDef : SortedDefinableOver N S.carrier (rvGraph (X := CanonicalSort O) (fun w => (e.symm w).val)) from
    ⟨e,by simpa only [Equiv.symm_symm] using definable_rvGraph_inverse (M := N) (A := S.carrier) e.symm graphDef⟩
  let I := (Fin U.arity ⊕ Fin k) ⊕ Fin U.arity
  let W : TCsort → Type u := fun s => (S.carrier s : Type u) ⊕ RVVariables I s
  let cuts (i : Fin U.arity) : SortedFormula L E W := .equal (s := .rv)
    (.var (.inr (.inl (.inl i)))) (.var (.inr (.inr i)))
  have cutDef : isRVSet N S {x : I → RV0 O | ∀ i, x (.inl (.inl i)) = x (.inr i)} := by
    refine ⟨SortedFormula.allOf (List.ofFn cuts),fun x => ?_⟩
    simp only [mem_ofPred_eq,SortedFormula.realize_allOf,List.mem_ofFn,forall_exists_index]
    exact ⟨fun h _ i hi => hi ▸ h i,fun h i => h _ i rfl⟩
  have d := isRVSet_inter (isRVSet_precomp Sum.inl (residueLabelGraph_definable O hO power S U)) cutDef
  have eq : rvGraph (X := CanonicalSort O) (fun w => (e.symm w).val) =
      {w | w .rv ∘ Sum.inl ∈ G ∧ ∀ i, w .rv (.inl (.inl i)) = w .rv (.inr i)} := by
    ext w
    change (∃ g : G, g.val = w .rv ∘ Sum.inl ∧ g.val ∘ Sum.inl = w .rv ∘ Sum.inr) ↔
      w .rv ∘ Sum.inl ∈ G ∧ ∀ i, w .rv (.inl (.inl i)) = w .rv (.inr i)
    constructor
    · rintro ⟨g,hg,he⟩
      exact ⟨hg ▸ g.property, fun i => (congrFun hg (.inl i)).symm.trans (congrFun he i)⟩
    · rintro ⟨h,h'⟩
      exact ⟨⟨_,h⟩,rfl,funext h'⟩
  rw [eq]
  exact d

/-- Finite input value labels imply finite value labels for the whole
label graph. On each input-value slice, a residue tuple determines at
most one output-value tuple. -/
private theorem labelGraph_value_labels_finite
    (fin : (Labels O U.carrier).Finite)
    (sep : SeparatedSets (fun _ => True) (fun _ => True)
      {w : ((Fin U.arity ⊕ Fin k → O.ValueGroupˣ) × (Fin U.arity ⊕ Fin k → Residue O)) |
        (fun i => T.join (w.1 i) (w.2 i)) ∈ residueLabelGraph O hO power S U}) :
    (Labels O (residueLabelGraph O hO power S U)).Finite := by
  let I := Fin U.arity ⊕ Fin k
  let G := residueLabelGraph O hO power S U
  let D (α : Fin U.arity → O.ValueGroupˣ) :=
    {w : (Fin k → O.ValueGroupˣ) × (I → Residue O) |
      (fun i => T.join (Sum.elim α w.1 i) (w.2 i)) ∈ G}
  have output (α : Fin U.arity → O.ValueGroupˣ) : (Prod.fst '' D α).Finite := by
    have sepD : SeparatedSets (fun _ => True) (fun _ => True) (D α) :=
      SeparatedSets.preimage (Sum.elim α) id (fun _ => trivial) (fun _ => trivial) sep
    apply sepD.finite_fst_of_functional
    rintro β β' z ⟨x,hx,hf⟩ ⟨x',hx',hf'⟩
    have eqX : x = x' := Subtype.ext (hx.trans hx'.symm)
    subst x'
    funext i
    have nz : z (.inr i) ≠ 0 := by
      intro h
      have hfz := congrFun hf i
      change U.label x i = T.join (β i) (z (.inr i)) at hfz
      rw [h,T.join_zero] at hfz
      exact U.nonzero x i hfz
    have eqF : T.join (β i) (z (.inr i)) = T.join (β' i) (z (.inr i)) :=
      (congrFun hf i).symm.trans (congrFun hf' i)
    calc
      β i = code (T.join (β i) (z (.inr i))) := (T.valueCoordinate_join _ nz).symm
      _ = code (T.join (β' i) (z (.inr i))) := congrArg code eqF
      _ = β' i := T.valueCoordinate_join _ nz
  letI := fin.fintype
  apply (Set.finite_iUnion (fun α : Labels O U.carrier => (output α.val).image (Sum.elim α.val))).subset
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,hx,hf⟩ := hw
  have hxmem : code ∘ w ∘ Sum.inl ∈ Labels O U.carrier := ⟨x.val,x.property,by rw [hx]⟩
  let α : Labels O U.carrier := ⟨_,hxmem⟩
  refine Set.mem_iUnion.mpr ⟨α,_,⟨(code ∘ w ∘ Sum.inr,T.residueCoordinate ∘ w),?_,rfl⟩,?_⟩
  · change (fun i => T.join (Sum.elim α.val (code ∘ w ∘ Sum.inr) i) (T.residueCoordinate (w i))) ∈ G
    have eq : Sum.elim α.val (code ∘ w ∘ Sum.inr) = code ∘ w := by
      funext i
      cases i <;> rfl
    rw [eq]
    simpa only [Function.comp_apply,T.join_coordinates] using (show w ∈ G from ⟨x,hx,hf⟩)
  · funext i
    cases i <;> rfl

private theorem fixed_value_slice_finite_fibers (γ : Fin U.arity ⊕ Fin k → O.ValueGroupˣ)
    (y : Fin k → Residue O) :
    {r : Fin U.arity → Residue O | Sum.elim r y ∈ residueCoordinateSlice O T γ
      (residueLabelGraph O hO power S U)}.Finite := by
  classical
  let D := {r : Fin U.arity → Residue O | Sum.elim r y ∈ residueCoordinateSlice O T γ
    (residueLabelGraph O hO power S U)}
  let f (r : D) : U.carrier := ⟨fun i => T.join (γ (.inl i)) (r.val i), by
    obtain ⟨x,hx,_⟩ := r.property.2
    change x.val = (fun i => T.join (γ (.inl i)) (r.val i)) at hx
    rw [← hx]
    exact x.property⟩
  have inj : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    funext i
    have hi := congrArg T.residueCoordinate (congrFun (congrArg Subtype.val he) i)
    simpa only [f,T.residueCoordinate_join] using hi
  let out (i : Fin k) := T.join (γ (.inr i)) (y i)
  have h (r : D) : f r ∈ U.label ⁻¹' {out} := by
    obtain ⟨x,hx,hy⟩ := r.property.2
    have eq : f r = x := Subtype.ext hx.symm
    exact Set.mem_singleton_iff.mpr (eq.symm ▸ hy)
  let g (r : D) : U.label ⁻¹' {out} := ⟨f r,h r⟩
  have := (U.finiteFibers out).to_subtype
  have : Finite D := Finite.of_injective g (fun _ _ eq => inj (congrArg Subtype.val eq))
  exact Set.toFinite D

variable (defSlice : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
  isRVSet (canonicalStructure (L := L) O hO power) S D →
  ∀ γ, (residueRV O ⁻¹' S.carrier .rv).Definable L (residueCoordinateSlice O T γ D))
  (ordinary : OrdinaryResidueClassGeometry.{u} L (residueRV O ⁻¹' S.carrier .rv))

/-- The residue dimension bound in Remark 4.8 follows by applying the
ordinary finite-to-one dimension theorem to the normalized label graph. -/
theorem positiveResidueMeasure_degree_class (hu : U.IsResidue N S lab)
    (sep : SeparatedSets (fun _ => True) (fun _ => True)
      {w : ((Fin U.arity ⊕ Fin k → O.ValueGroupˣ) × (Fin U.arity ⊕ Fin k → Residue O)) |
        (fun i => T.join (w.1 i) (w.2 i)) ∈ residueLabelGraph O hO power S U}) :
    (positiveResidueMeasure O hO power S T @defSlice ordinary (residueClass U hu)).degreeLE k := by
  classical
  let D := residueLabelGraph O hO power S U
  have d : isRVSet N S D := residueLabelGraph_definable O hO power S U
  have fin := residueCoordinateLabels_finite O hO U.carrier hu
  have graphFin : (Labels O D).Finite := labelGraph_value_labels_finite O hO power S T U fin sep
  rw [positiveResidueMeasure,residueFamilyEuler_class,residueWeight]
  rw [residueFamilyWeight_iso O hO power S T ordinary.measure @defSlice U.definable d _ graphFin
    (labelGraph_iso O hO power S U)]
  letI := graphFin.fintype
  change ResidueClass.degreeLE k (∑ γ : Labels O D, ordinary.measure.weight _ (defSlice D d γ.val))
  have bounds (a : Finset (Labels O D)) :
      ResidueClass.degreeLE k (∑ γ ∈ a, ordinary.measure.weight _ (defSlice D d γ.val)) := by
    induction a using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact trivial
    | @insert γ a ha ih =>
      rw [Finset.sum_insert ha]
      exact ResidueClass.degree_add (ordinary.finite_projection _ _
        (fixed_value_slice_finite_fibers O hO power S T U γ.val)) ih
  exact bounds Finset.univ

end GeneralizedEuler.Section4
