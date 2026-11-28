module

public import Section4.GradedEulerMaps
public import Section4.ResidueEulerIsomorphism
public import Section4.DistinguishedResiduePoint
public import Section4.RVProducts
public import Section4.TaggedObjects
import all Section4.Factors
import all Section4.ResidueScissors
import all Section4.Scissors
import all Section4.ResidueEulerIsomorphism
import all Section4.DistinguishedResiduePoint
import all Section4.PositivePresentations

/-! Homogeneous presentations of positive residue classes. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open GeneralizedEuler.Section2 FirstOrder MvPolynomial
open scoped BigOperators

variable {L : Language} {E : Type*} {Z : TCsort → Type*} {M : SortedStructure L E Z}
  {S : SortedSubstructure M} {Γ : Type*} (v : Z .rv → Γ) {k l : ℕ}

namespace RVObject

/-- The structure map of a Cartesian product keeps both tuples of
labels, including when one of the tuples is empty. -/
def cartesianProduct (U : RVObject M S k) (V : RVObject M S l) : RVObject M S (k+l) := by
  let e := finSumFinEquiv (m := U.arity) (n := V.arity)
  let d := finSumFinEquiv (m := k) (n := l)
  let C : Set (Fin (U.arity + V.arity) → Z .rv) := {x | x ∘ e ∈ productSet U.carrier V.carrier}
  let left (x : C) : U.carrier := ⟨x.val ∘ e ∘ Sum.inl,x.property.1⟩
  let right (x : C) : V.carrier := ⟨x.val ∘ e ∘ Sum.inr,x.property.2⟩
  let f (x : C) := Sum.elim (U.label (left x)) (V.label (right x)) ∘ d.symm
  refine ⟨_, C, isRVSet_precomp e (rv_product_definable U.definable V.definable), f, ?_, ?_, ?_⟩
  · let lu : Fin U.arity ⊕ Fin k → Fin (U.arity + V.arity) ⊕ Fin (k+l) :=
      Sum.map (e ∘ Sum.inl) (d ∘ Sum.inl)
    let rv : Fin V.arity ⊕ Fin l → Fin (U.arity + V.arity) ⊕ Fin (k+l) :=
      Sum.map (e ∘ Sum.inr) (d ∘ Sum.inr)
    have u : isRVSet M S {w : Fin U.arity ⊕ Fin k → Z .rv |
        ∃ a : U.carrier, a.val = w ∘ Sum.inl ∧ U.label a = w ∘ Sum.inr} := U.graph
    have v : isRVSet M S {w : Fin V.arity ⊕ Fin l → Z .rv |
        ∃ a : V.carrier, a.val = w ∘ Sum.inl ∧ V.label a = w ∘ Sum.inr} := V.graph
    have h := isRVSet_inter (isRVSet_precomp lu u) (isRVSet_precomp rv v)
    change isRVSet M S {w : Fin (U.arity + V.arity) ⊕ Fin (k+l) → Z .rv |
      ∃ x : C, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr}
    convert h using 1
    ext w
    change (∃ x : C, x.val = w ∘ Sum.inl ∧ f x = w ∘ Sum.inr) ↔ _
    constructor
    · rintro ⟨x,hx,hf⟩
      refine ⟨⟨left x, ?_, ?_⟩, ⟨right x, ?_, ?_⟩⟩
      · exact congrArg (· ∘ e ∘ Sum.inl) hx
      · funext i
        simpa only [f,lu,Function.comp_apply,Sum.map_inr,Equiv.symm_apply_apply,Sum.elim_inl]
          using congrFun hf (d (.inl i))
      · exact congrArg (· ∘ e ∘ Sum.inr) hx
      · funext i
        simpa only [f,rv,Function.comp_apply,Sum.map_inr,Equiv.symm_apply_apply,Sum.elim_inr]
          using congrFun hf (d (.inr i))
    · rintro ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩
      let x : C := ⟨w ∘ Sum.inl, ⟨ha ▸ a.property,hb ▸ b.property⟩⟩
      have la : left x = a := Subtype.ext ha.symm
      have rb : right x = b := Subtype.ext hb.symm
      refine ⟨x,rfl,funext fun i => ?_⟩
      obtain ⟨j,rfl⟩ := d.surjective i
      cases j with
      | inl j => simpa only [f,lu,Function.comp_apply,Sum.map_inr,Equiv.symm_apply_apply,Sum.elim_inl,la] using congrFun ha' j
      | inr j => simpa only [f,rv,Function.comp_apply,Sum.map_inr,Equiv.symm_apply_apply,Sum.elim_inr,rb] using congrFun hb' j
  · intro x j
    obtain ⟨i,rfl⟩ := d.surjective j
    cases i with
    | inl i => simpa only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using U.nonzero (left x) i
    | inr i => simpa only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] using V.nonzero (right x) i
  · intro y
    let pair (x : C) := (left x,right x)
    have injective : Function.Injective pair := by
      intro x z h
      apply Subtype.ext
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j with
      | inl j => exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) j
      | inr j => exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) j
    apply (((U.finiteFibers (y ∘ d ∘ Sum.inl)).prod (V.finiteFibers (y ∘ d ∘ Sum.inr))).preimage
      injective.injOn).subset
    intro x hx
    have eq : f x = y := hx
    refine ⟨?_,?_⟩
    · change U.label (left x) = _
      funext i
      simpa only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using congrFun eq (d (.inl i))
    · change V.label (right x) = _
      funext i
      simpa only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] using congrFun eq (d (.inr i))

theorem cartesianProduct_residue (U : RVObject M S k) (V : RVObject M S l)
    (hu : U.IsResidue M S v) (hv : V.IsResidue M S v) :
    (U.cartesianProduct V).IsResidue M S v := by
  let e := finSumFinEquiv (m := U.arity) (n := V.arity)
  apply ((hu.prod hv).image (fun p => Sum.elim p.1 p.2 ∘ e.symm)).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨(v ∘ x.val ∘ e ∘ Sum.inl,v ∘ x.val ∘ e ∘ Sum.inr), ⟨?_,?_⟩,?_⟩
  · exact ⟨⟨_,x.property.1⟩,rfl⟩
  · exact ⟨⟨_,x.property.2⟩,rfl⟩
  · funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
      <;> rfl

theorem residue_class_cartesianProduct (U : RVObject M S k) (V : RVObject M S l)
    (hu : U.IsResidue M S v) (hv : V.IsResidue M S v) :
    residueClass (U.cartesianProduct V) (cartesianProduct_residue v U V hu hv) =
      residueClass U hu * residueClass V hv := by
  apply residue_class_product
  exact rv_reindex_equivalent M S finSumFinEquiv.symm _ (rv_product_definable U.definable V.definable)

end RVObject

private theorem residueSemiring_sum_generators (x : ResidueSemiring M S v)
    (Q : RVObject M S 0) (hQ : Q.IsResidue M S v) (one : residueClass Q hQ = 1) :
    ∃ (I : Type) (_ : Fintype I) (U : I → ResidueObject M S v),
      x = ∑ i, residueClass (U i).val.2 (U i).property := by
  let q := (ringConGen (residueRelation M S v)).mk'
  obtain ⟨a,rfl⟩ := (ringConGen (residueRelation M S v)).mk'_surjective x
  change ∃ (I : Type) (_ : Fintype I) (U : I → ResidueObject M S v),
    q a = ∑ i, residueClass (U i).val.2 (U i).property
  induction a using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Fin a,inferInstance,fun _ => ⟨⟨0,Q⟩,hQ⟩,?_⟩
    simp [one,show MvPolynomial.C a = (a : MvPolynomial (ResidueObject M S v) ℕ) by
      exact map_natCast _ a]
  | add a b ha hb =>
    obtain ⟨I,_,U,eU⟩ := ha
    obtain ⟨H,_,V,eV⟩ := hb
    refine ⟨I ⊕ H,inferInstance,Sum.elim U V,?_⟩
    rw [Fintype.sum_sum_type,map_add,eU,eV]
    rfl
  | mul_X a b ha =>
    obtain ⟨I,_,U,eU⟩ := ha
    have qb : q (X b) = residueClass b.val.2 b.property := by
      rcases b with ⟨⟨_,_⟩,_⟩
      rfl
    let V (i : I) : ResidueObject M S v := ⟨⟨_,
      (U i).val.2.cartesianProduct b.val.2⟩, by
        change ((U i).val.2.cartesianProduct b.val.2).IsResidue M S v
        exact RVObject.cartesianProduct_residue v (U i).val.2 b.val.2 (U i).property b.property⟩
    refine ⟨I,inferInstance,V,?_⟩
    rw [map_mul,eU,qb,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change residueClass (U i).val.2 (U i).property * residueClass b.val.2 b.property =
      residueClass ((U i).val.2.cartesianProduct b.val.2)
        (RVObject.cartesianProduct_residue v (U i).val.2 b.val.2 (U i).property b.property)
    exact (RVObject.residue_class_cartesianProduct v (U i).val.2 b.val.2
      (U i).property b.property).symm

section Canonical

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language}
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (P : E → RV0 O → RV0 O) (S : SortedSubstructure (canonicalStructure (L := L) O hO P))

local notation "N" => canonicalStructure (L := L) O hO P
local notation "lab" => signedLabel O hO
local notation "Res" => ResidueSemiring N S lab

/-- A positive homogeneous class is a finite sum of objects of its
own degree. Taking the coefficient in the scissor semiring itself
avoids any cancellation or groupification. -/
theorem residueDegree_sum_generators {k : ℕ} (x : residueDegree (M := N) (S := S) lab k) :
    ∃ (I : Type) (_ : Fintype I) (U : I → RVObject N S k) (h : ∀ i, (U i).IsResidue N S lab),
      x.val = ∑ i, residueClass (U i) (h i) := by
  classical
  obtain ⟨I,_,U,eU⟩ := residueSemiring_sum_generators lab x.val
    (residueTuplePointObject O hO P S 0) (residueTuplePoint_finite O hO P S lab 0)
    (residue_class_one _ _ ⟨_,rfl⟩)
  let H := {i : I // k = (U i).val.1}
  let V (i : H) : RVObject N S k := i.property.symm ▸ (U i.val).val.2
  have hObj (i : H) : (U i.val).val = (⟨k,V i⟩ : GradedObject N S) :=
    Sigma.ext i.property.symm (eqRec_heq i.property.symm (U i.val).val.2).symm
  have hV (i : H) : (V i).IsResidue N S lab := by
    change (⟨k,V i⟩ : GradedObject N S).2.IsResidue N S lab
    rw [← hObj i]
    exact (U i.val).property
  have same (i : H) : residueClass (V i) (hV i) = residueClass (U i.val).val.2 (U i.val).property := by
    apply congrArg (fun g : ResidueObject N S lab => (ringConGen (residueRelation N S lab)).mk' (X g))
    apply Subtype.ext
    exact (hObj i).symm
  let mark := GradedEuler.polynomialMeasure _ _ (GradedEuler.residue_homogeneous N S lab) (RingHom.id Res)
  have coeff : (mark x.val).coeff k = x.val := by
    have law : mark x.val = Polynomial.C x.val * Polynomial.X ^ k := x.property
    rw [law, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  have term (i : I) : mark (residueClass (U i).val.2 (U i).property) =
      Polynomial.C (residueClass (U i).val.2 (U i).property) * Polynomial.X ^ (U i).val.1 := by
    have h := (residueDegree_class lab (U i).val.2 (U i).property).out
    exact h
  refine ⟨H,inferInstance,V,hV,?_⟩
  rw [← coeff,eU,map_sum,Polynomial.finsetSum_coeff]
  simp only [term,Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  have filter (i : I) : i ∈ (Finset.univ.filter fun j => k = (U j).val.1) ↔
      (fun j : I => k = (U j).val.1) i := by simp
  rw [Finset.sum_subtype _ filter]
  exact Finset.sum_congr rfl (fun i _ => (same i).symm)

end Canonical

end GeneralizedEuler.Section4
