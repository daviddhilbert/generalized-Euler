module

public import Section2.TaggedFormulaElimination
public import Section2.TaggedTheory
public import Mathlib.ModelTheory.ElementaryMaps
import all Section2.TaggedLanguage

set_option linter.style.haveILetI false

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z b

variable {L : Language.{u,v}} {E : Type w}
  {X : TCsort → Type z} (M : SortedStructure L E X)

private theorem all_realize_of_elementary {J : Language} {B A : Type*}
    [J.Structure B] [J.Structure A] (e : B ↪ₑ[J] A)
    {I : Type*} [Finite I] (φ : J.Formula I) (h : ∀ x : I → B, φ.Realize x) :
    ∀ x : I → A, φ.Realize x := by
  let ψ : J.Sentence := (φ.relabel (Sum.inr : I → Empty ⊕ I)).iAlls I
  have source : B ⊨ ψ := by
    rw [Sentence.Realize]
    simpa only [ψ,Formula.realize_iAlls,Formula.realize_relabel,Sum.elim_comp_inr] using h
  have target : A ⊨ ψ := (e.map_sentence ψ).mp source
  rw [Sentence.Realize] at target
  simpa only [ψ,Formula.realize_iAlls,Formula.realize_relabel,Sum.elim_comp_inr] using target

namespace CompleteTaggedPresentation

variable (d : ∀ s, SortedTerm L E (fun _ => Empty) s)

private theorem realize_defaultTerm {A : Type*} [(taggedLanguage L E).Structure A]
    {Y : TCsort → Type*} {N : SortedStructure L E Y} (P : GuardedPresentation N A)
    {I : Type*} (x : I → A) (s : TCsort) :
    ((d s).toTagged.relabel (fun a => a.2.elim : TaggedVar (fun _ => Empty) → I)).realize x =
      P.sortEmbedding s ((d s).realize N (fun _ => Empty.elim)) := by
  rw [Term.realize_relabel, show x ∘ _ = P.assignment (fun _ => Empty.elim) from
    funext (fun a => a.2.elim)]
  exact (d s).realize_toGuarded P _

/-- The actual disjoint-sum encoding has all the laws of the complete presentation. -/
theorem tagged :
    let defaultValue := fun s => (d s).realize M (fun _ => Empty.elim)
    letI := taggedStructure M defaultValue
    CompleteTaggedPresentation (taggedPresentation M defaultValue) d := by
  classical
  let defaultValue := fun s => (d s).realize M (fun _ => Empty.elim)
  letI := taggedStructure M defaultValue
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    cases x with
    | inl x => exact ⟨.vf,x,rfl⟩
    | inr x => exact ⟨.rv,x,rfl⟩
  · intro s t x y h
    cases s <;> cases t <;> first | rfl | cases h
  · intro n f x h
    have bad : ¬ ∀ i : Fin f.inputs.length, (untag (f.inputs.get i) (x (Fin.cast f.arity i))).isSome := by
      rintro yes
      obtain ⟨i,hi⟩ := h
      exact hi ((hasTag_iff _ _).mp (yes i))
    change tag f.output (if _ then _ else defaultValue f.output) = _
    rw [ite_eq_right (show ¬tagsMatch f.inputs (x ∘ Fin.cast f.arity) from bad)]
    rfl
  · intro n ss h r x bad
    rintro ⟨correct,_⟩
    obtain ⟨i,hi⟩ := bad
    exact hi ((hasTag_iff _ _).mp (correct i))

variable {A : Type b} [(taggedLanguage L E).Structure A]
    {Y : TCsort → Type*} {N : SortedStructure L E Y}
    (P : GuardedPresentation N A)

/-- Complete guard laws transfer along the elementary embedding of the
original tagged model. Each law is a universal sentence. -/
theorem of_elementary
    (e : letI := taggedStructure M (fun s => (d s).realize M (fun _ => Empty.elim))
      TaggedCarrier X ↪ₑ[taggedLanguage L E] A) :
    CompleteTaggedPresentation P d := by
  classical
  let defaultValue := fun s => (d s).realize M (fun _ => Empty.elim)
  letI := taggedStructure M defaultValue
  let P₀ := taggedPresentation M defaultValue
  have H₀ : CompleteTaggedPresentation P₀ d := tagged M d
  let guard (s : TCsort) := sortGuardFormula (L := L) (E := E) s (.var (() : Unit))
  have cover := all_realize_of_elementary e (guard .vf ⊔ guard .rv) (by
    intro x
    rw [Formula.realize_sup, sortGuardFormula_realize P₀, sortGuardFormula_realize P₀]
    obtain ⟨s,y,h⟩ := H₀.covers (x ())
    cases s
    · exact Or.inl ⟨y,h⟩
    · exact Or.inr ⟨y,h⟩)
  have disjoint := all_realize_of_elementary e ((guard .vf).imp (guard .rv).not) (by
    intro x
    rw [Formula.realize_imp, Formula.realize_not, sortGuardFormula_realize P₀,
      sortGuardFormula_realize P₀]
    rintro ⟨y,hy⟩ ⟨z,hz⟩
    cases H₀.disjoint y z (hy.trans hz.symm))
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    have h := cover (fun _ => x)
    rw [Formula.realize_sup, sortGuardFormula_realize P, sortGuardFormula_realize P] at h
    rcases h with ⟨y,hy⟩ | ⟨z,hz⟩
    · exact ⟨.vf,y,hy⟩
    · exact ⟨.rv,z,hz⟩
  · intro s t y z h
    cases s <;> cases t
    · rfl
    · have contra := disjoint (fun _ => P.sortEmbedding .vf y)
      rw [Formula.realize_imp, Formula.realize_not, sortGuardFormula_realize P,
        sortGuardFormula_realize P] at contra
      exact (contra ⟨y,rfl⟩ ⟨z,h.symm⟩).elim
    · have contra := disjoint (fun _ => P.sortEmbedding .vf z)
      rw [Formula.realize_imp, Formula.realize_not, sortGuardFormula_realize P,
        sortGuardFormula_realize P] at contra
      exact (contra ⟨z,rfl⟩ ⟨y,h⟩).elim
    · rfl
  · intro n f x bad
    let tests : (taggedLanguage L E).Formula (Fin n) :=
      Formula.iInf fun i : Fin f.inputs.length =>
        sortGuardFormula (f.inputs.get i) (.var (Fin.cast f.arity i))
    let t : (taggedLanguage L E).Term (Fin n) := (d f.output).toTagged.relabel (fun a => a.2.elim)
    let φ : (taggedLanguage L E).Formula (Fin n) :=
      tests.not.imp ((Term.func f Term.var).equal t)
    have h := all_realize_of_elementary e φ (by
      intro y
      simp only [φ, tests, Formula.realize_imp, Formula.realize_not, Formula.realize_iInf,
        Formula.realize_equal, Term.realize_func, Term.realize_var,
        sortGuardFormula_realize P₀, t, realize_defaultTerm d P₀]
      intro wrong
      exact H₀.wrongFunction f y (not_forall.mp wrong)) x
    simp only [φ, tests, Formula.realize_imp, Formula.realize_not, Formula.realize_iInf,
      Formula.realize_equal, Term.realize_func, Term.realize_var,
      sortGuardFormula_realize P, t, realize_defaultTerm d P] at h
    exact h (not_forall.mpr bad)
  · intro n ss arity r x bad
    let tests : (taggedLanguage L E).Formula (Fin n) :=
      Formula.iInf fun i : Fin ss.length =>
        sortGuardFormula (ss.get i) (.var (Fin.cast arity i))
    let φ : (taggedLanguage L E).Formula (Fin n) :=
      tests.not.imp ((Relations.formula (TaggedRelation.symbol ss arity r) Term.var).not)
    have h := all_realize_of_elementary e φ (by
      intro y
      simp only [φ, tests, Formula.realize_imp, Formula.realize_not, Formula.realize_iInf,
        Formula.realize_rel, Term.realize_var, sortGuardFormula_realize P₀]
      intro wrong
      exact H₀.wrongRelation arity r y (not_forall.mp wrong)) x
    simp only [φ, tests, Formula.realize_imp, Formula.realize_not, Formula.realize_iInf,
      Formula.realize_rel, Term.realize_var, sortGuardFormula_realize P] at h
    exact h (not_forall.mpr bad)

end CompleteTaggedPresentation

end GeneralizedEuler.Section2
