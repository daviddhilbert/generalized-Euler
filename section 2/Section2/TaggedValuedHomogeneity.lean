module

public import Section2.TaggedImmediateExtension
public import Section2.QuotientInterpretation
import all Section2.TaggedImmediateExtension
import all Section2.RecoveredValuedField

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language Cardinal SaturatedExtension

universe u

variable {L : Language.{u,u}} {E : Type u} {X : TCsort → Type u}
  {M : SortedStructure L E X}

/-- A sorted automorphism preserves all symbols in the recovered
valued-field language. -/
noncomputable def SortedIsomorphism.recoveredValuedEquiv (g : SortedIsomorphism M M)
    (minusOne : L.Term Empty) :
    letI := valuedStructureOfSorted M (recoveredRing M minusOne)
    X .vf ≃[convexLanguage L] X .vf := by
  letI := valuedStructureOfSorted M (recoveredRing M minusOne)
  let v := g.toEmbedding .vf
  refine { toEquiv := Equiv.ofBijective v ⟨v.injective,g.surjective .vf⟩
           map_fun' := ?_
           map_rel' := ?_ }
  · intro n f a
    cases f with
    | inl f =>
      change v (M.funMap (.vf f) (expandHomogeneousArgs a)) =
        M.funMap (.vf f) (expandHomogeneousArgs (v ∘ a))
      rw [g.toSortedEmbedding.map_fun]
      congr 1
      exact expandHomogeneousArgs_map (fun s x => g.toEmbedding s x) a
    | inr f => exact f.elim
  · intro n r a
    cases r with
    | inl r =>
      change M.relMap (.vf r) (expandHomogeneousArgs (v ∘ a)) ↔ M.relMap (.vf r) (expandHomogeneousArgs a)
      rw [← expandHomogeneousArgs_map (fun s x => g.toEmbedding s x)]
      exact g.toSortedEmbedding.map_rel (.vf r) _
    | inr r =>
      cases r
      let V : TCsort → Type u := fun s => ULift.{u} (PLift (s = .vf))
      let t : SortedTerm L E V .vf := .var ⟨⟨rfl⟩⟩
      let val (s : TCsort) : V s → X s := fun i => i.down.down.symm ▸ a 0
      have h := g.realize_iff (recoveredRingFormula minusOne t) val
      rw [realize_recoveredRingFormula,realize_recoveredRingFormula] at h
      change v (a 0) ∈ recoveredRing M minusOne ↔ a 0 ∈ recoveredRing M minusOne
      simpa only [t,SortedTerm.realize,SortedEmbedding.mapAssignment_apply,val] using h

/-- Completeness of a tagged presentation is invariant under a sorted
isomorphism. In particular the named defaults have the same images. -/
theorem CompleteTaggedPresentation.comapIso
    {A : Type u} [(taggedLanguage L E).Structure A] {Y : TCsort → Type u}
    {N : SortedStructure L E Y} {P : GuardedPresentation N A}
    {d : ∀ s, SortedTerm L E (fun _ => Empty) s} (H : CompleteTaggedPresentation P d)
    (g : SortedIsomorphism M N) : CompleteTaggedPresentation (P.comapIso g) d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    obtain ⟨s,y,hy⟩ := H.covers a
    obtain ⟨x,rfl⟩ := g.surjective s y
    exact ⟨s,x,hy⟩
  · intro s t x y h
    exact H.disjoint (g.toEmbedding s x) (g.toEmbedding t y) h
  · intro n f a wrong
    obtain ⟨i,hi⟩ := wrong
    have hi' : ¬∃ y : Y (f.inputs.get i), P.sortEmbedding _ y = a (Fin.cast f.arity i) := by
      rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := g.surjective _ y
      exact hi ⟨x,hy⟩
    rw [H.wrongFunction f a ⟨i,hi'⟩]
    change P.sortEmbedding _ ((d f.output).realize N (fun _ => Empty.elim)) =
      P.sortEmbedding _ (g.toEmbedding _ ((d f.output).realize M (fun _ => Empty.elim)))
    congr 1
    rw [g.toSortedEmbedding.realize_term]
    congr 1
    funext s i
    exact i.elim
  · intro n ss h r a wrong
    obtain ⟨i,hi⟩ := wrong
    apply H.wrongRelation h r a
    refine ⟨i,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := g.surjective _ y
    exact hi ⟨x,hy⟩

/-- A partial elementary map of the valued field is elementary on its
tagged field names, since every tagged test on those names translates
back to the valued field. -/
theorem CompleteTaggedPresentation.stronglyHomogeneous_recovered_valued_field
    {A : Type u} [(taggedLanguage L E).Structure A] {P : GuardedPresentation M A}
    {d : ∀ s, SortedTerm L E (fun _ => Empty) s} (H : CompleteTaggedPresentation P d)
    (minusOne : L.Term Empty) {κ : Cardinal.{u}}
    (hom : IsSH (L := taggedLanguage L E) A κ)
    {I : QuotientInterpretation (convexLanguage L) L E} :
    letI := valuedStructureOfSorted M (recoveredRing M minusOne)
    ∀ (R : RealizesQuotientInterpretation I (A := X .vf) M),
      (∀ x, R.rep .vf x = x) → IsSH (L := convexLanguage L) (X .vf) κ := by
  letI := valuedStructureOfSorted M (recoveredRing M minusOne)
  intro R idVF α v w small agreement
  have tagged : PartElem (L := taggedLanguage L E) (P.sortEmbedding .vf ∘ v) (P.sortEmbedding .vf ∘ w) := by
    intro n θ a
    let W := α ⊕ Fin n
    let sort : W → TCsort := fun _ => .vf
    let V (s : TCsort) := {i : W // sort i = s}
    let names : W → α := Sum.elim id a
    obtain ⟨φ,hφ⟩ := H.formula θ.toFormula sort
    let vals (x : α → X .vf) (s : TCsort) (i : V s) : X s :=
      (show TCsort.vf = s from i.property) ▸ x (names i.val)
    have assigns (x : α → X .vf) :
        R.assignment (x ∘ names ∘ fun i : TaggedVar V => i.2.val) = vals x := by
      funext s i
      rw [RealizesQuotientInterpretation.assignment_apply]
      cases s with
      | vf => exact idVF _
      | rv => cases i.property
    have eval (x : α → X .vf) :
        θ.Realize (P.sortEmbedding .vf ∘ x) ((P.sortEmbedding .vf ∘ x) ∘ a) ↔
          ((I.translate φ).relabel (names ∘ fun i : TaggedVar V => i.2.val)).Realize x := by
      have hs := (hφ (vals x)).symm
      change θ.toFormula.Realize (P.sortEmbedding .vf ∘ x ∘ names) ↔ φ.realize M (vals x) at hs
      rw [BoundedFormula.realize_toFormula] at hs
      rw [Formula.realize_relabel,R.realize_translate,assigns]
      exact hs
    have same := agreement ((I.translate φ).relabel (names ∘ fun i : TaggedVar V => i.2.val))
      (Fin.elim0 : Fin 0 → α)
    rw [Formula.boundedFormula_realize_eq_realize,Formula.boundedFormula_realize_eq_realize] at same
    exact (eval v).trans (same.trans (eval w).symm)
  obtain ⟨g,hg⟩ := hom α _ _ small tagged
  let G := P.sortedAutomorphism g
  refine ⟨G.recoveredValuedEquiv minusOne,fun i => (P.sortEmbedding .vf).injective ?_⟩
  change P.sortEmbedding .vf (G.toEmbedding .vf (v i)) = P.sortEmbedding .vf (w i)
  exact (P.sortedEmbedding_apply P g.toEmbedding .vf (v i)).trans (hg i)

end GeneralizedEuler.Section2
