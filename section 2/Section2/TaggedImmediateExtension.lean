module

public import Section2.TaggedElementaryExtension
public import Section2.SortedQE
public import Section2.ImmediateIdentity
public import Section2.TransportLift
public import Section2.SaturatedElementaryExtension
public import Section2.RecoveredValuedField
import all Section2.ImmediateIdentity
import all Section2.RecoveredValuedField
import all Section2.TaggedLanguage
import all Section2.TaggedSyntax
import all Section2.SaturatedElementaryExtension

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language Cardinal SaturatedExtension Set

universe u v w z a b

variable {L : Language.{u,v}} {E : Type w}
    {X : TCsort → Type z} {Y : TCsort → Type a} {M : SortedStructure L E X}
    {N : SortedStructure L E Y}
    {A B : Type*} [(taggedLanguage L E).Structure A] [(taggedLanguage L E).Structure B]

private theorem GuardedPresentation.exists_map (P : GuardedPresentation M A)
    (Q : GuardedPresentation N B) (e : A ↪[taggedLanguage L E] B) (s : TCsort) (x : X s) :
    ∃ y : Y s, Q.sortEmbedding s y = e (P.sortEmbedding s x) := by
  apply (Q.guard s _).mp
  exact (e.map_rel (TaggedRelation.sortGuard s) (fun _ => P.sortEmbedding s x)).mpr
    ((P.guard s _).mpr ⟨x,rfl⟩)

/-- A tagged embedding induces an embedding of the corresponding real sorts. -/
def GuardedPresentation.sortedEmbedding (P : GuardedPresentation M A)
    (Q : GuardedPresentation N B) (e : A ↪[taggedLanguage L E] B) : SortedEmbedding M N := by
  classical
  let g (s : TCsort) (x : X s) := (P.exists_map Q e s x).choose
  have h (s : TCsort) (x : X s) : Q.sortEmbedding s (g s x) = e (P.sortEmbedding s x) :=
    (P.exists_map Q e s x).choose_spec
  refine ⟨fun s => ⟨g s,fun x y he => (P.sortEmbedding s).injective
    (e.injective ((h s x).symm.trans ((congrArg (Q.sortEmbedding s) he).trans (h s y))))⟩,?_,?_⟩
  · intro ss s f x
    apply (Q.sortEmbedding s).injective
    change Q.sortEmbedding s (g s (M.funMap f x)) = Q.sortEmbedding s (N.funMap f (fun i => g _ (x i)))
    rw [h, ← P.map_fun, ← Q.map_fun, e.map_fun]
    simp only [h, Function.comp_def]
  · intro ss r x
    change N.relMap r (fun i => g _ (x i)) ↔ M.relMap r x
    rw [← Q.map_rel, ← P.map_rel]
    simpa only [h, Function.comp_def] using
      e.map_rel (TaggedRelation.symbol _ rfl r) (fun i => P.sortEmbedding _ (x i))

theorem GuardedPresentation.sortedEmbedding_apply (P : GuardedPresentation M A)
    (Q : GuardedPresentation N B) (e : A ↪[taggedLanguage L E] B) (s : TCsort) (x : X s) :
    Q.sortEmbedding s ((P.sortedEmbedding Q e).toEmbedding s x) = e (P.sortEmbedding s x) :=
  (P.exists_map Q e s x).choose_spec

theorem GuardedPresentation.sortedEmbedding_elementary (P : GuardedPresentation M A)
    (Q : GuardedPresentation N B) (e : A ↪ₑ[taggedLanguage L E] B)
    {V : TCsort → Type*} (φ : SortedFormula L E V) (v : ∀ s, V s → X s) :
    φ.realize N ((P.sortedEmbedding Q e.toEmbedding).mapAssignment v) ↔ φ.realize M v := by
  rw [← φ.realize_toGuarded P, ← φ.realize_toGuarded Q, ← e.map_formula]
  have h : Q.assignment ((P.sortedEmbedding Q e.toEmbedding).mapAssignment v) =
      e ∘ P.assignment v := by
    funext i
    simpa only [GuardedPresentation.assignment, SortedEmbedding.mapAssignment_apply,
      Function.comp_apply, ElementaryEmbedding.coe_toEmbedding]
      using P.sortedEmbedding_apply Q e.toEmbedding i.1 (v _ i.2)
  rw [h]

/-- Transport a guarded presentation along a sorted isomorphism. -/
def GuardedPresentation.comapIso (P : GuardedPresentation N A)
    (e : SortedIsomorphism M N) : GuardedPresentation M A where
  sortEmbedding s := (e.toEmbedding s).trans (P.sortEmbedding s)
  guard s x := (P.guard s x).trans ⟨
    fun ⟨y,hy⟩ => by obtain ⟨z,rfl⟩ := e.surjective s y; exact ⟨z,hy⟩,
    fun ⟨z,hz⟩ => ⟨e.toEmbedding s z,hz⟩⟩
  map_fun f xs := (P.map_fun f (fun i => e.toEmbedding _ (xs i))).trans
    (congrArg (P.sortEmbedding _) (e.map_fun f xs).symm)
  map_rel r xs := (P.map_rel r (fun i => e.toEmbedding _ (xs i))).trans (e.map_rel r xs)

/-- Restrict a tagged automorphism to its two guarded sorts. -/
def GuardedPresentation.sortedAutomorphism (P : GuardedPresentation M A)
    (e : A ≃[taggedLanguage L E] A) : SortedIsomorphism M M where
  toSortedEmbedding := P.sortedEmbedding P e.toEmbedding
  surjective s x := by
    obtain ⟨y,hy⟩ := P.exists_map P e.symm.toEmbedding s x
    refine ⟨y, (P.sortEmbedding s).injective ?_⟩
    rw [P.sortedEmbedding_apply, hy]
    exact e.apply_symm_apply _

/-- A quantifier-free comparison of sorted assignments gives full
elementarity of their tagged assignments. -/
theorem CompleteTaggedPresentation.formula_agreement (P : GuardedPresentation M A)
    {d : ∀ s, SortedTerm L E (fun _ => Empty) s} (H : CompleteTaggedPresentation P d)
    {I : Type b} (φ : (taggedLanguage L E).Formula I) (sort : I → TCsort)
    (x y : ∀ s, {i : I // sort i = s} → X s)
    (qe : ∀ ψ : SortedFormula L E (fun s => {i : I // sort i = s}),
      ∃ χ : SortedFormula L E (fun s => {i : I // sort i = s}),
        χ.IsQF ∧ ∀ v, ψ.realize M v ↔ χ.realize M v)
    (h : ∀ χ : SortedFormula L E (fun s => {i : I // sort i = s}), χ.IsQF →
      (χ.realize M x ↔ χ.realize M y)) :
    φ.Realize (fun i => P.sortEmbedding (sort i) (x _ ⟨i,rfl⟩)) ↔
      φ.Realize (fun i => P.sortEmbedding (sort i) (y _ ⟨i,rfl⟩)) := by
  obtain ⟨ψ,hψ⟩ := H.formula φ sort
  obtain ⟨χ,hχ,equiv⟩ := qe ψ
  exact ((hψ x).symm.trans (equiv x)).trans ((h χ hχ).trans ((equiv y).symm.trans (hψ y)))

section FixedRV

variable {L : Language.{u,u}} {E : Type u} {A : Type u} [(taggedLanguage L E).Structure A]
  {X : TCsort → Type u} {M : SortedStructure L E X}
  (P : GuardedPresentation M A)
  {d : ∀ s, SortedTerm L E (fun _ => Empty) s} (H : CompleteTaggedPresentation P d)

include H

/-- Interpret the pairs of an immediate embedding and the identities of all
RV points in one sorted substructure, then apply sorted QE. -/
theorem pe_of_fullRV_lift (qe : ∀ {V : TCsort → Type u} (φ : SortedFormula L E V),
      ∃ ψ : SortedFormula L E V, ψ.IsQF ∧ ∀ v, φ.realize M v ↔ ψ.realize M v)
    (F : FixedRVLift M M univ) (R : Set (A × A))
    (represented : ∀ p ∈ R, ∃ (s : TCsort) (x : F.source.carrier s),
      P.sortEmbedding s x.val = p.1 ∧ P.sortEmbedding s (F.embedding.toEmbedding s x) = p.2) :
    PE (L := taggedLanguage L E) R := by
  classical
  intro n φ p hp
  let I := ULift.{u} (Fin n)
  let p' : I → A × A := p ∘ ULift.down
  choose sort z hz₁ hz₂ using fun i : I => represented (p' i) (hp i.down)
  let V (s : TCsort) := {i : I // sort i = s}
  let v (s : TCsort) (i : V s) : F.source.carrier s := i.property ▸ z i.val
  let x : ∀ s, V s → X s := F.source.inclusion.mapAssignment v
  let y : ∀ s, V s → X s := F.embedding.mapAssignment v
  have e₁ : (fun i => P.sortEmbedding (sort i) (x _ ⟨i,rfl⟩)) = Prod.fst ∘ p' := by
    funext i
    simpa only [x, SortedEmbedding.mapAssignment_apply, SortedSubstructure.inclusion_apply, v, Function.comp_apply]
      using hz₁ i
  have e₂ : (fun i => P.sortEmbedding (sort i) (y _ ⟨i,rfl⟩)) = Prod.snd ∘ p' := by
    funext i
    simpa only [y, SortedEmbedding.mapAssignment_apply, v, Function.comp_apply] using hz₂ i
  have eq := H.formula_agreement P (φ.relabel (ULift.up : Fin n → I)) sort x y
    (fun ψ => qe ψ) (fun ψ hψ => (F.source.inclusion.realize_qf hψ v).trans
      (F.embedding.realize_qf hψ v).symm)
  rw [e₁,e₂,Formula.realize_relabel,Formula.realize_relabel] at eq
  exact eq

theorem pe_of_small_immediate_embedding
    (qe : ∀ {V : TCsort → Type u} (φ : SortedFormula L E V),
      ∃ ψ : SortedFormula L E V, ψ.IsQF ∧ ∀ v, φ.realize M v ↔ ψ.realize M v)
    (S : SortedSubstructure M) (e : SortedEmbedding S.structureOn M)
    (fixed : ∀ t : S.carrier .rv, e.toEmbedding .rv t = t.val) :
    PE (L := taggedLanguage L E) (range (fun x : S.carrier .vf =>
      (P.sortEmbedding .vf x.val,P.sortEmbedding .vf (e.toEmbedding .vf x))) ∪
      fixedPairs (range (P.sortEmbedding .rv))) := by
  let F := e.extendImmediateByIdentity S fixed
  apply pe_of_fullRV_lift P H qe F
  rintro p (⟨z,rfl⟩ | ⟨eq,⟨z,hz⟩⟩)
  · exact ⟨.vf,z,rfl,rfl⟩
  · exact ⟨.rv,⟨z,F.rv_eq.symm ▸ mem_univ _⟩,hz,hz.trans eq⟩

omit H in
private def SortedEmbedding.rangeIso
    {Z : TCsort → Type*} {C : SortedStructure L E Z} (g : SortedEmbedding C M) :
    SortedIsomorphism C g.rangeSubstructure.structureOn where
  toEmbedding s := ⟨fun x => ⟨g.toEmbedding s x,⟨x,rfl⟩⟩,
    fun _ _ h => (g.toEmbedding s).injective (congrArg Subtype.val h)⟩
  surjective _ x := by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,Subtype.ext hy⟩
  map_fun f x := Subtype.ext (g.map_fun f x)
  map_rel := g.map_rel

/-- A pair of elementary tagged embeddings that agree on their RV copy can
be compared over the entire RV sort of the ambient model. -/
theorem pe_range_pair_over_all_rv
    (qe : ∀ {V : TCsort → Type u} (φ : SortedFormula L E V),
      ∃ ψ : SortedFormula L E V, ψ.IsQF ∧ ∀ v, φ.realize M v ↔ ψ.realize M v)
    {B : Type u} [(taggedLanguage L E).Structure B]
    (f g : B ↪ₑ[taggedLanguage L E] A)
    (agree : ∀ b, g b ∈ range (P.sortEmbedding .rv) → f b = g b) :
    PE (L := taggedLanguage L E) (range (fun b => (f b,g b)) ∪ fixedPairs (range (P.sortEmbedding .rv))) := by
  let v := fun s => (d s).realize M (fun _ => Empty.elim)
  have hAx : B ⊨ sortAxioms L E := by
    have hA := P.models_sortAxioms v
    exact ⟨fun φ hφ => (g.map_sentence φ).mpr (hA.realize_of_mem φ hφ)⟩
  let hClosed : GuardedFunctionsClosed (L := L) (E := E) B := ((models_sortAxioms_iff B).mp hAx).2
  let Q := extractedPresentation B hClosed
  let f' := Q.sortedEmbedding P f.toEmbedding
  let g' := Q.sortedEmbedding P g.toEmbedding
  let S := g'.rangeSubstructure
  let e := f'.comp (g'.rangeIso.symm.toSortedEmbedding)
  have maps (s : TCsort) (x : guardedSort (L := L) (E := E) B s) :
      e.toEmbedding s ((g'.rangeIso).toEmbedding s x) = f'.toEmbedding s x := by
    change f'.toEmbedding s (g'.rangeIso.symm.toEmbedding s (g'.rangeIso.toEmbedding s x)) = _
    rw [SortedIsomorphism.symm_apply_apply]
  have fixed (t : S.carrier .rv) : e.toEmbedding .rv t = t.val := by
    obtain ⟨x,rfl⟩ := g'.rangeIso.surjective .rv t
    apply (P.sortEmbedding .rv).injective
    rw [maps, Q.sortedEmbedding_apply]
    change f x.val = P.sortEmbedding .rv (g'.toEmbedding .rv x)
    rw [Q.sortedEmbedding_apply]
    exact agree x.val ⟨g'.toEmbedding .rv x,(Q.sortedEmbedding_apply P g.toEmbedding .rv x)⟩
  have reverse : PE (L := taggedLanguage L E)
      (range (fun b => (g b,f b)) ∪ fixedPairs (range (P.sortEmbedding .rv))) := by
    let F := e.extendImmediateByIdentity S fixed
    apply pe_of_fullRV_lift P H qe F
    rintro p (⟨b,rfl⟩ | ⟨eq,⟨z,hz⟩⟩)
    · obtain ⟨s,y,hy⟩ := H.covers (g b)
      have h : Structure.RelMap (L := taggedLanguage L E) (TaggedRelation.sortGuard s)
          (fun _ => b) := (g.map_rel _ _).mp ((P.guard s _).mpr ⟨y,hy⟩)
      let x : guardedSort (L := L) (E := E) B s := ⟨b,h⟩
      cases s
      · refine ⟨.vf,g'.rangeIso.toEmbedding .vf x,?_,?_⟩
        · exact Q.sortedEmbedding_apply P g.toEmbedding .vf x
        · exact (congrArg (P.sortEmbedding .vf) (maps .vf x)).trans
            (Q.sortedEmbedding_apply P f.toEmbedding .vf x)
      · exact ⟨.rv,⟨y,F.rv_eq.symm ▸ mem_univ _⟩,hy,hy.trans (agree b ⟨y,hy⟩).symm⟩
    · exact ⟨.rv,⟨z,F.rv_eq.symm ▸ mem_univ _⟩,hz,hz.trans eq⟩
  intro n φ p hp
  apply (reverse φ (fun i => ((p i).2,(p i).1)) (fun i => ?_)).symm
  rcases hp i with ⟨b,hb⟩ | ⟨eq,mem⟩
  · exact Or.inl ⟨b,congrArg Prod.swap hb⟩
  · exact Or.inr ⟨eq.symm,eq ▸ mem⟩

end FixedRV

/-- Every immediate embedding with a small field domain extends to an
automorphism fixing the entire ambient RV sort. -/
@[expose] def HasSmallImmediateAutomorphisms {L : Language.{v,w}} {E : Type z} {X : TCsort → Type u}
    (M : SortedStructure L E X) (κ : Cardinal.{u}) : Prop :=
  ∀ (S : SortedSubstructure M), #(S.carrier .vf) < κ →
    ∀ (i : SortedEmbedding S.structureOn M), (∀ t : S.carrier .rv, i.toEmbedding .rv t = t.val) →
      ∃ g : SortedIsomorphism M M,
        (∀ s (x : S.carrier s), g.toEmbedding s x.val = i.toEmbedding s x) ∧
          ∀ t : X .rv, g.toEmbedding .rv t = t

section Extension

variable {L : Language.{u,u}} {E : Type u} {X : TCsort → Type u}

/-- A type in the recovered valued field translates to a tagged type with
one field-sort guard on each of its finite tuple of unknowns. -/
theorem GuardedPresentation.saturates_recovered_valued_field
    {A : Type u} [(taggedLanguage L E).Structure A] {M : SortedStructure L E X}
    (P : GuardedPresentation M A) (minusOne : L.Term Empty)
    {κ : Cardinal.{u}} (sat : IsSat (L := taggedLanguage L E) A κ) :
    letI := valuedStructureOfSorted M (recoveredRing M minusOne)
    IsSat (L := convexLanguage L) (X .vf) κ := by
  classical
  letI := valuedStructureOfSorted M (recoveredRing M minusOne)
  intro α v small n Δ finite
  let J := taggedLanguage L E
  let V : TCsort → Type u
    | .vf => α ⊕ Fin n
    | .rv => PEmpty
  let names (i : α ⊕ Fin n) : SortedTerm L E V .vf := .var i
  let rename : TaggedVar V → α ⊕ Fin n
    | ⟨.vf,i⟩ => i
    | ⟨.rv,i⟩ => i.elim
  let encode (φ : J.Formula (α ⊕ Fin n)) : J.BoundedFormula α n :=
    BoundedFormula.relabel id φ
  have evalEncode (φ : J.Formula (α ⊕ Fin n)) (a : α → A) (x : Fin n → A) :
      (encode φ).Realize a x ↔ φ.Realize (Sum.elim a x) := by
    rw [show encode φ = BoundedFormula.relabel id φ from rfl, BoundedFormula.realize_relabel,
      Formula.boundedFormula_realize_eq_realize]
    rfl
  let code (φ : (convexLanguage L).BoundedFormula α n) :=
    encode ((liftValuedFormula minusOne φ names).toTagged.relabel rename)
  let guard (i : Fin n) := encode (sortGuardFormula .vf (Term.var (.inr i)))
  let a := P.sortEmbedding .vf ∘ v
  have checkGuard (i : Fin n) (z : Fin n → A) :
      (guard i).Realize a z ↔ ∃ x, P.sortEmbedding .vf x = z i := by
    rw [evalEncode, sortGuardFormula_realize, Term.realize_var]
    rfl
  have checkCode (φ : (convexLanguage L).BoundedFormula α n) (x : Fin n → X .vf) :
      (code φ).Realize a (P.sortEmbedding .vf ∘ x) ↔ φ.Realize v x := by
    let w : ∀ s, V s → X s
      | .vf => Sum.elim v x
      | .rv => PEmpty.elim
    have assignment : Sum.elim a (P.sortEmbedding .vf ∘ x) ∘ rename = P.assignment w := by
      funext ⟨s,j⟩
      cases s
      · cases j <;> rfl
      · exact j.elim
    rw [evalEncode, Formula.realize_relabel, assignment, SortedFormula.realize_toGuarded]
    exact realize_liftValuedFormula M minusOne φ names w
  let conditions := code '' Δ ∪ range guard
  have finiteCode : FinSat a conditions := by
    intro list hlist
    let U := list.toFinset.filter (fun ψ => ψ ∈ code '' Δ)
    have sub : (U : Set (J.BoundedFormula α n)) ⊆ code '' Δ :=
      fun _ h => (Finset.mem_filter.mp h).2
    obtain ⟨S,hS,eq⟩ := Finset.subset_set_image_iff.mp sub
    obtain ⟨x,hx⟩ := finite S.toList (fun φ hφ => hS (Finset.mem_toList.mp hφ))
    refine ⟨P.sortEmbedding .vf ∘ x,fun ψ hψ => ?_⟩
    rcases hlist ψ hψ with hs | ⟨i,rfl⟩
    · have mem : ψ ∈ U := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hψ,hs⟩
      obtain ⟨φ,hφ,rfl⟩ := Finset.mem_image.mp (eq ▸ mem)
      exact (checkCode φ x).mpr (hx φ (Finset.mem_toList.mpr hφ))
    · exact (checkGuard i _).mpr ⟨x i,rfl⟩
  obtain ⟨z,hz⟩ := sat α a small conditions finiteCode
  choose x hx using fun i => (checkGuard i z).mp (hz _ (Or.inr ⟨i,rfl⟩))
  refine ⟨x,fun φ hφ => (checkCode φ x).mp ?_⟩
  rw [show P.sortEmbedding .vf ∘ x = z from funext hx]
  exact hz _ (Or.inl ⟨φ,hφ,rfl⟩)

theorem SortedIsomorphism.smallImmediateAutomorphisms
    {Y : TCsort → Type u} {M : SortedStructure L E X} {N : SortedStructure L E Y}
    (i : SortedIsomorphism M N) {κ : Cardinal.{u}} (h : HasSmallImmediateAutomorphisms M κ) :
    HasSmallImmediateAutomorphisms N κ := by
  intro S hS e fixed
  let U := S.comapEmbedding i.toSortedEmbedding
  let r := S.embeddingOfComap i.toSortedEmbedding
  let f := i.symm.toSortedEmbedding.comp (e.comp r)
  have small : #(U.carrier .vf) < κ :=
    (Cardinal.mk_le_of_injective (r.toEmbedding .vf).injective).trans_lt hS
  have fix (x : U.carrier .rv) : f.toEmbedding .rv x = x.val := by
    change i.symm.toEmbedding .rv (e.toEmbedding .rv ⟨i.toEmbedding .rv x.val,x.property⟩) = _
    rw [fixed, SortedIsomorphism.symm_apply_apply]
  obtain ⟨g,hg,hRV⟩ := h U small f fix
  let g' : SortedIsomorphism N N := {
    toSortedEmbedding := i.toSortedEmbedding.comp (g.toSortedEmbedding.comp i.symm.toSortedEmbedding)
    surjective s := (i.surjective s).comp ((g.surjective s).comp (i.symm.surjective s)) }
  refine ⟨g',fun s x => ?_,fun t => ?_⟩
  · have mem : i.symm.toEmbedding s x.val ∈ U.carrier s := by
      change i.toEmbedding s (i.symm.toEmbedding s x.val) ∈ S.carrier s
      rw [SortedIsomorphism.apply_symm_apply]
      exact x.property
    let y : U.carrier s := ⟨i.symm.toEmbedding s x.val,mem⟩
    change i.toEmbedding s (g.toEmbedding s y.val) = _
    rw [hg s y]
    change i.toEmbedding s (i.symm.toEmbedding s (e.toEmbedding s (r.toEmbedding s y))) = _
    rw [SortedIsomorphism.apply_symm_apply]
    congr 1
    apply Subtype.ext
    exact i.apply_symm_apply s x.val
  · change i.toEmbedding .rv (g.toEmbedding .rv (i.symm.toEmbedding .rv t)) = _
    rw [hRV,SortedIsomorphism.apply_symm_apply]

/-- A theory with sorted quantifier elimination has elementary extensions
in which small immediate maps extend over the whole, possibly large, RV
sort. The chain construction bounds the moving field domain at the start. -/
theorem exists_immediate_homogeneous_sorted_extension
    (T : SortedTheory L E)
    (hQE : ∀ {V : TCsort → Type u} (φ : SortedFormula L E V),
      ∃ ψ : SortedFormula L E V, ψ.IsQF ∧ ∀ P : T.PointedModel V, P.realizes φ ↔ P.realizes ψ)
    (M : SortedStructure L E X) (hM : ∀ φ ∈ T, φ.realize M)
    (d : ∀ s, SortedTerm L E (fun _ => Empty) s)
    (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    ∃ (Y : TCsort → Type u) (N : SortedStructure L E Y) (e : SortedEmbedding M N),
      (∀ {V : TCsort → Type u} (φ : SortedFormula L E V) (v : ∀ s, V s → X s),
        φ.realize N (e.mapAssignment v) ↔ φ.realize M v) ∧
      (∀ φ ∈ T, φ.realize N) ∧ HasSmallImmediateAutomorphisms N κ ∧
      ∃ (A : Type u) (_ : (taggedLanguage L E).Structure A),
        ∃ P : GuardedPresentation N A, CompleteTaggedPresentation P d ∧
          IsSat (L := taggedLanguage L E) A κ ∧ IsSH (L := taggedLanguage L E) A κ := by
  classical
  let J := taggedLanguage L E
  let B := TaggedCarrier X
  let value := fun s => (d s).realize M (fun _ => Empty.elim)
  letI : J.Structure B := taggedStructure M value
  letI : Nonempty B := ⟨tag .vf (value .vf)⟩
  letI : Fact κ.IsRegular := ⟨hκ⟩
  let A := Mon (L := J) κ B
  let f : B ↪ₑ[J] A := baseE κ B
  let P := taggedPresentation M value
  have baseModel : B ⊨ T.toTagged :=
    (T.realize_toTagged_iff P).mpr ⟨P.models_sortAxioms value,hM⟩
  have targetModel : A ⊨ T.toTagged :=
    ⟨fun φ hφ => (f.map_sentence φ).mp (baseModel.realize_of_mem φ hφ)⟩
  have hAx : A ⊨ sortAxioms L E :=
    ⟨fun φ hφ => targetModel.realize_of_mem φ (Or.inl hφ)⟩
  let closed : GuardedFunctionsClosed (L := L) (E := E) A := ((models_sortAxioms_iff A).mp hAx).2
  let N := extractedStructure A closed
  let Q := extractedPresentation A closed
  let i := P.sortedEmbedding Q f.toEmbedding
  have hN := ((T.realize_toTagged_iff Q).mp targetModel).2
  have H : CompleteTaggedPresentation Q d := CompleteTaggedPresentation.of_elementary M d Q f
  have qe {V : TCsort → Type u} (φ : SortedFormula L E V) :
      ∃ ψ : SortedFormula L E V, ψ.IsQF ∧ ∀ v, φ.realize N v ↔ ψ.realize N v := by
    obtain ⟨ψ,hψ,eq⟩ := hQE φ
    refine ⟨ψ,hψ,fun v => ?_⟩
    exact eq ⟨_,N,v,((models_sortAxioms_iff A).mp hAx).1,hN⟩
  refine ⟨_,N,i,fun φ v => P.sortedEmbedding_elementary Q f φ v,hN,?_,
    A,inferInstance,Q,H,mon_sat κ B,mon_sh κ B⟩
  intro S hS e fixed
  let Qrv := range (Q.sortEmbedding .rv)
  let v (a : S.carrier .vf) := Q.sortEmbedding .vf a.val
  let w (a : S.carrier .vf) := Q.sortEmbedding .vf (e.toEmbedding .vf a)
  obtain ⟨g,hg,hRV⟩ := mon_sh_fixing κ B Qrv
    (fun p q => pe_range_pair_over_all_rv Q H qe p q) v w hS
    (pe_of_small_immediate_embedding Q H qe S e fixed)
  let g' := Q.sortedAutomorphism g
  have fixes (t) : g'.toEmbedding .rv t = t := by
    apply (Q.sortEmbedding .rv).injective
    exact (Q.sortedEmbedding_apply Q g.toEmbedding .rv t).trans (hRV _ ⟨t,rfl⟩)
  refine ⟨g',fun s a => ?_,fixes⟩
  cases s with
  | vf =>
    apply (Q.sortEmbedding .vf).injective
    exact (Q.sortedEmbedding_apply Q g.toEmbedding .vf a.val).trans (hg a)
  | rv => exact (fixes a.val).trans (fixed a).symm

end Extension

end GeneralizedEuler.Section2
