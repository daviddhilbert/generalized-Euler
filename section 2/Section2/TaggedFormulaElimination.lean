module

public import Section2.TaggedSyntax

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z a b

variable {L : Language.{u,v}} {E : Type w}
  {X : TCsort → Type z} {A : Type b} [(taggedLanguage L E).Structure A]
  {M : SortedStructure L E X}

/-- The guards cover the carrier and the interpretations on arguments of
the wrong sort are the ones of the tagged encoding. The two default
values are named by closed sorted terms. -/
structure CompleteTaggedPresentation (P : GuardedPresentation M A)
    (d : ∀ s, SortedTerm L E (fun _ => Empty) s) : Prop where
  covers : ∀ x : A, ∃ (s : TCsort) (y : X s), P.sortEmbedding s y = x
  disjoint : ∀ ⦃s t⦄ (x : X s) (y : X t),
    P.sortEmbedding s x = P.sortEmbedding t y → s = t
  wrongFunction : ∀ {n} (f : TaggedFunction L E n) (x : Fin n → A),
    (∃ i : Fin f.inputs.length, ¬∃ y : X (f.inputs.get i),
        P.sortEmbedding _ y = x (Fin.cast f.arity i)) →
    Structure.funMap (L := taggedLanguage L E) f x =
      P.sortEmbedding _ ((d f.output).realize M (fun _ => Empty.elim))
  wrongRelation : ∀ {n} {ss : List TCsort} (h : ss.length = n) (r : RelationSymbol L ss)
    (x : Fin n → A),
    (∃ i : Fin ss.length, ¬∃ y : X (ss.get i), P.sortEmbedding _ y = x (Fin.cast h i)) →
    ¬Structure.RelMap (L := taggedLanguage L E) (TaggedRelation.symbol ss h r) x

namespace CompleteTaggedPresentation

variable {P : GuardedPresentation M A} {d : ∀ s, SortedTerm L E (fun _ => Empty) s}
  (H : CompleteTaggedPresentation P d)

private abbrev Code (L : Language.{u,v}) (E : Type w) (V : TCsort → Type a) :=
  (s : TCsort) × SortedTerm L E V s

private def eval {V : TCsort → Type a} (v : ∀ s, V s → X s) (t : Code L E V) : A :=
  P.sortEmbedding t.1 (t.2.realize M v)

private theorem eval_cast {V : TCsort → Type a} (v : ∀ s, V s → X s) (c : Code L E V)
    {s : TCsort} (eq : c.1 = s) :
    eval (P := P) v c = P.sortEmbedding s ((eq ▸ c.2 : SortedTerm L E V s).realize M v) := by
  cases c
  cases eq
  rfl

include H in
private theorem exists_rep {V : TCsort → Type a} (v : ∀ s, V s → X s)
    (t : Code L E V) (s : TCsort) :
    (∃ x : X s, P.sortEmbedding s x = eval (P := P) v t) ↔ t.1 = s := by
  constructor
  · rintro ⟨x,h⟩
    exact H.disjoint _ x h.symm
  · rcases t with ⟨t,r⟩
    rintro rfl
    exact ⟨r.realize M v,rfl⟩

include H in
private theorem term {α : Type*} {V : TCsort → Type a} (q : α → Code L E V)
    (t : (taggedLanguage L E).Term α) :
    ∃ c : Code L E V, ∀ v : ∀ s, V s → X s,
      t.realize (eval (P := P) v ∘ q) = eval (P := P) v c := by
  classical
  induction t with
  | var i => exact ⟨q i,fun _ => rfl⟩
  | @func n f args ih =>
    choose cs hc using ih
    cases f with
    | mk ss arity s f =>
      subst n
      by_cases sorts : ∀ i, (cs i).1 = ss.get i
      · let ts : SortedArgs (SortedTerm L E V) ss := fun i => sorts i ▸ (cs i).2
        refine ⟨⟨s,.app f ts⟩,fun v => ?_⟩
        have args_eq (i) : (args i).realize (eval (P := P) v ∘ q) =
            P.sortEmbedding _ ((ts i).realize M v) := by
          rw [hc]
          exact eval_cast v (cs i) (sorts i)
        rw [Term.realize_func, funext args_eq, P.map_fun]
        rfl
      · obtain ⟨i,hi⟩ := not_forall.mp sorts
        refine ⟨⟨s,(d s).relabel (fun _ => Empty.elim)⟩,fun v => ?_⟩
        rw [Term.realize_func, H.wrongFunction _ _ ⟨i,?_⟩]
        · simp only [eval, SortedTerm.realize_relabel]
          congr 2
          funext t x
          exact x.elim
        · simpa only [Fin.cast_refl, id_eq, hc, H.exists_rep] using hi

private def extendCode {α : Type*} {n : ℕ} {V : TCsort → Type a} (s : TCsort)
    (q : α ⊕ Fin n → Code L E V) : α ⊕ Fin (n+1) → Code L E (AddSortedVar V s) :=
  let old i : Code L E (AddSortedVar V s) := ⟨(q i).1, (q i).2.relabel (fun _ => Sum.inl)⟩
  Sum.elim (fun i => old (.inl i))
    (Fin.lastCases ⟨s,.var (.inr ⟨rfl⟩)⟩ (fun i => old (.inr i)))

private theorem eval_extendCode {α : Type*} {n : ℕ} {V : TCsort → Type a} (s : TCsort)
    (q : α ⊕ Fin n → Code L E V) (v : ∀ t, V t → X t) (y : X s) :
    eval (P := P) (extendSortedAssignment v y) ∘ extendCode s q =
      Sum.elim (fun i => eval (P := P) v (q (.inl i)))
        (Fin.snoc (fun i => eval (P := P) v (q (.inr i))) (P.sortEmbedding s y)) := by
  funext i
  rcases i with i | i
  · simp only [extendCode, eval, SortedTerm.realize_relabel, Function.comp_apply, Sum.elim_inl]
    rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, extendCode, Sum.elim_inr, Fin.snoc_last]
      rw [Fin.lastCases_last]
      rfl
    · simp only [Function.comp_apply, extendCode, Sum.elim_inr, Fin.snoc_castSucc]
      rw [Fin.lastCases_castSucc]
      simp only [eval,SortedTerm.realize_relabel]
      rfl

include H in
/-- Every ordinary formula on specified sorts can be expressed in the
sorted language. An ordinary quantifier is the conjunction of its two
sorted versions. -/
private theorem boundedFormula {α : Type*} {n : ℕ} (φ : (taggedLanguage L E).BoundedFormula α n)
    {V : TCsort → Type a} (q : α ⊕ Fin n → Code L E V) :
    ∃ ψ : SortedFormula L E V, ∀ v : ∀ s, V s → X s,
      ψ.realize M v ↔
        φ.Realize (fun i => eval (P := P) v (q (.inl i))) (fun i => eval (P := P) v (q (.inr i))) := by
  classical
  induction φ generalizing V with
  | falsum => exact ⟨.falsum,fun _ => Iff.rfl⟩
  | equal t u =>
    obtain ⟨c,hc⟩ := H.term q t
    obtain ⟨e,he⟩ := H.term q u
    rcases c with ⟨s,c⟩
    rcases e with ⟨r,e⟩
    by_cases h : s = r
    · subst r
      refine ⟨.equal c e,fun v => ?_⟩
      simp only [BoundedFormula.Realize]
      rw [show Sum.elim _ _ = eval (P := P) v ∘ q from
        funext (fun i => by cases i <;> rfl), hc, he]
      exact (P.sortEmbedding s).injective.eq_iff.symm
    · refine ⟨.falsum,fun v => ?_⟩
      simp only [BoundedFormula.Realize]
      rw [show Sum.elim _ _ = eval (P := P) v ∘ q from
        funext (fun i => by cases i <;> rfl), hc, he]
      exact iff_false_intro (fun eq => h (H.disjoint _ _ eq)) |>.symm
  | @rel n k r ts =>
    choose cs hc using fun i => H.term q (ts i)
    have eqArgs (v : ∀ s, V s → X s) : (fun i =>
        (ts i).realize (Sum.elim (fun i => eval (P := P) v (q (.inl i)))
          (fun i => eval (P := P) v (q (.inr i))))) = fun i => eval (P := P) v (cs i) := by
      funext i
      rw [show Sum.elim _ _ = eval (P := P) v ∘ q from funext (fun j => by cases j <;> rfl), hc]
    cases r with
    | sortGuard s =>
      by_cases hs : (cs 0).1 = s
      · refine ⟨.imp .falsum .falsum,fun v => ?_⟩
        simp only [BoundedFormula.Realize, eqArgs]
        rw [show (fun i : Fin 1 => eval (P := P) v (cs i)) = (fun _ => eval (P := P) v (cs 0)) from
          funext (fun i => by rw [Fin.fin_one_eq_zero i]), P.guard, H.exists_rep]
        exact ⟨fun _ => hs,fun _ => id⟩
      · refine ⟨.falsum,fun v => ?_⟩
        simp only [BoundedFormula.Realize, eqArgs]
        rw [show (fun i : Fin 1 => eval (P := P) v (cs i)) = (fun _ => eval (P := P) v (cs 0)) from
          funext (fun i => by rw [Fin.fin_one_eq_zero i]), P.guard, H.exists_rep]
        exact (iff_false_intro hs).symm
    | symbol ss arity r =>
      subst k
      by_cases sorts : ∀ i, (cs i).1 = ss.get i
      · let terms : SortedArgs (SortedTerm L E V) ss := fun i => sorts i ▸ (cs i).2
        refine ⟨.rel r terms,fun v => ?_⟩
        simp only [BoundedFormula.Realize, eqArgs]
        have each (i) : eval (P := P) v (cs i) = P.sortEmbedding _ ((terms i).realize M v) :=
          eval_cast v (cs i) (sorts i)
        rw [funext each, P.map_rel]
        rfl
      · obtain ⟨i,hi⟩ := not_forall.mp sorts
        refine ⟨.falsum,fun v => ?_⟩
        simp only [BoundedFormula.Realize, eqArgs]
        apply (iff_false_intro (H.wrongRelation rfl r _ ⟨i,?_⟩)).symm
        simpa only [Fin.cast_refl, id_eq, H.exists_rep] using hi
  | imp φ ψ ihφ ihψ =>
    obtain ⟨f,hf⟩ := ihφ q
    obtain ⟨g,hg⟩ := ihψ q
    exact ⟨.imp f g,fun v => by rw [SortedFormula.realize,BoundedFormula.realize_imp,hf,hg]⟩
  | all φ ih =>
    obtain ⟨f,hf⟩ := ih (extendCode .vf q)
    obtain ⟨g,hg⟩ := ih (extendCode .rv q)
    let conj := fun p q : SortedFormula L E V => SortedFormula.imp
      (.imp p (.imp q .falsum)) .falsum
    refine ⟨conj (.all .vf f) (.all .rv g),fun v => ?_⟩
    have first : ∀ s (p : SortedFormula L E (AddSortedVar V s)),
        (∀ v' : ∀ t, AddSortedVar V s t → X t, p.realize M v' ↔
          φ.Realize (fun i => eval (P := P) v' (extendCode s q (.inl i)))
            (fun i => eval (P := P) v' (extendCode s q (.inr i)))) →
        ((SortedFormula.all s p).realize M v ↔ ∀ y : X s,
          φ.Realize (fun i => eval (P := P) v (q (.inl i)))
            (Fin.snoc (fun i => eval (P := P) v (q (.inr i))) (P.sortEmbedding s y))) := by
      intro s p hp
      simp only [SortedFormula.realize]
      apply forall_congr'
      intro y
      rw [hp]
      have h := eval_extendCode (P := P) s q v y
      have h₁ := funext (fun i : α => congrFun h (.inl i))
      have h₂ := funext (fun i => congrFun h (.inr i))
      exact (congrArg₂ (fun a b => φ.Realize a b) h₁ h₂).to_iff
    change (¬ ((SortedFormula.all .vf f).realize M v →
      ¬ (SortedFormula.all .rv g).realize M v)) ↔ _
    simp only [not_imp, Classical.not_not, first .vf f hf, first .rv g hg, BoundedFormula.realize_all]
    constructor
    · intro h x
      obtain ⟨s,y,rfl⟩ := H.covers x
      cases s
      · exact h.1 y
      · exact h.2 y
    · exact fun h => ⟨fun y => h _,fun y => h _⟩

include H in
/-- Translate a formula whose variables have the specified sorts. -/
theorem formula {α : Type a} (φ : (taggedLanguage L E).Formula α) (sort : α → TCsort) :
    ∃ ψ : SortedFormula L E (fun s => {i : α // sort i = s}),
      ∀ v : ∀ s, {i : α // sort i = s} → X s,
        ψ.realize M v ↔ φ.Realize (fun i => P.sortEmbedding (sort i) (v _ ⟨i,rfl⟩)) := by
  let q : α ⊕ Fin 0 → Code L E (fun s => {i : α // sort i = s}) :=
    Sum.elim (fun i => ⟨sort i,.var ⟨i,rfl⟩⟩) Fin.elim0
  obtain ⟨ψ,hψ⟩ := H.boundedFormula φ q
  refine ⟨ψ,fun v => ?_⟩
  refine (hψ v).trans ?_
  unfold Formula.Realize
  rw [Subsingleton.elim (fun i : Fin 0 => eval (P := P) v (q (.inr i))) default]
  rfl

end CompleteTaggedPresentation

end GeneralizedEuler.Section2
