module

public import Section5.GeneratedParameterSchemes
public import Section4.Objects
public import Section2.FiniteFieldSaturation
public import Section2.QuotientInterpretation
import all Section5.FiniteTests

/-! Realizing the finite-tuple types of Section 5 from field saturation. -/

public section

namespace GeneralizedEuler.Section5

open FirstOrder FirstOrder.Language Cardinal GeneralizedEuler.Section2 GeneralizedEuler.Section4

universe u v e w

variable {L : Language.{u,v}} {E : Type e} {K : Type w} {J : Language}
  [J.Structure K] {X : TCsort → Type w} {M : SortedStructure L E X}
  {I : QuotientInterpretation J L E}

theorem finite_tagged_variables (V : TCsort → Type) [Finite (V .vf)] [Finite (V .rv)] :
    Finite (TaggedVar V) := by
  let tags : TaggedVar V ≃ V .vf ⊕ V .rv :=
    ⟨fun ⟨s, x⟩ => match s with | .vf => .inl x | .rv => .inr x,
      Sum.elim (fun x => ⟨.vf, x⟩) (fun y => ⟨.rv, y⟩),
      by rintro ⟨(_ | _), _⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩
  exact Finite.of_equiv _ tags.symm

/-- Saturation of the valued field realizes fixed-base mixed types.
Choose the representatives of named parameters once. Only the field
representatives of the finitely many free variables are quantified. -/
theorem realizes_named_tuple_types_of_field_saturation
    (R : RealizesQuotientInterpretation I (A := K) M)
    {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ)
    (sat : ∀ (A : Type w), #A ≤ μ → RealizesFinitelySatisfiableFieldTypes J K A)
    (B : TCsort → Type w) (p : ∀ s, B s → X s) (hB : #(TaggedVar B) ≤ μ)
    (V : TCsort → Type) [Finite (V .vf)] [Finite (V .rv)] :
    RealizesFinitelySatisfiableTypes M (fun s => B s ⊕ V s)
      {v | ∀ s c, v s (.inl c) = p s c} := by
  classical
  let : Finite (TaggedVar V) := finite_tagged_variables V
  obtain ⟨n, ⟨number⟩⟩ := Finite.exists_equiv_fin (TaggedVar V)
  let names : TaggedVar (fun s => B s ⊕ V s) → TaggedVar B ⊕ Fin n
    | ⟨s, .inl c⟩ => .inl ⟨s, c⟩
    | ⟨s, .inr i⟩ => .inr (number ⟨s, i⟩)
  let fixed (i : TaggedVar B) : K := (R.surjective i.1 (p i.1 i.2)).choose
  let assignment (b : Fin n → K) := R.assignment (Sum.elim fixed b ∘ names)
  let translate (φ : SortedFormula L E (fun s => B s ⊕ V s)) :=
    (I.translate φ).relabel names
  have hEval (φ : SortedFormula L E (fun s => B s ⊕ V s)) (b : Fin n → K) :
      (translate φ).Realize (Sum.elim fixed b) ↔ φ.realize M (assignment b) :=
    Formula.realize_relabel.trans (R.realize_translate φ _)
  have hFixed (b : Fin n → K) : ∀ s c, assignment b s (.inl c) = p s c := by
    intro s c
    dsimp only [assignment]
    rw [RealizesQuotientInterpretation.assignment_apply]
    exact (R.surjective s (p s c)).choose_spec
  have hRepresent (x : ∀ s, B s ⊕ V s → X s) (hx : ∀ s c, x s (.inl c) = p s c) :
      ∃ b, assignment b = x := by
    let representative (j : TaggedVar V) : K :=
      (R.surjective j.1 (x j.1 (.inr j.2))).choose
    let b := representative ∘ number.symm
    refine ⟨b, ?_⟩
    funext s j
    cases j with
    | inl c => exact hFixed b s c |>.trans (hx s c).symm
    | inr i =>
      dsimp only [assignment]
      rw [RealizesQuotientInterpretation.assignment_apply]
      change R.rep s (b (number ⟨s, i⟩)) = x s (.inr i)
      have he : b (number ⟨s, i⟩) = representative ⟨s, i⟩ := by
        simp only [b, Function.comp_apply, Equiv.symm_apply_apply]
      rw [he]
      exact (R.surjective s (x s (.inr i))).choose_spec
  unfold RealizesFinitelySatisfiableTypes
  intro Δ hΔ
  obtain ⟨b, hb⟩ := realize_finitely_satisfiable_field_tuple hμ sat n hB fixed (translate '' Δ) (by
    intro U hU
    obtain ⟨C, hC, hUC⟩ := Finset.subset_set_image_iff.mp hU
    obtain ⟨x, hx, hφ⟩ := hΔ C hC
    obtain ⟨b, rfl⟩ := hRepresent x hx
    refine ⟨b, fun ψ hψ => ?_⟩
    obtain ⟨φ, hφC, rfl⟩ := Finset.mem_image.mp (hUC.symm ▸ hψ)
    exact (hEval φ b).mpr (hφ φ hφC))
  exact ⟨assignment b, hFixed b, fun φ hφ => (hEval φ b).mp (hb _ ⟨φ, hφ, rfl⟩)⟩

theorem realizes_fixed_base_types_of_field_saturation
    (R : RealizesQuotientInterpretation I (A := K) M)
    {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ)
    (sat : ∀ (A : Type w), #A ≤ μ → RealizesFinitelySatisfiableFieldTypes J K A)
    (B : ∀ s, Set (X s)) (hB : #(TaggedVar (fun s => (B s : Type w))) ≤ μ)
    (V : TCsort → Type) [Finite (V .vf)] [Finite (V .rv)] :
    RealizesFinitelySatisfiableTypes M (WithBase B V) (BaseAssignments B V) :=
  realizes_named_tuple_types_of_field_saturation R hμ sat (fun s => B s)
    (fun _ c => c.val) hB V

/-- Generated parameters are terms in the original names and a fixed
finite tuple. Realize their types using those names, even if many terms
denote elements of the generated base. -/
theorem realizes_generated_base_types_of_field_saturation
    (R : RealizesQuotientInterpretation I (A := K) M)
    {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ)
    (sat : ∀ (A : Type w), #A ≤ μ → RealizesFinitelySatisfiableFieldTypes J K A)
    (S : SortedSubstructure M) (hS : #(TaggedVar (fun s => (S.carrier s : Type w))) ≤ μ)
    {P : TCsort → Type} [Finite (TaggedVar P)] (p : SortedAssignment X P)
    (V : TCsort → Type) [Finite (V .vf)] [Finite (V .rv)] :
    let T := M.termGenerated (namedTuple S p)
    RealizesFinitelySatisfiableTypes M (WithBase T.carrier V) (BaseAssignments T.carrier V) := by
  classical
  let T := M.termGenerated (namedTuple S p)
  let B := WithBase S.carrier P
  let tags : TaggedVar B ≃ (TaggedVar (fun s => (S.carrier s : Type w))) ⊕ TaggedVar P :=
    ⟨fun ⟨s, i⟩ => Sum.elim (fun c => .inl ⟨s, c⟩) (fun j => .inr ⟨s, j⟩) i,
      Sum.elim (fun ⟨s, c⟩ => ⟨s, .inl c⟩) (fun ⟨s, j⟩ => ⟨s, .inr j⟩),
      by rintro ⟨_, (_ | _)⟩ <;> rfl, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl⟩
  have hB : #(TaggedVar B) ≤ μ := by
    rw [Cardinal.mk_congr tags, Cardinal.mk_sum]
    have hp : Cardinal.lift.{w,0} #(TaggedVar P) ≤ ℵ₀ := by
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_monotone (Cardinal.mk_lt_aleph0 (α := TaggedVar P)).le
    simpa only [Cardinal.lift_uzero] using Cardinal.add_le_of_le hμ hS (hp.trans hμ)
  have realize := realizes_named_tuple_types_of_field_saturation R hμ sat B (namedTuple S p) hB V
  change RealizesFinitelySatisfiableTypes M (WithBase T.carrier V) (BaseAssignments T.carrier V)
  unfold RealizesFinitelySatisfiableTypes at realize ⊢
  intro Δ hΔ
  have terms (s) (c : T.carrier s) :
      ∃ t : SortedTerm L E B s, t.realize M (namedTuple S p) = c.val := c.property
  choose term hterm using terms
  let replace (s : TCsort) : WithBase T.carrier V s → SortedTerm L E (fun s => B s ⊕ V s) s :=
    Sum.elim (fun c => (term s c).relabel (fun _ => Sum.inl)) (fun j => .var (.inr j))
  let compress := substituteSortedTerms replace
  let old (w : ∀ s, B s ⊕ V s → X s) : ∀ s, WithBase T.carrier V s → X s :=
    fun s => Sum.elim Subtype.val (w s ∘ Sum.inr)
  have eval (w : ∀ s, B s ⊕ V s → X s) (hw : ∀ s c, w s (.inl c) = namedTuple S p s c)
      (φ : SortedFormula L E (WithBase T.carrier V)) :
      (compress φ).realize M w ↔ φ.realize M (old w) := by
    rw [show compress φ = substituteSortedTerms replace φ from rfl, realize_substituteSortedTerms]
    apply iff_of_eq
    congr 1
    funext s i
    rcases i with c | j
    · change ((term s c).relabel (fun _ => Sum.inl)).realize M w = c.val
      rw [SortedTerm.realize_relabel, show (fun t => w t ∘ Sum.inl) = namedTuple S p from
        funext fun t => funext (hw t), hterm]
    · rfl
  obtain ⟨w, hw, hall⟩ := realize (compress '' Δ) (by
    intro U hU
    obtain ⟨C, hC, hImg⟩ := Finset.subset_set_image_iff.mp hU
    obtain ⟨x, hx, hX⟩ := hΔ C hC
    let w (s : TCsort) : B s ⊕ V s → X s := Sum.elim (namedTuple S p s) (x s ∘ Sum.inr)
    have hw : ∀ s c, w s (.inl c) = namedTuple S p s c := fun _ _ => rfl
    have he : old w = x := by
      funext s i
      cases i with
      | inl c => exact (hx s c).symm
      | inr j => rfl
    refine ⟨w, hw, fun ψ hψ => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp (hImg.symm ▸ hψ)
    exact (eval w hw φ).mpr (he.symm ▸ hX φ hφ))
  exact ⟨old w, fun _ _ => rfl, fun φ hφ => (eval w hw φ).mp (hall _ ⟨φ, hφ, rfl⟩)⟩

/-- Realize any finitely satisfiable family of definable RV conditions
over the fixed base. -/
theorem realizes_rv_family (S : SortedSubstructure M) {n : ℕ} {I : Type*}
    (sat : RealizesFinitelySatisfiableTypes M (WithBase S.carrier (RVVariables (Fin n)))
      (BaseAssignments S.carrier (RVVariables (Fin n))))
    (D : I → Set (Fin n → X .rv)) (defD : ∀ i, isRVSet M S (D i))
    (finite : ∀ C : Finset I, ∃ y, ∀ i ∈ C, y ∈ D i) : ∃ y, ∀ i, y ∈ D i := by
  classical
  have defs (i) : ∃ φ : SortedFormula L E (WithBase S.carrier (RVVariables (Fin n))),
      ∀ y : ∀ s, RVVariables (Fin n) s → X s,
        y .rv ∈ D i ↔ φ.realize M (fun s => Sum.elim Subtype.val (y s)) := defD i
  choose φ hφ using defs
  have existsW := sat (Set.range φ) (by
    intro U hU
    obtain ⟨B, _, hB⟩ := Finset.subset_set_image_iff.mp (show (U : Set _) ⊆ φ '' Set.univ by
      simpa only [Set.image_univ] using hU)
    obtain ⟨y, hy⟩ := finite B
    let values (s : TCsort) : RVVariables (Fin n) s → X s :=
      match s with | .vf => PEmpty.elim | .rv => y
    refine ⟨fun s => Sum.elim Subtype.val (values s), fun _ _ => rfl, fun ψ hψ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hB.symm ▸ hψ)
    exact (hφ i values).mp (hy i hi))
  obtain ⟨w, hw, truth⟩ := existsW
  let vals (s : TCsort) := w s ∘ (Sum.inr : RVVariables (Fin n) s → _)
  have he : (fun s => Sum.elim Subtype.val (vals s)) = w := by
    funext s c
    cases c with
    | inl c => exact (hw s c).symm
    | inr j => rfl
  exact ⟨vals .rv, fun i => (hφ i vals).mpr (he.symm ▸ truth _ (Set.mem_range_self i))⟩

/-- The descending RV families used to lift finite-to-one objects
are a special case of fixed-base finite-tuple saturation. -/
theorem realizes_descending_rv_family (S : SortedSubstructure M) {n : ℕ}
    (sat : RealizesFinitelySatisfiableTypes M (WithBase S.carrier (RVVariables (Fin n)))
      (BaseAssignments S.carrier (RVVariables (Fin n))))
    (D : ℕ → Set (Fin n → X .rv)) (defD : ∀ i, isRVSet M S (D i))
    (nested : Antitone D) (hne : ∀ i, (D i).Nonempty) : ∃ y, ∀ i, y ∈ D i := by
  apply realizes_rv_family S sat D defD
  intro C
  obtain ⟨y, hy⟩ := hne (C.sup id)
  exact ⟨y, fun i hi => nested (Finset.le_sup (f := id) hi) hy⟩

end GeneralizedEuler.Section5
