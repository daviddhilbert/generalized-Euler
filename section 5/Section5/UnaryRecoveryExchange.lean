module

public import Section5.UnaryRecoveryPartition
public import Section2.RecoveredValuedField
public import Section2.UnaryType

/-! Field exchange gives the term tuple for the recovered coordinate.
The closure hypothesis is the conclusion of the RV-to-VF point theorem. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language

universe z

variable {L : Language} {E : Type*} {X : TCsort → Type z}
  {M : SortedStructure L E X} {S : SortedSubstructure M}
  {n : ℕ} {I J : Type}

set_option linter.style.haveILetI false in
theorem output_recovery_terms_among_moving_coordinates (I₀ : Finset (Fin n)) (i : Fin n) (hi : i ∈ I₀)
    (a : SortedAssignment X (MixedVariables n I)) (b : SortedAssignment X (MixedVariables n J))
    (exchange : letI := valuedStructureOfSorted M ∅
      ∀ (D : Set (X .vf)) (x y : X .vf),
        y ∈ Substructure.closure (convexLanguage L) (insert x D) →
        y ∉ Substructure.closure (convexLanguage L) D →
        x ∈ Substructure.closure (convexLanguage L) (insert y D))
    (output : letI := valuedStructureOfSorted M ∅
      ∀ k, b .vf k ∈ Substructure.closure (convexLanguage L) (S.carrier .vf ∪ Set.range (a .vf))) :
    (∀ k, k ∉ I₀ → b .vf k = a .vf k) →
    ∃ (j : Fin n) (T : FieldTermTuple M S (MixedVariables n Empty) n), j ∈ I₀ ∧
      (realizeFieldTuple T (recoveryInput i j a b)) .vf = b .vf := by
  classical
  intro fixes
  letI := valuedStructureOfSorted M ∅
  let C := Substructure.closure (convexLanguage L) (M := X .vf)
  let kept := S.carrier .vf ∪ {x | ∃ k : Fin n, k ≠ i ∧ a .vf k = x}
  have orig : S.carrier .vf ∪ Set.range (a .vf) ⊆ insert (a .vf i) kept := by
    rintro x (hx | ⟨k,rfl⟩)
    · exact Set.mem_insert_of_mem _ (Or.inl hx)
    · by_cases hi : k = i
      · subst k
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inr ⟨k,hi,rfl⟩)
  have found : ∃ j : Fin n, j ∈ I₀ ∧ ∀ k, b .vf k ∈ C (insert (b .vf j) kept) := by
    by_cases all : ∀ k, b .vf k ∈ C kept
    · exact ⟨i,hi,fun k => Substructure.closure_mono (Set.subset_insert _ _) (all k)⟩
    · obtain ⟨j,hj⟩ := not_forall.mp all
      have hMove : j ∈ I₀ := by
        by_contra hjOut
        have hjNe : j ≠ i := fun e => hjOut (e ▸ hi)
        apply hj
        rw [fixes j hjOut]
        exact Substructure.subset_closure (Or.inr ⟨j,hjNe,rfl⟩)
      let T := C (insert (b .vf j) kept)
      have hJ : b .vf j ∈ C (insert (a .vf i) kept) := Substructure.closure_mono orig (output j)
      have hA : a .vf i ∈ T := exchange kept (a .vf i) (b .vf j) hJ hj
      have sub : insert (a .vf i) kept ⊆ (T : Set (X .vf)) := by
        intro x hx
        rcases Set.mem_insert_iff.1 hx with rfl | h
        · exact hA
        · exact Substructure.subset_closure (Set.mem_insert_of_mem _ h)
      exact ⟨j,hMove,fun k => (Substructure.closure_le.2 sub) (Substructure.closure_mono orig (output k))⟩
  obtain ⟨j,hMove,hj⟩ := found
  let p := recoveryInput i j a b
  let Names := WithBase S.carrier (MixedVariables n Empty)
  let values : ∀ s, Names s → X s := fun s => Sum.elim Subtype.val (p s)
  have sub : insert (b .vf j) kept ⊆ Set.range (values .vf) := by
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | h
    · exact ⟨.inr i,Function.update_self i _ _⟩
    · rcases h with h | ⟨k,hk,rfl⟩
      · exact ⟨.inl ⟨x,h⟩,rfl⟩
      · exact ⟨.inr k,Function.update_of_ne hk _ _⟩
  have terms (k : Fin n) : ∃ t : (convexLanguage L).Term (Names .vf),
      t.realize (values .vf) = b .vf k := by
    have mem := Substructure.closure_mono sub (hj k)
    obtain ⟨t,ht⟩ := Substructure.mem_closure_iff_exists_term.mp mem
    let pick (x : Set.range (values .vf)) := x.property.choose
    refine ⟨t.relabel pick,?_⟩
    rwa [Term.realize_relabel,show values .vf ∘ pick = Subtype.val from funext fun x => x.property.choose_spec]
  choose term eq using terms
  refine ⟨j,fun k => liftValuedTerm SortedTerm.var (term k),hMove,?_⟩
  funext k
  change (liftValuedTerm SortedTerm.var (term k)).realize M values = b .vf k
  rw [realize_liftValuedTerm M (∅ : Set (X .vf))]
  exact eq k

set_option linter.style.haveILetI false in
theorem output_recovery_terms_of_exchange (i : Fin n)
    (a : SortedAssignment X (MixedVariables n I)) (b : SortedAssignment X (MixedVariables n J))
    (exchange : letI := valuedStructureOfSorted M ∅
      ∀ (D : Set (X .vf)) (x y : X .vf),
        y ∈ Substructure.closure (convexLanguage L) (insert x D) →
        y ∉ Substructure.closure (convexLanguage L) D →
        x ∈ Substructure.closure (convexLanguage L) (insert y D))
    (output : letI := valuedStructureOfSorted M ∅
      ∀ k, b .vf k ∈ Substructure.closure (convexLanguage L) (S.carrier .vf ∪ Set.range (a .vf))) :
    ∃ (j : Fin n) (T : FieldTermTuple M S (MixedVariables n Empty) n),
      (realizeFieldTuple T (recoveryInput i j a b)) .vf = b .vf := by
  obtain ⟨j,T,_,e⟩ := output_recovery_terms_among_moving_coordinates Finset.univ i (Finset.mem_univ i)
    a b exchange output (fun k nk => (nk (Finset.mem_univ k)).elim)
  exact ⟨j,T,e⟩

/-- Quantifying the other output coordinates reduces field recovery to
the unary type of one coordinate, with the input and RV parameters fixed. -/
theorem output_field_closure_of_unary_types {m : ℕ}
    (A : Set (SortedAssignment X (MixedVariables n I)))
    (B : Set (SortedAssignment X (MixedVariables m J))) (f : A ≃ B)
    (defF : DefinableRelation M S.carrier (fun a b => ∃ ha : a ∈ A, (f ⟨a,ha⟩).val = b))
    (move : letI := valuedStructureOfSorted M ∅
      ∀ (a : A) (y : X .vf),
        y ∉ Substructure.closure (convexLanguage L) (S.carrier .vf ∪ Set.range (a.val .vf)) →
        ∃ z, z ≠ y ∧ SameUnaryType M (S.carrier .vf ∪ Set.range (a.val .vf)) y z) :
    letI := valuedStructureOfSorted M ∅
    ∀ (a : A) (k : Fin m), (f a).val .vf k ∈
      Substructure.closure (convexLanguage L) (S.carrier .vf ∪ Set.range (a.val .vf)) := by
  intro a k
  by_contra outside
  obtain ⟨z, ne, same⟩ := move a _ outside
  obtain ⟨φ, hφ⟩ := defF
  let W := WithBase S.carrier (SumVariables (MixedVariables n I) (MixedVariables m J))
  let rename (s : TCsort) : W s → AddSortedBlock W .vf m s :=
    match s with
    | .vf => fun
      | .inr (.inr j) => .inr ⟨j, ⟨rfl⟩⟩
      | .inl c => .inl (.inl c)
      | .inr (.inl j) => .inl (.inr (.inl j))
    | .rv => .inl
  let equal : SortedFormula L E (AddSortedBlock W .vf m) :=
    .equal (.var (s := .vf) (.inr ⟨k, ⟨rfl⟩⟩)) (.var (.inl (.inr (.inr k))))
  let χ := ((φ.relabel rename).conjunction equal).exBlock .vf m
  let names (t : X .vf) (s : TCsort) : W s → X s :=
    match s with
    | .vf => Sum.elim Subtype.val (Sum.elim (a.val .vf) (fun _ => t))
    | .rv => Sum.elim Subtype.val (Sum.elim (a.val .rv) ((f a).val .rv))
  let output (p : Fin m → X .vf) : SortedAssignment X (MixedVariables m J) :=
    fun s => match s with | .vf => p | .rv => (f a).val .rv
  have eval (t : X .vf) : χ.realize M (names t) ↔ (f a).val .vf k = t := by
    rw [SortedFormula.realize_exBlock]
    have check (p : Fin m → X .vf) :
        (φ.relabel rename).realize M (appendSortedBlock (names t) p) ↔
          ∃ ha : a.val ∈ A, (f ⟨a.val,ha⟩).val = output p := by
      rw [SortedFormula.realize_relabel]
      have eq : (fun s => appendSortedBlock (names t) p s ∘ rename s) =
          (fun s => Sum.elim Subtype.val (appendAssignments a.val (output p) s)) := by
        funext s j
        cases s <;> rcases j with j | (j | j) <;> rfl
      rw [eq]
      exact (hφ (appendAssignments a.val (output p))).symm
    simp only [SortedFormula.realize_conjunction, check]
    change (∃ p : Fin m → X .vf, (∃ ha : a.val ∈ A, (f ⟨a.val,ha⟩).val = output p) ∧ p k = t) ↔ _
    constructor
    · rintro ⟨p, ⟨ha, eq⟩, ht⟩
      exact (congrArg (fun q => q .vf k) eq).trans ht
    · intro ht
      exact ⟨(f a).val .vf, ⟨a.property, by funext s; cases s <;> rfl⟩, ht⟩
  have truth := same χ (names ((f a).val .vf k)) (names z) (fun i => match i with
    | .inl c => Or.inr ⟨rfl, Or.inl c.property⟩
    | .inr (.inl j) => Or.inr ⟨rfl, Or.inr (Set.mem_range_self j)⟩
    | .inr (.inr _) => Or.inl ⟨rfl, rfl⟩) rfl
  exact ne ((eval z).mp (truth.mp ((eval _).mpr rfl))).symm

end GeneralizedEuler.Section5
