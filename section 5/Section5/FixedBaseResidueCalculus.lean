module

public import Section2.FixedBaseResidueFormulas
public import Section2.SortedDefinability
public import Section2.RVMonomials
public import Section2.ContinuousDefinitions
import all Section2.SortedStructure
import all Section2.ContinuousDefinitions
import all Section2.ResidueClassification

/-! Residue relations whose embedded images in RV are definable over the
names of a fixed substructure. They are closed under the Boolean
operations and under quantifiers over residues, and the ordinary
residue-field relations without parameters belong to them. -/

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u

section Calculus

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K)
  (hO : IsOrderConvex O) [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "M₀" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
local notation "k" => Residue O

/-- A residue predicate whose embedded image in RV is definable over the
names of the given substructure. -/
@[expose] def ResidueDefinableOver (S : SortedSubstructure M₀) {I : Type} (Q : (I → k) → Prop) : Prop :=
  SortedDefinableOver M₀ S.carrier
    {w : ∀ s, RVVariables I s → Z s | w .rv ∈ embeddedResidueSet O {v | Q v}}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_embeddedResidueSet_iff {I : Type} {D : Set (I → k)} {x : I → RV0 O} :
    x ∈ embeddedResidueSet O D ↔ ∃ v ∈ D, residueRV O ∘ v = x := by
  rw [embeddedResidueSet_eq_image]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem embedded_inj {I : Type} {v w : I → k} (h : residueRV O ∘ v = residueRV O ∘ w) :
    v = w :=
  funext fun i => residueRV_injective O (congrFun h i)

/-- The embedded residue field is named by an RV-only formula. -/
theorem residue_guard_definable (P : ∀ s, Set (Z s)) {I : Type} [Finite I] :
    SortedDefinableOver M₀ P
      {w : ∀ s, RVVariables I s → Z s | ∀ i, w .rv i ∈ range (residueRV O)} := by
  have guard (i : I) : SortedDefinableOver M₀ P
      {a : ∀ s, RVVariables I s → Z s | a .rv i ∈ Set.range (residueRV O)} := by
    let x : SortedTerm L E (fun s => (P s) ⊕ (RVVariables I s)) .rv := .var (.inr i)
    let q : SortedFormula L E (fun s => (P s) ⊕ (RVVariables I s)) :=
      (SortedFormula.equal x rvZeroTerm).disjunction
        (.rel .residueNonzero (Fin.cases x (fun j => j.elim0)))
    refine ⟨q,fun a => ?_⟩
    dsimp only [q]
    rw [SortedFormula.realize_disjunction, range_residueRV]
    simp only [Set.mem_ofPred_eq, SortedFormula.realize, realize_rvZeroTerm, x, SortedTerm.realize]
    rfl
  convert SortedDefinableOver.iInter guard using 1
  ext w
  simp only [mem_ofPred_eq, mem_iInter]

namespace ResidueDefinableOver

variable {O hO power} {S : SortedSubstructure (canonicalStructure (L := L) O hO power)} {I J : Type}

theorem of_iff {Q Q' : (I → k) → Prop} (h : ResidueDefinableOver O hO power S Q)
    (e : ∀ v, Q v ↔ Q' v) : ResidueDefinableOver O hO power S Q' := by
  have : Q = Q' := funext fun v => propext (e v)
  subst this
  exact h

theorem true [Finite I] : ResidueDefinableOver O hO power S (fun _ : I → k => True) := by
  unfold ResidueDefinableOver at *
  convert residue_guard_definable O hO power S.carrier (I := I) using 1
  ext w
  simp only [mem_ofPred_eq, mem_embeddedResidueSet_iff, true_and]
  constructor
  · rintro ⟨v,hv⟩ i
    exact ⟨v i,congrFun hv i⟩
  · intro h
    choose v hv using h
    exact ⟨v,funext hv⟩

theorem and {Q₁ Q₂ : (I → k) → Prop} (h₁ : ResidueDefinableOver O hO power S Q₁)
    (h₂ : ResidueDefinableOver O hO power S Q₂) :
    ResidueDefinableOver O hO power S (fun v => Q₁ v ∧ Q₂ v) := by
  unfold ResidueDefinableOver at *
  convert SortedDefinableOver.inter h₁ h₂ using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_embeddedResidueSet_iff]
  constructor
  · rintro ⟨v,⟨a,b⟩,hv⟩
    exact ⟨⟨v,a,hv⟩,⟨v,b,hv⟩⟩
  · rintro ⟨⟨v,a,hv⟩,⟨v',b,hv'⟩⟩
    have : v' = v := embedded_inj O (hv'.trans hv.symm)
    rw [this] at b
    exact ⟨v,⟨a,b⟩,hv⟩

theorem or {Q₁ Q₂ : (I → k) → Prop} (h₁ : ResidueDefinableOver O hO power S Q₁)
    (h₂ : ResidueDefinableOver O hO power S Q₂) :
    ResidueDefinableOver O hO power S (fun v => Q₁ v ∨ Q₂ v) := by
  unfold ResidueDefinableOver at *
  convert SortedDefinableOver.union h₁ h₂ using 1
  ext w
  simp only [mem_ofPred_eq, mem_union, mem_embeddedResidueSet_iff]
  constructor
  · rintro ⟨v,a|b,hv⟩
    · exact Or.inl ⟨v,a,hv⟩
    · exact Or.inr ⟨v,b,hv⟩
  · rintro (⟨v,a,hv⟩|⟨v,b,hv⟩)
    · exact ⟨v,Or.inl a,hv⟩
    · exact ⟨v,Or.inr b,hv⟩

theorem not [Finite I] {Q : (I → k) → Prop} (h : ResidueDefinableOver O hO power S Q) :
    ResidueDefinableOver O hO power S (fun v => ¬ Q v) := by
  unfold ResidueDefinableOver at *
  convert SortedDefinableOver.inter (true (O := O) (hO := hO) (power := power) (S := S) (I := I))
    (SortedDefinableOver.compl h) using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_embeddedResidueSet_iff, true_and]
  constructor
  · rintro ⟨v,a,hv⟩
    refine ⟨⟨v,hv⟩,?_⟩
    rintro ⟨v',b,hv'⟩
    have : v' = v := embedded_inj O (hv'.trans hv.symm)
    subst this
    exact a b
  · rintro ⟨⟨v,hv⟩,b⟩
    exact ⟨v,fun a => b ⟨v,a,hv⟩,hv⟩

theorem imp [Finite I] {Q₁ Q₂ : (I → k) → Prop} (h₁ : ResidueDefinableOver O hO power S Q₁)
    (h₂ : ResidueDefinableOver O hO power S Q₂) :
    ResidueDefinableOver O hO power S (fun v => Q₁ v → Q₂ v) :=
  (h₁.not.or h₂).of_iff fun _ => imp_iff_not_or.symm

theorem comp [Finite J] (f : I → J) {Q : (I → k) → Prop} (h : ResidueDefinableOver O hO power S Q) :
    ResidueDefinableOver O hO power S (fun v : J → k => Q (v ∘ f)) := by
  unfold ResidueDefinableOver at *
  let g : ∀ s, RVVariables I s → RVVariables J s
    | .vf => PEmpty.elim
    | .rv => f
  have h' := h.pullback_relabel g
  convert SortedDefinableOver.inter (true (O := O) (hO := hO) (power := power) (S := S) (I := J))
    h' using 1
  ext w
  change (w .rv ∈ embeddedResidueSet O _) ↔
    (w .rv ∈ embeddedResidueSet O _) ∧ (w .rv ∘ f ∈ embeddedResidueSet O {v | Q v})
  simp only [mem_ofPred_eq, mem_embeddedResidueSet_iff, true_and]
  constructor
  · rintro ⟨v,a,hv⟩
    exact ⟨⟨v,hv⟩,⟨v ∘ f,a,by rw [←hv]; rfl⟩⟩
  · rintro ⟨⟨v,hv⟩,⟨u,a,hu⟩⟩
    have : u = v ∘ f := embedded_inj O (by rw [hu,←hv]; rfl)
    subst this
    exact ⟨v,a,hv⟩

theorem ex {Q : (I → k) → k → Prop}
    (h : ResidueDefinableOver O hO power S (fun w : Option I → k => Q (w ∘ some) (w none))) :
    ResidueDefinableOver O hO power S (fun v : I → k => ∃ z, Q v z) := by
  unfold ResidueDefinableOver at *
  let g : ∀ s, RVVariables (Option I) s → AddRVCoordinates (RVVariables I) Unit s
    | .vf => PEmpty.elim
    | .rv => fun o => o.elim (.inr ()) .inl
  have h' := (h.pullback_relabel g).project_rv_coordinates
  convert h' using 1
  ext w
  change (w .rv ∈ embeddedResidueSet O _) ↔ ∃ y : Unit → RV0 O,
    (Sum.elim (w .rv) y ∘ fun o : Option I => o.elim (.inr ()) .inl) ∈ embeddedResidueSet O _
  simp only [mem_ofPred_eq, mem_embeddedResidueSet_iff]
  constructor
  · rintro ⟨v,⟨z,hz⟩,hv⟩
    refine ⟨fun _ => residueRV O z,fun o => o.elim z v,hz,funext fun o => ?_⟩
    cases o with
    | none => rfl
    | some i => exact congrFun hv i
  · rintro ⟨y,v,hv,eq⟩
    refine ⟨v ∘ some,⟨v none,hv⟩,funext fun i => ?_⟩
    exact congrFun eq (some i)

theorem all [Finite I] {Q : (I → k) → k → Prop}
    (h : ResidueDefinableOver O hO power S (fun w : Option I → k => Q (w ∘ some) (w none))) :
    ResidueDefinableOver O hO power S (fun v : I → k => ∀ z, Q v z) :=
  (ex h.not).not.of_iff fun _ => not_exists_not

theorem exists_fin {ι : Type*} [Finite ι] {Q : ι → (I → k) → Prop}
    (h : ∀ i, ResidueDefinableOver O hO power S (Q i)) :
    ResidueDefinableOver O hO power S (fun v => ∃ i, Q i v) := by
  unfold ResidueDefinableOver at *
  convert SortedDefinableOver.iUnion h using 1
  ext w
  simp only [mem_ofPred_eq, mem_iUnion, mem_embeddedResidueSet_iff]
  constructor
  · rintro ⟨v,⟨i,a⟩,hv⟩
    exact ⟨i,v,a,hv⟩
  · rintro ⟨i,v,a,hv⟩
    exact ⟨v,⟨i,a⟩,hv⟩

theorem forall_fin [Finite I] {ι : Type*} [Finite ι] {Q : ι → (I → k) → Prop}
    (h : ∀ i, ResidueDefinableOver O hO power S (Q i)) :
    ResidueDefinableOver O hO power S (fun v => ∀ i, Q i v) :=
  (exists_fin fun i => (h i).not).not.of_iff fun _ => not_exists_not

/-- Ordinary residue relations without parameters are definable over
every substructure. -/
theorem of_empty [Finite I] {T : L.Theory} [Residue O ⊨ T] (qe : EliminatesQuantifiers T)
    {F : OrderedFieldTerms L} (only : ∀ {m} (rel : L.Relations m), ∃ e : m = 2, e ▸ rel = F.le)
    (terms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) F)
    {Q : (I → k) → Prop} (d : (∅ : Set k).Definable L {v | Q v}) :
    ResidueDefinableOver O hO power S Q :=
  fixedBase_embedded_residue_definable O hO power qe S only ∅ (fun _ h => h.elim) _ d terms

/-- With arbitrary parameters, the embedded and ordinary definability
agree by the induced residue structure. -/
theorem toDefinable {Q : (I → k) → Prop} [Finite I]
    (induced : HasInducedResidueDefinability O M₀) (h : ResidueDefinableOver O hO power S Q) :
    (univ : Set k).Definable L {v | Q v} :=
  (induced _).mpr (SortedDefinableOver.mono h fun _ => subset_univ _)

end ResidueDefinableOver

omit [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] in
/-- Fixing the first of two coordinates keeps ordinary definability with
arbitrary parameters. -/
theorem definable_fix_first {Q : k → k → Prop}
    (h : (univ : Set k).Definable L {v : Fin 2 → k | Q (v 0) (v 1)}) (r : k) :
    (univ : Set k).Definable₁ L {x | Q r x} := by
  have hmap : (univ : Set k).DefinableMap L (fun x : Fin 1 → k => ![r, x 0]) := by
    intro i
    fin_cases i
    · exact L.definableFun_const (Fin 1) (mem_univ r)
    · exact DefinableFun.proj L
  exact Set.Definable.preimage_map hmap h

end Calculus

section Atoms

variable {k : Type*} [Field k] [LinearOrder k] {L : Language} [L.Structure k]
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := k) F)

include hF

private theorem empty_const (b : k) (hb : b = 0 ∨ b = 1) {I : Type*} :
    (∅ : Set k).DefinableFun L (fun _ : I → k => b) := by
  rcases hb with rfl | rfl
  · exact definable_const_of_closed_term F.zero 0 hF.zero
  · exact definable_const_of_closed_term F.one 1 hF.one

/-- The order of the residue field needs no parameters. -/
theorem empty_definable_lt {I : Type*} (i j : I) :
    (∅ : Set k).Definable L {v : I → k | v i < v j} :=
  definable_lt_of_definableFunctions F hF (DefinableFun.proj (A := (∅ : Set k)) L)
    (DefinableFun.proj (A := (∅ : Set k)) L)

theorem empty_definable_const_lt {I : Type*} (b : k) (hb : b = 0 ∨ b = 1) (i : I) :
    (∅ : Set k).Definable L {v : I → k | b < v i} :=
  definable_lt_of_definableFunctions F hF (empty_const F hF b hb) (DefinableFun.proj (A := (∅ : Set k)) L)

theorem empty_definable_lt_const {I : Type*} (b : k) (hb : b = 0 ∨ b = 1) (i : I) :
    (∅ : Set k).Definable L {v : I → k | v i < b} :=
  definable_lt_of_definableFunctions F hF (DefinableFun.proj (A := (∅ : Set k)) L) (empty_const F hF b hb)

theorem empty_definable_eq_const {I : Type*} (b : k) (hb : b = 0 ∨ b = 1) (i : I) :
    (∅ : Set k).Definable L {v : I → k | v i = b} := by
  have h := ((empty_definable_lt_const F hF b hb i).union (empty_definable_const_lt F hF b hb i)).compl
  convert h using 1
  ext v
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, not_lt]
  exact ⟨fun e => ⟨e.ge,e.le⟩,fun ⟨a,b⟩ => le_antisymm b a⟩

/-- Distances with a variable radius need no parameters. -/
theorem empty_definable_dist [IsStrictOrderedRing k] {I : Type*} (i j l : I) :
    (∅ : Set k).Definable L {v : I → k | |v i - v j| < v l} := by
  have h₁ := definable_lt_of_definableFunctions F hF
    (definable_sub_of_definableFunctions F hF (DefinableFun.proj (A := (∅ : Set k)) L (i := i)) (DefinableFun.proj (A := (∅ : Set k)) L (i := j)))
    (DefinableFun.proj (A := (∅ : Set k)) L (i := l))
  have h₂ := definable_lt_of_definableFunctions F hF
    (definable_sub_of_definableFunctions F hF (DefinableFun.proj (A := (∅ : Set k)) L (i := j)) (DefinableFun.proj (A := (∅ : Set k)) L (i := i)))
    (DefinableFun.proj (A := (∅ : Set k)) L (i := l))
  convert h₁.inter h₂ using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, abs_sub_lt_iff]

theorem empty_definable_dist_one [IsStrictOrderedRing k] {I : Type*} (i l : I) :
    (∅ : Set k).Definable L {v : I → k | |v i - 1| < v l} := by
  have h₁ := definable_lt_of_definableFunctions F hF
    (definable_sub_of_definableFunctions F hF (DefinableFun.proj (A := (∅ : Set k)) L (i := i)) (empty_const F hF 1 (Or.inr rfl)))
    (DefinableFun.proj (A := (∅ : Set k)) L (i := l))
  have h₂ := definable_lt_of_definableFunctions F hF
    (definable_sub_of_definableFunctions F hF (empty_const F hF 1 (Or.inr rfl)) (DefinableFun.proj (A := (∅ : Set k)) L (i := i)))
    (DefinableFun.proj (A := (∅ : Set k)) L (i := l))
  convert h₁.inter h₂ using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, abs_sub_lt_iff]

end Atoms

end GeneralizedEuler.Section5
