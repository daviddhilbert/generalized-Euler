module

public import Section2.WeaklyOMinimalTheory
public import Section2.DimensionFormulas
public import Section2.RecoveredValuedField
public import Section2.CanonicalRecovery
public import Section5.VFDefinableRank
import all Section5.VFDefinableRank
import all Section5.FiniteTests

/-! The ordered-sort projection-rank theorem in a canonical model, from
the dimension theory of Macpherson, Marker and Steinhorn applied to the
one-sorted valued field. The field sort with its induced structure is a
reduct of the one-sorted `T`-convex valued field once each named RV
parameter is replaced by a field representative. Choosing the
representatives generically over the given tuple keeps the rank of the
tuple. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language Set Cardinal

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{z,z}} [L.Structure K] {E : Type z} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

section Translation

set_option linter.style.haveILetI false in
/-- A one-sorted valued-field definition over field parameters is a
sorted definition over any base containing them. -/
theorem sortedDefinable_of_convexDefinable (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    {Q : Set K} {n : ℕ} {D : Set (Fin n → K)}
    (hD : letI := convexStructure O L; Q.Definable (convexLanguage L) D)
    (B : ∀ s, Set (Z s)) (hQ : Q ⊆ B .vf) :
    SortedDefinableOver N B {v : fieldAssignment n Z | v .vf ∈ D} := by
  letI := convexStructure O L
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hD
  let Var (s : TCsort) := (B s : Type z) ⊕ MixedVariables n Empty s
  let name : (Q ⊕ Fin n) ⊕ Fin 0 → SortedTerm L E Var .vf :=
    Sum.elim (Sum.elim (fun a => .var (.inl ⟨a.val, hQ a.property⟩)) (fun i => .var (.inr i)))
      Fin.elim0
  refine ⟨liftValuedFormula minusOne φ name, fun x => ?_⟩
  rw [realize_liftValuedFormula,
    show valuedStructureOfSorted N (recoveredRing N minusOne) = convexStructure O L from
      recoveredValuedStructure_canonical_eq O hO power minusOne hm,
    Formula.boundedFormula_realize_eq_realize]
  have eval : (fun i => (name (.inl i)).realize N (fun s => Sum.elim Subtype.val (x s))) =
      Sum.elim Subtype.val (x .vf) := by
    funext i
    cases i <;> rfl
  rw [eval]
  exact Set.ext_iff.mp hφ (x .vf)

set_option linter.style.haveILetI false in
/-- A point of the term closure of `Q` is uniquely definable over `Q`
in the one-sorted valued field. -/
theorem convexDefinable_singleton_of_mem_closure {Q : Set K} {x : K}
    (hx : x ∈ Substructure.closure L Q) :
    letI := convexStructure O L
    Q.Definable₁ (convexLanguage L) {x} := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp hx
  refine Set.definable_iff_exists_formula_sum.mpr ⟨Term.equal (var (Sum.inr 0))
    ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm (t.relabel Sum.inl)), ?_⟩
  ext v
  simp only [mem_ofPred_eq, mem_singleton_iff, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, LHom.realize_onTerm, Term.realize_relabel, Sum.elim_comp_inl, ht]

set_option linter.style.haveILetI false in
/-- A sorted definable set of field tuples, with any parameters, is
definable in the one-sorted valued field with parameters. -/
theorem convexDefinable_of_sortedDefinable {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L; RealizesQuotientInterpretation I (A := K) N)
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    {B : ∀ s, Set (Z s)} {n : ℕ} {D : Set (fieldAssignment n Z)}
    (hD : SortedDefinableOver N B D) :
    letI := convexStructure O L
    (univ : Set K).Definable (convexLanguage L) {w : Fin n → K | fieldTupleAssignment w ∈ D} := by
  letI := convexStructure O L
  have h := R.definable_preimage_with_all_parameters hD
  let f : TaggedVar (MixedVariables n Empty) → Fin n := fun
    | ⟨.vf, j⟩ => j
    | ⟨.rv, e⟩ => e.elim
  convert h.preimage_comp f using 1
  ext w
  simp only [mem_ofPred_eq, mem_preimage]
  apply Eq.to_iff
  congr 1
  funext s x
  cases s with
  | vf =>
    rw [RealizesQuotientInterpretation.assignment_apply, repVF]
    rfl
  | rv => exact x.elim

set_option linter.style.haveILetI false in
/-- Equality of leading terms is definable without parameters in the
one-sorted valued field. -/
theorem exists_rvEq_formula {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L; RealizesQuotientInterpretation I (A := K) N)
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x) :
    letI := convexStructure O L
    ∃ θ : (convexLanguage L).Formula (Fin 2), ∀ v : Fin 2 → K, θ.Realize v ↔ rv O (v 0) = rv O (v 1) := by
  letI := convexStructure O L
  let D : Set (fieldAssignment 2 Z) := {w | rv O (w .vf 0) = rv O (w .vf 1)}
  have hD : SortedDefinableOver N (fun _ => (∅ : Set _)) D :=
    ⟨.equal (rvOfVF (.var (.inr 0))) (rvOfVF (.var (.inr 1))), fun _ => Iff.rfl⟩
  have h := R.definable_preimage (B := (∅ : Set K)) hD (fun s x => x.property.elim)
  let f : TaggedVar (MixedVariables 2 Empty) → Fin 2 := fun
    | ⟨.vf, j⟩ => j
    | ⟨.rv, e⟩ => e.elim
  obtain ⟨θ, hθ⟩ := Set.empty_definable_iff.mp (h.preimage_comp f)
  refine ⟨θ, fun v => ?_⟩
  have hv := Set.ext_iff.mp hθ v
  simp only [mem_preimage, mem_ofPred_eq] at hv
  rw [← hv]
  change rv O (R.assignment (v ∘ f) .vf 0) = rv O (R.assignment (v ∘ f) .vf 1) ↔ _
  rw [RealizesQuotientInterpretation.assignment_apply,
    RealizesQuotientInterpretation.assignment_apply, repVF, repVF]
  rfl

/-- The order formula of the one-sorted valued field. -/
def convexOrderFormula (F : OrderedFieldTerms L) : (convexLanguage L).Formula (Fin 2) :=
  (LHom.sumInl : L →ᴸ convexLanguage L).onFormula (Relations.formula₂ F.le (var 0) (var 1))

set_option linter.style.haveILetI false in
/-- The order of the field is defined by the order symbol. -/
theorem convex_order_formula (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F) :
    letI := convexStructure O L
    ∀ x y : K, x ≤ y ↔ (convexOrderFormula F).Realize ![x, y] := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  intro x y
  rw [convexOrderFormula, LHom.realize_onFormula, Formula.realize_rel₂, hF.le]
  rfl

end Translation

section Closure

/-- Independence over `B` for term closure in the field language. -/
@[expose] def TermIndepOver (B C : Set K) : Prop :=
  ∀ c ∈ C, c ∉ Substructure.closure L (B ∪ (C \ {c}))

variable (exchange : ∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
    y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D))

include exchange in
theorem TermIndepOver.cons {B C : Set K} {v : K} (h : TermIndepOver (L := L) B C)
    (hv : v ∉ Substructure.closure L (B ∪ C)) : TermIndepOver (L := L) B (insert v C) := by
  intro c hc
  by_cases hcv : c = v
  · subst hcv
    refine fun mem => hv (Substructure.closure_mono (union_subset_union_right B ?_) mem)
    intro x hx
    rcases hx.1 with rfl | hx'
    · exact absurd rfl hx.2
    · exact hx'
  · have hcC : c ∈ C := (mem_insert_iff.mp hc).resolve_left hcv
    intro mem
    have eq : B ∪ (insert v C \ {c}) = insert v (B ∪ (C \ {c})) := by
      ext x
      simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (h | ⟨h | h, hne⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, hne⟩)
      · rintro (h | h | ⟨h, hne⟩)
        · exact Or.inr ⟨Or.inl h, fun e => hcv (e ▸ h)⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, hne⟩
    rw [eq] at mem
    have back := exchange _ v c mem (h c hcC)
    apply hv
    refine Substructure.closure_mono ?_ back
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr hcC
    · rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr hx.1

theorem TermIndepOver.shift {B C Y : Set K} (h : TermIndepOver (L := L) B (C ∪ Y))
    (disj : Disjoint C Y) : TermIndepOver (L := L) (B ∪ Y) C := by
  intro c hc mem
  apply h c (Or.inl hc)
  refine Substructure.closure_mono ?_ mem
  intro x hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl hx
  · refine Or.inr ⟨Or.inr hx, fun e => ?_⟩
    rw [mem_singleton_iff] at e
    subst e
    exact disj.ne_of_mem hc hx rfl
  · exact Or.inr ⟨Or.inl hx.1, hx.2⟩

set_option linter.style.haveILetI false in
include exchange in
/-- Exchange for definable closure in the one-sorted valued field, from
exchange for term closure and agreement of the two closures on finite
sets. -/
theorem convex_dcl_exchange
    (dclSub : letI := convexStructure O L
      ∀ (Q : Finset K) (x : K), (Q : Set K).Definable₁ (convexLanguage L) {x} →
        x ∈ Substructure.closure L (Q : Set K)) :
    letI := convexStructure O L
    HasDefinableClosureExchange (convexLanguage L) K := by
  letI := convexStructure O L
  classical
  intro A r q hq hrq
  obtain ⟨A1, hA1, hdef⟩ := Set.definable_iff_finitely_definable.mp hrq
  let A0 := A1.erase r
  have sub0 : (A0 : Set K) ⊆ A := fun a ha => by
    obtain ⟨hne, ha1⟩ := Finset.mem_erase.mp ha
    rcases hA1 ha1 with h | h
    · exact absurd h hne
    · exact h
  have sub1 : (A1 : Set K) ⊆ ((insert r A0 : Finset K) : Set K) := by
    intro a ha
    by_cases h : a = r
    · simp [h]
    · simp [A0, h, ha]
  have hq1 : q ∈ Substructure.closure L ((insert r A0 : Finset K) : Set K) :=
    dclSub (insert r A0) q (Set.Definable.mono hdef sub1)
  have hq0 : q ∉ Substructure.closure L (A0 : Set K) := fun h =>
    hq (Set.Definable.mono (convexDefinable_singleton_of_mem_closure (O := O) h) sub0)
  rw [Finset.coe_insert] at hq1
  have back := exchange (A0 : Set K) r q hq1 hq0
  exact Set.Definable.mono (convexDefinable_singleton_of_mem_closure (O := O) back)
    (Set.insert_subset_insert sub0)

end Closure

section Generic

variable {I : QuotientInterpretation (convexLanguage L) L E}
  (R : letI := convexStructure O L
    RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
  (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
  {κ : Cardinal.{z}} (sat : letI := convexStructure O L; SaturatedExtension.IsSat (L := convexLanguage L) K κ)
  (hκ : ℵ₀ ≤ κ) (nontrivial : O.valuation.IsNontrivial)

omit [LinearOrder K] [IsStrictOrderedRing K] in
include nontrivial in
theorem infinite_rv_fiber [CharZero K] {a : K} (ha : a ≠ 0) : {b : K | rv O b = rv O a}.Infinite := by
  obtain ⟨ε, hε0, hε1⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp nontrivial
  let f : ℕ → K := fun j => a + a * ε * j
  have mem (j : ℕ) : f j ∈ {b : K | rv O b = rv O a} := by
    change rv O (a + a * ε * j) = rv O a
    rw [rv_eq_rv_iff_valuation O ha, add_sub_cancel_left, map_mul, map_mul]
    have hj : O.valuation (j : K) ≤ 1 := O.valuation_le_one ⟨(j : K), natCast_mem O j⟩
    have ha' : 0 < O.valuation a := pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr ha)
    calc O.valuation a * O.valuation ε * O.valuation (j : K)
        ≤ O.valuation a * O.valuation ε := mul_le_of_le_one_right' hj
      _ < O.valuation a := mul_lt_of_lt_one_right ha' hε1
  have inj : Function.Injective f := by
    intro i j h
    have h' : a * ε * (i : K) = a * ε * (j : K) := add_left_cancel h
    exact Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero ha hε0) h')
  exact Set.infinite_of_injective_forall_mem inj mem

set_option linter.style.haveILetI false in
include R repVF sat hκ nontrivial in
/-- A nonzero leading term has a representative outside the term
closure of any finite set. -/
theorem exists_generic_rv_representative (Q : Finset K) {a : K} (ha : a ≠ 0) :
    ∃ v, rv O v = rv O a ∧ v ∉ Substructure.closure L (Q : Set K) := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  classical
  obtain ⟨θ, hθ⟩ := exists_rvEq_formula R repVF
  let Names := (Q : Set K) ⊕ Unit
  have small : #Names < κ := lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite Names) hκ
  have types := SaturatedExtension.IsSat.realizesFieldTypes sat small
  let p : Names → K := Sum.elim Subtype.val (fun _ => a)
  let rvForm : (convexLanguage L).Formula (Names ⊕ Unit) :=
    θ.relabel ![Sum.inr (), Sum.inl (Sum.inr ())]
  let avoid (t : L.Term (Q : Set K)) : (convexLanguage L).Formula (Names ⊕ Unit) :=
    ∼(Term.equal (var (Sum.inr ())) ((LHom.sumInl : L →ᴸ convexLanguage L).onTerm
      (t.relabel (fun q => Sum.inl (Sum.inl q)))))
  have realize_rv (b : K) : rvForm.Realize (Sum.elim p (fun _ => b)) ↔ rv O b = rv O a := by
    rw [Formula.realize_relabel, hθ]
    rfl
  have realize_avoid (t : L.Term (Q : Set K)) (b : K) :
      (avoid t).Realize (Sum.elim p (fun _ => b)) ↔ b ≠ t.realize Subtype.val := by
    simp only [avoid, Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
      LHom.realize_onTerm, Term.realize_relabel]
    rfl
  let Δ : Set ((convexLanguage L).Formula (Names ⊕ Unit)) := insert rvForm (Set.range avoid)
  have fiber : {b : K | rv O b = rv O a}.Infinite := by
    haveI : CharZero K := inferInstance
    exact infinite_rv_fiber nontrivial ha
  let g (ψ : (convexLanguage L).Formula (Names ⊕ Unit)) : K :=
    if h : ψ ∈ Set.range avoid then (Classical.choose h).realize Subtype.val else 0
  obtain ⟨b, hb⟩ := types p Δ (by
    intro U hU
    obtain ⟨b, hb, hbS⟩ := (fiber.sdiff (U.finite_toSet.image g)).nonempty
    refine ⟨b, fun ψ hψ => ?_⟩
    rcases hU hψ with rfl | ⟨t, rfl⟩
    · exact (realize_rv b).mpr hb
    · have h : avoid t ∈ Set.range avoid := ⟨t, rfl⟩
      have spec : avoid (Classical.choose h) = avoid t := Classical.choose_spec h
      rw [← spec, realize_avoid]
      intro e
      apply hbS
      refine ⟨avoid t, hψ, ?_⟩
      simp only [g, dif_pos h]
      exact e.symm)
  refine ⟨b, (realize_rv b).mp (hb _ (mem_insert _ _)), fun mem => ?_⟩
  obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp mem
  exact (realize_avoid t b).mp (hb _ (mem_insert_of_mem _ ⟨t, rfl⟩)) ht.symm

include R repVF sat hκ nontrivial in
/-- Generic representatives for finitely many nonzero leading terms,
independent over a finite base together with a given independent set. -/
theorem exists_generic_rv_family
    (exchange : ∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D))
    {B C : Set K} (hB : B.Finite) (hC : C.Finite) (h : TermIndepOver (L := L) B C) :
    ∀ {m : ℕ} (t : Fin m → K), (∀ j, t j ≠ 0) →
      ∃ v : Fin m → K, (∀ j, rv O (v j) = rv O (t j)) ∧ Function.Injective v ∧
        (∀ j, v j ∉ C) ∧ TermIndepOver (L := L) B (C ∪ Set.range v) := by
  intro m
  induction m with
  | zero =>
    intro t _
    refine ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, ?_⟩
    rw [Set.range_eq_empty, union_empty]
    exact h
  | succ m ih =>
    intro t ht
    obtain ⟨v, hv, inj, notC, ind⟩ := ih (t ∘ Fin.castSucc) (fun j => ht _)
    have fin : (B ∪ (C ∪ Set.range v)).Finite := hB.union (hC.union (Set.finite_range v))
    obtain ⟨w, hw, out⟩ := exists_generic_rv_representative R repVF sat hκ nontrivial
      fin.toFinset (ht (Fin.last m))
    rw [Set.Finite.coe_toFinset] at out
    have sub : B ∪ (C ∪ Set.range v) ⊆ Substructure.closure L (B ∪ (C ∪ Set.range v)) :=
      Substructure.subset_closure
    let u : Fin (m + 1) → K := Fin.snoc v w
    have ulast : u (Fin.last m) = w := by simp [u]
    have ucast (i : Fin m) : u i.castSucc = v i := by simp [u]
    have urange : Set.range u = insert w (Set.range v) := by simp [u]
    refine ⟨u, fun j => ?_, ?_, fun j => ?_, ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [ucast]
        simpa using hv i
      · rw [ulast]
        simpa using hw
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · rw [ucast, ucast] at hij
        exact congrArg Fin.castSucc (inj hij)
      · rw [ucast, ulast] at hij
        exact absurd (sub (Or.inr (Or.inr ⟨i, hij⟩))) out
      · rw [ucast, ulast] at hij
        exact absurd (sub (Or.inr (Or.inr ⟨j, hij.symm⟩))) out
      · rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [ucast]
        exact notC i
      · rw [ulast]
        exact fun hc => out (sub (Or.inr (Or.inl hc)))
    · rw [urange, union_insert]
      exact ind.cons exchange (by rwa [← union_assoc] at out ⊢)

end Generic

section Boxes

variable [TopologicalSpace K] [OrderTopology K]

omit [IsStrictOrderedRing K] in
/-- A coordinate permutation of a set with interior has interior. -/
theorem interior_nonempty_of_hasInteriorProjection_self [DenselyOrdered K] [NoMinOrder K]
    [NoMaxOrder K] {d : ℕ} {X : Set (Fin d → K)} (h : HasInteriorProjection (k := d) X) :
    (interior X).Nonempty := by
  obtain ⟨p, hp⟩ := h
  have bij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective, rfl⟩
  let σ := Equiv.ofBijective p bij
  obtain ⟨a, b, hab, box⟩ := (interior_nonempty_iff_box _).mp hp
  refine (interior_nonempty_iff_box _).mpr ⟨a ∘ σ.symm, b ∘ σ.symm, fun i => hab _, fun y hy => ?_⟩
  have mem : y ∘ p ∈ coordinateProjection p '' X := box (y ∘ p) (fun i => by
    have := hy (p i)
    simp only [Function.comp_apply] at this
    have e : σ.symm (p i) = i := σ.symm_apply_apply i
    rw [e] at this
    exact this)
  obtain ⟨x, hx, ex⟩ := mem
  have : x = y := by
    funext j
    obtain ⟨i, rfl⟩ := bij.2 j
    exact congrFun ex i
  exact this ▸ hx

omit [IsStrictOrderedRing K] in
theorem projectionDimension_lt_of_interior_eq_empty [DenselyOrdered K] [NoMinOrder K]
    [NoMaxOrder K] {d : ℕ} (hd : 0 < d) {X : Set (Fin d → K)} (h : interior X = ∅) :
    projectionDimension X < d := by
  rcases X.eq_empty_or_nonempty with rfl | ne
  · have : projectionDimension (∅ : Set (Fin d → K)) = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      apply projectionDimension_le_iff.mpr
      intro m p _ hi
      obtain ⟨y, hy⟩ := hi
      have := interior_subset hy
      simp at this
    omega
  · have le : projectionDimension X ≤ d := by
      apply projectionDimension_le_iff.mpr
      intro m p hm
      have := m.isLt
      omega
    rcases lt_or_eq_of_le le with lt | eq
    · exact lt
    · have hp := hasInteriorProjection_projectionDimension ne
      rw [eq] at hp
      have := interior_nonempty_of_hasInteriorProjection_self hp
      rw [h] at this
      exact absurd this Set.not_nonempty_empty

end Boxes

section Saturation

/-- Saturation over a base realizes any family of definable sets of
assignments whose finite subfamilies have common points. -/
theorem exists_mem_all_of_saturation {A : ∀ s, Set (Z s)} {V : TCsort → Type}
    (sat : RealizesFinitelySatisfiableTypes N (WithBase A V) (BaseAssignments A V))
    {J : Type*} (S : J → Set (SortedAssignment Z V)) (hS : ∀ j, SortedDefinableOver N A (S j))
    (fin : ∀ F : Finset J, ∃ v, ∀ j ∈ F, v ∈ S j) : ∃ v, ∀ j, v ∈ S j := by
  classical
  choose φ hφ using hS
  obtain ⟨x, hxW, hx⟩ := sat (Set.range φ) (by
    intro U hU
    rw [← Set.image_univ] at hU
    obtain ⟨F, -, hF⟩ := Finset.subset_set_image_iff.mp hU
    obtain ⟨v, hv⟩ := fin F
    refine ⟨fun s => Sum.elim Subtype.val (v s), fun s c => rfl, fun ψ hψ => ?_⟩
    rw [← hF] at hψ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hψ
    exact (hφ j v).mp (hv j hj))
  refine ⟨fun s => x s ∘ Sum.inr, fun j => (hφ j _).mpr ?_⟩
  have e : (fun s => Sum.elim Subtype.val ((fun s => x s ∘ Sum.inr) s)) = x := by
    funext s i
    rcases i with c | i
    · exact (hxW s c).symm
    · rfl
  rw [e]
  exact hx _ ⟨j, rfl⟩

end Saturation

section LowerBound

variable [TopologicalSpace K] [OrderTopology K]

/-- The tuples at which a formula singles out coordinate `i` given the
others. -/
@[expose] def singlingSet {A : ∀ s, Set (Z s)} {d : ℕ} (i : Fin d)
    (ψ : SortedFormula L E (WithBase A (MixedVariables d Empty))) : Set (Fin d → K) :=
  {w | ψ.realize N (fun s => Sum.elim Subtype.val (fieldTupleAssignment w s)) ∧
    ∀ z, ψ.realize N (fun s => Sum.elim Subtype.val (fieldTupleAssignment (Function.update w i z) s)) →
      z = w i}

theorem singlingSet_definable {A : ∀ s, Set (Z s)} {d : ℕ} (i : Fin d)
    (ψ : SortedFormula L E (WithBase A (MixedVariables d Empty))) :
    SortedDefinableOver N A {u : fieldAssignment d Z | u .vf ∈ singlingSet (hO := hO) (power := power) i ψ} := by
  classical
  let base : Set (fieldAssignment d Z) :=
    {u | ψ.realize N (fun s => Sum.elim Subtype.val (u s))}
  have hbase : SortedDefinableOver N A base := ⟨ψ, fun _ => Iff.rfl⟩
  have fta (u : fieldAssignment d Z) : fieldTupleAssignment (u .vf) = u := by
    funext s j
    cases s with
    | vf => rfl
    | rv => exact j.elim
  let f (s : TCsort) : MixedVariables d Empty s → AddSortedVar (MixedVariables d Empty) .vf s :=
    match s with
    | .vf => fun j => if j = i then .inr ⟨rfl⟩ else .inl j
    | .rv => fun e => e.elim
  have hY : SortedDefinableOver N A
      {y : ∀ s, AddSortedVar (MixedVariables d Empty) .vf s → Z s |
        (fun s => y s ∘ f s) ∈ base ∧ ¬ y .vf (.inr ⟨rfl⟩) = y .vf (.inl i)} :=
    (hbase.pullback_relabel f).inter (SortedDefinableOver.coordinate_eq .vf _ _).compl
  have hP := (hY.project_one .vf).compl
  convert hbase.inter hP using 1
  ext u
  simp only [singlingSet, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_exists, not_and, not_not]
  rw [fta]
  refine and_congr_right fun _ => forall_congr' fun z => ?_
  have ev : (fun s => extendSortedAssignment u z s ∘ f s) =
      fieldTupleAssignment (Function.update (u .vf) i z) := by
    funext s j
    cases s with
    | vf =>
      by_cases h : j = i
      · subst h
        simp [f, extendSortedAssignment, fieldTupleAssignment]
      · simp [f, h, extendSortedAssignment, fieldTupleAssignment, Function.update_of_ne h]
    | rv => exact j.elim
  change (ψ.realize N _ → z = u .vf i) ↔ (_ ∈ base → _)
  rw [show (fun s => extendSortedAssignment u z s ∘ f s) ∈ base ↔
    ψ.realize N (fun s => Sum.elim Subtype.val (fieldTupleAssignment (Function.update (u .vf) i z) s))
    from by rw [← ev]; exact Iff.rfl]
  rfl

theorem interior_singlingSet_eq_empty [DenselyOrdered K] [NoMinOrder K] [NoMaxOrder K]
    {A : ∀ s, Set (Z s)} {d : ℕ} (i : Fin d)
    (ψ : SortedFormula L E (WithBase A (MixedVariables d Empty))) :
    interior (singlingSet (hO := hO) (power := power) i ψ) = ∅ := by
  classical
  by_contra ne
  obtain ⟨a, b, hab, box⟩ := (interior_nonempty_iff_box _).mp (Set.nonempty_iff_ne_empty.mpr ne)
  choose w0 hw0 using fun j => exists_between (hab j)
  obtain ⟨z, hz1, hz2⟩ := exists_between (hw0 i).1
  have in0 : w0 ∈ singlingSet (hO := hO) (power := power) i ψ := box w0 (fun j => hw0 j)
  have in1 : Function.update w0 i z ∈ singlingSet (hO := hO) (power := power) i ψ := by
    apply box
    intro j
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact ⟨hz1, hz2.trans (hw0 j).2⟩
    · simp only [Function.update_of_ne h]
      exact hw0 j
  have eq := in0.2 z in1.1
  exact (ne_of_lt hz2) eq

omit [IsStrictOrderedRing K] in
theorem interior_coordinate_eq_eq_empty [DenselyOrdered K] [NoMinOrder K] [NoMaxOrder K]
    {d : ℕ} {i j : Fin d} (hij : i ≠ j) : interior {w : Fin d → K | w i = w j} = ∅ := by
  classical
  by_contra ne
  obtain ⟨a, b, hab, box⟩ := (interior_nonempty_iff_box _).mp (Set.nonempty_iff_ne_empty.mpr ne)
  choose w0 hw0 using fun k => exists_between (hab k)
  have in0 : w0 i = w0 j := box w0 (fun k => hw0 k)
  obtain ⟨z, hz1, hz2⟩ := exists_between (hw0 i).1
  have in1 : (Function.update w0 i z) i = (Function.update w0 i z) j := by
    refine box (Function.update w0 i z) ?_
    intro k
    by_cases h : k = i
    · subst h
      simp only [Function.update_self]
      exact ⟨hz1, hz2.trans (hw0 k).2⟩
    · simp only [Function.update_of_ne h]
      exact hw0 k
  simp only [Function.update_self, Function.update_of_ne hij.symm] at in1
  exact (ne_of_lt hz2) (in1.trans in0.symm)

set_option linter.style.haveILetI false in
/-- Two definable sets without interior have a union without interior,
by Macpherson–Marker–Steinhorn, Corollary 4.4. -/
theorem interior_union_eq_empty_of_mms (mms44 : MMSFiniteUnionDimension.{z})
    {le : (convexLanguage L).Formula (Fin 2)}
    (hW : letI := convexStructure O L; HasWeaklyOMinimalTheory (convexLanguage L) (M := K) le)
    (hX : letI := convexStructure O L; HasDefinableClosureExchange (convexLanguage L) K)
    {d : ℕ} (hd : 0 < d) {X Y : Set (Fin d → K)}
    (dX : letI := convexStructure O L; (univ : Set K).Definable (convexLanguage L) X)
    (dY : letI := convexStructure O L; (univ : Set K).Definable (convexLanguage L) Y)
    (iX : interior X = ∅) (iY : interior Y = ∅) : interior (X ∪ Y) = ∅ := by
  letI := convexStructure O L
  have eq := mms44 (convexLanguage L) K le hW hX X Y dX dY
  by_contra hne
  have ne := Set.nonempty_iff_ne_empty.mpr hne
  have image : coordinateProjection (Function.Embedding.refl (Fin d)) '' (X ∪ Y) = X ∪ Y := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have full : HasInteriorProjection (k := d) (X ∪ Y) :=
    ⟨Function.Embedding.refl _, by rw [image]; exact ne⟩
  have le1 := le_projectionDimension full
  have nonempty : (X ∪ Y).Nonempty := ne.mono interior_subset
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · rw [hX0, empty_union] at hne
    exact hne iY
  rcases Y.eq_empty_or_nonempty with hY0 | hYne
  · rw [hY0, union_empty] at hne
    exact hne iX
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty nonempty,
    projectionDimensionWithBot, dimensionWithBot_of_nonempty hXne,
    projectionDimensionWithBot, dimensionWithBot_of_nonempty hYne, ← WithBot.coe_max,
    WithBot.coe_inj] at eq
  have l1 := projectionDimension_lt_of_interior_eq_empty hd iX
  have l2 := projectionDimension_lt_of_interior_eq_empty hd iY
  omega

set_option linter.style.haveILetI false in
theorem interior_biUnion_eq_empty_of_mms (mms44 : MMSFiniteUnionDimension.{z})
    {le : (convexLanguage L).Formula (Fin 2)}
    (hW : letI := convexStructure O L; HasWeaklyOMinimalTheory (convexLanguage L) (M := K) le)
    (hX : letI := convexStructure O L; HasDefinableClosureExchange (convexLanguage L) K)
    {d : ℕ} (hd : 0 < d) {J : Type*} (Fs : Finset J) (W : J → Set (Fin d → K))
    (dW : letI := convexStructure O L; ∀ j, (univ : Set K).Definable (convexLanguage L) (W j))
    (iW : ∀ j, interior (W j) = ∅) : interior (⋃ j ∈ Fs, W j) = ∅ := by
  letI := convexStructure O L
  classical
  induction Fs using Finset.induction_on with
  | empty => simp
  | insert a Fs _ ih =>
    rw [Finset.set_biUnion_insert]
    exact interior_union_eq_empty_of_mms (O := O) mms44 hW hX hd (dW a)
      (Set.definable_biUnion_finset dW Fs) (iW a) ih

set_option linter.style.haveILetI false in
/-- The lower half of the projection-rank theorem: saturation over the
parameters realizes a tuple whose coordinates on an open projection are
independent. -/
theorem vfRank_lower (mms44 : MMSFiniteUnionDimension.{z}) {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    {le : (convexLanguage L).Formula (Fin 2)}
    (hW : letI := convexStructure O L; HasWeaklyOMinimalTheory (convexLanguage L) (M := K) le)
    (hX : letI := convexStructure O L; HasDefinableClosureExchange (convexLanguage L) K)
    {n : ℕ} (A : ∀ s, Set (Z s)) (D : Set (Fin n → K))
    (hD : SortedDefinableOver N A {v : fieldAssignment n Z | v .vf ∈ D})
    (sat : RealizesFinitelySatisfiableTypes N (WithBase A (MixedVariables n Empty))
      (BaseAssignments A (MixedVariables n Empty)))
    (ne : D.Nonempty) :
    ∃ x ∈ D, ∃ C ⊆ Set.range x, vfIndependentOver (L := L) (hO := hO) (power := power) A C ∧
      C.ncard = projectionDimension D := by
  letI := convexStructure O L
  classical
  obtain ⟨e, he⟩ := hasInteriorProjection_projectionDimension ne
  generalize projectionDimension D = d at e he ⊢
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · obtain ⟨x, hx⟩ := ne
    exact ⟨x, hx, ∅, empty_subset _, fun c hc => hc.elim, by simp⟩
  let J := Unit ⊕ ({p : Fin d × Fin d // p.1 ≠ p.2} ⊕
    (Fin d × SortedFormula L E (WithBase A (MixedVariables d Empty))))
  let S : J → Set (fieldAssignment n Z) := fun
    | .inl _ => {v | v .vf ∈ D}
    | .inr (.inl p) => {v | v .vf (e p.val.1) ≠ v .vf (e p.val.2)}
    | .inr (.inr q) => {v | v .vf ∘ e ∉ singlingSet (hO := hO) (power := power) q.1 q.2}
  let restrict (s : TCsort) : MixedVariables d Empty s → MixedVariables n Empty s :=
    match s with
    | .vf => e
    | .rv => id
  have hS : ∀ j, SortedDefinableOver N A (S j) := by
    rintro (_ | p | q)
    · exact hD
    · exact (SortedDefinableOver.coordinate_eq .vf _ _).compl
    · have h := ((singlingSet_definable (hO := hO) (power := power) q.1 q.2).pullback_relabel restrict).compl
      convert h using 1
      ext v
      rfl
  let W : J → Set (Fin d → K) := fun
    | .inl _ => ∅
    | .inr (.inl p) => {w | w p.val.1 = w p.val.2}
    | .inr (.inr q) => singlingSet (hO := hO) (power := power) q.1 q.2
  have dW : ∀ j, (univ : Set K).Definable (convexLanguage L) (W j) := by
    rintro (_ | p | q)
    · exact Set.definable_empty
    · exact convexDefinable_of_sortedDefinable R repVF
        (SortedDefinableOver.coordinate_eq (M := N) (A := fun _ => (∅ : Set _))
          (Var := MixedVariables d Empty) .vf p.val.1 p.val.2)
    · exact convexDefinable_of_sortedDefinable R repVF (singlingSet_definable q.1 q.2)
  have iW : ∀ j, interior (W j) = ∅ := by
    rintro (_ | p | q)
    · simp [W]
    · exact interior_coordinate_eq_eq_empty p.property
    · exact interior_singlingSet_eq_empty q.1 q.2
  have fin : ∀ Fs : Finset J, ∃ v, ∀ j ∈ Fs, v ∈ S j := by
    intro Fs
    have empty := interior_biUnion_eq_empty_of_mms (O := O) mms44 hW hX hdpos Fs W dW iW
    have notSub : ¬ (interior (coordinateProjection e '' D) ⊆ ⋃ j ∈ Fs, W j) := by
      intro sub
      have h := interior_mono sub
      rw [interior_interior, empty] at h
      exact (Set.not_nonempty_empty) (he.mono h)
    obtain ⟨w', hw'1, hw'2⟩ := Set.not_subset.mp notSub
    obtain ⟨x, hx, rfl⟩ := interior_subset hw'1
    have notIn : ∀ j ∈ Fs, coordinateProjection e x ∉ W j := fun j hj h =>
      hw'2 (Set.mem_biUnion hj h)
    refine ⟨fieldTupleAssignment x, fun j hj => ?_⟩
    rcases j with _ | p | q
    · exact hx
    · exact fun eq => notIn _ hj eq
    · exact notIn _ hj
  obtain ⟨v, hv⟩ := exists_mem_all_of_saturation sat S hS fin
  let y := v .vf
  have yD : y ∈ D := hv (.inl ())
  have inj : Function.Injective (y ∘ e) := by
    intro i j h
    by_contra hij
    exact hv (.inr (.inl ⟨(i, j), hij⟩)) h
  refine ⟨y, yD, Set.range (y ∘ e), Set.range_comp_subset_range _ _, ?_, ?_⟩
  · rintro c ⟨i, rfl⟩ ⟨χ, hχ⟩
    let idx : K → Fin d := fun p => if h : ∃ j, y (e j) = p then Classical.choose h else i
    let P (s : TCsort) : Set (Z s) := match s with
      | .vf => A .vf ∪ (Set.range (y ∘ e) \ {(y ∘ e) i})
      | .rv => A .rv
    let g (s : TCsort) : (P s : Type z) ⊕ MixedVariables 1 Empty s →
        (A s : Type z) ⊕ MixedVariables d Empty s :=
      match s with
      | .vf => fun a => match a with
        | .inl p => if h : p.val ∈ A .vf then .inl ⟨p.val, h⟩ else .inr (idx p.val)
        | .inr _ => .inr i
      | .rv => fun a => match a with
        | .inl t => .inl t
        | .inr e => e.elim
    let ψ := χ.relabel g
    have eval (z : K) : (fun s => Sum.elim Subtype.val
        (fieldTupleAssignment (Function.update (y ∘ e) i z) s) ∘ g s) =
        fun s => Sum.elim Subtype.val (fieldTupleAssignment (fun _ : Fin 1 => z) s) := by
      funext s a
      cases s with
      | vf =>
        rcases a with p | j
        · by_cases h : p.val ∈ A .vf
          · simp only [g, dif_pos h, Function.comp_apply, Sum.elim_inl]
          · simp only [g, dif_neg h, Function.comp_apply, Sum.elim_inr, Sum.elim_inl]
            have hp : p.val ∈ Set.range (y ∘ e) \ {(y ∘ e) i} := (p.property).resolve_left h
            have ex : ∃ j, y (e j) = p.val := hp.1
            have spec : y (e (idx p.val)) = p.val := by
              simp only [idx, dif_pos ex]
              exact Classical.choose_spec ex
            have hne : idx p.val ≠ i := fun eq => hp.2 (by rw [← spec, eq]; rfl)
            change Function.update (y ∘ e) i z (idx p.val) = p.val
            rw [Function.update_of_ne hne]
            exact spec
        · simp only [g, Function.comp_apply, Sum.elim_inr]
          change Function.update (y ∘ e) i z i = z
          exact Function.update_self _ _ _
      | rv =>
        rcases a with t | j
        · rfl
        · exact j.elim
    have key (z : K) : ψ.realize N (fun s => Sum.elim Subtype.val
        (fieldTupleAssignment (Function.update (y ∘ e) i z) s)) ↔ z = (y ∘ e) i := by
      refine (SortedFormula.realize_relabel χ g _).trans ?_
      refine (iff_of_eq (congrArg (SortedFormula.realize N χ) (eval z))).trans ?_
      exact (hχ _).symm
    apply hv (.inr (.inr (i, ψ)))
    refine ⟨?_, fun z hz => (key z).mp hz⟩
    have h := (key ((y ∘ e) i)).mpr rfl
    rwa [Function.update_eq_self] at h
  · rw [Set.ncard_range_of_injective inj]
    simp

end LowerBound

section UpperBound

variable [TopologicalSpace K] [OrderTopology K]

theorem TermIndepOver.mono_base {B B' C : Set K} (h : TermIndepOver (L := L) B' C)
    (sub : B ⊆ Substructure.closure L B') : TermIndepOver (L := L) B C := by
  intro c hc mem
  apply h c hc
  refine (Substructure.closure_le.mpr ?_) mem
  refine union_subset (sub.trans (Substructure.closure_mono subset_union_left)) ?_
  exact subset_union_right.trans Substructure.subset_closure

/-- Independence for sorted definable closure, with arbitrary RV
parameters, implies independence for term closure over the field
parameters. -/
theorem termIndepOver_of_vfIndependentOver (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1) {A : ∀ s, Set (Z s)} {C : Set K}
    (indep : vfIndependentOver (L := L) (hO := hO) (power := power) A C) :
    TermIndepOver (L := L) (A .vf) C := by
  intro c hc mem
  apply indep c hc
  exact sortedDefinable_of_convexDefinable minusOne hm
    (convexDefinable_singleton_of_mem_closure (O := O) mem) _ (fun _ h => h)

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- The upper half of the projection-rank theorem. The RV parameters of
the definition are replaced by generic field representatives, after
which Macpherson–Marker–Steinhorn, Theorem 4.12 applies in the
one-sorted valued field. -/
theorem vfRank_upper (mms412 : MMSRankDimension.{z}) {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    (repRV : letI := convexStructure O L; ∀ x, R.rep .rv x = rv O x)
    {le : (convexLanguage L).Formula (Fin 2)}
    (hW : letI := convexStructure O L; HasWeaklyOMinimalTheory (convexLanguage L) (M := K) le)
    (hX : letI := convexStructure O L; HasDefinableClosureExchange (convexLanguage L) K)
    {κ : Cardinal.{z}} (sat : letI := convexStructure O L; SaturatedExtension.IsSat (L := convexLanguage L) K κ)
    (hκ : ℵ₀ ≤ κ) (nontrivial : O.valuation.IsNontrivial)
    (exchange : ∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D))
    (dclSub : letI := convexStructure O L
      ∀ (Q : Finset K) (x : K), (Q : Set K).Definable₁ (convexLanguage L) {x} →
        x ∈ Substructure.closure L (Q : Set K))
    (zero : (0 : K) ∈ Substructure.closure L (∅ : Set K))
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    {n : ℕ} (A : ∀ s, Set (Z s)) (D : Set (Fin n → K))
    (hD : SortedDefinableOver N A {v : fieldAssignment n Z | v .vf ∈ D}) :
    ∀ x ∈ D, ∀ C ⊆ Set.range x, vfIndependentOver (L := L) (hO := hO) (power := power) A C →
      C.ncard ≤ projectionDimension D := by
  letI := convexStructure O L
  classical
  intro x hx C hC indep
  have Cfin : C.Finite := (Set.finite_range x).subset hC
  by_contra hlt
  rw [not_le] at hlt
  set k := C.ncard with hk
  have kpos : 0 < k := by omega
  -- an enumeration of `C` by coordinates of `x`
  have : Finite C := Cfin.to_subtype
  let eC : C ≃ Fin k := Finite.equivFin C
  have idx (c : C) : ∃ j, x j = c.val := hC c.property
  choose jdx hjdx using idx
  let ι : Fin k → Fin n := fun i => jdx (eC.symm i)
  have xι (i : Fin k) : x (ι i) = (eC.symm i).val := hjdx _
  have xιinj : Function.Injective (x ∘ ι) := by
    intro i i' h
    apply eC.symm.injective
    apply Subtype.ext
    rw [← xι, ← xι]
    exact h
  have ιinj : Function.Injective ι := fun i i' h => xιinj (by simp only [Function.comp_apply, h])
  let ιe : Fin k ↪ Fin n := ⟨ι, ιinj⟩
  have rangeι : Set.range (x ∘ ι) = C := by
    ext c
    constructor
    · rintro ⟨i, rfl⟩
      simp only [Function.comp_apply, xι]
      exact (eC.symm i).property
    · intro hc
      refine ⟨eC ⟨c, hc⟩, ?_⟩
      simp only [Function.comp_apply, xι, Equiv.symm_apply_apply]
  have empty : interior (coordinateProjection ιe '' D) = ∅ := by
    by_contra ne
    have := le_projectionDimension ⟨ιe, Set.nonempty_iff_ne_empty.mpr ne⟩
    omega
  -- the one-sorted translation of the definition of `D`
  obtain ⟨φ, hφ⟩ := hD
  let χ := I.translate φ
  let F := χ.freeVarFinset
  let A0 : Set K := {a | ∃ b : A .vf, b.val = a ∧
    (⟨.vf, .inl b⟩ : TaggedVar (fun s => (A s : Type z) ⊕ MixedVariables n Empty s)) ∈ F}
  have A0fin : A0.Finite := by
    let g : TaggedVar (fun s => (A s : Type z) ⊕ MixedVariables n Empty s) → K := fun
      | ⟨.vf, .inl b⟩ => b.val
      | _ => 0
    refine (F.finite_toSet.image g).subset ?_
    rintro a ⟨b, rfl, hb⟩
    exact ⟨_, hb, rfl⟩
  let T1 : Set (A .rv) := {t | (⟨.rv, .inl t⟩ : TaggedVar (fun s => (A s : Type z) ⊕
    MixedVariables n Empty s)) ∈ F ∧ t.val ≠ 0}
  have T1fin : T1.Finite := by
    let g : A .rv → TaggedVar (fun s => (A s : Type z) ⊕ MixedVariables n Empty s) :=
      fun t => ⟨.rv, .inl t⟩
    have ginj : Function.Injective g := by
      intro t t' h
      simp only [g, Sigma.mk.injEq, heq_eq_eq, Sum.inl.injEq, true_and] at h
      exact h
    exact ((F.finite_toSet.preimage ginj.injOn).subset (fun t ht => ht.1))
  have : Finite T1 := T1fin.to_subtype
  let r := Nat.card T1
  let eT : T1 ≃ Fin r := Finite.equivFin T1
  choose a0 ha0 using fun t : A .rv => rv_surjective O t.val
  let tvals : Fin r → K := fun j => a0 (eT.symm j).val
  have tne (j : Fin r) : tvals j ≠ 0 := by
    intro h
    apply (eT.symm j).property.2
    rw [← ha0, show a0 (eT.symm j).val = 0 from h, map_zero]
  let base : Set K := A0 ∪ {0}
  have basefin : base.Finite := A0fin.union (Set.finite_singleton 0)
  have indC : TermIndepOver (L := L) base C := by
    refine (termIndepOver_of_vfIndependentOver minusOne hm indep).mono_base ?_
    rintro a (⟨b, rfl, -⟩ | h)
    · exact Substructure.subset_closure b.property
    · rw [mem_singleton_iff.mp h]
      exact Substructure.closure_mono (empty_subset _) zero
  obtain ⟨ρ, hρ, ρinj, ρC, indρ⟩ := exists_generic_rv_family R repVF sat hκ nontrivial exchange
    basefin Cfin indC tvals tne
  obtain ⟨c', hc', c'inj, c'C, indc'⟩ := exists_generic_rv_family R repVF sat hκ nontrivial exchange
    basefin (Cfin.union (Set.finite_range ρ)) indρ tvals tne
  let P : Set K := base ∪ Set.range ρ
  have Pfin : P.Finite := basefin.union (Set.finite_range ρ)
  -- representatives of all RV parameters
  let ρA : A .rv → K := fun t => if h : t ∈ T1 then ρ (eT ⟨t, h⟩) else a0 t
  have hρA (t : A .rv) : rv O (ρA t) = t.val := by
    by_cases h : t ∈ T1
    · simp only [ρA, dif_pos h, hρ, tvals, Equiv.symm_apply_apply, ha0]
    · simp only [ρA, dif_neg h, ha0]
  let u (z : Fin n → K) : TaggedVar (fun s => (A s : Type z) ⊕ MixedVariables n Empty s) → K := fun
    | ⟨.vf, .inl b⟩ => b.val
    | ⟨.vf, .inr j⟩ => z j
    | ⟨.rv, .inl t⟩ => ρA t
    | ⟨.rv, .inr e⟩ => e.elim
  have assign (z : Fin n → K) : R.assignment (u z) =
      fun s => Sum.elim Subtype.val (fieldTupleAssignment z s) := by
    funext s w
    rw [RealizesQuotientInterpretation.assignment_apply]
    cases s with
    | vf =>
      rcases w with b | j
      · exact repVF _
      · exact repVF _
    | rv =>
      rcases w with t | e
      · rw [repRV]
        exact hρA t
      · exact e.elim
  have Dχ (z : Fin n → K) : z ∈ D ↔ χ.Realize (u z) := by
    rw [RealizesQuotientInterpretation.realize_translate R, assign]
    exact hφ (fieldTupleAssignment z)
  -- the parameters of the translated definition lie in `P`
  have mA0 (b : A .vf) (h : (⟨.vf, .inl b⟩ : TaggedVar (fun s => (A s : Type z) ⊕
      MixedVariables n Empty s)) ∈ F) : b.val ∈ P := Or.inl (Or.inl ⟨b, rfl, h⟩)
  have m0 : (0 : K) ∈ P := Or.inl (Or.inr rfl)
  let f : F → P ⊕ Fin n := fun a =>
    match a with
    | ⟨⟨.vf, .inl b⟩, h⟩ => .inl ⟨b.val, mA0 b h⟩
    | ⟨⟨.vf, .inr j⟩, _⟩ => .inr j
    | ⟨⟨.rv, .inl t⟩, h⟩ =>
      if ht : t.val = 0 then .inl ⟨0, m0⟩ else .inl ⟨ρ (eT ⟨t, ⟨h, ht⟩⟩), Or.inr ⟨_, rfl⟩⟩
    | ⟨⟨.rv, .inr e⟩, _⟩ => e.elim
  have hf (z : Fin n → K) (a : F) : Sum.elim Subtype.val z (f a) = u z a.val := by
    rcases a with ⟨⟨s, w⟩, h⟩
    cases s with
    | vf =>
      rcases w with b | j
      · rfl
      · rfl
    | rv =>
      rcases w with t | e
      · by_cases ht : t.val = 0
        · simp only [f, dif_pos ht, Sum.elim_inl]
          have hT : t ∉ T1 := fun h' => h'.2 ht
          change 0 = ρA t
          simp only [ρA, dif_neg hT]
          have := ha0 t
          rw [ht, rv_eq_zero_iff] at this
          exact this.symm
        · simp only [f, dif_neg ht, Sum.elim_inl]
          change _ = ρA t
          simp only [ρA, dif_pos (show t ∈ T1 from ⟨h, ht⟩)]
      · exact e.elim
  have hDP : P.Definable (convexLanguage L) D := by
    refine Set.definable_iff_exists_formula_sum.mpr ⟨χ.restrictFreeVar f, ?_⟩
    ext z
    rw [Dχ, mem_ofPred_eq, Formula.Realize, Formula.Realize,
      BoundedFormula.realize_restrictFreeVar (u z) (hf z)]
  -- the product of the projection with the representative discs
  obtain ⟨θ, hθ⟩ := exists_rvEq_formula R repVF
  let Ehat : Set (Fin k ⊕ Fin r → K) :=
    ((fun w => w ∘ Sum.inl) ⁻¹' (coordinateProjection ιe '' D)) ∩
      ⋂ j, {w | rv O (w (Sum.inr j)) = rv O (ρ j)}
  have hEhat : P.Definable (convexLanguage L) Ehat := by
    refine Set.Definable.inter ((hDP.image_comp ι).preimage_comp Sum.inl) ?_
    refine Set.definable_iInter_of_finite (fun j => ?_)
    refine Set.definable_iff_exists_formula_sum.mpr
      ⟨θ.relabel ![Sum.inr (Sum.inr j), Sum.inl ⟨ρ j, Set.mem_union_right _ (Set.mem_range_self j)⟩], ?_⟩
    ext w
    simp only [mem_ofPred_eq, Formula.realize_relabel, hθ]
    rfl
  let X : Set (Fin (k + r) → K) := (fun y => y ∘ finSumFinEquiv) ⁻¹' Ehat
  have hXdef : P.Definable (convexLanguage L) X := hEhat.preimage_comp finSumFinEquiv
  have emptyX : interior X = ∅ := by
    by_contra ne
    obtain ⟨a, b, hab, box⟩ := (interior_nonempty_iff_box X).mp (Set.nonempty_iff_ne_empty.mpr ne)
    apply (Set.nonempty_iff_ne_empty.mp ?_) empty
    choose mid hmid using fun j : Fin r => exists_between (hab (finSumFinEquiv (.inr j)))
    refine (interior_nonempty_iff_box _).mpr ⟨fun i => a (finSumFinEquiv (.inl i)),
      fun i => b (finSumFinEquiv (.inl i)), fun i => hab _, fun y hy => ?_⟩
    let w : Fin (k + r) → K := fun m => Sum.elim y mid (finSumFinEquiv.symm m)
    have hw : w ∈ X := box w (fun m => by
      obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective m
      rcases q with i | j
      · simpa [w] using hy i
      · simpa [w] using hmid j)
    have e1 : (w ∘ finSumFinEquiv) ∘ Sum.inl = y := by
      funext i
      simp [w]
    have := hw.1
    simp only [mem_preimage] at this
    rw [e1] at this
    exact this
  -- the generic point
  let pt : Fin (k + r) → K := fun m => Sum.elim (x ∘ ι) c' (finSumFinEquiv.symm m)
  have ptX : pt ∈ X := by
    have e1 : pt ∘ finSumFinEquiv = Sum.elim (x ∘ ι) c' := by
      funext q
      simp [pt]
    show pt ∘ finSumFinEquiv ∈ Ehat
    rw [e1]
    refine ⟨⟨x, hx, rfl⟩, mem_iInter.mpr fun j => ?_⟩
    change rv O (c' j) = rv O (ρ j)
    rw [hc', hρ]
  let C'' : Set K := C ∪ Set.range c'
  have Csub : C'' ⊆ Set.range pt := by
    rintro c (hc | ⟨j, rfl⟩)
    · rw [← rangeι] at hc
      obtain ⟨i, rfl⟩ := hc
      exact ⟨finSumFinEquiv (.inl i), by simp [pt]⟩
    · exact ⟨finSumFinEquiv (.inr j), by simp [pt]⟩
  have disj : Disjoint (C ∪ Set.range c') (Set.range ρ) := by
    rw [Set.disjoint_left]
    rintro y (hy | ⟨j, rfl⟩) ⟨j', hj'⟩
    · exact ρC j' (hj' ▸ hy)
    · exact c'C j (Or.inr ⟨j', hj'⟩)
  have indP : TermIndepOver (L := L) P C'' := by
    apply TermIndepOver.shift _ disj
    rwa [Set.union_right_comm] at indc'
  have dclInd : DclIndependentOver (convexLanguage L) K P C'' := by
    intro c hc hdef
    have fin : (P ∪ (C'' \ {c})).Finite :=
      Pfin.union ((Cfin.union (Set.finite_range c')).subset sdiff_subset)
    have := dclSub fin.toFinset c (by rwa [Set.Finite.coe_toFinset])
    rw [Set.Finite.coe_toFinset] at this
    exact indP c hc this
  have card : C''.ncard = k + r := by
    have dj : Disjoint C (Set.range c') := by
      rw [Set.disjoint_left]
      rintro y hy ⟨j, rfl⟩
      exact c'C j (Or.inl hy)
    rw [Set.ncard_union_eq dj Cfin (Set.finite_range c'), Set.ncard_range_of_injective c'inj,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have bound := mms412 (convexLanguage L) K le hW hX κ sat P
    (lt_of_lt_of_le Pfin.lt_aleph0 hκ) X hXdef pt ptX C'' Csub dclInd
  have lt := projectionDimension_lt_of_interior_eq_empty (by omega : 0 < k + r) emptyX
  omega

end UpperBound

section Assembly

variable [TopologicalSpace K] [OrderTopology K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem zero_mem_closure_empty (F : FieldTerms L) (hF : InterpretsFieldTerms (K := K) F) :
    (0 : K) ∈ Substructure.closure L (∅ : Set K) := by
  refine Substructure.mem_closure_iff_exists_term.mpr ⟨F.zero.relabel Empty.elim, ?_⟩
  rw [Term.realize_relabel]
  have e : (Subtype.val ∘ (Empty.elim : Empty → (∅ : Set K))) = (Empty.elim : Empty → K) :=
    funext fun i => i.elim
  rw [e, hF.zero]

set_option linter.style.haveILetI false in
/-- The ordered-sort projection-rank theorem `HasVFProjectionRankBySingletons`
in a canonical sorted structure whose one-sorted valued field is
saturated and weakly o-minimal, from Corollary 4.4 and Theorem 4.12 of
Macpherson–Marker–Steinhorn. The remaining inputs are exchange for term
closure, the agreement of definable closure with term closure on finite
sets, and the representative interpretation of the two sorts. -/
theorem hasVFProjectionRankBySingletons_of_mms (mms44 : MMSFiniteUnionDimension.{z})
    (mms412 : MMSRankDimension.{z}) {I : QuotientInterpretation (convexLanguage L) L E}
    (R : letI := convexStructure O L
      RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO power))
    (repVF : letI := convexStructure O L; ∀ x, R.rep .vf x = x)
    (repRV : letI := convexStructure O L; ∀ x, R.rep .rv x = rv O x)
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {κ : Cardinal.{z}} (sat : letI := convexStructure O L; SaturatedExtension.IsSat (L := convexLanguage L) K κ)
    (hκ : ℵ₀ ≤ κ) (nontrivial : O.valuation.IsNontrivial)
    (weak : letI := convexStructure O L
      ∀ U : Set K, (univ : Set K).Definable₁ (convexLanguage L) U → FiniteConvexUnion U)
    (exchange : ∀ (D : Set K) (x y : K), y ∈ Substructure.closure L (insert x D) →
      y ∉ Substructure.closure L D → x ∈ Substructure.closure L (insert y D))
    (dclSub : letI := convexStructure O L
      ∀ (Q : Finset K) (x : K), (Q : Set K).Definable₁ (convexLanguage L) {x} →
        x ∈ Substructure.closure L (Q : Set K)) :
    HasVFProjectionRankBySingletons (L := L) (hO := hO) (power := power) := by
  letI := convexStructure O L
  have hW : HasWeaklyOMinimalTheory (convexLanguage L) (M := K) (convexOrderFormula F) :=
    hasWeaklyOMinimalTheory_of_isSat weak (convex_order_formula (O := O) F hF) sat
      (lt_of_lt_of_le Cardinal.aleph0_pos hκ)
  have hX : HasDefinableClosureExchange (convexLanguage L) K :=
    convex_dcl_exchange (O := O) exchange dclSub
  have zero := zero_mem_closure_empty F.toFieldTerms hF.toInterpretsFieldTerms
  intro n A D hD satA
  exact ⟨vfRank_upper mms412 R repVF repRV hW hX sat hκ nontrivial exchange dclSub zero
      F.minusOne hF.realize_minusOne A D hD,
    fun ne => vfRank_lower mms44 R repVF hW hX A D hD satA ne⟩

end Assembly

end GeneralizedEuler.Section5
