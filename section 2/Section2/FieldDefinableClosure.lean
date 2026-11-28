module

public import Section2.ConvexLanguage
public import Mathlib.ModelTheory.Substructures
public import Mathlib.ModelTheory.Definability
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! Definable field closure in a universal theory with quantifier
elimination, and the rank-one residue generation argument. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v

variable {L : Language.{u, v}} {K : Type*} [L.Structure K]

/-- Ordinary definable-closure exchange in a model of an o-minimal
theory, as stated in van den Dries and Lewenberg, §3.2. -/
@[expose] def HasDefinableClosureExchange (L : Language.{u,v}) (K : Type*) [L.Structure K] : Prop :=
  ∀ (A : Set K) (r q : K), ¬ A.Definable₁ L {q} →
    (insert r A).Definable₁ L {q} → (insert q A).Definable₁ L {r}

/-- In a universal theory with QE, a point uniquely defined over a
nonempty parameter tuple is the value of a term over that tuple. -/
theorem exists_term_of_uniquely_definable {T : L.Theory} [T.IsUniversal] [K ⊨ T] [Nonempty K]
    (hQE : EliminatesQuantifiers T) {V : Type*} [Nonempty V] (p : V → K)
    (a : K) (φ : L.Formula (V ⊕ Unit))
    (hφ : ∀ x : K, φ.Realize (Sum.elim p (fun _ => x)) ↔ x = a) :
    ∃ t : L.Term V, t.realize p = a := by
  let B := Substructure.closure L (Set.range p)
  let g (i : V) : B := ⟨p i, Substructure.subset_closure (Set.mem_range_self i)⟩
  let : Nonempty B := (inferInstance : Nonempty V).map g
  let e : B ↪ₑ[L] K := elementaryEmbeddingOfQE hQE B.subtype
  let ψ := φ.iExs Unit
  have he (i : V) : e (g i) = p i := rfl
  have hK : ψ.Realize (e ∘ g) := by
    rw [show e ∘ g = p from funext he, Formula.realize_iExs]
    exact ⟨fun _ => a, (hφ a).mpr rfl⟩
  obtain ⟨b, hb⟩ := Formula.realize_iExs.mp ((e.map_formula ψ g).mp hK)
  have h := (e.map_formula φ (Sum.elim g b)).mpr hb
  have heq : e ∘ Sum.elim g b = Sum.elim p (fun _ => e (b ())) := by
    funext i
    cases i with
    | inl i => exact he i
    | inr i => cases i; rfl
  rw [heq, hφ] at h
  have hmem : a ∈ (B : Set K) := h ▸ (b ()).property
  change a ∈ (Substructure.closure L (Set.range p) : Set K) at hmem
  rw [Substructure.coe_closure_eq_range_term_realize] at hmem
  obtain ⟨t, ht⟩ := hmem
  let pick (i : Set.range p) : V := i.property.choose
  have hp : p ∘ pick = Subtype.val := funext (fun i => i.property.choose_spec)
  exact ⟨t.relabel pick, by rw [Term.realize_relabel, hp]; exact ht⟩

/-- In a universal theory with QE, term closure of a nonempty parameter set
is the usual definable closure, expressed as definability of singletons. -/
theorem mem_termClosure_iff_definable_singleton
    {T : L.Theory} [T.IsUniversal] [K ⊨ T] [Nonempty K]
    (hQE : EliminatesQuantifiers T) (A : Set K) [Nonempty A] (a : K) :
    a ∈ Substructure.closure L A ↔ A.Definable₁ L {a} := by
  change a ∈ (Substructure.closure L A : Set K) ↔ A.Definable₁ L {a}
  rw [Substructure.coe_closure_eq_range_term_realize, Set.Definable₁,
    Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(Term.var (Sum.inr 0)).equal (t.relabel Sum.inl), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_equal,
      Term.realize_var, Sum.elim_inr, Term.realize_relabel]
    rw [show Sum.elim Subtype.val x ∘ Sum.inl = Subtype.val from rfl, ht]
  · rintro ⟨φ, hφ⟩
    let f : A ⊕ Fin 1 → A ⊕ Unit := Sum.map id (fun _ => ())
    refine exists_term_of_uniquely_definable hQE Subtype.val a (φ.relabel f) ?_
    intro x
    rw [Formula.realize_relabel, show Sum.elim Subtype.val (fun _ => x) ∘ f =
        Sum.elim Subtype.val (fun _ => x) from funext (fun i => by cases i <;> rfl)]
    exact (Set.ext_iff.mp hφ (fun _ => x)).symm

/-- Transfer ordinary definable-closure exchange to term closure over
a language substructure. -/
theorem termClosure_exchange_of_definableClosure_exchange
    {T : L.Theory} [T.IsUniversal] [K ⊨ T] [Nonempty K]
    (hQE : EliminatesQuantifiers T)
    (exchange : ∀ (A : Set K) (r q : K), ¬ A.Definable₁ L {q} →
      (insert r A).Definable₁ L {q} → (insert q A).Definable₁ L {r})
    (D : L.Substructure K) [Nonempty D] (r q : K) (fresh : q ∉ D)
    (hq : q ∈ Substructure.closure L (insert r (D : Set K))) :
    r ∈ Substructure.closure L (insert q (D : Set K)) := by
  let A := (D : Set K)
  let : Nonempty (insert r A : Set K) := ⟨⟨r, Set.mem_insert _ _⟩⟩
  let : Nonempty (insert q A : Set K) := ⟨⟨q, Set.mem_insert _ _⟩⟩
  apply (mem_termClosure_iff_definable_singleton hQE (insert q A) r).mpr
  apply exchange A r q _ ((mem_termClosure_iff_definable_singleton hQE (insert r A) q).mp hq)
  intro h
  apply fresh
  simpa only [A, Substructure.closure_eq] using
    (mem_termClosure_iff_definable_singleton hQE A q).mpr h

/-- Exchange with arbitrary parameters follows by first taking the
closure of the old parameters. A closed term makes that closure nonempty. -/
theorem termClosure_exchange
    {T : L.Theory} [T.IsUniversal] [K ⊨ T] [Nonempty K]
    (hQE : EliminatesQuantifiers T) (constant : L.Term Empty)
    (exchange : HasDefinableClosureExchange L K)
    (A : Set K) (r q : K) (hq : q ∈ Substructure.closure L (insert r A))
    (fresh : q ∉ Substructure.closure L A) : r ∈ Substructure.closure L (insert q A) := by
  let D := Substructure.closure L A
  let : Nonempty D := ⟨⟨constant.realize Empty.elim,
    constant.realize_mem (S := D) Empty.elim (fun i => i.elim)⟩⟩
  have equal (x : K) : Substructure.closure L (insert x (D : Set K)) =
      Substructure.closure L (insert x A) := by
    rw [Substructure.closure_insert, Substructure.closure_eq, Substructure.closure_insert]
  rw [← equal q]
  exact termClosure_exchange_of_definableClosure_exchange hQE exchange D r q fresh ((equal r).symm ▸ hq)

/-- A nonloop generates a rank-at-most-one extension over the base. -/
theorem matroid_closure_singleton_of_rank_le_one (B : Matroid K) (hrank : B.eRk B.E ≤ 1)
    {a : K} (ha : B.IsNonloop a) : B.closure {a} = B.E := by
  have hsub : {a} ⊆ B.E := Set.singleton_subset_iff.mpr ha.mem_ground
  have hRankFinite := B.isRkFinite_of_finite (Set.finite_singleton a)
  have h := hRankFinite.closure_eq_closure_of_subset_of_eRk_ge_eRk hsub (ha.eRk_eq.symm ▸ hrank)
  simpa only [B.closure_ground] using h

/-- Relative rank at most one and a genuinely new residue give term
generation over the old residue parameters and that residue. -/
theorem exists_residue_term_of_relative_rank_le_one
    {T : L.Theory} [T.IsUniversal] [K ⊨ T] [Nonempty K] (hQE : EliminatesQuantifiers T)
    (old : Set K) (a : K) (B : Matroid K) (hFull : B.E = Set.univ)
    (hrank : B.eRk B.E ≤ 1) (ha : B.IsNonloop a)
    (hClosure : ∀ x ∈ B.closure {a}, ∃ φ : L.Formula ((old ⊕ Unit) ⊕ Unit),
      ∀ y : K, φ.Realize (Sum.elim (Sum.elim Subtype.val (fun _ => a)) (fun _ => y)) ↔ y = x)
    (x : K) :
    ∃ t : L.Term (old ⊕ Unit), t.realize (Sum.elim Subtype.val (fun _ => a)) = x := by
  have hm : x ∈ B.closure {a} := by
    rw [matroid_closure_singleton_of_rank_le_one B hrank ha, hFull]
    exact Set.mem_univ x
  obtain ⟨φ, hφ⟩ := hClosure x hm
  exact exists_term_of_uniquely_definable hQE _ x φ hφ

end GeneralizedEuler.Section2
