module

public import Section2.AdjunctionPowers
public import Section2.RelativeValueSubspace
public import Section2.FieldDefinableClosure
public import Section2.PrescribedLift
public import Section2.Pregeometry
public import Section2.ResidueMap
public import Mathlib.Combinatorics.Matroid.Loop

/-! Consequences of the one-generator Wilkie inequality used in the
reviewed proof of Theorem 2.16. -/

public section

namespace GeneralizedEuler.Section2

open Set FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {E : Type w} [Field E]
  {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  {graph : E → L.Formula (Fin 2)} (g : NamedFieldPowers K graph)
  (O : ValuationSubring K) (p : NamedRVPowers O g.pow)
  (A : Subfield K) (hStable : ∀ e (x : PositiveField K), (x : K) ∈ A → (g.pow e x : K) ∈ A)

set_option linter.style.haveILetI false in
/-- The one-generator form of the Wilkie inequality, from van den
Dries (1997), Corollary 5.6. The matroid is the relative residue
pregeometry over the old residue field. -/
@[expose]
def OneGeneratorWilkieInequality (M : Matroid (Residue O)) : Prop :=
  letI := unsignedValueModule O g.pow p.pow p.agrees g.zero g.one g.add g.mul p.units
  let U := oldValueSubspace O g.pow g.zero g.one g.add g.mul A hStable p.pow p.agrees p.units
  ∃ (_ : FiniteDimensional E (Additive (O.ValueGroupˣ) ⧸ U)),
    (Module.finrank E (Additive (O.ValueGroupˣ) ⧸ U) : ℕ∞) + M.eRk M.E ≤ 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem residue_rank_ge_one {M : Matroid (Residue O)} (r : Residue O) (hr : M.IsNonloop r) :
    1 ≤ M.eRk M.E := by
  rw [← hr.eRk_eq]
  exact M.eRk_mono (Set.singleton_subset_iff.mpr hr.mem_ground)

set_option linter.style.haveILetI false in
/-- A fresh leading term with old value gives a nonloop residue.
A fresh value has nonzero relative value rank. The Wilkie inequality
rules out both kinds of rank growth at once. -/
theorem wilkie_value_and_residue_alternatives
    (a : PositiveField K) (hFresh : rv O a.val ∉ rv O '' (A : Set K))
    (M : Matroid (Residue O))
    (hNonloop : ∀ r, residueRV O r ∉ rv O '' (A : Set K) → M.IsNonloop r)
    (bound : OneGeneratorWilkieInequality g O p A hStable M) :
    RelativeValueRankLEOne O g.pow g.zero g.one g.add g.mul A hStable p.pow p.agrees p.units ∧
      (O.valuation a.val ∈ O.valuation '' (A : Set K) →
        ∀ x : K, O.valuation x ∈ O.valuation '' (A : Set K)) ∧
      (O.valuation a.val ∉ O.valuation '' (A : Set K) →
        ∀ x : K, O.valuation x = 1 → rv O x ∈ rv O '' (A : Set K)) ∧
      M.eRk M.E ≤ 1 := by
  letI := unsignedValueModule O g.pow p.pow p.agrees g.zero g.one g.add g.mul p.units
  let U := oldValueSubspace O g.pow g.zero g.one g.add g.mul A hStable p.pow p.agrees p.units
  obtain ⟨hFin, hBound⟩ := bound
  let : FiniteDimensional E (_ ⧸ U) := hFin
  let n := Module.finrank E (Additive (O.ValueGroupˣ) ⧸ U)
  change (n : ℕ∞) + M.eRk M.E ≤ 1 at hBound
  have hValueRank : n ≤ 1 := by
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_one]
    exact (le_add_of_nonneg_right (show (0 : ℕ∞) ≤ M.eRk M.E from zero_le)).trans hBound
  have hResidueRank : M.eRk M.E ≤ 1 :=
    (le_add_of_nonneg_left (show (0 : ℕ∞) ≤ (n : ℕ∞) from zero_le)).trans hBound
  have lower_value_rank {z : Additive (O.ValueGroupˣ)} (hz : z ∉ U) : 1 ≤ (n : ℕ∞) := by
    have hq : U.mkQ z ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero U).mp h)
    let : Nontrivial (Additive (O.ValueGroupˣ) ⧸ U) := ⟨⟨U.mkQ z, 0, hq⟩⟩
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Module.finrank_pos (R := E))
    rw [← ENat.natCast_one]
    exact ENat.natCast_le_natCast.mpr hn
  have incompatible (hn : 1 ≤ (n : ℕ∞)) (hr : 1 ≤ M.eRk M.E) : False := by
    have h := (add_le_add hn hr).trans hBound
    norm_num at h
  refine ⟨⟨hFin, hValueRank⟩, ?_, ?_, hResidueRank⟩
  · intro hOld x
    obtain ⟨_, _, _, r, _, hr⟩ := exists_new_residue_of_old_value O hOld hFresh
    have hAtLeast := residue_rank_ge_one O r (hNonloop r hr)
    by_cases hx : x = 0
    · exact ⟨0, A.zero_mem, congrArg O.valuation hx.symm⟩
    · let b : PositiveField K := ⟨|x|, abs_pos.mpr hx⟩
      have hm : positiveFieldValue O b ∈ U :=
        Classical.byContradiction fun h => incompatible (lower_value_rank h) hAtLeast
      have h := (mem_oldValueSubspace_iff O g.pow g.zero g.one g.add g.mul
        A hStable p.pow p.agrees p.units _).mp hm
      rwa [positiveFieldValue_coe, valuation_abs] at h
  · intro hNew x hx
    have ha : positiveFieldValue O a ∉ U := by
      intro ha
      have h := (mem_oldValueSubspace_iff O g.pow g.zero g.one g.add g.mul
        A hStable p.pow p.agrees p.units _).mp ha
      rw [positiveFieldValue_coe] at h
      exact hNew h
    have hmem : rv O x ∈ Set.range (residueRV O) := by
      rw [range_residueRV]
      exact Or.inr ((unsignedValue_rv O x).trans hx)
    obtain ⟨r, hr⟩ := hmem
    rw [← hr]
    exact Classical.byContradiction fun h =>
      incompatible (lower_value_rank ha) (residue_rank_ge_one O r (hNonloop r h))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The relative residue pregeometry over the residues of the old
field. Its nonloops are the new residues. The singleton closure
records definability over the old residues and that singleton. -/
structure ResiduePregeometryData (L : Language.{u, v}) [L.Structure (Residue O)] where
  matroid : Matroid (Residue O)
  ground : matroid.E = Set.univ
  nonloop : ∀ r, residueRV O r ∉ rv O '' (A : Set K) → matroid.IsNonloop r
  closure : ∀ r x, x ∈ matroid.closure {r} →
    ∃ φ : L.Formula (({s : Residue O | residueRV O s ∈ rv O '' (A : Set K)} ⊕ Unit) ⊕ Unit),
      ∀ y : Residue O, φ.Realize (Sum.elim (Sum.elim Subtype.val (fun _ => r)) (fun _ => y)) ↔ y = x

omit [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [Field E] in
/-- Ordinary definable-closure exchange (§3.2 of van den Dries and
Lewenberg) supplies the relative residue pregeometry used in Wilkie's
inequality, once the old residues are identified with a substructure. -/
noncomputable def ResiduePregeometryData.of_definableClosure_exchange
    [L.Structure (Residue O)] {T : L.Theory} [T.IsUniversal] [Residue O ⊨ T]
    (hQE : EliminatesQuantifiers T) (D : L.Substructure (Residue O)) [Nonempty D]
    (hD : ∀ r : Residue O, r ∈ D ↔ residueRV O r ∈ rv O '' (A : Set K))
    (exchange : ∀ (B : Set (Residue O)) (r q : Residue O), ¬ B.Definable₁ L {q} →
      (insert r B).Definable₁ L {q} → (insert q B).Definable₁ L {r}) :
    ResiduePregeometryData O A L := by
  let old := (D : Set (Residue O))
  let termCl := (Substructure.closure L : Set (Residue O) → L.Substructure (Residue O))
  let cl : ClosureOperator (Set (Residue O)) :=
    { toFun := fun U => (termCl (old ∪ U) : Set (Residue O))
      monotone' := fun _ _ h => Substructure.closure_mono (union_subset_union_right old h)
      le_closure' := fun _ => subset_union_right.trans Substructure.subset_closure
      idempotent' := fun U => by
        rw [union_eq_right.mpr (subset_union_left.trans Substructure.subset_closure)]
        exact congrArg (fun S : L.Substructure (Residue O) => (S : Set (Residue O)))
          (Substructure.closure_eq (termCl (old ∪ U))) }
  have ex (U : Set (Residue O)) (a b : Residue O) :
      a ∈ cl (insert b U) → a ∉ cl U → b ∈ cl (insert a U) := by
    change a ∈ termCl (old ∪ insert b U) → a ∉ termCl (old ∪ U) → b ∈ termCl (old ∪ insert a U)
    simp only [union_insert]
    let B := old ∪ U
    let : Nonempty B := (inferInstance : Nonempty D).map (fun d => ⟨d.val, Or.inl d.property⟩)
    let : Nonempty (insert a B : Set (Residue O)) := ⟨⟨a, mem_insert _ _⟩⟩
    let : Nonempty (insert b B : Set (Residue O)) := ⟨⟨b, mem_insert _ _⟩⟩
    intro hb ha
    exact (mem_termClosure_iff_definable_singleton hQE (insert a B) b).mpr
      (exchange B b a (fun h => ha ((mem_termClosure_iff_definable_singleton hQE B a).mpr h))
        ((mem_termClosure_iff_definable_singleton hQE (insert b B) a).mp hb))
  have finite (U : Set (Residue O)) (x : Residue O) (hx : x ∈ cl U) :
      ∃ V ⊆ U, V.Finite ∧ x ∈ cl V := by
    refine Substructure.closure_induction (p := fun y => ∃ V ⊆ U, V.Finite ∧ y ∈ cl V) hx ?_ ?_
    · rintro y (hy | hy)
      · exact ⟨∅, empty_subset _, finite_empty, Substructure.subset_closure (Or.inl hy)⟩
      · exact ⟨{y}, singleton_subset_iff.mpr hy, finite_singleton y,
          Substructure.subset_closure (Or.inr (mem_singleton y))⟩
    · intro n symbol p hp
      choose V hVU hV hmem using hp
      refine ⟨⋃ i, V i, iUnion_subset hVU, finite_iUnion hV, (termCl (old ∪ ⋃ i, V i)).fun_mem symbol p ?_⟩
      intro i
      exact cl.monotone (subset_iUnion V i) (hmem i)
  let M := matroidOfExchangeClosure cl ex finite
  have ground : M.E = univ := matroidOfExchangeClosure_ground cl ex finite
  have close (U : Set (Residue O)) : M.closure U = cl U :=
    matroidOfExchangeClosure_closure cl ex finite U
  refine ⟨M, ground, ?_, ?_⟩
  · intro r fresh
    refine M.isNonloop_of_notMem_closure (X := ∅) ?_ (ground.symm ▸ mem_univ r)
    rw [close]
    change r ∉ termCl (old ∪ ∅)
    rw [union_empty]
    change r ∉ Substructure.closure L (D : Set (Residue O))
    rw [Substructure.closure_eq]
    exact fun h => fresh ((hD r).mp h)
  · intro r x hx
    rw [close] at hx
    let B := {s : Residue O | residueRV O s ∈ rv O '' (A : Set K)}
    let p : B ⊕ Unit → Residue O := Sum.elim Subtype.val (fun _ => r)
    have hp : range p = old ∪ {r} := by
      ext y
      constructor
      · rintro ⟨y | _, rfl⟩
        · exact Or.inl ((hD y).mpr y.property)
        · exact Or.inr (mem_singleton r)
      · rintro (hy | rfl)
        · exact ⟨.inl ⟨y, (hD y).mp hy⟩, rfl⟩
        · exact ⟨.inr (), rfl⟩
    change x ∈ termCl (old ∪ {r}) at hx
    rw [← hp, Substructure.mem_closure_iff_exists_term] at hx
    obtain ⟨t, ht⟩ := hx
    let pick (i : range p) : B ⊕ Unit := i.property.choose
    have hpick : p ∘ pick = Subtype.val := funext (fun i => i.property.choose_spec)
    refine ⟨(Term.var (Sum.inr ())).equal (t.relabel (Sum.inl ∘ pick)), fun y => ?_⟩
    simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr, Term.realize_relabel]
    rw [show Sum.elim p (fun _ => y) ∘ (Sum.inl ∘ pick) = Subtype.val from hpick, ht]

omit [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K] [Field E] in
/-- Build the pregeometry over the old field from its natural
residue embedding and ordinary o-minimal exchange. -/
noncomputable def ResiduePregeometryData.of_residueEmbedding
    {J : Type*} [Field J] (I : ValuationSubring J) [L.Structure (Residue I)]
    [L.Structure (Residue O)] {T : L.Theory} [T.IsUniversal] [Residue O ⊨ T]
    (hQE : EliminatesQuantifiers T) (f : J →+* K) (hf : RespectsValuationRing I O f)
    (hA : range f = (A : Set K))
    (e : Residue I ↪[L] Residue O) (he : ∀ r, e r = mapResidue I O f hf r)
    (exchange : ∀ (B : Set (Residue O)) (r q : Residue O), ¬ B.Definable₁ L {q} →
      (insert r B).Definable₁ L {q} → (insert q B).Definable₁ L {r}) :
    ResiduePregeometryData O A L := by
  let D := e.toHom.range
  let : Nonempty D := ⟨⟨e 0, ⟨0, rfl⟩⟩⟩
  apply ResiduePregeometryData.of_definableClosure_exchange O A hQE D _ exchange
  intro r
  change r ∈ range e ↔ residueRV O r ∈ rv O '' (A : Set K)
  rw [show (e : Residue I → Residue O) = mapResidue I O f hf from funext he,
    ← hA, ← range_comp]
  exact mem_range_mapResidue_iff I O f hf r

/-- The valued-group and residue conclusions for a specific
one-generator adjunction. -/
structure AdjunctionRankData [L.Structure (Residue O)] (a : PositiveField K) where
  residue : ResiduePregeometryData O A L
  valueRank : RelativeValueRankLEOne O g.pow g.zero g.one g.add g.mul A hStable p.pow p.agrees p.units
  oldValues : O.valuation a.val ∈ O.valuation '' (A : Set K) →
    ∀ x : K, O.valuation x ∈ O.valuation '' (A : Set K)
  oldResidues : O.valuation a.val ∉ O.valuation '' (A : Set K) →
    ∀ x : K, O.valuation x = 1 → rv O x ∈ rv O '' (A : Set K)
  residueRank : O.valuation a.val ∈ O.valuation '' (A : Set K) →
    residue.matroid.eRk residue.matroid.E ≤ 1

/-- Specialization of the relative inequality to the representative
adjunction. -/
theorem nonempty_adjunctionRankData_of_wilkie [L.Structure (Residue O)]
    (a : PositiveField K) (ha : rv O a.val ∉ rv O '' (A : Set K))
    (residue : ResiduePregeometryData O A L)
    (bound : OneGeneratorWilkieInequality g O p A hStable residue.matroid) :
    Nonempty (AdjunctionRankData g O p A hStable a) := by
  obtain ⟨hR, hV, hK, hD⟩ :=
    wilkie_value_and_residue_alternatives g O p A hStable a ha residue.matroid residue.nonloop bound
  exact ⟨⟨residue, hR, hV, hK, fun _ => hD⟩⟩

end GeneralizedEuler.Section2
