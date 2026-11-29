module

public import Section5.CanonicalNamedPolydiscImages
import all Section2.RecoveredValuedField
import all Section3.DiscParameters
import all Section2.SortedFormulaSubstitution

/-! The second assertion of Lemma 3.12 over the fixed two-sorted base,
possibly with further named disc codes: an atomic open polydisc stays
atomic after naming its own codes. The codes of a definable open
polydisc are definable. A sorted formula over the codes of the polydisc
is turned into one over the old parameters by taking the running point
as the tuple of centers and quantifying a tuple of field elements whose
valuations are the radii; the defining formula of the polydisc pins
these radii down. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory}
  {terms : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)} {K : Type u}

set_option linter.style.haveILetI false in
/-- The codes of an open polydisc that is definable over a two-sorted
base and named disc codes are themselves definable: every set of field
tuples definable over the base, the old codes and the codes of the
polydisc meets the polydisc in a set definable over the base and the
old codes. -/
theorem canonical_open_polydisc_codes_eliminable (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn) {m n : ℕ} (closed : Fin m → Bool)
      (C : Fin m → DiscCode d.ring) (a : Fin n → K) (r : Fin n → d.ring.ValueGroup)
      (hr : ∀ j, r j ≠ 0),
    let A := {x : Fin n → K | ∀ j, x j ∈ openDisc d.ring (a j) (r j)}
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
      {w : fieldAssignment n (CanonicalSort d.ring) | w .vf ∈ A} →
    ∀ U : Set (Fin n → K),
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier
      (Fin.append closed (fun _ : Fin n => false))
      (Fin.append C (fun j => openDiscCode d.ring (a j) (r j) (hr j)))
      {w : fieldAssignment n (CanonicalSort d.ring) | w .vf ∈ U} →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
      {w : fieldAssignment n (CanonicalSort d.ring) | w .vf ∈ U ∩ A} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S m n closed C a r hr A defA U defU
  classical
  let O := d.ring
  let M := d.structureOn
  obtain ⟨α, hα⟩ := defA
  obtain ⟨φ, hφ⟩ := defU
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin m ⊕ MixedVariables n Empty s)
  let X := AddSortedBlock W .vf n
  let Y := AddSortedBlock X .vf n
  -- the substitution for the formula over the old and the new codes
  let rφ (s : TCsort) : (S.carrier s : Type u) ⊕ (Fin (m + n) ⊕ MixedVariables n Empty s) →
      SortedTerm L E X s
    | .inl b => .var (.inl (.inl b))
    | .inr (.inl i) => match s with
      | .vf => Fin.addCases (motive := fun _ => SortedTerm L E X .vf)
          (fun i => .var (.inl (.inr (.inl i)))) (fun j => .var (.inl (.inr (.inr j)))) i
      | .rv => Fin.addCases (motive := fun _ => SortedTerm L E X .rv)
          (fun i => .var (.inl (.inr (.inl i)))) (fun j => rvOfVF (.var (.inr ⟨j, ⟨rfl⟩⟩))) i
    | .inr (.inr j) => .var (.inl (.inr (.inr j)))
  -- the substitution for the defining formula of the polydisc, at a test tuple
  let rα (s : TCsort) : (S.carrier s : Type u) ⊕ (Fin m ⊕ MixedVariables n Empty s) →
      SortedTerm L E Y s
    | .inl b => .var (.inl (.inl (.inl b)))
    | .inr (.inl i) => .var (.inl (.inl (.inr (.inl i))))
    | .inr (.inr j) => match s, j with
      | .vf, j => .var (.inr ⟨j, ⟨rfl⟩⟩)
      | .rv, j => j.elim
  let mem (j : Fin n) : SortedFormula L E Y :=
    liftValuedFormula terms.minusOne
      (discMemberFormula terms.valued.toFieldTerms false (.var (0 : Fin 3)) (.var 1) (.var 2))
      (Sum.elim ![(.var (.inr ⟨j, ⟨rfl⟩⟩) : SortedTerm L E Y .vf),
        .var (.inl (.inl (.inr (.inr j)))), .var (.inl (.inr ⟨j, ⟨rfl⟩⟩))] Fin.elim0)
  let inPoly : SortedFormula L E Y := SortedFormula.allOf (List.ofFn mem)
  let inA : SortedFormula L E Y := substituteSortedTerms rα α
  let same : SortedFormula L E Y := (inPoly.imp inA).conjunction (inA.imp inPoly)
  let body : SortedFormula L E X := (same.allBlock .vf n).conjunction (substituteSortedTerms rφ φ)
  refine ⟨body.exBlock .vf n, fun c t rep x => ?_⟩
  let v (s : TCsort) : W s → CanonicalSort O s :=
    Sum.elim Subtype.val (Sum.elim (discAssignment O c t s) (x s))
  letI := convexStructure O L
  have hF := (d.orderedTerms.valued O).toInterpretsFieldTerms
  have structure_eq : valuedStructureOfSorted d.structureOn (recoveredRing d.structureOn terms.minusOne) =
      convexStructure d.ring L :=
    recoveredValuedStructure_canonical_eq O d.convex d.rvPowers.pow terms.minusOne
      d.orderedTerms.realize_minusOne
  -- evaluation of the pieces
  have memEval (w z : Fin n → K) (j : Fin n) :
      (mem j).realize M (appendSortedBlock (appendSortedBlock v w) z) ↔
        z j ∈ openDisc O (x .vf j) (O.valuation (w j)) := by
    dsimp only [mem]
    rw [realize_liftValuedFormula, structure_eq, Formula.boundedFormula_realize_eq_realize]
    have values : (fun i : Fin 3 => (Sum.elim ![(.var (.inr ⟨j, ⟨rfl⟩⟩) : SortedTerm L E Y .vf),
        .var (.inl (.inl (.inr (.inr j)))), .var (.inl (.inr ⟨j, ⟨rfl⟩⟩))] Fin.elim0 (.inl i)).realize M
          (appendSortedBlock (appendSortedBlock v w) z)) = ![z j, x .vf j, w j] := by
      funext i
      fin_cases i <;> rfl
    rw [values]
    exact realize_discMemberFormula O hF false _ _ _ _
  have polyEval (w z : Fin n → K) :
      inPoly.realize M (appendSortedBlock (appendSortedBlock v w) z) ↔
        ∀ j, z j ∈ openDisc O (x .vf j) (O.valuation (w j)) := by
    simp only [inPoly, SortedFormula.realize_allOf, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, memEval]
  have aEval (w z : Fin n → K) :
      inA.realize M (appendSortedBlock (appendSortedBlock v w) z) ↔ z ∈ A := by
    dsimp only [inA]
    rw [realize_substituteSortedTerms]
    refine (Iff.of_eq ?_).trans (hα c t rep (fieldTupleAssignment (X := CanonicalSort O) z)).symm
    congr 1
    funext s i
    rcases i with b | i | j
    · rfl
    · rfl
    · cases s with
      | vf => rfl
      | rv => exact j.elim
  have phiEval (w : Fin n → K) :
      (substituteSortedTerms rφ φ).realize M (appendSortedBlock v w) ↔
        φ.realize M (fun s => Sum.elim Subtype.val (Sum.elim
          (discAssignment O (Fin.append c (x .vf)) (Fin.append t (fun j => rv O (w j))) s) (x s))) := by
    rw [realize_substituteSortedTerms]
    apply Iff.of_eq
    congr 1
    funext s i
    rcases i with b | i | j
    · rfl
    · cases s with
      | vf =>
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · change _ = Fin.append c (x .vf) (Fin.castAdd n i)
          simp only [rφ, Fin.addCases_left, Fin.append_left]
          rfl
        · change _ = Fin.append c (x .vf) (Fin.natAdd m j)
          simp only [rφ, Fin.addCases_right, Fin.append_right]
          rfl
      | rv =>
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · change _ = Fin.append t (fun j => rv O (w j)) (Fin.castAdd n i)
          simp only [rφ, Fin.addCases_left, Fin.append_left]
          rfl
        · change _ = Fin.append t (fun j => rv O (w j)) (Fin.natAdd m j)
          simp only [rφ, Fin.addCases_right, Fin.append_right]
          change M.funMap .rv _ = rv O (w j)
          rw [SortedStructure.funMap_rv]
          exact canonicalStructure_rvMap (L := L) O d.convex d.rvPowers.pow _
    · rfl
  have bodyEval : (body.exBlock .vf n).realize M v ↔ ∃ w : Fin n → K,
      (∀ z : Fin n → K, (∀ j, z j ∈ openDisc O (x .vf j) (O.valuation (w j))) ↔ z ∈ A) ∧
      φ.realize M (fun s => Sum.elim Subtype.val (Sum.elim
        (discAssignment O (Fin.append c (x .vf)) (Fin.append t (fun j => rv O (w j))) s) (x s))) := by
    rw [SortedFormula.realize_exBlock]
    refine exists_congr fun w => ?_
    rw [SortedFormula.realize_conjunction, SortedFormula.realize_allBlock, phiEval]
    refine and_congr_left fun _ => forall_congr' fun z => ?_
    simp only [same, SortedFormula.realize_conjunction, SortedFormula.realize, polyEval, aEval]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  -- the new codes are represented by the running point and the radii
  have newRep (w : Fin n → K) (hw : ∀ j, openDisc O (x .vf j) (O.valuation (w j)) = openDisc O (a j) (r j)) :
      representsDiscTuple O (Fin.append closed (fun _ : Fin n => false))
        (Fin.append C (fun j => openDiscCode O (a j) (r j) (hr j)))
        (Fin.append c (x .vf)) (Fin.append t (fun j => rv O (w j))) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact rep i
    · simp only [Fin.append_right, openDiscCode_points, Bool.false_eq_true, ite_false, unsignedValue_rv]
      exact (hw j).symm
  change x .vf ∈ U ∩ A ↔ (body.exBlock .vf n).realize M v
  rw [bodyEval]
  constructor
  · rintro ⟨inU, inA'⟩
    choose w hw using fun j => O.valuation_surjective (r j)
    have discs (j : Fin n) : openDisc O (x .vf j) (O.valuation (w j)) = openDisc O (a j) (r j) := by
      rw [hw j]; exact openDisc_change_center O (inA' j)
    refine ⟨w, fun z => ?_, (hφ _ _ (newRep w discs) x).mp inU⟩
    simp only [discs]
    rfl
  · rintro ⟨w, poly, truth⟩
    have center : a ∈ A := fun j => mem_openDisc_center O (hr j) (a j)
    have positive (j : Fin n) : O.valuation (w j) ≠ 0 := by
      intro h
      have := (poly a).mpr center j
      change O.valuation (a j - x .vf j) < O.valuation (w j) at this
      rw [h] at this
      exact not_lt_zero this
    have inA' : x .vf ∈ A := (poly (x .vf)).mp (fun j => mem_openDisc_center O (positive j) _)
    have discs (j : Fin n) : openDisc O (x .vf j) (O.valuation (w j)) = openDisc O (a j) (r j) := by
      ext y
      have h := poly (Function.update (x .vf) j y)
      have others (i : Fin n) (hi : i ≠ j) :
          Function.update (x .vf) j y i ∈ openDisc O (x .vf i) (O.valuation (w i)) ∧
          Function.update (x .vf) j y i ∈ openDisc O (a i) (r i) := by
        rw [Function.update_of_ne hi]
        exact ⟨mem_openDisc_center O (positive i) _, inA' i⟩
      constructor
      · intro hy
        have hz := h.mp (fun i => by
          by_cases hi : i = j
          · subst hi; rw [Function.update_self]; exact hy
          · exact (others i hi).1)
        simpa only [Function.update_self] using hz j
      · intro hy
        have hz := h.mpr (fun i => by
          by_cases hi : i = j
          · subst hi; rw [Function.update_self]; exact hy
          · exact (others i hi).2)
        simpa only [Function.update_self] using hz j
    exact ⟨(hφ _ _ (newRep w discs) x).mpr truth, inA'⟩

set_option linter.style.haveILetI false in
/-- Lemma 3.12, second assertion, over the fixed two-sorted base `S`,
possibly together with named disc codes `C` (the setting of
`𝓡_rv^•`): an open polydisc `𝔞 ⊆ VF^n` that is atomic over `S` and `C`
remains atomic over `S`, `C` and its own codes `⌜𝔞⌝`. This holds in
every canonical model and uses no further input. -/
theorem canonical_open_polydisc_atomic_over_codes (d : CanonicalQEModel T Tv terms graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn) {m n : ℕ} (closed : Fin m → Bool)
      (C : Fin m → DiscCode d.ring) (a : Fin n → K) (r : Fin n → d.ring.ValueGroup)
      (hr : ∀ j, r j ≠ 0),
    let A := {x : Fin n → K | ∀ j, x j ∈ openDisc d.ring (a j) (r j)}
    AtomicOver {U : Set (Fin n → K) | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier closed C {w : fieldAssignment n (CanonicalSort d.ring) | w .vf ∈ U}} A →
    AtomicOver {U : Set (Fin n → K) | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier (Fin.append closed (fun _ : Fin n => false))
      (Fin.append C (fun j => openDiscCode d.ring (a j) (r j) (hr j)))
      {w : fieldAssignment n (CanonicalSort d.ring) | w .vf ∈ U}} A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro S m n closed C a r hr A atom
  refine ⟨?_, atom.2.nonempty, fun U hU x hx y hy => ?_⟩
  · exact definableWithDiscParameters_reindex (Fin.castAdd n) (fun i => Fin.append_left _ _ i)
      (fun i => Fin.append_left _ _ i) atom.1
  · have h := atom.2.uniform (U ∩ A)
      (canonical_open_polydisc_codes_eliminable d S closed C a r hr atom.1 U hU) x hx y hy
    exact ⟨fun hxU => (h.mp ⟨hxU, hx⟩).1, fun hyU => (h.mpr ⟨hyU, hy⟩).1⟩

end GeneralizedEuler.Section5
