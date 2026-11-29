module

public import Section5.CanonicalTensorPresentation
public import Section2.ValueFormulaPullback
public import Section2.LinearCellCharts
import all Section5.CanonicalTensorPresentation
import all Section2.RVSignCharts

set_option linter.style.haveILetI false

/-! Lemma 2.29 over the canonical model and an arbitrary fixed base
containing `rv(-1)`, for an arbitrary signed value set and including the
case of a trivially valued base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe u

section Signs

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language.{u, u}}
  [L.Structure K] {E : Type u} {O : ValuationSubring K} [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (C : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power

omit [L.Structure K] [L.Structure (Residue O)] in
private theorem rvSignPattern_neg {n : ℕ} (x : Fin n → RV0 O) (i : Fin n) (hx : x i ≠ 0) :
    rvSignPattern O hO (fun j => rv O (-1) * x j) i = !rvSignPattern O hO x i := by
  letI := rvLinearOrder O hO
  obtain ⟨a, ha⟩ := rv_surjective O (x i)
  have ha0 : a ≠ 0 := fun h => hx (by rw [← ha, h, map_zero])
  have h1 : (rv O (-1) * x i < 0) ↔ ¬ (x i < 0) := by
    rw [← ha, ← map_mul, neg_one_mul, rv_lt_zero_iff O hO, rv_lt_zero_iff O hO, neg_lt_zero]
    exact ⟨fun h => not_lt.mpr h.le, fun h => lt_of_le_of_ne (not_lt.mp h) (Ne.symm ha0)⟩
  change decide (rv O (-1) * x i < 0) = !decide (x i < 0)
  by_cases hlt : x i < 0
  · have : ¬ (rv O (-1) * x i < 0) := fun h => (h1.mp h) hlt
    simp [hlt, this]
  · have : rv O (-1) * x i < 0 := h1.mpr hlt
    simp [hlt, this]

/-- The nonzero tuples whose unsigned values lie in the value set of one
sign pattern, from the definability of the signed pullback. -/
theorem definable_nonzero_value_slice {n : ℕ}
    (U : (Fin n → Bool) → Set (Fin n → Additive O.ValueGroupˣ))
    (hneg : rv O (-1) ∈ C.carrier .rv)
    (hU : SortedDefinableOver 𝓜 C.carrier
      {x : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | x .rv ∈ signIndexedValuePullback O hO U})
    (s : Fin n → Bool) :
    SortedDefinableOver 𝓜 C.carrier {x : ∀ t, RVVariables (Fin n) t → CanonicalSort O t |
      (∀ i, x .rv i ≠ 0) ∧ (fun i => RVValueSection.valueCoordinate (x .rv i)) ∈ U s} := by
  classical
  have hsigned := signedValuePullback_definable_of_signIndexed O s hO power C.carrier U hU
  let Var := AddRVCoordinates (RVVariables (Fin n)) (Fin n)
  let f : ∀ t, RVVariables (Fin n) t → Var t
    | .vf => PEmpty.elim
    | .rv => Sum.inr
  have hpull := hsigned.pullback_relabel f
  have heq (i : Fin n) : SortedDefinableOver 𝓜 C.carrier {z : ∀ t, Var t → CanonicalSort O t |
      z .rv (.inr i) = z .rv (.inl i) ∨ z .rv (.inr i) = rv O (-1) * z .rv (.inl i)} := by
    have h₁ := SortedDefinableOver.coordinate_eq (M := 𝓜) (A := C.carrier) (Var := Var) .rv (.inr i) (.inl i)
    let negOne : SortedTerm L E (fun t => (C.carrier t : Type u) ⊕ Var t) .rv := .var (.inl ⟨_, hneg⟩)
    let input : SortedTerm L E (fun t => (C.carrier t : Type u) ⊕ Var t) .rv := .var (.inr (.inl i))
    have h₂ := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := C.carrier) (Var := Var) .rv (.inr i)
      (rvMulTerm negOne input)
    convert h₁.union h₂ using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, realize_rvMulTerm]
    rfl
  have hD := SortedDefinableOver.project_rv_coordinates (I := Fin n)
    (hpull.inter (SortedDefinableOver.iInter heq))
  convert hD using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨hx, hv⟩
    let flip (i : Fin n) : Bool := decide (s i ≠ rvSignPattern O hO (x .rv) i)
    let y : Fin n → RV0 O := fun i => if flip i then rv O (-1) * x .rv i else x .rv i
    refine ⟨y, ?_, fun i => ?_⟩
    · change y ∈ signedValuePullback O s (U s)
      have hval (i : Fin n) : RVValueSection.valueCoordinate (y i) = RVValueSection.valueCoordinate (x .rv i) := by
        simp only [y]
        split
        · exact valueCoordinate_signedRVNeg O (x .rv i)
        · rfl
      refine ⟨fun i => ?_, ?_⟩
      · rw [changeRVSigns_positive_iff O s hO y i]
        by_cases hf : flip i = true
        · have hyi : y i = rv O (-1) * x .rv i := by simp only [y, hf, ite_true]
          refine ⟨by rw [hyi]; exact mul_ne_zero (fun h => by
            rw [(rv_eq_zero_iff O)] at h; exact neg_ne_zero.mpr one_ne_zero h) (hx i), ?_⟩
          have hp := rvSignPattern_neg hO (x .rv) i (hx i)
          have : rvSignPattern O hO y i = rvSignPattern O hO (fun j => rv O (-1) * x .rv j) i := by
            simp only [rvSignPattern, hyi]
          rw [this, hp]
          simp only [flip, decide_eq_true_eq] at hf
          cases h : s i <;> cases h' : rvSignPattern O hO (x .rv) i <;> simp_all
        · have hyi : y i = x .rv i := ite_eq_right_iff.mpr (fun h => absurd h hf)
          refine ⟨by rw [hyi]; exact hx i, ?_⟩
          have : rvSignPattern O hO y i = rvSignPattern O hO (x .rv) i := by
            simp only [rvSignPattern, hyi]
          rw [this]
          simpa [flip] using hf
      · have : (Additive.ofMul ∘ RVValueSection.valueCoordinate ∘ y) =
            (fun i => Additive.ofMul (RVValueSection.valueCoordinate (x .rv i))) :=
          funext fun i => congrArg Additive.ofMul (hval i)
        rw [this]
        exact hv
    · change y i = x .rv i ∨ y i = rv O (-1) * x .rv i
      simp only [y]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro ⟨y, hy, hrel⟩
    have hy' : y ∈ signedValuePullback O s (U s) := hy
    have hynz (i : Fin n) : y i ≠ 0 :=
      ((changeRVSigns_positive_iff O s hO y i).mp (hy'.1 i)).1
    have hrel' (i : Fin n) : y i = x .rv i ∨ y i = rv O (-1) * x .rv i := hrel i
    have hval (i : Fin n) : RVValueSection.valueCoordinate (y i) = RVValueSection.valueCoordinate (x .rv i) := by
      rcases hrel' i with h | h
      · rw [h]
      · rw [h]; exact valueCoordinate_signedRVNeg O (x .rv i)
    refine ⟨fun i => ?_, ?_⟩
    · intro h0
      rcases hrel' i with h | h
      · exact hynz i (h.trans h0)
      · exact hynz i (by rw [h, h0, mul_zero (M₀ := RV0 O)])
    · have : (fun i => RVValueSection.valueCoordinate (x .rv i)) = (RVValueSection.valueCoordinate ∘ y) :=
        funext fun i => (hval i).symm
      rw [this]
      exact hy'.2

end Signs

section Main

variable {K : Type u} {L : Language.{u, u}} {E : Type u} [Field E] {T : L.Theory}
  {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L} {graph : E → L.Formula (Fin 2)}

set_option maxHeartbeats 1000000 in
/-- Lemma 2.29 over the canonical model. Let `C` be a base containing
`rv(-1)` and `W` the unsigned values of its leading terms, an ordered
subspace over the field of exponents (`G = 0` is allowed). Let
`D ⊆ Γⁿ` be a signed value set whose pullback `D♯` (the signed pieces
`U s` of `signIndexedValuePullback`) is definable over `C`, and let
`dim_Γ(D) = k`. Then `D♯` is definably bijective over `C` to a finite
disjoint (tagged) union of the sets `(K⁺)^{n-k} × D'_j♯`, with
`D'_j ⊆ Γ^k` definable over `W` in the value language and with `D'_j♯`
definable over `C`. The literature inputs are quantifier elimination
(Theorem 2.16, through its standard inputs) and linear cell
decomposition in the value group. -/
theorem CanonicalQEModel.fixedBase_valueSet_decomposition [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := positiveRVModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul
    letI := unsignedValueModule d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
      d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    letI := Preorder.topology (Additive d.ring.ValueGroupˣ)
    ∀ (C : SortedSubstructure d.structureOn), rv d.ring (-1) ∈ C.carrier .rv →
      let W := fixedBaseValueSubmodule d.ring C
        (positiveValueLinearMap d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
          d.powers.one d.powers.add d.powers.mul d.rvPowers.units)
        (positiveRVToRV0_smul d.ring d.powers.pow d.rvPowers.pow d.rvPowers.agrees d.powers.zero
          d.powers.one d.powers.add d.powers.mul)
      HasLinearCellDecomposition (J := orderedValueLanguage E) W →
      ∀ {n : ℕ} (U : (Fin n → Bool) → Set (Fin n → Additive d.ring.ValueGroupˣ)),
        SortedDefinableOver d.structureOn C.carrier
          {x : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s |
            x .rv ∈ signIndexedValuePullback d.ring d.convex U} →
        ∀ k : ℕ, projectionDimensionWithBot (signedValueSet U) = k →
        ∃ (count : ℕ) (D' : Fin count → Set (Fin k → Additive d.ring.ValueGroupˣ))
          (tag : Fin count ↪ RV0 d.ring),
          (∀ j, tag j ∈ C.carrier .rv) ∧
          (∀ j, (W : Set (Additive d.ring.ValueGroupˣ)).Definable (orderedValueLanguage E) (D' j)) ∧
          (∀ j, SortedDefinableOver d.structureOn C.carrier
            {x : ∀ s, RVVariables (Fin k) s → CanonicalSort d.ring s |
              x .rv ∈ positiveValuePullback d.ring (D' j)}) ∧
          RVDefinablyEquivalent d.structureOn C.carrier (signIndexedValuePullback d.ring d.convex U)
            (taggedRVUnion (fun j => affineRVTarget d.ring (n := n - k)
              (positiveValuePullback d.ring (D' j))) tag) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := Preorder.topology (Additive O.ValueGroupˣ)
  intro C hneg W cells n U hU k hk
  classical
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder O d.convex
  letI := residue_isOrderedRing O d.convex
  letI := Preorder.topology (Residue O)
  let M := d.structureOn
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let pw := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  -- quantifier elimination over the canonical model
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  obtain ⟨_, _, _, models⟩ := d.realizes_interpretedTheory hd presentation
  have qe {Var : TCsort → Type u} (φ : SortedFormula L E Var) :
      ∃ ψ : SortedFormula L E Var, ψ.IsQF ∧ ∀ w, ψ.realize M w ↔ φ.realize M w := by
    obtain ⟨ψ, q, eq⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ, q, fun w => (eq (⟨_, M, w, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel Var)).symm⟩
  -- the split coordinates over the base
  have residueTerms := d.residueOrderedTerms hd
  obtain ⟨residuePowers, _⟩ := powers (Residue O) residueTerms hd.1.residueModel
  have defCoords := fixedBaseNativeCoordinateDefinability (S := C) v pw d.orderedTerms g P rfl
    (canonical_powers_continuous d powers) hd.1.matching residuePowers residueTerms
  obtain ⟨σ, hbase, commutes⟩ := exists_rvValueSection_preserving_base_and_powers O g.pow P.pow
    P.agrees g.zero g.one g.add g.mul P.units (positiveRVBase O C pw)
  have hrepC (γ : O.ValueGroupˣ) (hγ : Additive.ofMul γ ∈ W) : σ.representative γ ∈ C.carrier .rv :=
    hbase γ hγ
  have hvalC (t : C.carrier .rv) : Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ W :=
    valueCoordinate_mem_fixedBaseValueSubmodule O C v hv pw hneg t
  have hsec : ∀ t ∈ C.carrier .rv, σ.representative (RVValueSection.valueCoordinate t) ∈ C.carrier .rv :=
    fun t ht => hrepC _ (hvalC ⟨t, ht⟩)
  have hparams (t : C.carrier .rv) : (σ.encode t.val).1 ∈ (W : Set (Additive O.ValueGroupˣ)) ∧
      (σ.encode t.val).2 ∈ fixedBaseResidueParameters O C :=
    ⟨hvalC t, (σ.encode_mem_old_coordinates C hsec t).2⟩
  -- each signed piece is definable over `W` in the value language
  have hWs (s : Fin n → Bool) : (W : Set (Additive O.ValueGroupˣ)).Definable (orderedValueLanguage E) (U s) :=
    σ.definable_value_set_of_rv_pullback defCoords g.pow P.agrees P.offPositive P.units commutes C hparams
      (fun φ => qe φ) (U s) (definable_nonzero_value_slice d.convex P.pow C U hneg hU s)
  -- the converse transfer
  have powerPos (e : E) (t : RV0 O) (ht : IsPositiveRV O t) : IsPositiveRV O (P.pow e t) :=
    leadingTermPower_pos O (P.agrees e) ht
  have powerValue (e : E) (t : RV0 O) (ht : IsPositiveRV O t) :
      rvValue O (P.pow e t) = e • rvValue O t := by
    obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ht
    have hp : positiveRVToRV0 O (e • Additive.ofMul x).toMul = P.pow e (positiveRVToRV0 O x) :=
      pw e (Additive.ofMul x)
    rw [← hp]
    change Additive.ofMul (RVValueSection.valueCoordinate _) =
      e • Additive.ofMul (RVValueSection.valueCoordinate _)
    rw [valueCoordinate_positiveRV, valueCoordinate_positiveRV, ← hv (e • Additive.ofMul x), v.map_smul,
      hv (Additive.ofMul x)]
    rfl
  have repValue (γ : O.ValueGroupˣ) :
      Additive.ofMul (RVValueSection.valueCoordinate (σ.representative γ)) = Additive.ofMul γ := by
    congr 1
    apply Units.ext
    rw [RVValueSection.coe_valueCoordinate ((σ.representative_pos _).ne_zero O),
      σ.unsignedValue_representative]
  have reps : ∀ a ∈ (W : Set (Additive O.ValueGroupˣ)),
      ∃ t ∈ C.carrier .rv, IsPositiveRV O t ∧ rvValue O t = a :=
    fun a ha => ⟨σ.representative a.toMul, hrepC _ ha, σ.representative_pos _, repValue a.toMul⟩
  -- the affine partitions of the sign pieces
  let Q (s : Fin n → Bool) := (exists_fixedBaseAffinePartition_of_cells W cells U k hk s (hWs s)).some
  let Idx := Σ s : Fin n → Bool, Fin (Q s).count
  let enum := Fintype.equivFin Idx
  let piece (p : Idx) := reindexedAffineValueGraph ((Q p.1).coordinates p.2) ((Q p.1).domain p.2)
    ((Q p.1).coefficients p.2) ((Q p.1).translation p.2)
  have hsub (p : Idx) : piece p ⊆ U p.1 := by
    rw [(Q p.1).cover]
    exact Set.subset_iUnion (fun j => reindexedAffineValueGraph ((Q p.1).coordinates j) ((Q p.1).domain j)
      ((Q p.1).coefficients j) ((Q p.1).translation j)) p.2
  let D' (i : Fin (Fintype.card Idx)) := (Q (enum.symm i).1).domain (enum.symm i).2
  have numeral (j : ℕ) : (j : K) ∈ C.carrier .vf :=
    (mem_subfieldOfFieldSubstructure F d.orderedTerms (vfReductOfSortedSubstructure O d.convex P.pow C) _).mp
      (natCast_mem _ _)
  let tag : Fin (Fintype.card Idx) ↪ RV0 O := Fin.valEmbedding.trans (natRVEmbedding O d.convex)
  have htag (i : Fin (Fintype.card Idx)) : tag i ∈ C.carrier .rv :=
    natRVEmbedding_mem_base O d.convex P.pow C numeral i.val
  let source (i : Fin (Fintype.card Idx)) := signedValuePullback O (enum.symm i).1 (piece (enum.symm i))
  have hsrc (i : Fin (Fintype.card Idx)) :
      SortedDefinableOver M C.carrier {x : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | x .rv ∈ source i} := by
    have h₁ := signedValuePullback_definable_of_signIndexed O (enum.symm i).1 d.convex P.pow C.carrier U hU
    have h₂ := definable_nonzero_value_pullback (C := C) powerPos powerValue reps (piece (enum.symm i))
      ((Q (enum.symm i).1).pieceDefinable (enum.symm i).2)
    show SortedDefinableOver (canonicalStructure (L := L) O d.convex P.pow) C.carrier _
    convert h₁.inter h₂ using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hpos, hval⟩
      exact ⟨⟨hpos, hsub _ hval⟩,
        fun j => ((changeRVSigns_positive_iff O (enum.symm i).1 d.convex (x .rv) j).mp (hpos j)).1, hval⟩
    · rintro ⟨⟨hpos, _⟩, _, hval⟩
      exact ⟨hpos, hval⟩
  have hchart (i : Fin (Fintype.card Idx)) : RVDefinablyEquivalent M C.carrier (source i)
      (affineRVTarget O (n := n - k) (positiveValuePullback O (D' i))) := by
    refine (signedValuePullback_definablyEquivalent O (enum.symm i).1 d.convex P.pow C.carrier
      (piece (enum.symm i)) hneg (hsrc i)).trans ?_
    let s := (enum.symm i).1
    let j := (enum.symm i).2
    let u (l : Fin (n - k)) := σ.representative ((Q s).translation j l).toMul
    have hupos (l : Fin (n - k)) : IsPositiveRV O (u l) := σ.representative_pos _
    have huval (l : Fin (n - k)) :
        Additive.ofMul (RVValueSection.valueCoordinate (u l)) = (Q s).translation j l :=
      repValue _
    have hu (l : Fin (n - k)) : u l ∈ C.carrier .rv := hrepC _ ((Q s).translation_mem j l)
    have hx : positiveValuePullback O (piece (enum.symm i)) =
        affineRVSource O P.pow ((Q s).coordinates j) ((Q s).coefficients j) u
          (positiveValuePullback O ((Q s).domain j)) :=
      positiveValuePullback_reindexedAffineValueGraph O P.agrees g.zero g.one g.add g.mul P.units
        ((Q s).coordinates j) ((Q s).domain j) ((Q s).coefficients j) ((Q s).translation j) u hupos huval
    rw [hx]
    apply affineRVChart_definablyEquivalent O P.pow ((Q s).coordinates j) ((Q s).coefficients j) u _
      d.convex C.carrier hu
    · intro t ht l
      exact (positive_affine_monomial O P.agrees g.zero g.one g.add g.mul P.units ((Q s).coefficients j)
        u hupos t ht l).1
    · rw [← hx]
      exact definable_positiveValuePullback_of_value_definable powerPos powerValue reps
        (piece (enum.symm i)) ((Q s).pieceDefinable j)
  have hcover : signIndexedValuePullback O d.convex U = ⋃ i, source i := by
    rw [signIndexedValuePullback_eq_union]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      have hval := hs.2
      rw [(Q s).cover, Set.mem_iUnion] at hval
      obtain ⟨j, hj⟩ := hval
      refine ⟨enum ⟨s, j⟩, ?_⟩
      change x ∈ signedValuePullback O (enum.symm (enum ⟨s, j⟩)).1 (piece (enum.symm (enum ⟨s, j⟩)))
      rw [Equiv.symm_apply_apply]
      exact ⟨hs.1, hj⟩
    · rintro ⟨i, hi⟩
      exact ⟨(enum.symm i).1, hi.1, hsub _ hi.2⟩
  have hdisj : Pairwise (fun i j => Disjoint (source i) (source j)) := by
    intro i j hij
    have hne : enum.symm i ≠ enum.symm j := fun h => hij (enum.symm.injective h)
    change Disjoint (signedValuePullback O (enum.symm i).1 (piece (enum.symm i)))
      (signedValuePullback O (enum.symm j).1 (piece (enum.symm j)))
    generalize enum.symm i = p at hne ⊢
    generalize enum.symm j = q at hne ⊢
    obtain ⟨s, a⟩ := p
    obtain ⟨t, b⟩ := q
    by_cases hst : s = t
    · subst hst
      have hab : a ≠ b := fun h => hne (by rw [h])
      exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp ((Q s).disjoint hab) hx.2 hy.2
    · exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp (signedValuePullback_pairwise_disjoint O d.convex U hst)
          ⟨hx.1, hsub ⟨s, a⟩ hx.2⟩ ⟨hy.1, hsub ⟨t, b⟩ hy.2⟩
  refine ⟨Fintype.card Idx, D', tag, htag, fun i => (Q _).domainDefinable _,
    fun i => definable_positiveValuePullback_of_value_definable powerPos powerValue reps (D' i)
      ((Q _).domainDefinable _), ?_⟩
  rw [hcover]
  exact rvDefinablyEquivalent_tagged_union (M := M) (A := C.carrier) source
    (fun i => affineRVTarget O (n := n - k) (positiveValuePullback O (D' i))) tag htag hdisj hchart

end Main

end GeneralizedEuler.Section5
