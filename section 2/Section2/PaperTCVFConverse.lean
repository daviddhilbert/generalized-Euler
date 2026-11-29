module

public import Section2.PaperTCVFBridge
public import Section2.ResiduePowerGraph

/-! The canonical models of Proposition 2.13 satisfy the axioms
(Ax. 1)–(Ax. 10) of Definition 2.7. Together with
`TCVFAxioms.realize_interpretedValuedTheory` this identifies, up to
isomorphism, the models of Definition 2.7 with the models of the
interpreted theory. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w c z

variable {L : Language.{u, v}} {E : Type w} [Field E] [LinearOrder E] {G : ℕ → Type c}
  {T : L.Theory} {Tconvex : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

omit [LinearOrder E] in
/-- Two named power families defined by the same formulas coincide. -/
private theorem namedFieldPowers_pow_eq {K : Type z} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [L.Structure K] (g g' : NamedFieldPowers K graph) (e : E)
    (x : PositiveField K) : g.pow e x = g'.pow e x := by
  apply Subtype.ext
  have h1 : (graph e).Realize ![(x : K), (g.pow e x : K)] :=
    (g.defines e _).mpr (totalFieldPower_positive (g.pow e) x)
  exact (((g'.defines e _).mp h1).symm.trans (totalFieldPower_positive (g'.pow e) x))

set_option linter.style.haveILetI false in
/-- The canonical expansion of a proper `T`-convex pair satisfying the model
conditions of Proposition 2.13 is a model of the axioms (Ax. 1)–(Ax. 10) of
Definition 2.7, with its own field, order, `L_T`-structure and valuation ring,
the quotient group with zero `RV₀` and its signed order. The inputs are the
named field powers (used to compare the residue powers in (Ax. 10)) and the
fact that power functions with positive exponent are increasing in models
of the power-bounded theory `T` (van den Dries, §3). -/
theorem CanonicalQEModel.tcvfAxioms_of_satisfiesTCVF
    (powers : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ pow : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (pow.pow e x : K)))
    (hmono : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      ∀ (g : NamedFieldPowers K graph) (e : E), 0 < e → StrictMono (g.pow e))
    {K : Type z} (d : CanonicalQEModel T Tconvex F graph K) (hd : d.satisfiesTCVF) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI : Field (CanonicalSort d.ring .vf) := d.field
    letI : LinearOrder (CanonicalSort d.ring .vf) := d.order
    letI : IsStrictOrderedRing (CanonicalSort d.ring .vf) := d.orderedRing
    letI : L.Structure (CanonicalSort d.ring .vf) := d.languageStructure
    letI : CommGroupWithZero (CanonicalSort d.ring .rv) :=
      (inferInstance : CommGroupWithZero (RV0 d.ring))
    letI : LinearOrder (CanonicalSort d.ring .rv) := rvLinearOrder d.ring d.convex
    TCVFAxioms T F graph d.structureOn d.ring := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  letI := rvLinearOrder d.ring d.convex
  have hO := d.convex
  have hrv (x : K) : d.structureOn.rvMap x = rv d.ring x :=
    canonicalStructure_rvMap d.ring d.convex d.rvPowers.pow x
  have pos_iff (t : RV0 d.ring) : IsPositiveRV d.ring t ↔ 0 < t :=
    isPositiveRV_iff_pos d.ring hO
  -- The valuation is monotone along the positive leading terms.
  have value_mono (x y : K) (hx : 0 < rv d.ring x) (hxy : rv d.ring x ≤ rv d.ring y) :
      d.ring.valuation x ≤ d.ring.valuation y := by
    have hx' : 0 < x := (zero_lt_rv_iff d.ring hO).mp hx
    rcases (rv_le_rv_iff d.ring hO).mp hxy with h | h
    · exact valuation_le_of_nonneg_le d.ring hO hx'.le h
    · have h' := congrArg (unsignedValue d.ring) h
      rw [unsignedValue_rv, unsignedValue_rv] at h'
      exact h'.le
  -- The named field powers are continuous, since they coincide with the
  -- continuous family supplied by `powers`.
  have hcont : ∀ e, Continuous (fun x : PositiveField K => (d.powers.pow e x : K)) := by
    obtain ⟨pw, hpw⟩ := powers K d.orderedTerms d.models
    intro e
    have heq : (fun x : PositiveField K => (d.powers.pow e x : K)) =
        (fun x : PositiveField K => (pw.pow e x : K)) :=
      funext fun x => congrArg Subtype.val (namedFieldPowers_pow_eq d.powers pw e x)
    rw [heq]
    exact hpw e
  have hResTerms := d.residueOrderedTerms hd
  let ι : Residue d.ring ↪ RV0 d.ring := ⟨residueRV d.ring, residueRV_injective d.ring⟩
  -- (Ax. 6)
  have unitIff (t : RV0 d.ring) :
      unsignedValue d.ring t = 1 ↔ t ∈ Set.range ι ∧ t ≠ 0 := by
    change unsignedValue d.ring t = 1 ↔ t ∈ Set.range (residueRV d.ring) ∧ t ≠ 0
    rw [range_residueRV]
    constructor
    · intro ht
      refine ⟨Or.inr ht, fun h0 => ?_⟩
      rw [h0, map_zero] at ht
      exact zero_ne_one ht
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
  have leIff (r s : Residue d.ring) : Structure.RelMap F.le ![r, s] ↔ ι r ≤ ι s :=
    (hd.2.1 ![r, s]).trans (residueRV_strictMono d.ring hO).le_iff_le.symm
  have resOn : ∀ {n} (f : L.Functions n)
      (a : SortedArgs (CanonicalSort d.ring) (List.replicate n .rv)) (r : Fin n → Residue d.ring),
      homogeneousArgs a = ι ∘ r →
        d.structureOn.funMap (.residue f) a = ι (Structure.funMap f r) := by
    intro n f a r har
    change extendResidueOperation d.ring (Structure.funMap f) (homogeneousArgs a) =
      residueRV d.ring (Structure.funMap f r)
    rw [har]
    exact extendResidueOperation_on_residue d.ring _ r
  have resOff : ∀ {n} (f : L.Functions n)
      (a : SortedArgs (CanonicalSort d.ring) (List.replicate n .rv)),
      (∃ i, homogeneousArgs a i ∉ Set.range ι) → d.structureOn.funMap (.residue f) a = 0 := by
    intro n f a hex
    change extendResidueOperation d.ring (Structure.funMap f) (homogeneousArgs a) = 0
    exact extendResidueOperation_off_residue d.ring _ hex
  -- (Ax. 10), last clause: on `K^+` the RV power is the residue power.
  have powRes (e : E) (r s : Residue d.ring) (hr : 0 < ι r) (hrs : (graph e).Realize ![r, s]) :
      d.rvPowers.pow e (ι r) = ι s := by
    change (0 : RV0 d.ring) < residueRV d.ring r at hr
    obtain ⟨q, -⟩ := powers (Residue d.ring) hResTerms hd.1.residueModel
    have key := namedRVPower_residue_eq d.ring hO d.orderedTerms d.powers d.rvPowers hcont
      hd.1.matching q hResTerms e r
    have hs : totalFieldPower (q.pow e) r = s := (q.defines e ![r, s]).mp hrs
    have hmem : d.rvPowers.pow e (residueRV d.ring r) ∈ Set.range (residueRV d.ring) := by
      obtain ⟨x, hx⟩ := (pos_iff _).mpr hr
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [residueRV_zero] at hr
        exact lt_irrefl _ hr
      have hv : d.ring.valuation (x : K) = 1 := by
        rw [← unsignedValue_rv, hx]
        exact unsignedValue_residueRV_of_ne_zero d.ring hr0
      rw [← hx, d.rvPowers.agrees e x, range_residueRV]
      exact Or.inr (by rw [unsignedValue_rv]; exact d.rvPowers.units e x hv)
    change d.rvPowers.pow e (residueRV d.ring r) = residueRV d.ring s
    rw [← hs, ← key, residueRV_rvResidue_of_mem_range d.ring hmem]
  exact
    { funMap_vf := fun f a => rfl
      relMap_vf := fun r a => Iff.rfl
      funMap_rvZero := fun a => rfl
      funMap_rvOne := fun a => rfl
      funMap_rvMul := fun s t => rfl
      funMap_rvInv := fun t => rfl
      relMap_rvLE := fun s t => Iff.rfl
      orderedTerms := d.orderedTerms
      fieldModel := d.models
      rv_mul := by
        intro x y
        simp only [hrv]
        exact map_mul (rv d.ring) x y
      rv_eq_zero := by
        intro x
        rw [hrv]
        exact rv_eq_zero_iff d.ring
      rv_surjective := by
        intro t
        obtain ⟨x, hx⟩ := rv_surjective d.ring t
        exact ⟨x, (hrv x).trans hx⟩
      rv_lt := by
        intro s t
        simp only [hrv]
        exact rv_lt_iff_all_representatives d.ring hO
      unit_one := map_one (unsignedValue d.ring)
      unit_mul := by
        intro s t hs ht
        change unsignedValue d.ring s = 1 at hs
        change unsignedValue d.ring t = 1 at ht
        change unsignedValue d.ring (s * t) = 1
        rw [map_mul, hs, ht, one_mul]
      unit_inv := by
        intro t ht
        change unsignedValue d.ring t = 1 at ht
        exact (map_inv₀ (unsignedValue d.ring) t).trans (by rw [ht, inv_one])
      not_unit_zero := by
        change ¬unsignedValue d.ring 0 = 1
        rw [map_zero]
        exact zero_ne_one
      unit_nontrivial := by
        refine ⟨rv d.ring (-1), ?_, ?_⟩
        · change unsignedValue d.ring (rv d.ring (-1)) = 1
          rw [unsignedValue_rv, Valuation.map_neg, map_one]
        · have h1 : rv d.ring (-1) < 0 := (rv_lt_zero_iff d.ring hO).mpr (by norm_num)
          have h2 : (0 : RV0 d.ring) < rv d.ring 1 := (zero_lt_rv_iff d.ring hO).mpr one_pos
          rw [map_one] at h2
          exact (h1.trans h2).ne
      unit_convex := by
        intro s t u hs hst htu hsu huu
        change unsignedValue d.ring s = 1 at hsu
        change unsignedValue d.ring u = 1 at huu
        change unsignedValue d.ring t = 1
        obtain ⟨x, rfl⟩ := rv_surjective d.ring s
        obtain ⟨y, rfl⟩ := rv_surjective d.ring t
        obtain ⟨z, rfl⟩ := rv_surjective d.ring u
        rw [unsignedValue_rv] at hsu huu ⊢
        have hy : 0 < rv d.ring y := lt_of_lt_of_le hs hst
        exact le_antisymm (huu ▸ value_mono y z hy htu) (hsu ▸ value_mono x y hs hst)
      mem_ring := by
        intro x
        simp only [hrv]
        change x ∈ d.ring ↔ ∃ y : K, unsignedValue d.ring (rv d.ring y) = 1 ∧
          rv d.ring |x| ≤ rv d.ring |y|
        constructor
        · intro hx
          rcases (mem_valuationRing_iff_rvOrder d.ring hO x).mp hx with h | h
          · refine ⟨1, by rw [map_one, map_one], ?_⟩
            rw [rvAbs_rv] at h
            rwa [abs_one, map_one]
          · exact ⟨x, h, le_rfl⟩
        · rintro ⟨y, hy, hle⟩
          rw [unsignedValue_rv] at hy
          apply (d.ring.valuation_le_one_iff x).mp
          rw [← hy, ← valuation_abs d.ring x, ← valuation_abs d.ring y]
          rcases (rv_le_rv_iff d.ring hO).mp hle with h | h
          · exact valuation_le_of_nonneg_le d.ring hO (abs_nonneg x) h
          · have h' := congrArg (unsignedValue d.ring) h
            rw [unsignedValue_rv, unsignedValue_rv] at h'
            exact h'.le
      nontrivial := hd.1.nontrivial
      tConvex := hd.1.tConvex
      residueSort := ⟨d.residueStructure, ι, residueRV_zero d.ring, unitIff,
        fun x hx => (residueRV_residue_of_ne_zero d.ring x hx).trans (hrv x).symm,
        hd.1.residueModel, hResTerms,
        leIff, resOn, resOff, hd.1.matching, powRes⟩
      power_pos := by
        intro e x y hx hxy
        have hy : (d.powers.pow e ⟨x, hx⟩ : K) = y :=
          (totalFieldPower_positive (d.powers.pow e) ⟨x, hx⟩).symm.trans
            ((d.powers.defines e ![x, y]).mp hxy)
        rw [hrv, hrv]
        change d.rvPowers.pow e (rv d.ring x) = rv d.ring y
        rw [← hy]
        exact d.rvPowers.agrees e ⟨x, hx⟩
      power_nonpos := fun e t ht =>
        d.rvPowers.offPositive e t (fun hp => (not_lt.mpr ht) ((pos_iff t).mp hp))
      power_pos_of_pos := fun e t ht =>
        (pos_iff _).mp (leadingTermPower_pos d.ring (d.rvPowers.agrees e) ((pos_iff t).mpr ht))
      power_zero := fun t ht =>
        (leadingTermPower_scalarLaws d.ring d.rvPowers.agrees d.powers.zero d.powers.one
          d.powers.add d.powers.mul ((pos_iff t).mpr ht)).1
      power_one := fun t ht =>
        (leadingTermPower_scalarLaws d.ring d.rvPowers.agrees d.powers.zero d.powers.one
          d.powers.add d.powers.mul ((pos_iff t).mpr ht)).2.1
      power_mul := fun e s t hs ht =>
        leadingTermPower_mul d.ring (d.rvPowers.agrees e) ((pos_iff s).mpr hs) ((pos_iff t).mpr ht)
      power_add := fun e e' t ht =>
        (leadingTermPower_scalarLaws d.ring d.rvPowers.agrees d.powers.zero d.powers.one
          d.powers.add d.powers.mul ((pos_iff t).mpr ht)).2.2.1 e e'
      power_comp := fun e e' t ht =>
        (leadingTermPower_scalarLaws d.ring d.rvPowers.agrees d.powers.zero d.powers.one
          d.powers.add d.powers.mul ((pos_iff t).mpr ht)).2.2.2 e e'
      power_strictMono := by
        intro e he s hs t ht hst
        exact leadingTermPower_positive_exponent d.ring hO d.powers.pow d.rvPowers.pow
          d.rvPowers.agrees d.powers.one d.powers.mul
          (fun e he => hmono K d.orderedTerms d.models d.powers e he) he
          ((pos_iff s).mpr hs) ((pos_iff t).mpr ht) hst }

set_option linter.style.haveILetI false in
/-- The converse of `TCVFAxioms.realize_interpretedValuedTheory` up to
isomorphism: every model of the interpreted theory is isomorphic to a
canonical model that satisfies the axioms (Ax. 1)–(Ax. 10) of
Definition 2.7. -/
theorem exists_tcvfAxioms_model_of_interpretedValuedTheory
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (hPair : ∀ (K : Type z) (V : (convexLanguage L).Structure K),
      letI := V
      K ⊨ Tconvex → Nonempty (ProperTConvexPair T F K V))
    (hResidue : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (hPowers : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (hmono : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      ∀ (g : NamedFieldPowers K graph) (e : E), 0 < e → StrictMono (g.pow e))
    {X : TCsort → Type z} (M : SortedStructure L E X)
    (hM : ∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex,
      φ.realize M) :
    ∃ d : CanonicalQEModel T Tconvex F graph (X .vf), d.satisfiesTCVF ∧
      Nonempty (SortedIsomorphism M d.structureOn) ∧
      (letI := d.field
       letI := d.order
       letI := d.orderedRing
       letI := d.languageStructure
       letI := d.residueStructure
       letI : Field (CanonicalSort d.ring .vf) := d.field
       letI : LinearOrder (CanonicalSort d.ring .vf) := d.order
       letI : IsStrictOrderedRing (CanonicalSort d.ring .vf) := d.orderedRing
       letI : L.Structure (CanonicalSort d.ring .vf) := d.languageStructure
       letI : CommGroupWithZero (CanonicalSort d.ring .rv) :=
         (inferInstance : CommGroupWithZero (RV0 d.ring))
       letI : LinearOrder (CanonicalSort d.ring .rv) := rvLinearOrder d.ring d.convex
       TCVFAxioms T F graph d.structureOn d.ring) := by
  obtain ⟨d, hd, hiso⟩ :=
    exists_canonical_model_of_interpretedValuedTheory presentation hPair hResidue hPowers M hM
  exact ⟨d, hd, hiso, d.tcvfAxioms_of_satisfiesTCVF hPowers hmono hd⟩

end GeneralizedEuler.Section2
