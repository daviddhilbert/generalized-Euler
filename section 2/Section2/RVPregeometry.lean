module

public import Section2.RVResidueClosure
public import Section2.Pregeometry
public import Section2.CanonicalRecovery
public import Section2.FieldDefinableClosure

/-! Remark 2.27 on auxiliary closure, with the residue exchange theorem
applied over the residue substructure of each fixed base. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open Set FirstOrder FirstOrder.Language

variable {L : Language} {E K : Type*} [Field E] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [L.Structure K] (O : ValuationSubring K) [L.Structure (Residue O)] (hO : IsOrderConvex O)
  (P : E → RV0 O → RV0 O)

local notation "M" => canonicalStructure (L := L) O hO P

set_option linter.style.haveILetI false in
theorem rvClosure_exchange
    (S : SortedSubstructure M) (minusIn : rv O (-1) ∈ S.carrier .rv)
    (terms : OrderedFieldTerms L)
    (hTerms : letI := residueLinearOrder O hO; InterpretsOrderedFieldTerms (A := Residue O) terms)
    (g : E → PositiveField K →* PositiveField K)
    (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
    (zero : ∀ x, g 0 x = 1) (one : ∀ x, g 1 x = x)
    (add : ∀ e d x, g (e+d) x = g e x * g d x)
    (mul : ∀ e d x, g (e*d) x = g e (g d x))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (off : ∀ e t, ¬IsPositiveRV O t → P e t = 0)
    (hPowers : ∀ (D : L.Substructure (Residue O)) e r, r ∈ D → IsPositiveRV O (residueRV O r) →
      ∃ q ∈ D, P e (residueRV O r) = residueRV O q)
    (hExchange : ∀ (D : L.Substructure (Residue O)) (r q : Residue O), q ∉ D →
      q ∈ Substructure.closure L (insert r (D : Set (Residue O))) →
      r ∈ Substructure.closure L (insert q (D : Set (Residue O))))
    (closed : ∀ C : SortedSubstructure M, (∀ s, S.carrier s ⊆ C.carrier s) →
      RVDefinablyClosed M (C.carrier .rv)) :
    ∀ (R : Set (RV0 O)) (x t : RV0 O), x ∈ S.rvClosure (insert t R) → x ∉ S.rvClosure R →
      t ∈ S.rvClosure (insert x R) := by
  intro R x t hx fresh
  let B := S.adjoinRV R
  change x ∈ (S.adjoinRV (insert t R)).carrier .rv at hx
  rw [S.adjoinRV_insert R t .rv] at hx
  change x ∉ B.carrier .rv at fresh
  have ht : t ≠ 0 := by
    intro h0
    apply fresh
    have old : t ∈ B.carrier .rv := h0 ▸ B.closed .rvZero (fun i => i.elim0) (fun i => i.elim0)
    exact SortedSubstructure.adjoinRV_le (fun _ => Subset.rfl) (singleton_subset_iff.mpr old) .rv hx
  have negB := S.subset_adjoinRV R .rv minusIn
  have hdef : SortedDefinableOver M (fun s => match s with
      | .vf => ∅
      | .rv => insert x (B.carrier .rv))
      {v : ∀ s, RVVariables Unit s → CanonicalSort O s | v .rv () = t} := by
    by_cases old : ∃ u ∈ B.carrier .rv, unsignedValue O t = unsignedValue O u
    · exact definable_rv_exchange_at_old_value_of_adjoin O hO P terms hTerms B negB g agrees off
        hPowers hExchange ht fresh old hx
    · exact definable_rv_exchange_at_new_value_of_adjoin O hO P g agrees zero one add mul B units
        negB off (fun ⟨u, hu, he⟩ => old ⟨u, hu, he.symm⟩) fresh hx
  change t ∈ (S.adjoinRV (insert x R)).carrier .rv
  rw [S.adjoinRV_insert R x .rv]
  apply closed (B.adjoinRV {x}) (fun s => (S.subset_adjoinRV R s).trans (B.subset_adjoinRV {x} s))
  apply hdef.mono
  intro s
  cases s with
  | vf => exact Subset.rfl
  | rv => exact insert_subset (B.subset_adjoinRV_rv _ (mem_singleton _)) (B.subset_adjoinRV _ .rv)

section Canonical

universe u

variable {J : Language.{u,u}} {F : Type u} [Field F] {T : J.Theory} [T.IsUniversal]
  {Tv : (convexLanguage J).Theory} {terms : OrderedFieldTerms J} {graph : F → J.Formula (Fin 2)}
  {K' : Type u}

set_option linter.style.haveILetI false in
omit [Field E] in
private theorem canonical_rvClosure_pregeometry_of_closed
    (d : CanonicalQEModel T Tv terms graph K')
    (hQE : EliminatesQuantifiers T)
    (hTCVF : d.satisfiesTCVF) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (letI := residueLinearOrder d.ring d.convex;
      InterpretsOrderedFieldTerms (A := Residue d.ring) terms) →
    (letI := Preorder.topology K'; ∀ e, Continuous (fun x : PositiveField K' => (d.powers.pow e x : K'))) →
    (∀ (A : Set (Residue d.ring)) (r q : Residue d.ring), ¬ A.Definable₁ J {q} →
      (insert r A).Definable₁ J {q} → (insert q A).Definable₁ J {r}) →
    ∀ S : SortedSubstructure d.structureOn, rv d.ring (-1) ∈ S.carrier .rv →
      (∀ C : SortedSubstructure d.structureOn, (∀ s, S.carrier s ⊆ C.carrier s) →
        ∀ x, SortedDefinableOver d.structureOn C.carrier
          {v : ∀ s, RVVariables Unit s → CanonicalSort d.ring s | v .rv () = x} → x ∈ C.carrier .rv) →
      (∀ (R : Set (RV0 d.ring)) (x t : RV0 d.ring), x ∈ S.rvClosure (insert t R) → x ∉ S.rvClosure R →
        t ∈ S.rvClosure (insert x R)) ∧
      (∀ (R : Set (RV0 d.ring)) (x : RV0 d.ring), SortedDefinableOver d.structureOn (S.adjoinRV R).carrier
        {v : ∀ s, RVVariables Unit s → CanonicalSort d.ring s | v .rv () = x} → x ∈ S.rvClosure R) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro residueTerms continuousPowers residueExchange S neg closed
  letI := Preorder.topology K'
  letI : OrderTopology K' := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := Preorder.topology (Residue d.ring)
  unfold CanonicalQEModel.satisfiesTCVF at hTCVF
  letI := hTCVF.1.residueModel
  have residuePowers := rvPower_mem_residueSubstructure_of_matching d.ring hQE d.convex terms d.orderedTerms
    d.powers d.rvPowers continuousPowers hTCVF.1.matching residueTerms
  have termExchange (D : J.Substructure (Residue d.ring)) (r q : Residue d.ring) (fresh : q ∉ D)
      (hq : q ∈ Substructure.closure J (insert r (D : Set (Residue d.ring)))) :
      r ∈ Substructure.closure J (insert q (D : Set (Residue d.ring))) := by
    letI := fieldOnFieldSubstructure terms residueTerms D
    exact termClosure_exchange_of_definableClosure_exchange hQE residueExchange D r q fresh hq
  refine ⟨rvClosure_exchange d.ring d.convex d.rvPowers.pow S neg terms residueTerms
    d.powers.pow d.rvPowers.agrees d.powers.zero d.powers.one d.powers.add d.powers.mul d.rvPowers.units
    d.rvPowers.offPositive residuePowers termExchange ?_, ?_⟩
  · intro C sub x defx
    exact closed C sub x (defx.mono (fun s => by cases s; exacts [empty_subset _, Subset.rfl]))
  · intro R x defx
    exact closed (S.adjoinRV R) (S.subset_adjoinRV R) x defx

set_option linter.style.haveILetI false in
omit [Field E] in
/-- The fixed-base RV pregeometry in a canonical model. Definable
closure agrees with term closure after adding any RV parameters. The
residue step uses ordinary o-minimal definable-closure exchange, as in
van den Dries and Lewenberg, §3.2. -/
theorem CanonicalQEModel.rvClosure_pregeometry
    (d : CanonicalQEModel T Tv terms graph K')
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (hTCVF : d.satisfiesTCVF)
    (adjunction : d.hasAdjunctionInputs d)
    (Tc : SortedTheory J F)
    (qe : ∀ {W : TCsort → Type u} (φ : SortedFormula J F W), ∃ ψ, ψ.IsQF ∧
      ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ)
    (models : ∀ φ ∈ Tc, φ.realize d.structureOn) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    (∀ C : SortedSubstructure d.structureOn, C.structureOn.IsVFGenerated →
      (∃ t ∈ C.carrier .rv, t ≠ 0 ∧ unsignedValue d.ring t ≠ 1) →
      ∀ φ ∈ Tc, φ.realize C.structureOn) →
    (letI := residueLinearOrder d.ring d.convex;
      InterpretsOrderedFieldTerms (A := Residue d.ring) terms) →
    (letI := Preorder.topology K'; ∀ e, Continuous (fun x : PositiveField K' => (d.powers.pow e x : K'))) →
    (∀ (A : Set (Residue d.ring)) (r q : Residue d.ring), ¬ A.Definable₁ J {q} →
      (insert r A).Definable₁ J {q} → (insert q A).Definable₁ J {r}) →
    ∀ S : SortedSubstructure d.structureOn, rv d.ring (-1) ∈ S.carrier .rv →
      (∃ t ∈ S.carrier .rv, t ≠ 0 ∧ unsignedValue d.ring t ≠ 1) →
      (∀ (R : Set (RV0 d.ring)) (x t : RV0 d.ring), x ∈ S.rvClosure (insert t R) → x ∉ S.rvClosure R →
        t ∈ S.rvClosure (insert x R)) ∧
      (∀ (R : Set (RV0 d.ring)) (x : RV0 d.ring), SortedDefinableOver d.structureOn (S.adjoinRV R).carrier
        {v : ∀ s, RVVariables Unit s → CanonicalSort d.ring s | v .rv () = x} → x ∈ S.rvClosure R) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro proper residueTerms continuousPowers residueExchange S neg val
  apply canonical_rvClosure_pregeometry_of_closed d hQE hTCVF residueTerms continuousPowers residueExchange S neg
  intro C sub
  obtain ⟨t, ht, hn, hv⟩ := val
  exact d.rvPoint_mem_of_nontrivial_base hQE hOM adjunction Tc qe models proper C ⟨t, sub .rv ht, hn, hv⟩

set_option linter.style.haveILetI false in
omit [Field E] in
/-- The RV pregeometry in a saturated canonical model, including
trivially valued fixed bases. -/
theorem CanonicalQEModel.rvClosure_pregeometry_of_saturation
    {G : ℕ → Type u} (d : CanonicalQEModel T Tv terms graph K')
    (hOM : IsOMinimalFieldTheory.{u,u,u} T) (hQE : EliminatesQuantifiers T)
    (hTCVF : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    (adjunction : d.hasAdjunctionInputs d)
    (Tc : SortedTheory J F)
    (qe : ∀ {W : TCsort → Type u} (φ : SortedFormula J F W), ∃ ψ, ψ.IsQF ∧
      ∀ P : Tc.PointedModel W, P.realizes φ ↔ P.realizes ψ)
    (models : ∀ φ ∈ Tc, φ.realize d.structureOn) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring J
    RealizesFinitelySatisfiableFieldTypes (convexLanguage J) K' Unit →
    (∀ C : SortedSubstructure d.structureOn, C.structureOn.IsVFGenerated →
      (∃ t ∈ C.carrier .rv, t ≠ 0 ∧ unsignedValue d.ring t ≠ 1) →
      ∀ φ ∈ Tc, φ.realize C.structureOn) →
    (letI := residueLinearOrder d.ring d.convex;
      InterpretsOrderedFieldTerms (A := Residue d.ring) terms) →
    (letI := Preorder.topology K'; ∀ e, Continuous (fun x : PositiveField K' => (d.powers.pow e x : K'))) →
    (∀ (A : Set (Residue d.ring)) (r q : Residue d.ring), ¬ A.Definable₁ J {q} →
      (insert r A).Definable₁ J {q} → (insert q A).Definable₁ J {r}) →
    ∀ S : SortedSubstructure d.structureOn, rv d.ring (-1) ∈ S.carrier .rv →
      (∀ (R : Set (RV0 d.ring)) (x t : RV0 d.ring), x ∈ S.rvClosure (insert t R) → x ∉ S.rvClosure R →
        t ∈ S.rvClosure (insert x R)) ∧
      (∀ (R : Set (RV0 d.ring)) (x : RV0 d.ring), SortedDefinableOver d.structureOn (S.adjoinRV R).carrier
        {v : ∀ s, RVVariables Unit s → CanonicalSort d.ring s | v .rv () = x} → x ∈ S.rvClosure R) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring J
  intro sat proper residueTerms continuousPowers residueExchange S neg
  apply canonical_rvClosure_pregeometry_of_closed d hQE hTCVF residueTerms continuousPowers residueExchange S neg
  intro C _ x defx
  apply d.rvDefinablyClosed_of_saturation hTCVF presentation hQE hOM adjunction Tc qe models sat proper C
  apply definableOver_rv_parameters C defx
  intro φ
  obtain ⟨ψ, qf, eq⟩ := qe φ
  exact ⟨ψ, qf, fun v =>
    (eq (⟨CanonicalSort d.ring, d.structureOn, v, fun s => by cases s <;> exact ⟨0⟩, models⟩ :
      Tc.PointedModel _)).symm⟩

end Canonical

end GeneralizedEuler.Section2
