module

public import Section3.CanonicalDerivativeFormulas
public import Section3.DefinableBoundary
public import Section3.FixedBaseRVTopology
import all Section3.DefinableBoundary
import all Section3.BoundaryGraphFormula
import all Section2.RecoveredValuedField
import all Section2.SortedStructure
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] {E : Type u} (power : E → RV0 O → RV0 O)
  {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort O s)

local notation "M₀" => canonicalStructure (L := L) O hO power

private def reductionFormula (F : OrderedFieldTerms L) {W : TCsort → Type u}
    (x : SortedTerm L E W .vf) (r : SortedTerm L E W .rv) :=
  (recoveredRingFormula F.minusOne x).conjunction
    (((residueUnit (rvOfVF x)).conjunction (.equal (rvOfVF x) r)).disjunction
      ((residueUnit (rvOfVF x)).neg.conjunction (.equal r rvZeroTerm)))

private theorem realize_reductionFormula (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {W : TCsort → Type u}
    (x : SortedTerm L E W .vf) (r : SortedTerm L E W .rv)
    (w : ∀ s, W s → CanonicalSort O s) :
    (reductionFormula F x r).realize M₀ w ↔ ∃ a : O, (a : K) = x.realize M₀ w ∧
      residueRV O (IsLocalRing.residue O a) = r.realize M₀ w := by
  classical
  let b := x.realize M₀ w
  let t := r.realize M₀ w
  have term : (rvOfVF x).realize M₀ w = rv O b := rfl
  have unit : (residueUnit (rvOfVF x)).realize M₀ w ↔ O.valuation b = 1 := by
    change unsignedValue O ((rvOfVF x).realize M₀ w) = 1 ↔ _
    rw [term,unsignedValue_rv]
  have ring : (recoveredRingFormula F.minusOne x).realize M₀ w ↔ b ∈ O := by
    rw [realize_recoveredRingFormula,recoveredRing_canonical O hO power F.minusOne hF.realize_minusOne]
    rfl
  simp only [reductionFormula,SortedFormula.realize_conjunction,SortedFormula.realize_disjunction,
    SortedFormula.realize_neg,ring,unit,SortedFormula.realize,term,realize_rvZeroTerm]
  change (b ∈ O ∧ ((O.valuation b = 1 ∧ rv O b = t) ∨ (O.valuation b ≠ 1 ∧ t = 0))) ↔ _
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨⟨b,hb⟩,rfl,?_⟩
    rw [residueRV_residue]
    exact h.elim (fun ⟨eq,he⟩ => (ite_eq_left eq).trans he) (fun ⟨ne,he⟩ => (ite_eq_right ne).trans he.symm)
  · rintro ⟨a,ha,hr⟩
    have he : (a : K) = b := ha
    have mem : b ∈ O := he ▸ a.property
    refine ⟨mem,?_⟩
    rw [residueRV_residue,he] at hr
    by_cases eq : O.valuation b = 1
    · exact Or.inl ⟨eq,(ite_eq_left eq).symm.trans hr⟩
    · exact Or.inr ⟨eq,hr.symm.trans (ite_eq_right eq)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem representative_iff {n : ℕ} (a : Fin n → K) (t : Fin n → Residue O)
    (hn : ∀ i, t i ≠ 0) :
    rv O ∘ a = residueRV O ∘ t ↔
      ∃ b : Fin n → O, Subtype.val ∘ b = a ∧ IsLocalRing.residue O ∘ b = t := by
  constructor
  · intro h
    have mem (i : Fin n) : a i ∈ O :=
      mem_ring_of_rv_mem_residue O ⟨t i,(congrFun h i).symm⟩
    refine ⟨fun i => ⟨a i,mem i⟩,rfl,funext fun i => ?_⟩
    have eq := congrArg (rvResidue O) (congrFun h i)
    simpa only [Function.comp_apply,rvResidue_rv,totalResidue_of_mem _ (mem i),rvResidue_residueRV] using eq
  · rintro ⟨b,rfl,rfl⟩
    exact funext fun i => (residueRV_residue_of_ne_zero O (b i) (hn i)).symm

/-- A named test for failure of one derivative reduction on some
representative of a nonzero residue tuple. The graph formulas and the
test of actual existence retain their original parameters. -/
theorem exists_derivative_failure_formula (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ}
    (f : (Fin n → K) → K) (g : (Fin n → Residue O) → Residue O)
    (P : (Fin n → K) → Prop)
    (G : ScalarFunctionGraphFormula L E V .vf n)
    (H : ScalarFunctionGraphFormula L E V .rv n)
    (D : ScalarDomainFormula L E V .vf n)
    (hg : ∀ b : Option (Fin n) → K,
      G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f (b ∘ some))
    (hh : ∀ b : Option (Fin n) → Residue O,
      H.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔ b none = g (b ∘ some))
    (hd : ∀ b, D.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ P b) :
    ∃ φ : SortedFormula L E (AddSortedBlock V .rv n), ∀ t : Fin n → Residue O,
      (∀ i, t i ≠ 0) → (φ.realize M₀ (appendSortedBlock v (residueRV O ∘ t)) ↔
      ∃ a : Fin n → O, IsLocalRing.residue O ∘ a = t ∧
        (¬ P (Subtype.val ∘ a) ∨
          ¬ ∃ b : O, (b : K) = f (Subtype.val ∘ a) ∧ IsLocalRing.residue O b = g t)) := by
  let A := AddSortedBlock V .rv n
  let B := AddSortedBlock A .vf n
  let C := AddSortedBlock B .vf 1
  let W := AddSortedBlock C .rv 1
  let x (i : Fin n) : B .vf := .inr ⟨i,⟨rfl⟩⟩
  let lab (i : Fin n) : A .rv := .inr ⟨i,⟨rfl⟩⟩
  let a₀ : C .vf := .inr ⟨0,⟨rfl⟩⟩
  let b₀ : W .rv := .inr ⟨0,⟨rfl⟩⟩
  let dRen (s) : V s ⊕ ScalarVariables .vf (Fin n) s → B s
    | .inl p => .inl (.inl p)
    | .inr ⟨i,h⟩ => .inr ⟨i,h⟩
  let gRen (s) : V s ⊕ ScalarVariables .vf (Option (Fin n)) s → W s
    | .inl p => .inl (.inl (.inl (.inl p)))
    | .inr ⟨none,⟨h⟩⟩ => h ▸ Sum.inl a₀
    | .inr ⟨some i,⟨h⟩⟩ => h ▸ Sum.inl (Sum.inl (x i))
  let hRen (s) : V s ⊕ ScalarVariables .rv (Option (Fin n)) s → W s
    | .inl p => .inl (.inl (.inl (.inl p)))
    | .inr ⟨none,⟨h⟩⟩ => h ▸ b₀
    | .inr ⟨some i,⟨h⟩⟩ => h ▸ Sum.inl (Sum.inl (Sum.inl (lab i)))
  let fiber : SortedFormula L E B :=
    everyCoord (fun i => SortedFormula.equal (rvOfVF (.var (x i))) (.var (.inl (lab i))))
  let aTerm : SortedTerm L E W .vf := .var (.inl a₀)
  let bTerm : SortedTerm L E W .rv := .var b₀
  let guard := (.equal bTerm rvZeroTerm : SortedFormula L E W).disjunction (residueUnit bTerm)
  let cmp := (G.relabel gRen).conjunction
    (guard.conjunction ((H.relabel hRen).conjunction (reductionFormula F aTerm bTerm).neg))
  let fails := (D.relabel dRen).neg.disjunction ((cmp.exBlock .rv 1).exBlock .vf 1)
  refine ⟨(fiber.conjunction fails).exBlock .vf n,fun t nz => ?_⟩
  let p := appendSortedBlock (s := .rv) v (residueRV O ∘ t)
  let u (a : Fin n → K) := appendSortedBlock (s := .vf) p a
  let e (a : Fin n → K) (b : Fin 1 → K) (c : Fin 1 → RV0 O) :=
    appendSortedBlock (s := .rv) (appendSortedBlock (s := .vf) (u a) b) c
  have fib (a : Fin n → K) : fiber.realize M₀ (u a) ↔ rv O ∘ a = residueRV O ∘ t := by
    simp only [fiber,everyCoord_realize,SortedFormula.realize,SortedTerm.realize,rvOfVF,canonicalStructure,
      x,lab,u,p,appendSortedBlock]
    exact funext_iff.symm
  have defD (a : Fin n → K) : (D.relabel dRen).realize M₀ (u a) ↔ P a := by
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => u a s ∘ dRen s) = namedScalarAssignment v (Function.Embedding.refl K) a := by
      funext s j
      rcases j with p | ⟨i,⟨rfl⟩⟩
      · rfl
      · rfl
    rw [eq,hd]
  have valG (a : Fin n → K) (b : Fin 1 → K) (c : Fin 1 → RV0 O) :
      (G.relabel gRen).realize M₀ (e a b c) ↔ b 0 = f a := by
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => e a b c s ∘ gRen s) =
        namedScalarAssignment v (Function.Embedding.refl K) (fun j => j.elim (b 0) a) := by
      funext s j
      rcases j with p | ⟨(_ | i),⟨rfl⟩⟩ <;> rfl
    rw [eq,hg]
    rfl
  have valH (a : Fin n → K) (b : Fin 1 → K) (r : Residue O) :
      (H.relabel hRen).realize M₀ (e a b (fun _ => residueRV O r)) ↔ r = g t := by
    rw [SortedFormula.realize_relabel]
    have eq : (fun s => e a b (fun _ => residueRV O r) s ∘ hRen s) =
        namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ (fun j => j.elim r t) := by
      funext s j
      rcases j with p | ⟨(_ | i),⟨rfl⟩⟩ <;> rfl
    rw [eq,hh]
    rfl
  have reduce (a : Fin n → K) (b : Fin 1 → K) (c : Fin 1 → RV0 O) :
      (reductionFormula F aTerm bTerm).realize M₀ (e a b c) ↔
        ∃ d : O, (d : K) = b 0 ∧ residueRV O (IsLocalRing.residue O d) = c 0 :=
    realize_reductionFormula O hO power F hF aTerm bTerm (e a b c)
  have rangeGuard (a : Fin n → K) (b : Fin 1 → K) (c : Fin 1 → RV0 O) :
      guard.realize M₀ (e a b c) ↔ c 0 ∈ range (residueRV O) := by
    rw [show guard = _ from rfl,SortedFormula.realize_disjunction,range_residueRV]
    simp only [SortedFormula.realize,realize_rvZeroTerm,mem_ofPred_eq,residueUnit]
    rfl
  have compare (a : Fin n → K) (b : Fin 1 → K) (c : Fin 1 → RV0 O) :
      cmp.realize M₀ (e a b c) ↔
        b 0 = f a ∧ c 0 ∈ range (residueRV O) ∧ (H.relabel hRen).realize M₀ (e a b c) ∧
        ¬ ∃ d : O, (d : K) = b 0 ∧ residueRV O (IsLocalRing.residue O d) = c 0 := by
    simp only [cmp,SortedFormula.realize_conjunction,SortedFormula.realize_neg,valG,rangeGuard,reduce]
  have test (a : Fin n → K) : fails.realize M₀ (u a) ↔ ¬ P a ∨
      ∃ b : Fin 1 → K, ∃ c : Fin 1 → RV0 O,
        b 0 = f a ∧ c 0 ∈ range (residueRV O) ∧ (H.relabel hRen).realize M₀ (e a b c) ∧
        ¬ ∃ d : O, (d : K) = b 0 ∧ residueRV O (IsLocalRing.residue O d) = c 0 := by
    rw [show fails = _ from rfl,SortedFormula.realize_disjunction,SortedFormula.realize_neg,defD,
      SortedFormula.realize_exBlock]
    apply or_congr_right
    apply exists_congr
    intro b
    rw [SortedFormula.realize_exBlock]
    exact exists_congr (compare a b)
  rw [SortedFormula.realize_exBlock]
  change (∃ a, (fiber.conjunction fails).realize M₀ (u a)) ↔ _
  simp only [SortedFormula.realize_conjunction,fib,test]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,rfl,eq⟩ := (representative_iff O a t nz).mp ha
    refine ⟨b,eq,h.elim Or.inl (fun ⟨z,c,hz,⟨r,hr⟩,hc,no⟩ => ?_)⟩
    have he : c = fun _ => residueRV O r := funext fun i => Fin.eq_zero i ▸ hr.symm
    subst c
    have same := (valH _ _ r).mp hc
    exact Or.inr (fun ⟨d,hd,rEq⟩ => no ⟨d,hd.trans hz.symm,congrArg (residueRV O) (rEq.trans same.symm)⟩)
  · rintro ⟨a,ha,h⟩
    refine ⟨Subtype.val ∘ a,(representative_iff O _ t nz).mpr ⟨a,rfl,ha⟩,
      h.elim Or.inl (fun no => Or.inr
        ⟨fun _ => f (Subtype.val ∘ a),fun _ => residueRV O (g t),rfl,⟨_,rfl⟩,?_,?_⟩)⟩
    · exact (valH _ _ _).mpr rfl
    · exact fun ⟨b,hb,he⟩ => no ⟨b,hb,residueRV_injective O he⟩

/-- A generic reduction established with auxiliary parameters can be
restricted to an open locus defined over the original VF and RV names.
The locus is the interior of the common intrinsic success set. -/
theorem fixed_base_word_reduction_locus (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {m} (r : L.Relations m), ∃ e : m = 2, e ▸ r = F.le)
    {n : ℕ} {J : Type u} [Finite J] (W D : Set (Fin n → Residue O))
    (dW : SortedDefinableOver M₀ (fun s => range (v s))
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O W})
    (nz : ∀ t ∈ W, ∀ i, t i ≠ 0)
    (f : J → (Fin n → K) → K) (g : J → (Fin n → Residue O) → Residue O)
    (words : J → List (Fin n))
    (source : ∀ j, ∃ G : ScalarFunctionGraphFormula L E V .vf n,
      ∀ b : Option (Fin n) → K,
        G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f j (b ∘ some))
    (target : ∀ j, ∃ G : ScalarFunctionGraphFormula L E V .rv n,
      ∀ b : Option (Fin n) → Residue O,
        G.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔ b none = g j (b ∘ some)) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    letI := residueOrderTopology O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    IsOpen (W \ D) → projectionDimensionWithBot D < (n : WithBot ℕ) →
    (∀ t ∈ W \ D, ∀ a : Fin n → O, IsLocalRing.residue O ∘ a = t → ∀ j,
      HasActualWordAt (f j) (Subtype.val ∘ a) (words j) ∧
      ∃ x : O, (x : K) = iteratedOrderPartial (f j) (words j) (Subtype.val ∘ a) ∧
        IsLocalRing.residue O x = iteratedOrderPartial (g j) (words j) t) →
    ∃ V₀ ⊆ W, SortedDefinableOver M₀ (fun s => range (v s))
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O V₀} ∧
      IsOpen (W \ V₀) ∧ projectionDimensionWithBot V₀ < (n : WithBot ℕ) ∧
      ∀ t ∈ W \ V₀, ∀ a : Fin n → O, IsLocalRing.residue O ∘ a = t → ∀ j,
        HasActualWordAt (f j) (Subtype.val ∘ a) (words j) ∧
        ∃ x : O, (x : K) = iteratedOrderPartial (f j) (words j) (Subtype.val ∘ a) ∧
          IsLocalRing.residue O x = iteratedOrderPartial (g j) (words j) t := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := residueOrderTopology O hO
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  letI : OrderTopology (RV0 O) := ⟨rfl⟩
  letI := rv_denselyOrdered O hO
  letI := (rv_noEndpoints O hO).1
  letI := (rv_noEndpoints O hO).2
  intro hFR op dim good
  classical
  let S := fun s => range (v s)
  let ok (t : Fin n → Residue O) (a : Fin n → O) (j : J) :=
    HasActualWordAt (f j) (Subtype.val ∘ a) (words j) ∧
      ∃ x : O, (x : K) = iteratedOrderPartial (f j) (words j) (Subtype.val ∘ a) ∧
        IsLocalRing.residue O x = iteratedOrderPartial (g j) (words j) t
  let A := {t ∈ W | ∀ a : Fin n → O, IsLocalRing.residue O ∘ a = t → ∀ j, ok t a j}
  have formula (j : J) : ∃ φ : SortedFormula L E (AddSortedBlock V .rv n), ∀ t ∈ W,
      φ.realize M₀ (appendSortedBlock v (residueRV O ∘ t)) ↔
        ∃ a : Fin n → O, IsLocalRing.residue O ∘ a = t ∧ ¬ ok t a j := by
    obtain ⟨G,hG⟩ := source j
    obtain ⟨H,hH⟩ := target j
    obtain ⟨⟨G',hG'⟩,⟨P,hP⟩⟩ := canonical_vf_word_formulas O hO power v F hF (f j) G hG (words j)
    obtain ⟨H',hH'⟩ := canonical_residue_word_formula O hO power v F only (g j) H hH (words j) hFR
    obtain ⟨ψ,hψ⟩ := exists_derivative_failure_formula O hO power v F hF
      (iteratedOrderPartial (f j) (words j)) (iteratedOrderPartial (g j) (words j))
      (fun a => HasActualWordAt (f j) a (words j)) G' H' P hG' hH' hP
    refine ⟨ψ,fun t ht => (hψ t (nz t ht)).trans (exists_congr fun a => ?_)⟩
    exact and_congr_right (fun _ => not_and_or.symm)
  choose φ test using formula
  let Bad (j : J) := {t : Fin n → RV0 O | (φ j).realize M₀ (appendSortedBlock v t)}
  have dBad (j : J) : SortedDefinableOver M₀ S
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ Bad j} :=
    BlockDefinable.sortedDefinableOver_rv M₀ v ⟨φ j,fun _ => Iff.rfl⟩ (fun s i => ⟨i,rfl⟩)
  have dA : SortedDefinableOver M₀ S
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O A} := by
    convert dW.inter (SortedDefinableOver.iInter (fun j => (dBad j).compl)) using 1
    ext u
    rw [mem_inter_iff,mem_iInter]
    simp only [mem_ofPred_eq,mem_compl_iff,embeddedResidueSet_eq_image]
    constructor
    · rintro ⟨t,⟨ht,all⟩,eq⟩
      exact ⟨⟨t,ht,eq⟩,fun j h => by
        have hb : u .rv ∈ Bad j := h
        rw [←eq] at hb
        obtain ⟨a,ha,no⟩ := (test j t ht).mp hb
        exact no (all a ha j)⟩
    · rintro ⟨⟨t,ht,eq⟩,all⟩
      exact ⟨t,⟨ht,fun a ha j => by
        by_contra h
        have fail : residueRV O ∘ t ∈ Bad j := (test j t ht).mpr ⟨a,ha,h⟩
        exact all j (eq ▸ fail)⟩,eq⟩
  let A₀ := embeddedResidueSet O A
  let pull : ∀ s, RVVariables (Fin n) s → RVVariables (Fin n ⊕ Fin n) s
    | .vf => id
    | .rv => Sum.inr
  have rvOrder (a b : RV0 O) : (M₀).relMap .rvLE (Fin.cases a (Fin.cases b (fun j => j.elim0))) ↔ a ≤ b :=
    Iff.rfl
  have dInt := sorted_rv_fiber_interior (M := (M₀)) (P := S) (n := n) rvOrder
    (fun _ t => t ∈ A₀) (dA.pullback_relabel pull)
  let V₀ := W \ interior A
  have dV : SortedDefinableOver M₀ S
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O V₀} := by
    convert dW.inter dInt.compl using 1
    ext u
    rw [mem_inter_iff]
    simp only [mem_ofPred_eq,mem_compl_iff,embeddedResidueSet_eq_image]
    constructor
    · rintro ⟨t,⟨ht,hn⟩,eq⟩
      refine ⟨⟨t,ht,eq⟩,fun h => ?_⟩
      have h' : u .rv ∈ interior A₀ := h
      rw [←eq] at h'
      exact hn ((mem_embedded_residue_interior_iff O hO (nz t ht) A).mp h')
    · rintro ⟨⟨t,ht,eq⟩,hn⟩
      exact ⟨t,⟨ht,fun h => hn (eq ▸ (mem_embedded_residue_interior_iff O hO (nz t ht) A).mpr h)⟩,eq⟩
  have eq : W \ V₀ = interior A := by
    ext t
    constructor
    · intro h
      by_contra hn
      exact h.2 ⟨h.1,hn⟩
    · intro ht
      exact ⟨(interior_subset ht).1,fun h => h.2 ht⟩
  have sub : V₀ ⊆ D := by
    have inc : W \ D ⊆ A := fun s hs => ⟨hs.1,good s hs⟩
    intro t ht
    by_contra hn
    exact ht.2 (interior_maximal inc op ⟨ht.1,hn⟩)
  refine ⟨V₀,sdiff_subset,dV,eq ▸ isOpen_interior,dimensionWithBot_lt_arity_iff.mpr ?_,
    fun t ht => (interior_subset (eq ▸ ht)).2⟩
  exact eq_empty_of_subset_empty ((interior_mono sub).trans (dimensionWithBot_lt_arity_iff.mp dim).subset)

end GeneralizedEuler.Section3
