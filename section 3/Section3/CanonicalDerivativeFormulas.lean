module

public import Section3.SortedOrderPartialGraphs
public import Section3.CanonicalHigherDerivatives
import all Section3.IteratedReduction
import all Section2.SortedStructure
import all Section2.ResidueTopology
import all Section2.RecoveredValuedField

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] (O : ValuationSubring K)
  (hO : IsOrderConvex O) [L.Structure (Residue O)]
  {E : Type u} (power : E → RV0 O → RV0 O)
  {Names : TCsort → Type u} (v : ∀ s, Names s → CanonicalSort O s)

local notation "M₀" => canonicalStructure (L := L) O hO power

abbrev ScalarFunctionGraphFormula (L : Language.{u,u}) (E : Type u)
    (Names : TCsort → Type u) (s : TCsort) (n : ℕ) :=
  SortedFormula L E (fun t => Names t ⊕ ScalarVariables s (Option (Fin n)) t)

abbrev ScalarDomainFormula (L : Language.{u,u}) (E : Type u)
    (Names : TCsort → Type u) (s : TCsort) (n : ℕ) :=
  SortedFormula L E (fun t => Names t ⊕ ScalarVariables s (Fin n) t)

/-- The field derivative graph and its definedness use the same
field and RV names as the original graph. -/
theorem canonical_vf_orderPartial_formula (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ} (f : (Fin n → K) → K)
    (G : ScalarFunctionGraphFormula L E Names .vf n)
    (defG : ∀ b : Option (Fin n) → K, G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔
      b none = f (b ∘ some)) (i : Fin n) :
    (∃ G' : ScalarFunctionGraphFormula L E Names .vf n, ∀ b : Option (Fin n) → K,
      G'.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔
        b none = orderPartial i f (b ∘ some)) ∧
    (∃ D : ScalarDomainFormula L E Names .vf n, ∀ b : Fin n → K,
      D.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔
        ∃ d, HasOrderDerivativeAt (fun y => f (Function.update b i y)) (b i) d) := by
  let op {V : TCsort → Type u} {k : ℕ} (g : L.Functions k) (ts : Fin k → SortedTerm L E V .vf) :=
    SortedTerm.app (.vf g) (expandHomogeneousArgs ts)
  refine sorted_orderPartial_graph_formula (M := M₀) (v₀ := v) (ι := Function.Embedding.refl K)
    F hF @op ?_ ?_ ?_ f G defG i
  · intro V k g ts w b hb
    change Structure.funMap g (homogeneousArgs (fun j => (expandHomogeneousArgs ts j).realize M₀ w)) =
      Structure.funMap g b
    rw [homogeneousArgs_map,homogeneousArgs_expand,show SortedTerm.realize M₀ w ∘ ts = b from funext hb]
  · intro V t
    refine ⟨SortedFormula.falsum.neg,fun w => ?_⟩
    rw [SortedFormula.realize_neg]
    exact ⟨fun _ => ⟨t.realize M₀ w,rfl⟩,fun _ h => h⟩
  · intro V k r ts
    refine ⟨.rel (.vf r) (expandHomogeneousArgs ts),fun w b hb => ?_⟩
    change Structure.RelMap r (homogeneousArgs (fun j => (expandHomogeneousArgs ts j).realize M₀ w)) ↔
      Structure.RelMap r b
    rw [homogeneousArgs_map,homogeneousArgs_expand,show SortedTerm.realize M₀ w ∘ ts = b from funext hb]

/-- The same operation within the canonical copy of the residue
field uses the residue guard for quantified variables. -/
theorem canonical_residue_orderPartial_formula (F : OrderedFieldTerms L)
    (only : ∀ {m} (r : L.Relations m), ∃ e : m = 2, e ▸ r = F.le)
    {n : ℕ} (g : (Fin n → Residue O) → Residue O) (G : ScalarFunctionGraphFormula L E Names .rv n)
    (defG : ∀ b : Option (Fin n) → Residue O,
      G.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔
        b none = g (b ∘ some)) (i : Fin n) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    (∃ G' : ScalarFunctionGraphFormula L E Names .rv n, ∀ b : Option (Fin n) → Residue O,
      G'.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔
        b none = orderPartial i g (b ∘ some)) ∧
    (∃ D : ScalarDomainFormula L E Names .rv n, ∀ b : Fin n → Residue O,
      D.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔
        ∃ d, HasOrderDerivativeAt (fun y => g (Function.update b i y)) (b i) d) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := rvLinearOrder O hO
  intro hF
  let e : Residue O ↪ RV0 O := ⟨residueRV O,residueRV_injective O⟩
  let op {V : TCsort → Type u} {k : ℕ} (f : L.Functions k) (ts : Fin k → SortedTerm L E V .rv) :=
    SortedTerm.app (.residue f) (expandHomogeneousArgs ts)
  refine sorted_orderPartial_graph_formula (M := M₀) (v₀ := v) (ι := e) F hF @op ?_ ?_ ?_ g G defG i
  · intro V k f ts w b hb
    change extendResidueOperation O (Structure.funMap f)
      (homogeneousArgs (fun j => (expandHomogeneousArgs ts j).realize M₀ w)) =
        residueRV O (Structure.funMap f b)
    rw [homogeneousArgs_map,homogeneousArgs_expand,show SortedTerm.realize M₀ w ∘ ts = residueRV O ∘ b from
      funext hb,extendResidueOperation_on_residue]
  · intro V t
    let φ := (.equal t rvZeroTerm : SortedFormula L E V).disjunction (residueUnit t)
    refine ⟨φ,fun w => ?_⟩
    rw [show φ = _ from rfl,SortedFormula.realize_disjunction]
    change _ ↔ t.realize M₀ w ∈ range (residueRV O)
    rw [range_residueRV]
    simp only [SortedFormula.realize,realize_rvZeroTerm,mem_ofPred_eq,residueUnit]
    rfl
  · intro V k r ts
    obtain ⟨rfl,rfl⟩ := only r
    let args : SortedArgs (SortedTerm L E V) [.rv,.rv] :=
      Fin.cases (ts 0) (Fin.cases (ts 1) (fun i => i.elim0))
    refine ⟨.rel .rvLE args,fun w b hb => ?_⟩
    change (ts 0).realize M₀ w ≤ (ts 1).realize M₀ w ↔ Structure.RelMap F.le b
    rw [hb 0,hb 1,hF.le]
    exact (residueRV_strictMono O hO).le_iff_le

/-- All the intermediate field derivatives in a word are tested by
a single formula over the original names. -/
theorem canonical_vf_word_formulas (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ} (f : (Fin n → K) → K)
    (G : ScalarFunctionGraphFormula L E Names .vf n)
    (defG : ∀ b : Option (Fin n) → K, G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔
      b none = f (b ∘ some)) (w : List (Fin n)) :
    (∃ G' : ScalarFunctionGraphFormula L E Names .vf n, ∀ b : Option (Fin n) → K,
      G'.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔
        b none = iteratedOrderPartial f w (b ∘ some)) ∧
    (∃ D : ScalarDomainFormula L E Names .vf n, ∀ b : Fin n → K,
      D.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ HasActualWordAt f b w) := by
  induction w with
  | nil => exact ⟨⟨G,defG⟩,⟨SortedFormula.falsum.neg,fun b => by
      rw [SortedFormula.realize_neg,HasActualWordAt]
      exact iff_of_true not_false trivial⟩⟩
  | cons i w ih =>
    obtain ⟨⟨G',hG'⟩,⟨D,hD⟩⟩ := ih
    obtain ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩ := canonical_vf_orderPartial_formula O hO power v F hF
      (iteratedOrderPartial f w) G' hG' i
    refine ⟨⟨P,hP⟩,⟨D.conjunction Q,fun b => ?_⟩⟩
    rw [SortedFormula.realize_conjunction,hD,hQ]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨s,hs⟩
      change HasOrderDerivativeAt _ _ (orderPartial i (iteratedOrderPartial f w) b)
      rwa [orderPartial_eq_of_derivative (f := iteratedOrderPartial f w) hs]
    · intro hs
      exact ⟨_,hs⟩

/-- The ordinary partial derivatives of an induced residue graph have
sorted formulas over exactly the same parameter assignment. -/
theorem canonical_residue_word_formula (F : OrderedFieldTerms L)
    (only : ∀ {m} (r : L.Relations m), ∃ e : m = 2, e ▸ r = F.le)
    {n : ℕ} (g : (Fin n → Residue O) → Residue O) (G : ScalarFunctionGraphFormula L E Names .rv n)
    (defG : ∀ b : Option (Fin n) → Residue O,
      G.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔
        b none = g (b ∘ some)) (w : List (Fin n)) :
    letI := residueLinearOrder O hO
    letI := residue_isOrderedRing O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    ∃ G' : ScalarFunctionGraphFormula L E Names .rv n, ∀ b : Option (Fin n) → Residue O,
      G'.realize M₀ (namedScalarAssignment v ⟨residueRV O,residueRV_injective O⟩ b) ↔
        b none = iteratedOrderPartial g w (b ∘ some) := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  intro hF
  induction w with
  | nil => exact ⟨G,defG⟩
  | cons i w ih =>
    obtain ⟨G',hG'⟩ := ih
    exact (canonical_residue_orderPartial_formula O hO power v F only
      (iteratedOrderPartial g w) G' hG' i hF).1

end GeneralizedEuler.Section3
