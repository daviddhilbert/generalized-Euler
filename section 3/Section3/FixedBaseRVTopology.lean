module

public import Section3.ValueChartLocus
public import Section2.RVAgreement
public import Section2.SortedDefinability
public import Section2.SortedQuantifierBlock
public import Section2.ResidueTopology
import all Section2.SortedSyntax
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder Set

variable {L : Language} {E : Type*} {X : TCsort → Type*} {M : SortedStructure L E X}
  {P : ∀ s, Set (X s)} {n : ℕ} [LinearOrder (X .rv)] [TopologicalSpace (X .rv)]
  [OrderTopology (X .rv)] [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]

omit [TopologicalSpace (X .rv)] [OrderTopology (X .rv)] [DenselyOrdered (X .rv)]
  [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)] in
private theorem sorted_rv_box
    (order : ∀ x y : X .rv, M.relMap .rvLE (Fin.cases x (Fin.cases y (fun i => i.elim0))) ↔ x ≤ y)
    {I : Type*} (l x u : Fin n → I) :
    SortedDefinableOver M P {w : ∀ s, RVVariables I s → X s |
      ∀ i, w .rv (l i) < w .rv (x i) ∧ w .rv (x i) < w .rv (u i)} := by
  have cmp (i j : I) : SortedDefinableOver M P
      {w : ∀ s, RVVariables I s → X s | w .rv i < w .rv j} := by
    let t (k : I) : SortedTerm L E (fun s => (P s) ⊕ RVVariables I s) .rv := .var (.inr k)
    let args : SortedArgs (SortedTerm L E (fun s => (P s) ⊕ RVVariables I s)) [.rv,.rv] :=
      Fin.cases (t j) (Fin.cases (t i) (fun i => i.elim0))
    let φ : SortedFormula L E (fun s => (P s) ⊕ RVVariables I s) := .rel .rvLE args
    refine ⟨φ.neg,fun w => ?_⟩
    rw [SortedFormula.realize_neg]
    change w .rv i < w .rv j ↔ ¬ M.relMap .rvLE _
    have eq : (fun k => (args k).realize M
        (fun s => Sum.elim Subtype.val (w s))) = Fin.cases (w .rv j) (Fin.cases (w .rv i) (fun i => i.elim0)) := by
      funext k
      fin_cases k <;> rfl
    rw [eq, order, not_le]
  convert SortedDefinableOver.iInter (fun i => (cmp (l i) (x i)).inter (cmp (x i) (u i))) using 1
  ext w
  simp only [mem_ofPred_eq,mem_iInter,mem_inter_iff]

/-- An interior test in the RV order keeps the original two-sorted
names, including when the fiber depends on the point being tested. -/
theorem sorted_rv_fiber_interior
    (order : ∀ x y : X .rv, M.relMap .rvLE (Fin.cases x (Fin.cases y (fun i => i.elim0))) ↔ x ≤ y)
    (R : (Fin n → X .rv) → (Fin n → X .rv) → Prop)
    (hR : SortedDefinableOver M P {w : ∀ s, RVVariables (Fin n ⊕ Fin n) s → X s |
      R (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)}) :
    SortedDefinableOver M P {w : ∀ s, RVVariables (Fin n) s → X s |
      w .rv ∈ interior {y | R (w .rv) y}} := by
  let N := Fin n
  let V := (N ⊕ N) ⊕ N
  let A := RVVariables V
  let W := AddRVBlock A n
  let x : N → V := Sum.inl ∘ Sum.inl
  let l : N → V := Sum.inl ∘ Sum.inr
  let u : N → V := Sum.inr
  let r : ∀ s, RVVariables (N ⊕ N) s → W s
    | .vf => id
    | .rv => Sum.map x id
  let χ : Set (∀ s, W s → X s) := {a |
    (∀ i, a .rv (.inl (l i)) < a .rv (.inr i) ∧ a .rv (.inr i) < a .rv (.inl (u i))) ∧
    ¬ R (a .rv ∘ Sum.inl ∘ x) (a .rv ∘ Sum.inr)}
  have bad : SortedDefinableOver M P χ := by
    have box := sorted_rv_box (M := M) (P := P) order (Sum.inl ∘ l) Sum.inr (Sum.inl ∘ u)
    convert box.inter (hR.pullback_relabel r).compl using 1
    ext a
    rfl
  have hit := (bad.project_rv_block).compl
  have corners := sorted_rv_box (M := M) (P := P) order l x u
  have first := SortedDefinableOver.project_rv_block (Var := RVVariables (N ⊕ N)) (n := n) (corners.inter hit)
  have sol := SortedDefinableOver.project_rv_block (Var := RVVariables N) (n := n) first
  convert sol using 1
  ext a
  change a .rv ∈ interior {y | R (a .rv) y} ↔ _
  rw [mem_interior_iff_box]
  change _ ↔ ∃ b c : N → X .rv, (∀ i, b i < a .rv i ∧ a .rv i < c i) ∧
    ¬ ∃ y : N → X .rv, (∀ i, b i < y i ∧ y i < c i) ∧ ¬ R (a .rv) y
  simp only [not_exists, not_and, not_not]
  rfl

/-- Topological closure in RV is definable over the same base. -/
theorem sorted_rv_closure
    (order : ∀ x y : X .rv, M.relMap .rvLE (Fin.cases x (Fin.cases y (fun i => i.elim0))) ↔ x ≤ y)
    {D : Set (Fin n → X .rv)}
    (dD : SortedDefinableOver M P {w : ∀ s, RVVariables (Fin n) s → X s | w .rv ∈ D}) :
    SortedDefinableOver M P {w : ∀ s, RVVariables (Fin n) s → X s | w .rv ∈ closure D} := by
  let rename : ∀ s, RVVariables (Fin n) s → RVVariables (Fin n ⊕ Fin n) s
    | .vf => id
    | .rv => Sum.inr
  rw [closure_eq_compl_interior_compl]
  exact (sorted_rv_fiber_interior order (fun _ y => y ∈ Dᶜ)
    (dD.compl.pullback_relabel rename)).compl

section Residue

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O) [L.Structure (Residue O)]
  (power : E → RV0 O → RV0 O)

local notation "C" => CanonicalSort O
local notation "M₀" => canonicalStructure (L := L) O hO power

/-- Away from coordinate zero, the residue and RV interiors agree
in the open signed charts of the embedded residue field. -/
theorem mem_embedded_residue_interior_iff {a : Fin n → Residue O} (hn : ∀ i, a i ≠ 0)
    (D : Set (Fin n → Residue O)) :
    letI := residueOrderTopology O hO
    letI := rvOrderTopology O hO
    (residueRV O ∘ a) ∈ interior (embeddedResidueSet O D) ↔ a ∈ interior D := by
  letI : Fact (IsOrderConvex O) := ⟨hO⟩
  letI := residueLinearOrder O hO
  letI := residueOrderTopology O hO
  letI := rvOrderTopology O hO
  choose b hb using fun i => exists_nonzeroSignRegion_of_ne_zero (hn i)
  let S := ∀ i, nonzeroSignRegion (X := Residue O) (b i)
  let incl (w : S) : Fin n → Residue O := fun i => (w i).val
  let emb (w : S) : Fin n → RV0 O := residueRV O ∘ incl w
  have oi : Topology.IsOpenEmbedding incl := Topology.IsOpenEmbedding.piMap
    (fun i => (nonzeroSignRegion_open (X := Residue O) (b i)).isOpenEmbedding_subtypeVal)
  have oe : Topology.IsOpenEmbedding emb := Topology.IsOpenEmbedding.piMap
    (fun i => residueRV_signed_isOpenEmbedding O (b i))
  have eq : emb ⁻¹' embeddedResidueSet O D = incl ⁻¹' D := by
    rw [embeddedResidueSet_eq_image]
    have inj : Function.Injective (fun v : Fin n → Residue O => residueRV O ∘ v) :=
      fun _ _ eqn => funext fun i => residueRV_injective O (congrFun eqn i)
    exact Set.preimage_comp.trans
      (congrArg (fun B => incl ⁻¹' B) (Set.preimage_image_eq _ inj))
  let z : S := fun i => ⟨a i,hb i⟩
  change z ∈ emb ⁻¹' interior (embeddedResidueSet O D) ↔ z ∈ incl ⁻¹' interior D
  rw [oe.isOpenMap.preimage_interior_eq_interior_preimage oe.continuous,
    oi.isOpenMap.preimage_interior_eq_interior_preimage oi.continuous,eq]

/-- Definability of the diagonal interior test in residue coordinates
with the original names in both sorts. -/
theorem sorted_residue_fiber_interior (P : ∀ s, Set (C s))
    (R : (Fin n → Residue O) → (Fin n → Residue O) → Prop)
    (nonzero : ∀ a, R a a → ∀ i, a i ≠ 0)
    (defR : SortedDefinableOver M₀ P
      {w : ∀ s, RVVariables (Fin n ⊕ Fin n) s → C s |
        w .rv ∈ embeddedResidueSet O {v | R (v ∘ Sum.inl) (v ∘ Sum.inr)}}) :
    letI := residueOrderTopology O hO
    SortedDefinableOver M₀ P {w : ∀ s, RVVariables (Fin n) s → C s |
      w .rv ∈ embeddedResidueSet O {a | a ∈ interior {b | R a b}}} := by
  letI := residueLinearOrder O hO
  letI := residueOrderTopology O hO
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  letI : OrderTopology (RV0 O) := ⟨rfl⟩
  letI := rv_denselyOrdered O hO
  letI := (rv_noEndpoints O hO).1
  letI := (rv_noEndpoints O hO).2
  let B := {a | a ∈ interior {b | R a b}}
  let rr (x y : Fin n → RV0 O) := ∃ a b : Fin n → Residue O,
    residueRV O ∘ a = x ∧ residueRV O ∘ b = y ∧ R a b
  have rrDef : SortedDefinableOver M₀ P
      {w : ∀ s, RVVariables (Fin n ⊕ Fin n) s → C s | rr (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)} := by
    convert defR using 1
    ext w
    change rr _ _ ↔ w .rv ∈ embeddedResidueSet O _
    rw [embeddedResidueSet_eq_image]
    constructor
    · rintro ⟨a,b,ha,hb,h⟩
      refine ⟨Sum.elim a b,h,funext fun i => ?_⟩
      cases i with
      | inl i => exact congrFun ha i
      | inr i => exact congrFun hb i
    · rintro ⟨a,ha,eq⟩
      exact ⟨a ∘ Sum.inl,a ∘ Sum.inr,funext fun i => congrFun eq (.inl i),
        funext fun i => congrFun eq (.inr i),ha⟩
  have order (x y : RV0 O) : (M₀).relMap .rvLE (Fin.cases x (Fin.cases y (fun i => i.elim0))) ↔ x ≤ y := Iff.rfl
  have d := sorted_rv_fiber_interior (M := (M₀)) (P := P) (n := n) order rr rrDef
  convert d using 1
  ext w
  change w .rv ∈ embeddedResidueSet O B ↔ w .rv ∈ interior {y | rr (w .rv) y}
  have same (a : Fin n → Residue O) :
      {y | rr (residueRV O ∘ a) y} = embeddedResidueSet O {b | R a b} := by
    rw [embeddedResidueSet_eq_image]
    ext y
    constructor
    · rintro ⟨a',b,eq,eb,h⟩
      have : a' = a := funext fun i => residueRV_injective O (congrFun eq i)
      subst a'
      exact ⟨b,h,eb⟩
    · rintro ⟨b,h,eq⟩
      exact ⟨a,b,rfl,eq,h⟩
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨a,ha,eq⟩
    have hn := nonzero a (interior_subset ha)
    rw [←eq,same]
    exact (mem_embedded_residue_interior_iff O hO hn _).mpr ha
  · intro hw
    obtain ⟨a,b,ha,hb,h⟩ := interior_subset hw
    have eq : a = b := funext fun i => residueRV_injective O (congrFun (ha.trans hb.symm) i)
    subst b
    rw [←ha,same] at hw
    exact ⟨a,(mem_embedded_residue_interior_iff O hO (nonzero a h) _).mp hw,ha⟩

end Residue

end GeneralizedEuler.Section3
