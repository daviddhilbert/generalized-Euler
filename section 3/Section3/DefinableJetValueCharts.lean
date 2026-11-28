module

public import Section3.DefinableSliceMeanValue
public import Section3.FixedBaseRVTopology
public import Section2.ResidueClassification
public import Section2.ValueResidueOrthogonality
public import Section2.RVSplitCoordinates
import all Section2.RVSplitCoordinates
import all Section2.ResidueClassification
import all Section2.SortedDefinability
import all Section2.RVMonomials
import all Section2.RecoveredValuedField
import all Section2.SortedStructure
import all Section3.AdjacentCharts

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O) {n : ℕ}

local notation "M" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- Equality of the unsigned output values is definable in the induced
RV structure over the parameters of the graph. -/
theorem sorted_definable_jet_value_equality {Q : ∀ s, Set (Z s)}
    (R : (Fin n → Residue O) → RV0 O)
    (graph : SortedDefinableOver M Q
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R a}) :
    SortedDefinableOver M Q {w : ∀ s, RVVariables (Fin n ⊕ Fin n) s → Z s |
      w .rv ∈ embeddedResidueSet O {x | unsignedValue O (R (x ∘ Sum.inl)) =
        unsignedValue O (R (x ∘ Sum.inr))}} := by
  let I := Fin n ⊕ Fin n
  let V := AddRVCoordinates (RVVariables I) Bool
  let U := {w : I → Residue O |
    unsignedValue O (R (w ∘ Sum.inl)) = unsignedValue O (R (w ∘ Sum.inr))}
  let α (side : Bool) : Fin n ⊕ Unit → I ⊕ Bool :=
    Sum.elim (fun i => .inl (if side then .inr i else .inl i)) (fun _ => .inr side)
  let G (side : Bool) := {w : ∀ s, V s → Z s |
    ∃ a : Fin n → Residue O,
      (fun i => w .rv (α side (.inl i))) = residueRV O ∘ a ∧ w .rv (.inr side) = R a}
  have defG (side : Bool) : SortedDefinableOver M Q (G side) := by
    let rename : ∀ s, RVVariables (Fin n ⊕ Unit) s → V s
      | .vf => id
      | .rv => α side
    exact graph.pullback_relabel rename
  let EqV := {w : ∀ s, V s → Z s | unsignedValue O (w .rv (.inr false)) = unsignedValue O (w .rv (.inr true))}
  have defEq : SortedDefinableOver M Q EqV := by
    refine ⟨rvSameUnsignedValueFormula (.var (.inr (.inr false))) (.var (.inr (.inr true))),fun w => ?_⟩
    simpa only [EqV,mem_ofPred_eq,SortedTerm.realize,Sum.elim_inr] using
      (realize_rvSameUnsignedValueFormula (L := L) (Var := fun s => (Q s : Type u) ⊕ V s) O hO power
        (.var (.inr (.inr false))) (.var (.inr (.inr true))) (fun s => Sum.elim Subtype.val (w s))).symm
  have defined := ((defG false).inter ((defG true).inter defEq)).project_rv_coordinates
  convert defined using 1
  ext w
  change w .rv ∈ embeddedResidueSet O U ↔
    ∃ y : Bool → RV0 O, appendRVCoordinates w y ∈ G false ∩ (G true ∩ EqV)
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨v,hv,eq⟩
    let y : Bool → RV0 O := fun b => if b then R (v ∘ Sum.inr) else R (v ∘ Sum.inl)
    refine ⟨y,⟨⟨v ∘ Sum.inl,?_,rfl⟩,⟨⟨v ∘ Sum.inr,?_,rfl⟩,hv⟩⟩⟩
    · funext i
      exact (congrFun eq (.inl i)).symm
    · funext i
      exact (congrFun eq (.inr i)).symm
  · rintro ⟨y,⟨a,ha,h₀⟩,⟨b,hb,h₁⟩,h⟩
    let v : I → Residue O := Sum.elim a b
    have e₀ : y false = R a := h₀
    have e₁ : y true = R b := h₁
    change unsignedValue O (y false) = unsignedValue O (y true) at h
    refine ⟨v,?_,?_⟩
    · change unsignedValue O (R a) = unsignedValue O (R b)
      rwa [e₀,e₁] at h
    · funext i
      cases i with
      | inl i => exact (congrFun ha i).symm
      | inr i => exact (congrFun hb i).symm

/-- The comparison of the output values is also definable in the
ordinary induced residue structure. -/
theorem definable_jet_value_equality
    (induced : HasInducedResidueDefinability O M) (R : (Fin n → Residue O) → RV0 O)
    (graph : SortedDefinableOver M (fun _ => univ)
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R a}) :
    (univ : Set (Residue O)).Definable L {w : Fin n ⊕ Fin n → Residue O |
      unsignedValue O (R (w ∘ Sum.inl)) = unsignedValue O (R (w ∘ Sum.inr))} :=
  (induced _).mpr (sorted_definable_jet_value_equality O hO power R graph)

/-- Orthogonality in arbitrary arity, restricted to a partial graph
from a residue tuple to one value coordinate. -/
theorem finite_jet_value_range_of_separated_graph {V H : Type*} {A : Set H} (f : H → V)
    (sep : SeparatedSets (fun _ : Set V => True) (fun _ : Set H => True)
      {p : V × H | p.2 ∈ A ∧ p.1 = f p.2}) : (f '' A).Finite := by
  have h := sep.finite_fst_of_functional (by
    intro a x y hx hy
    exact hx.2.trans hy.2.symm)
  apply h.subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(f x,x),⟨hx,rfl⟩,rfl⟩

/-- The output of an RV graph may be replaced by any leading term of
the same unsigned value. -/
theorem definable_jet_unsigned_graph {C : ∀ s, Set (Z s)}
    (D₀ : Set (Fin n → Residue O)) (R : (Fin n → Residue O) → RV0 O)
    (graph : SortedDefinableOver M C
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, a ∈ D₀ ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R a}) :
    SortedDefinableOver M C
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, a ∈ D₀ ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧
          unsignedValue O (w .rv (.inr ())) = unsignedValue O (R a)} := by
  let I := Fin n ⊕ Unit
  let V := AddRVCoordinates (RVVariables I) Unit
  let rename : ∀ s, RVVariables I s → V s
    | .vf => id
    | .rv => Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let D := {w : ∀ s, V s → Z s |
    unsignedValue O (w .rv (.inl (.inr ()))) = unsignedValue O (w .rv (.inr ()))}
  have dD : SortedDefinableOver M C D := by
    refine ⟨rvSameUnsignedValueFormula (.var (.inr (.inl (.inr ())))) (.var (.inr (.inr ()))),fun w => ?_⟩
    simpa only [D,mem_ofPred_eq,SortedTerm.realize,Sum.elim_inr] using
      (realize_rvSameUnsignedValueFormula (L := L) (Var := fun s => (C s : Type u) ⊕ V s) O hO power
        (.var (.inr (.inl (.inr ())))) (.var (.inr (.inr ()))) (fun s => Sum.elim Subtype.val (w s))).symm
  convert ((graph.pullback_relabel rename).inter dD).project_rv_coordinates using 1
  ext w
  change (∃ a : Fin n → Residue O, a ∈ D₀ ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧
    unsignedValue O (w .rv (.inr ())) = unsignedValue O (R a)) ↔
    ∃ y : Unit → RV0 O, (∃ a : Fin n → Residue O,
      a ∈ D₀ ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧ y () = R a) ∧
      unsignedValue O (w .rv (.inr ())) = unsignedValue O (y ())
  exact ⟨fun ⟨a,hd,ha,h⟩ => ⟨fun _ => R a,⟨a,hd,ha,rfl⟩,h⟩,
    fun ⟨_,⟨a,hd,ha,he⟩,h⟩ => ⟨a,hd,ha,h.trans (congrArg (unsignedValue O) he)⟩⟩

/-- Apply Section 2's RV rectangle separation to the unsigned graph
of a contracted jet. The zero output is added back as one value. -/
theorem finite_jet_value_image_of_RV_graph {JG JH : Language}
    [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)]
    {A : Set O.ValueGroupˣ} {B : Set (Residue O)}
    (C : SortedSubstructure M) (P : RVCoordinatePresentation M JG JH A B)
    (S : RVValueSection O) (decode : ∀ γ a, P.decode (γ,a) = S.join γ a)
    (qe : ∀ φ : SortedFormula L E (FullRVVariables C (Fin n ⊕ Unit)),
      ∃ χ : SortedFormula L E (FullRVVariables C (Fin n ⊕ Unit)), χ.IsQF ∧
        ∀ v, χ.realize M v ↔ φ.realize M v)
    (names : ∀ t : C.carrier .rv, (P.encode t.val).1 ∈ A ∧ (P.encode t.val).2 ∈ B)
    (inputs : ∀ i : Fin n ⊕ Unit, SplitDefinable JG JH A B
      (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) (Fin n ⊕ Unit) =>
        P.encode (P.decode (x.1 i,x.2 i)))))
    (D₀ : Set (Fin n → Residue O)) (R : (Fin n → Residue O) → RV0 O)
    (graph : SortedDefinableOver M C.carrier
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, a ∈ D₀ ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R a}) :
    (((unsignedValue O) ∘ R) '' D₀).Finite := by
  let I := Fin n ⊕ Unit
  let U := {w : I → RV0 O | ∃ a : Fin n → Residue O,
    a ∈ D₀ ∧ w ∘ Sum.inl = residueRV O ∘ a ∧ unsignedValue O (w (.inr ())) = unsignedValue O (R a)}
  have separated := P.separated_rv_pullback (U := U) C
    (definable_jet_unsigned_graph O hO power D₀ R graph) qe names inputs
  let g (γ : O.ValueGroupˣ) : I → O.ValueGroupˣ := Sum.elim (fun _ => 1) (fun _ => γ)
  let r (a : Fin n → Residue O) : I → Residue O := Sum.elim a (fun _ => 1)
  have split := SeparatedSets.preimage g r (left' := fun _ => True) (right' := fun _ => True)
    (fun _ => trivial) (fun _ => trivial) separated
  let G := {w : O.ValueGroupˣ × (Fin n → Residue O) |
    w.2 ∈ D₀ ∧ (w.1 : O.ValueGroup) = unsignedValue O (R w.2)}
  have eq : (Prod.map g r ⁻¹' {w : SplitAssignment O.ValueGroupˣ (Residue O) I |
      (fun i => P.decode (w.1 i,w.2 i)) ∈ U}) = G := by
    ext w
    have in₀ (i : Fin n) : P.decode (g w.1 (.inl i),r w.2 (.inl i)) = residueRV O (w.2 i) := by
      rw [decode]
      exact S.join_one (w.2 i)
    have out₀ : unsignedValue O (P.decode (g w.1 (.inr ()),r w.2 (.inr ()))) = w.1 := by
      rw [decode]
      change unsignedValue O (S.join w.1 1) = _
      rw [RVValueSection.join,map_mul,residueRV_one,map_one,mul_one,S.unsignedValue_representative]
    change (∃ a : Fin n → Residue O, a ∈ D₀ ∧ (fun i => P.decode (g w.1 (.inl i),r w.2 (.inl i))) =
      residueRV O ∘ a ∧ unsignedValue O (P.decode (g w.1 (.inr ()),r w.2 (.inr ()))) =
      unsignedValue O (R a)) ↔ w ∈ G
    simp_rw [in₀,out₀]
    refine ⟨?_,fun hr => ⟨w.2,hr.1,rfl,hr.2⟩⟩
    rintro ⟨a,hd,he,hr⟩
    have eq := embedResidueCoordinates_injective O he
    exact ⟨eq ▸ hd,eq ▸ hr⟩
  have h : (Prod.fst '' G).Finite :=
    (eq ▸ split).finite_fst_of_functional (fun a b x ha hb => Units.ext (ha.2.trans hb.2.symm))
  apply ((h.image (fun γ : O.ValueGroupˣ => (γ : O.ValueGroup))).insert 0).subset
  rintro _ ⟨x,hx,rfl⟩
  change unsignedValue O (R x) ∈ _
  by_cases he : unsignedValue O (R x) = 0
  · exact mem_insert_iff.mpr (Or.inl he)
  · let γ := Units.mk0 (unsignedValue O (R x)) he
    exact mem_insert_iff.mpr (Or.inr ⟨γ,⟨(γ,x),⟨hx,rfl⟩,rfl⟩,rfl⟩)

/-- Scaling a partial RV contraction and reading off its residue gives
an ordinary residue-field definable graph. This supplies both
normalized functions used in Remark 3.30. -/
theorem definable_scaled_residue_graph {C : ∀ s, Set (Z s)}
    (induced : HasInducedResidueDefinability O M) (D : Set (Fin n → Residue O))
    (R : (Fin n → Residue O) → RV0 O) (c : K)
    (graph : SortedDefinableOver M C
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, a ∈ D ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R a}) :
    (univ : Set (Residue O)).Definable L {u : Fin n ⊕ Unit → Residue O |
      u ∘ Sum.inl ∈ D ∧ u (.inr ()) = scaledResidue O (R (u ∘ Sum.inl)) c} := by
  let I := Fin n ⊕ Unit
  let V := AddRVCoordinates (RVVariables I) Unit
  let Q := fun s => (univ : Set (Z s))
  let W := fun s => (Q s : Type u) ⊕ V s
  let P := {x : I → Residue O | x ∘ Sum.inl ∈ D ∧ x (.inr ()) = scaledResidue O (R (x ∘ Sum.inl)) c}
  let ren : ∀ s, RVVariables I s → V s
    | .vf => id
    | .rv => Sum.elim (fun i => .inl (.inl i)) Sum.inr
  let read (w : ∀ s, V s → Z s) := w .rv (.inr ()) / rv O c
  let good := {w : ∀ s, V s → Z s | w .rv (.inl (.inr ())) = residueRV O (rvResidue O (read w))}
  have dGood : SortedDefinableOver M Q good := by
    let x : SortedTerm L E W .rv := rvDivTerm (.var (.inr (.inr ()))) (.var (.inl ⟨rv O c,mem_univ _⟩))
    let out : SortedTerm L E W .rv := .var (.inr (.inl (.inr ())))
    let φ := ((residueUnit x).conjunction (.equal out x)).disjunction
      ((residueUnit x).neg.conjunction (.equal out rvZeroTerm))
    refine ⟨φ,fun w => ?_⟩
    let v (s : TCsort) : W s → Z s := Sum.elim Subtype.val (w s)
    have xv : x.realize M v = read w := by rw [show x = _ from rfl,realize_rvDivTerm]; rfl
    have unit : (residueUnit x).realize M v ↔ unsignedValue O (read w) = 1 := by
      change unsignedValue O (x.realize M v) = 1 ↔ _
      rw [xv]
    change w .rv (.inl (.inr ())) = residueRV O (rvResidue O (read w)) ↔ φ.realize M v
    simp only [φ,SortedFormula.realize_disjunction,SortedFormula.realize_conjunction,SortedFormula.realize_neg,
      unit,SortedFormula.realize,realize_rvZeroTerm,xv]
    change _ ↔ ((unsignedValue O (read w) = 1 ∧ w .rv (.inl (.inr ())) = read w) ∨
      (unsignedValue O (read w) ≠ 1 ∧ w .rv (.inl (.inr ())) = 0))
    by_cases eq : unsignedValue O (read w) = 1
    · have mem : read w ∈ range (residueRV O) := by rw [range_residueRV]; exact Or.inr eq
      rw [residueRV_rvResidue_of_mem_range O mem]
      simp [eq]
    · have zero : rvResidue O (read w) = 0 := by
        by_cases h : read w = 0
        · rw [h,←residueRV_zero O,rvResidue_residueRV]
        · exact rvResidue_eq_zero_of_not_mem_range O (by rw [range_residueRV]; exact fun he => he.elim h eq)
      rw [zero,residueRV_zero]
      simp [eq]
  have defR := ((graph.mono (fun _ => subset_univ _)).pullback_relabel ren).inter dGood
  apply (induced P).mpr
  convert defR.project_rv_coordinates using 1
  ext w
  change w .rv ∈ embeddedResidueSet O P ↔
    ∃ y : Unit → RV0 O, (∃ a : Fin n → Residue O,
      a ∈ D ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧ y () = R a) ∧
      w .rv (.inr ()) = residueRV O (rvResidue O (y () / rv O c))
  rw [embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨b,⟨hD,hR⟩,eq⟩
    refine ⟨fun _ => R (b ∘ Sum.inl),⟨b ∘ Sum.inl,hD,funext fun i => (congrFun eq (.inl i)).symm,rfl⟩,?_⟩
    exact (congrFun eq (.inr ())).symm.trans (congrArg (residueRV O) hR)
  · rintro ⟨y,⟨a,ha,inp,out⟩,he⟩
    let z := scaledResidue O (R a) c
    refine ⟨Sum.elim a (fun _ => z),⟨ha,rfl⟩,funext fun i => ?_⟩
    rcases i with i | i
    · exact (congrFun inp i).symm
    · rw [Subsingleton.elim i ()]
      exact (he.trans (congrArg (fun t => residueRV O (rvResidue O (t / rv O c))) out)).symm

/-- Convert a unary residue graph to the one-coordinate tuple graph
used by the scaled residue and unsigned value theorems. -/
theorem definable_unary_RV_graph_as_tuple {C : ∀ s, Set (Z s)}
    (D : Set (Residue O)) (R : Residue O → RV0 O)
    (graph : SortedDefinableOver M C {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
      ∃ a : Residue O, a ∈ D ∧ w .rv (.inl 0) = residueRV O a ∧ w .rv (.inr ()) = R a}) :
    SortedDefinableOver M C {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
      ∃ a : Fin 1 → Residue O, a 0 ∈ D ∧ w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R (a 0)} := by
  convert graph using 1
  ext w
  constructor
  · rintro ⟨a,ha,eq,h⟩
    exact ⟨a 0,ha,congrFun eq 0,h⟩
  · rintro ⟨a,ha,eq,h⟩
    exact ⟨fun _ => a,ha,funext fun i => Fin.eq_zero i ▸ eq,h⟩

/-- Totalize a scalar contraction chart by zero off its original domain. -/
theorem definable_scaled_unary_function {C : ∀ s, Set (Z s)}
    (induced : HasInducedResidueDefinability O M) (D : Set (Residue O))
    (dD : (univ : Set (Residue O)).Definable₁ L D)
    (R : Residue O → RV0 O) (c : K) [DecidablePred (· ∈ D)]
    (graph : SortedDefinableOver M C {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
      ∃ a : Residue O, a ∈ D ∧ w .rv (.inl 0) = residueRV O a ∧ w .rv (.inr ()) = R a}) :
    (univ : Set (Residue O)).DefinableFun L (fun w : Fin 1 → Residue O =>
      if w 0 ∈ D then scaledResidue O (R (w 0)) c else 0) := by
  let D' : Set (Fin 1 → Residue O) := {a | a 0 ∈ D}
  let R' (a : Fin 1 → Residue O) := R (a 0)
  have dg := definable_unary_RV_graph_as_tuple O hO power D R graph
  let ren : Fin 1 ⊕ Unit → Option (Fin 1) := Sum.elim some (fun _ => none)
  have dz := (L.definableFun_const (Fin 1) (mem_univ (0 : Residue O)))
  have d := (definable_scaled_residue_graph O hO power induced D' R' c dg).preimage_comp ren
  have off := (dD.compl.preimage_comp some).inter dz
  change (univ : Set (Residue O)).Definable L
    (Function.tupleGraph (fun w : Fin 1 → Residue O => if w 0 ∈ D then scaledResidue O (R (w 0)) c else 0))
  convert d.union off using 1
  ext w
  change (if w (some 0) ∈ D then scaledResidue O (R (w (some 0))) c else 0) = w none ↔
    (w (some 0) ∈ D ∧ w none = scaledResidue O (R (w (some 0))) c) ∨
    (w (some 0) ∉ D ∧ 0 = w none)
  by_cases h : w (some 0) ∈ D <;> simp [h,eq_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem scaledResidue_ne_zero_iff_value (t : RV0 O) {c : K} (hc : c ≠ 0) :
    scaledResidue O t c ≠ 0 ↔ unsignedValue O t = O.valuation c := by
  let z := t / rv O c
  have v : unsignedValue O z = 1 ↔ unsignedValue O t = O.valuation c := by
    change unsignedValue O (t / rv O c) = 1 ↔ _
    rw [map_div₀ (G₀ := RV0 O) (G₀' := O.ValueGroup) (unsignedValue O),unsignedValue_rv,
      div_eq_one_iff_eq ((map_ne_zero O.valuation).mpr hc)]
  change rvResidue O z ≠ 0 ↔ _
  rw [←v]
  constructor
  · intro ne
    have hz : z ∈ range (residueRV O) := by
      by_contra no
      exact ne (rvResidue_eq_zero_of_not_mem_range O no)
    rw [range_residueRV] at hz
    exact hz.resolve_left (fun h => ne (by rw [h,←residueRV_zero O,rvResidue_residueRV]))
  · intro eq no
    have e := residueRV_rvResidue_of_mem_range O (t := z) (by rw [range_residueRV]; exact Or.inr eq)
    rw [no,residueRV_zero] at e
    rw [←e,map_zero] at eq
    exact zero_ne_one eq

private theorem fixed_base_jet_value_locus {Q : ∀ s, Set (Z s)}
    (p : Fin n → ℕ) (A : Set (Fin n → Residue O))
    (R : (Fin n → ℕ) → (Fin n → Residue O) → RV0 O)
    (nonzero : ∀ a ∈ A, ∀ i, a i ≠ 0)
    (dA : SortedDefinableOver M Q {w : ∀ s, RVVariables (Fin n) s → Z s |
      w .rv ∈ embeddedResidueSet O A})
    (graphs : ∀ q ≤ p, SortedDefinableOver M Q
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R q a}) :
    letI := residueOrderTopology O hO
    SortedDefinableOver M Q {w : ∀ s, RVVariables (Fin n) s → Z s |
      w .rv ∈ embeddedResidueSet O {t | t ∈ interior A ∧ ∀ q ≤ p,
        t ∈ interior {u | u ∈ A ∧ unsignedValue O (R q t) = unsignedValue O (R q u)}}} := by
  letI := residueOrderTopology O hO
  let J := {q : Fin n → ℕ // q ≤ p}
  letI : Finite J := Finite.of_injective
    (fun q : J => fun i : Fin n => (⟨q.val i,Nat.lt_succ_of_le (q.property i)⟩ : Fin (p i+1))) (by
      intro a b h
      exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))
  let V := RVVariables (Fin n ⊕ Fin n)
  let first : ∀ s, RVVariables (Fin n) s → V s
    | .vf => id
    | .rv => Sum.inl
  let second : ∀ s, RVVariables (Fin n) s → V s
    | .vf => id
    | .rv => Sum.inr
  let C := {v : Fin n ⊕ Fin n → Residue O | v ∘ Sum.inl ∈ A ∧ v ∘ Sum.inr ∈ A}
  have dd : SortedDefinableOver M Q {w : ∀ s, V s → Z s | w .rv ∈ embeddedResidueSet O C} := by
    convert (dA.pullback_relabel first).inter (dA.pullback_relabel second) using 1
    ext w
    change w .rv ∈ embeddedResidueSet O C ↔
      w .rv ∘ Sum.inl ∈ embeddedResidueSet O A ∧ w .rv ∘ Sum.inr ∈ embeddedResidueSet O A
    simp only [embeddedResidueSet_eq_image]
    constructor
    · rintro ⟨v,⟨ha,hb⟩,e⟩
      exact ⟨⟨v ∘ Sum.inl,ha,funext fun i => congrFun e (.inl i)⟩,
        ⟨v ∘ Sum.inr,hb,funext fun i => congrFun e (.inr i)⟩⟩
    · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
      refine ⟨Sum.elim a b,⟨ha,hb⟩,funext fun i => ?_⟩
      cases i with
      | inl i => exact congrFun ea i
      | inr i => exact congrFun eb i
  let e (j : J) (a b : Fin n → Residue O) := unsignedValue O (R j a) = unsignedValue O (R j b)
  have overlap {I : Type} {D H : Set (I → Residue O)} :
      embeddedResidueSet O (D ∩ H) = embeddedResidueSet O D ∩ embeddedResidueSet O H := by
    simp only [embeddedResidueSet_eq_image]
    exact Set.image_inter (fun _ _ h => funext fun i => residueRV_injective O (congrFun h i))
  have dInt := sorted_residue_fiber_interior O hO power Q (fun a b => a ∈ A ∧ b ∈ A)
    (fun a ha => nonzero a ha.1) dd
  have dGood (j : J) := sorted_residue_fiber_interior O hO power Q
    (fun a b => (a ∈ A ∧ b ∈ A) ∧ e j a b) (fun a ha => nonzero a ha.1.1) (by
      let E := {v : Fin n ⊕ Fin n → Residue O | e j (v ∘ Sum.inl) (v ∘ Sum.inr)}
      change SortedDefinableOver M Q {w : ∀ s, V s → Z s | w .rv ∈ embeddedResidueSet O (C ∩ E)}
      rw [overlap]
      exact dd.inter (sorted_definable_jet_value_equality O hO power (R j) (graphs j j.property)))
  convert dInt.inter (SortedDefinableOver.iInter dGood) using 1
  ext w
  rw [mem_inter_iff,mem_iInter]
  simp only [mem_ofPred_eq,embeddedResidueSet_eq_image]
  constructor
  · rintro ⟨a,⟨int,all⟩,eq⟩
    have int' : a ∈ interior {b | a ∈ A ∧ b ∈ A} :=
      interior_mono (t := {b | a ∈ A ∧ b ∈ A}) (fun _ ht => ⟨interior_subset int,ht⟩) int
    refine ⟨⟨a,int',eq⟩,fun j => ?_⟩
    have inc : {b | b ∈ A ∧ e j a b} ⊆ {b | (a ∈ A ∧ b ∈ A) ∧ e j a b} :=
      fun _ ht => ⟨⟨interior_subset int,ht.1⟩,ht.2⟩
    exact ⟨a,interior_mono inc (all j j.property),eq⟩
  · rintro ⟨⟨a,ha,ea⟩,all⟩
    refine ⟨a,⟨interior_mono (fun _ h => h.2) ha,fun q hq => ?_⟩,ea⟩
    obtain ⟨b,hb,eb⟩ := all ⟨q,hq⟩
    have eq : b = a := funext fun i => residueRV_injective O (congrFun (eb.trans ea.symm) i)
    subst b
    have inc : {b | (a ∈ A ∧ b ∈ A) ∧ e ⟨q,hq⟩ a b} ⊆ {b | b ∈ A ∧ e ⟨q,hq⟩ a b} :=
      fun _ ht => ⟨ht.1.2,ht.2⟩
    exact interior_mono inc hb

/-- Lemma 3.31 with the value loci derived from the definable RV
contractions. The maps carry their own derivative and smoothness
hypotheses, as in the manuscript. -/
theorem contracted_definable_order_jets_of_RV_graphs
    [TopologicalSpace K] [OrderTopology K] (F : OrderedFieldTerms L)
    (p : Fin n → ℕ) (A : Set (Fin n → Residue O))
    (f : (Fin n → ℕ) → (Fin n → K) → K) (R : (Fin n → ℕ) → (Fin n → Residue O) → RV0 O)
    (dA : (univ : Set (Residue O)).Definable L A)
    (contract : ∀ q ≤ p, ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ A →
      rv O (f q (Subtype.val ∘ a)) = R q (IsLocalRing.residue O ∘ a))
    (base : ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ A → f 0 (Subtype.val ∘ a) ∈ O)
    {JG JH : Language} [JG.Structure O.ValueGroupˣ] [JH.Structure (Residue O)]
    {values : Set O.ValueGroupˣ} {residues : Set (Residue O)}
    (C : SortedSubstructure M)
    (fixedA : SortedDefinableOver M C.carrier {w : ∀ s, RVVariables (Fin n) s → Z s |
      w .rv ∈ embeddedResidueSet O A})
    (nonzero : ∀ a ∈ A, ∀ i, a i ≠ 0)
    (P : RVCoordinatePresentation M JG JH values residues)
    (S : RVValueSection O) (decode : ∀ γ a, P.decode (γ,a) = S.join γ a)
    (qe : ∀ φ : SortedFormula L E (FullRVVariables C (Fin n ⊕ Unit)),
      ∃ χ : SortedFormula L E (FullRVVariables C (Fin n ⊕ Unit)), χ.IsQF ∧
        ∀ v, χ.realize M v ↔ φ.realize M v)
    (names : ∀ t : C.carrier .rv, (P.encode t.val).1 ∈ values ∧ (P.encode t.val).2 ∈ residues)
    (inputs : ∀ i : Fin n ⊕ Unit, SplitDefinable JG JH values residues
      (splitTermGraph (fun x : SplitAssignment O.ValueGroupˣ (Residue O) (Fin n ⊕ Unit) =>
        P.encode (P.decode (x.1 i,x.2 i)))))
    (induced : HasInducedResidueDefinability O M)
    (graphs : ∀ q ≤ p, SortedDefinableOver M C.carrier
      {w : ∀ s, RVVariables (Fin n ⊕ Unit) s → Z s |
        ∃ a : Fin n → Residue O, w .rv ∘ Sum.inl = residueRV O ∘ a ∧ w .rv (.inr ()) = R q a})
    (derivative : ∀ q ≤ p, ∀ i, q i ≠ 0 → ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ A →
      HasOrderDerivativeAt
        (fun y => f (Function.update q i (q i-1)) (Function.update (Subtype.val ∘ a) i y)) (a i : K)
        (f q (Subtype.val ∘ a)))
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L) :
    letI := convexStructure O L
    letI := residueLinearOrder O hO
    letI := residueOrderTopology O hO
    InterpretsOrderedFieldTerms (A := Residue O) F →
    (∀ D : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L D → IsNowhereDense (frontier D)) →
    (∀ g : K → K, (univ : Set K).DefinableFun (convexLanguage L) (fun a : Fin 1 → K => g (a 0)) →
      ∃ (N : ℕ) (b : Fin N → K → K),
        (∀ j, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => b j (a 0))) ∧ ∀ x, ∃ j, b j x = g x) →
    (∀ q ≤ p, (univ : Set K).DefinableFun (convexLanguage L) (f q)) →
    (∀ q ≤ p, ∀ (a : Fin n → O) i l u,
      MapsTo (Function.update (IsLocalRing.residue O ∘ a) i) (Ioo l u) A →
      SmoothSliceChart O hO (Ioo l u)
        (fun y => f q (Subtype.val ∘ Function.update a i y))
        (fun s => R q (Function.update (IsLocalRing.residue O ∘ a) i s))) →
    ∃ W ⊆ A, (univ : Set (Residue O)).Definable L W ∧
      SortedDefinableOver M C.carrier {w : ∀ s, RVVariables (Fin n) s → Z s |
        w .rv ∈ embeddedResidueSet O W} ∧ IsOpen W ∧
      projectionDimensionWithBot (A \ W) < (n : WithBot ℕ) ∧
      (∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W →
        (∀ q ≤ p, f q (Subtype.val ∘ a) ∈ O) ∧
        ∀ q ≤ p, ∀ i, q i ≠ 0 →
          let j := Function.update q i (q i-1)
          let t := IsLocalRing.residue O ∘ a
          AdjacentComparison O hO (fun y => f j (Subtype.val ∘ Function.update a i y))
            (fun y => f q (Subtype.val ∘ Function.update a i y))
            (fun s => R j (Function.update t i s)) (a i) ∧
          HasOrderDerivativeAt (fun s => rvResidue O (R j (Function.update t i s))) (t i) (rvResidue O (R q t))) ∧
      (∀ t ∈ W, ∀ w, wordIndex w ≤ p →
        rvResidue O (R (wordIndex w) t) = iteratedOrderPartial (fun u => rvResidue O (R 0 u)) w t) ∧
      ((∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W → ∀ q ≤ p, ∀ i, q i ≠ 0 →
        ¬ (f q (Subtype.val ∘ a) = 0 ∨ O.valuation (f q (Subtype.val ∘ a)) <
          O.valuation (f (Function.update q i (q i-1)) (Subtype.val ∘ a)))) →
        ∀ t ∈ W, ∀ c : K, c ≠ 0 → unsignedValue O (R 0 t) = O.valuation c →
        ∀ w, wordIndex w ≤ p → R (wordIndex w) t = rv O c * residueRV O
          (iteratedOrderPartial (fun u => scaledResidue O (R 0 u) c) w t)) := by
  letI := convexStructure O L
  letI := residueLinearOrder O hO
  letI := residueOrderTopology O hO
  intro hFR front branches defF smooth
  have fin (q) (hq : q ≤ p) : ((unsignedValue O ∘ R q) '' A).Finite := by
    have h := finite_jet_value_image_of_RV_graph O hO power C P S decode qe names inputs univ (R q)
      (by simpa only [mem_univ,true_and] using graphs q hq)
    exact h.subset (image_mono (subset_univ _))
  have eq (q) (hq : q ≤ p) : (univ : Set (Residue O)).Definable L
      {w : Fin n ⊕ Fin n → Residue O | unsignedValue O (R q (w ∘ Sum.inl)) =
        unsignedValue O (R q (w ∘ Sum.inr))} :=
    definable_jet_value_equality O hO power induced (R q)
      ((graphs q hq).mono (fun _ => subset_univ _))
  obtain ⟨W,sub,dW,op,dim,locus,identities⟩ := contracted_definable_order_jets O hO F p A f R dA
    contract base fin eq derivative weak pure hFR front branches defF smooth
  refine ⟨W,sub,dW,?_,op,dim,identities⟩
  rw [show W = _ from Set.ext locus]
  exact fixed_base_jet_value_locus O hO power p A R nonzero fixedA graphs

end GeneralizedEuler.Section3
