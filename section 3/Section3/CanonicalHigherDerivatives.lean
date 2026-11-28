module

public import Section3.CanonicalDerivativeComparison
public import Section3.PureResidueLifts
public import Section3.DifferentialPolynomial
import all Section3.CanonicalDerivativeComparison
import all Section3.IteratedReduction
import all Section2.RecoveredValuedField

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {L : Language} [L.Structure K]
  (O : ValuationSubring K) [hO : Fact (IsOrderConvex O)] [L.Structure (Residue O)] {n : ℕ}

noncomputable local instance higherResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out
local instance higherResidueRing : IsOrderedRing (Residue O) := residue_isOrderedRing O hO.out
noncomputable local instance higherResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out
local instance higherResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-- Residue reduction on every representative of the specified labels. -/
@[expose] def ReducesOn (W : Set (Fin n → Residue O))
    (f : (Fin n → K) → K) (g : (Fin n → Residue O) → Residue O) : Prop :=
  ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W →
    ∃ u : O, (u : K) = f (Subtype.val ∘ a) ∧ IsLocalRing.residue O u = g (IsLocalRing.residue O ∘ a)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] hO in
theorem ReducesOn.mono {U W : Set (Fin n → Residue O)}
    {f : (Fin n → K) → K} {g : (Fin n → Residue O) → Residue O}
    (h : ReducesOn O W f g) (sub : U ⊆ W) : ReducesOn O U f g :=
  fun a ha => h a (sub ha)

variable (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
  {E : Type*} (power : E → RV0 O → RV0 O)

include hF in
/-- Apply the finite pure branch theorem to a scalar map given in the
valued-field language, including graphs of intrinsic partial derivatives. -/
theorem pure_branches_of_valued_graph {P : Set K}
    (only : ∀ {k} (r : L.Relations k), ∃ e : k = 2, e ▸ r = F.le)
    (qe : ∀ φ : SortedFormula L E (FunctionGraphVars
      (P ⊕ Fin n) PEmpty.{u+1}),
      ∃ ψ : SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) PEmpty.{u+1}),
        ψ.IsQF ∧ ∀ v, ψ.realize (canonicalStructure (L := L) O hO.out power) v ↔
          φ.realize (canonicalStructure (L := L) O hO.out power) v)
    {ε : K} (pos : 0 < ε) (small : O.valuation ε < 1)
    (critical : ∀ T : Finset (L.Term (Option (P ⊕ Fin n))),
      ∃ (N : ℕ) (C : ((P ⊕ Fin n) → K) → Finset K),
        (∅ : Set K).Definable L {v : Option (P ⊕ Fin n) → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ N) ∧
        ∀ a (j : T), criticalSet (fun y => j.val.realize (Option.elim · y a)) ⊆ C a)
    (f : (Fin n → K) → K) :
    letI := convexStructure O L
    P.DefinableFun (convexLanguage L) f →
    ∃ (N : ℕ) (b : Fin N → (Fin n → K) → K),
      (∀ j, P.DefinableFun L (b j)) ∧ ∀ a, ∃ j, b j a = f a := by
  letI := convexStructure O L
  intro df
  let M := canonicalStructure (L := L) O hO.out power
  let V := FunctionGraphVars (P ⊕ Fin n) PEmpty.{u+1}
  obtain ⟨φ,truth⟩ := Set.definable_iff_exists_formula_sum.mp df
  let names : P ⊕ Option (Fin n) → SortedTerm L E V .vf
    | .inl p => .var (some (.inl p))
    | .inr none => .var none
    | .inr (some i) => .var (some (.inr i))
  let G := liftValuedFormula F.minusOne φ (Sum.elim names Fin.elim0)
  have unique (a : Fin n → K) (y : K) :
      G.realize M (graphAssignment O (Sum.elim Subtype.val a) PEmpty.elim y) ↔ y = f a := by
    change (liftValuedFormula F.minusOne φ (Sum.elim names Fin.elim0)).realize M _ ↔ _
    rw [realize_liftValuedFormula, recoveredValuedStructure_canonical_eq O hO.out power F.minusOne
      hF.realize_minusOne, Formula.boundedFormula_realize_eq_realize]
    let z : Option (Fin n) → K := (Option.elim · y a)
    have eq : (fun i => (Sum.elim names Fin.elim0 (.inl i)).realize M
        (graphAssignment O (Sum.elim Subtype.val a) PEmpty.elim y)) = Sum.elim Subtype.val z := by
      funext i
      rcases i with p | (_ | j) <;> rfl
    rw [eq]
    have h := Set.ext_iff.mp truth z
    exact h.symm.trans eq_comm
  obtain ⟨N,b,dB,select⟩ := pure_field_candidates_of_qe O hO.out power F hF only G (qe G) pos small critical
  let args (a : Fin n → K) : P ⊕ Fin n → K := Sum.elim Subtype.val a
  have defs (j : Fin N) : P.DefinableFun L (fun a => b j (args a)) := by
    obtain ⟨θ,hθ⟩ := empty_definable_iff.mp (dB j)
    let rename : Option (P ⊕ Fin n) → P ⊕ Option (Fin n)
      | none => .inr none
      | some (.inl p) => .inl p
      | some (.inr i) => .inr (some i)
    refine Set.definable_iff_exists_formula_sum.mpr ⟨θ.relabel rename,Set.ext fun x => ?_⟩
    rw [Set.mem_ofPred_eq,Formula.realize_relabel]
    have inputs : (Sum.elim Subtype.val x ∘ rename) ∘ some = args (x ∘ some) := by
      funext i
      cases i <;> rfl
    have h := Set.ext_iff.mp hθ (Sum.elim Subtype.val x ∘ rename)
    rw [Set.mem_ofPred_eq] at h
    rw [Function.tupleGraph,Set.mem_ofPred_eq,inputs] at h
    exact h
  exact ⟨N,fun j a => b j (args a),defs,
    fun a => select (args a) PEmpty.elim (f a) (unique a)⟩

/-- Ordinary generic continuity of definable residue functions, in the
form supplied by o-minimal continuity cell decomposition. -/
@[expose] def HasGenericResidueContinuity (n : ℕ) : Prop :=
  ∀ g : (Fin n → Residue O) → Residue O, (univ : Set (Residue O)).DefinableFun L g →
    ∃ U : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L U ∧ IsOpen U ∧
      IsNowhereDense Uᶜ ∧ ContinuousOn g U

include hF in
/-- The generic identity for one actual coordinate derivative on every
field representative of a surviving residue label. -/
theorem reduce_first_partial_on_open_locus
    (hFR : InterpretsOrderedFieldTerms (A := Residue O) F)
    (e : Residue O ↪ₑ[L] K) (integral : ∀ r, e r ∈ O)
    (sectionEq : ∀ r, IsLocalRing.residue O ⟨e r, integral r⟩ = r)
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO.out power))
    (tame : ∀ B : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L B →
      interior B = ∅ → IsNowhereDense B)
    (bound : letI := rvOrderTopology O hO.out
      letI := convexStructure O L
      ∀ B : Set (Fin n → K), (univ : Set K).Definable (convexLanguage L) B →
        projectionDimensionWithBot (rvBoundary (fun a => rv O ∘ a) B) < (n : WithBot ℕ))
    (generic : HasGenericResidueContinuity (L := L) O n)
    (defClosure : ∀ B : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L B →
      (univ : Set (Residue O)).Definable L (closure B))
    (f : (Fin n → K) → K) (g : (Fin n → Residue O) → Residue O)
    (dg : (univ : Set (Residue O)).DefinableFun L g)
    {N : ℕ} (branches : Fin N → (Fin n → K) → K)
    (db : ∀ j, (univ : Set K).DefinableFun L (branches j))
    (cover : ∀ a, ∃ j, branches j a = f a)
    (W : Set (Fin n → Residue O)) (dW : (univ : Set (Residue O)).Definable L W)
    (op : IsOpen W) (nz : ∀ t ∈ W, ∀ j, t j ≠ 0) (red : ReducesOn O W f g)
    (i : Fin n) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) f →
    ∃ U ⊆ W, (univ : Set (Residue O)).Definable L U ∧ IsOpen U ∧ IsNowhereDense (W \ U) ∧
      ReducesOn O U (orderPartial i f) (orderPartial i g) ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U →
        HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y)) (a i : K)
          (orderPartial i f (Subtype.val ∘ a)) := by
  letI := convexStructure O L
  intro df
  obtain ⟨C,dC,oC,tC,cG⟩ := generic g dg
  obtain ⟨D,dD,oD,tD,cP⟩ := generic (orderPartial i g) (definable_orderPartial F hFR g dg i)
  obtain ⟨G,dG,rG,rP⟩ := exists_pure_lift_reducing_partials O F hFR hF e integral sectionEq g dg
  let V := W ∩ C ∩ D
  have dV : (univ : Set (Residue O)).Definable L V := (dW.inter dC).inter dD
  obtain ⟨B,_,dB,tB,good⟩ := compare_first_partial_to_residue O F hF power weak pure
    induced tame bound i V dV (fun t ht => nz t ht.1.1) f G dG branches db cover (orderPartial i g)
    (fun a ha => by
      obtain ⟨u,hu,hru⟩ := red a ha.1.1
      obtain ⟨v,hv,hrv⟩ := rG a ((cG _ ha.1.2).continuousAt (oC.mem_nhds ha.1.2))
      exact ⟨u,v,hu,hv,hru.trans hrv.symm⟩)
    (fun a ha => rP i a ((cP _ ha.2).continuousAt (oD.mem_nhds ha.2))) df
  let U := V \ closure B
  have tUB : IsNowhereDense (Cᶜ ∪ Dᶜ ∪ closure B) := (tC.union tD).union tB.closure
  have thin : IsNowhereDense (W \ U) := tUB.mono (by
    intro x hx
    by_cases hc : x ∈ C
    · by_cases hd : x ∈ D
      · exact Or.inr (by
          by_contra hb
          exact hx.2 ⟨⟨⟨hx.1,hc⟩,hd⟩,hb⟩)
      · exact Or.inl (Or.inr hd)
    · exact Or.inl (Or.inl hc))
  have actual (a : Fin n → O) (ha : IsLocalRing.residue O ∘ a ∈ U) :=
    good a ⟨ha.1,fun hb => ha.2 (subset_closure hb)⟩
  refine ⟨U,fun _ h => h.1.1.1,dV.sdiff (defClosure B dB),
    ((op.inter oC).inter oD).sdiff isClosed_closure,thin,?_,?_⟩
  · intro a ha
    obtain ⟨u,du,ru⟩ := actual a ha
    exact ⟨u,(orderPartial_eq_of_derivative du).symm,ru⟩
  · intro a ha
    obtain ⟨u,du,_⟩ := actual a ha
    rwa [orderPartial_eq_of_derivative du]

/-- All partials occurring in this ordered differentiation exist at the point. -/
@[expose] def HasActualWordAt (f : (Fin n → K) → K) (a : Fin n → K) : List (Fin n) → Prop
  | [] => True
  | i :: w => HasActualWordAt f a w ∧
      HasOrderDerivativeAt (fun y => iteratedOrderPartial f w (Function.update a i y))
        (a i) (iteratedOrderPartial f (i :: w) a)

section Iteration

variable (hFR : InterpretsOrderedFieldTerms (A := Residue O) F)
  (e : Residue O ↪ₑ[L] K) (integral : ∀ r, e r ∈ O)
  (sectionEq : ∀ r, IsLocalRing.residue O ⟨e r, integral r⟩ = r)
  (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
  (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO.out power))
  (tame : ∀ B : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L B →
    interior B = ∅ → IsNowhereDense B)
  (bound : letI := rvOrderTopology O hO.out
    letI := convexStructure O L
    ∀ B : Set (Fin n → K), (univ : Set K).Definable (convexLanguage L) B →
      projectionDimensionWithBot (rvBoundary (fun a => rv O ∘ a) B) < (n : WithBot ℕ))
  (generic : HasGenericResidueContinuity (L := L) O n)
  (defClosure : ∀ B : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L B →
    (univ : Set (Residue O)).Definable L (closure B))
  (finiteBranches : letI := convexStructure O L
    ∀ f : (Fin n → K) → K, (univ : Set K).DefinableFun (convexLanguage L) f →
    ∃ (N : ℕ) (b : Fin N → (Fin n → K) → K),
      (∀ j, (univ : Set K).DefinableFun L (b j)) ∧ ∀ a, ∃ j, b j a = f a)

include hF hFR e integral sectionEq weak pure induced tame bound generic defClosure finiteBranches in
/-- Iteration works with the intrinsic order partials of the two maps. -/
theorem reduce_iterated_partial_on_open_locus
    (W : Set (Fin n → Residue O)) (dW : (univ : Set (Residue O)).Definable L W)
    (op : IsOpen W) (nz : ∀ t ∈ W, ∀ j, t j ≠ 0)
    (f : (Fin n → K) → K) (g : (Fin n → Residue O) → Residue O)
    (dg : (univ : Set (Residue O)).DefinableFun L g) (red : ReducesOn O W f g) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) f →
    ∀ w : List (Fin n), ∃ U ⊆ W, (univ : Set (Residue O)).Definable L U ∧ IsOpen U ∧
      IsNowhereDense (W \ U) ∧ ReducesOn O U (iteratedOrderPartial f w) (iteratedOrderPartial g w) ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U → HasActualWordAt f (Subtype.val ∘ a) w := by
  letI := convexStructure O L
  intro df w
  have defField : ∀ w, (univ : Set K).DefinableFun (convexLanguage L) (iteratedOrderPartial f w) := by
    intro w
    induction w with
    | nil => exact df
    | cons i w ih => exact definable_orderPartial F.valued (hF.valued O) _ ih i
  have defResidue : ∀ w, (univ : Set (Residue O)).DefinableFun L (iteratedOrderPartial g w) := by
    intro w
    induction w with
    | nil => exact dg
    | cons i w ih => exact definable_orderPartial F hFR _ ih i
  induction w with
  | nil => exact ⟨W,Subset.rfl,dW,op,by simp,red,fun _ _ => trivial⟩
  | cons i w ih =>
    obtain ⟨V,sub,dV,oV,tV,rV,aV⟩ := ih
    obtain ⟨N,b,db,cover⟩ := finiteBranches _ (defField w)
    obtain ⟨U,uV,dU,oU,thin,reduce,actual⟩ := reduce_first_partial_on_open_locus O F hF power hFR
      e integral sectionEq weak pure induced tame bound generic defClosure _ _ (defResidue w)
      b db cover V dV oV (fun t ht => nz t (sub ht)) rV i (defField w)
    have thin' : IsNowhereDense (W \ U) := (tV.union thin).mono (by
      intro t ht
      by_cases h : t ∈ V
      · exact Or.inr ⟨h,ht.2⟩
      · exact Or.inl ⟨ht.1,h⟩)
    exact ⟨U,uV.trans sub,dU,oU,thin',reduce,fun a ha => ⟨aV a (uV ha),actual a ha⟩⟩

include hF hFR e integral sectionEq weak pure induced tame bound generic defClosure finiteBranches in
/-- Corollary 3.32 for finitely many components and derivative words.
Every named coefficient and derivative reduces on the same open locus. -/
theorem reduce_differential_polynomial_of_definable_graphs
    {J : Type*} [Finite J] (W : Set (Fin n → Residue O))
    (dW : (univ : Set (Residue O)).Definable L W) (op : IsOpen W)
    (nz : ∀ t ∈ W, ∀ j, t j ≠ 0)
    (f : J → (Fin n → K) → K) (g : J → (Fin n → Residue O) → Residue O)
    (dg : ∀ j, (univ : Set (Residue O)).DefinableFun L (g j))
    (red : ∀ j, ReducesOn O W (f j) (g j))
    (w : J → List (Fin n))
    (poly : (Fin n → O) → MvPolynomial J O) (coeff : (Fin n → Residue O) → MvPolynomial J (Residue O))
    (contract : ∀ a, IsLocalRing.residue O ∘ a ∈ W → MvPolynomial.map (IsLocalRing.residue O) (poly a) =
      coeff (IsLocalRing.residue O ∘ a)) :
    letI := convexStructure O L
    (∀ j, (univ : Set K).DefinableFun (convexLanguage L) (f j)) →
    ∃ V ⊆ W, (univ : Set (Residue O)).Definable L V ∧ IsOpen (W \ V) ∧
      projectionDimensionWithBot V < (n : WithBot ℕ) ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W \ V →
        ∃ x : J → O, (∀ j, (x j : K) = iteratedOrderPartial (f j) (w j) (Subtype.val ∘ a) ∧
          HasActualWordAt (f j) (Subtype.val ∘ a) (w j) ∧
          IsLocalRing.residue O (x j) = iteratedOrderPartial (g j) (w j) (IsLocalRing.residue O ∘ a)) ∧
          IsLocalRing.residue O (MvPolynomial.eval x (poly a)) =
            MvPolynomial.eval (fun j => iteratedOrderPartial (g j) (w j) (IsLocalRing.residue O ∘ a))
              (coeff (IsLocalRing.residue O ∘ a)) := by
  letI := convexStructure O L
  intro df
  classical
  choose U sub dU oU thin agree actual using fun j =>
    reduce_iterated_partial_on_open_locus O F hF power hFR e integral sectionEq
      weak pure induced tame bound generic defClosure finiteBranches W dW op nz (f j) (g j) (dg j)
      (red j) (df j) (w j)
  let V := ⋃ j, W \ U j
  have small : IsNowhereDense V := IsNowhereDense.iUnion thin
  have eq : W \ V = W ∩ ⋂ j, U j := by
    ext t
    constructor
    · intro ht
      refine ⟨ht.1,mem_iInter.mpr (fun j => ?_)⟩
      by_contra no
      exact ht.2 (mem_iUnion_of_mem j ⟨ht.1,no⟩)
    · rintro ⟨ht,all⟩
      exact ⟨ht,fun h => by
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact hj.2 (mem_iInter.mp all j)⟩
  refine ⟨V,iUnion_subset (fun _ => sdiff_subset),definable_iUnion_of_finite (fun j => dW.sdiff (dU j)),
    eq ▸ op.inter (isOpen_iInter_of_finite oU),
    dimensionWithBot_lt_arity_iff.mpr
      (eq_empty_of_subset_empty ((interior_mono subset_closure).trans small.subset)),?_⟩
  intro a ha
  have good (j : J) : IsLocalRing.residue O ∘ a ∈ U j := by
    rw [eq] at ha
    exact mem_iInter.mp ha.2 j
  choose x hx hr using fun j => agree j a (good j)
  refine ⟨x,fun j => ⟨hx j,actual j a (good j),hr j⟩,?_⟩
  rw [← contract a ha.1]
  exact residue_differential_polynomial O _ _ _ hr

end Iteration

end GeneralizedEuler.Section3
