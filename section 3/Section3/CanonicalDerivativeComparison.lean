module

public import Section3.FieldCalculusDefinability
public import Section3.RegularOrientation
import all Section2.ContinuousDefinitions
import all Section3.IteratedReduction
import all Section3.DefinableBoundary
import all Section3.RegularOrientation

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set FirstOrder FirstOrder.Language

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

private def fieldPartialExists (i : Fin n) (f : (Fin n → K) → K) (x : Fin n → K) : Prop :=
  ∃ d, HasOrderDerivativeAt (fun y => f (Function.update x i y)) (x i) d

private def derivativeComparisonFailure (O : ValuationSubring K) (i : Fin n)
    (f g : (Fin n → K) → K) : Set (Fin n → K) :=
  {a | (∀ j, O.valuation (a j) = 1) ∧
    ((¬fieldPartialExists i f a) ∨ (¬fieldPartialExists i g a) ∨
      (O.valuation (f a - g a) < 1 ∧
        1 ≤ O.valuation (orderPartial i (fun x => f x - g x) a)))}

variable {L : Language} [L.Structure K] (O : ValuationSubring K)
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

include hF

omit [IsStrictOrderedRing K] in
private theorem definable_units_tuple :
    letI := convexStructure O L
    (univ : Set K).Definable (convexLanguage L) {a : Fin n → K | ∀ i, O.valuation (a i) = 1} := by
  letI := convexStructure O L
  have integral (j : Fin n) : (univ : Set K).Definable (convexLanguage L) {a : Fin n → K | a j ∈ O} := by
    apply Set.Definable.mono (B := univ) _ (empty_subset _)
    apply empty_definable_iff.mpr
    exact ⟨valuationRingFormula (Term.var j),Set.ext fun _ =>
      (realize_valuationRingFormula O (.var j) _).symm⟩
  have one (j : Fin n) : (univ : Set K).Definable (convexLanguage L)
      {a : Fin n → K | O.valuation (a j) = 1} := by
    have lt := definable_valuation_lt_one O (P := univ) F hF (g := fun a : Fin n → K => a j)
      (DefinableFun.proj (convexLanguage L))
    convert (integral j).sdiff lt using 1
    ext a
    exact ⟨fun h => ⟨(O.valuation_le_one_iff _).mp h.le,h.not_lt⟩,
      fun h => ((O.valuation_le_one_iff _).mpr h.1).antisymm (le_of_not_gt h.2)⟩
  convert definable_iInter_of_finite one using 1
  ext a
  change (∀ i : Fin n, O.valuation (a i) = 1) ↔ a ∈ ⋂ i, {a | O.valuation (a i) = 1}
  simp only [mem_iInter,mem_ofPred_eq]

private theorem definable_derivativeComparisonFailure (i : Fin n) (f g : (Fin n → K) → K) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) f →
    (univ : Set K).DefinableFun (convexLanguage L) g →
    (univ : Set K).Definable (convexLanguage L) (derivativeComparisonFailure O i f g) := by
  letI := convexStructure O L
  intro df dg
  let S := convexLanguage L
  let h (x : Fin n → K) := f x - g x
  have dh : (univ : Set K).DefinableFun S h :=
    definable_sub_of_definableFunctions F.valued (hF.valued O) df dg
  have hasF := definable_exists_orderPartial F.valued (hF.valued O) f df i
  have hasG := definable_exists_orderPartial F.valued (hF.valued O) g dg i
  have small := definable_valuation_lt_one O F hF dh
  have slope := definable_valuation_lt_one O F hF (definable_orderPartial F.valued (hF.valued O) h dh i)
  have defn := (definable_units_tuple (L := L) O F hF).inter
    (hasF.compl.union (hasG.compl.union (small.sdiff slope)))
  convert defn using 1
  ext a
  simp [derivativeComparisonFailure,fieldPartialExists,h,not_lt]

section Slices

variable [TopologicalSpace K] [OrderTopology K]

/-- All failed comparisons on a unary slice have finitely many residue
labels. The failures include the points where either actual derivative
is missing. -/
private theorem finite_derivativeComparisonFailure_slice
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
    (i : Fin n) (f g : (Fin n → K) → K) (G : Set K)
    (defG : G.DefinableFun L g)
    {J : Type*} [Finite J] (branches : J → (Fin n → K) → K)
    (defBranches : ∀ j, (univ : Set K).DefinableFun L (branches j))
    (cover : ∀ x, ∃ j, branches j x = f x) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) f →
    ∀ a : Fin n → O, (IsLocalRing.residue O ''
        {y : O | Subtype.val ∘ Function.update a i y ∈ derivativeComparisonFailure O i f g}).Finite := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  intro df a
  let x₀ := (Subtype.val : O → K) ∘ a
  let up (t : K) := Function.update x₀ i t
  let h (x : Fin n → K) := f x - g x
  let f₁ (x : K) := f (up x)
  let g₁ (x : K) := g (up x)
  let h₁ (x : K) := h (up x)
  let b (j : J) (x : K) := branches j (up x)
  let E_f := {x | ¬∃ d, HasOrderDerivativeAt f₁ x d}
  let E_g := {x | ¬∃ d, HasOrderDerivativeAt g₁ x d}
  let B := {x : K | (∀ j, O.valuation (up x j) = 1) ∧
    O.valuation (h₁ x) < 1 ∧ 1 ≤ O.valuation (orderPartial i h (up x))}
  have df₁ : (univ : Set K).DefinableFun (convexLanguage L) (fun x : Fin 1 → K => f₁ (x 0)) :=
    df.comp (definableMap_field_update x₀ i)
  have dg₁ : (univ : Set K).DefinableFun L (fun x : Fin 1 → K => g₁ (x 0)) :=
    (defG.mono (subset_univ _)).comp (definableMap_field_update x₀ i)
  have db₁ (j) : (univ : Set K).DefinableFun L (fun x : Fin 1 → K => b j (x 0)) :=
    (defBranches j).comp (definableMap_field_update x₀ i)
  let Gv : (univ : Set K).DefinableFun (convexLanguage L) g :=
    Set.Definable.map_expansion (defG.mono (subset_univ _)) LHom.sumInl
  have dh : (univ : Set K).DefinableFun (convexLanguage L) h :=
    definable_sub_of_definableFunctions F.valued (hF.valued O) df Gv
  have defBad := Set.Definable.preimage_map (definableMap_field_update (L := convexLanguage L) x₀ i)
      ((definable_units_tuple (L := L) O F hF).inter
      ((definable_valuation_lt_one O F hF dh).sdiff
        (definable_valuation_lt_one O F hF (definable_orderPartial F.valued (hF.valued O) h dh i))))
  have defB : (univ : Set K).Definable₁ (convexLanguage L) B := by
    change (univ : Set K).Definable (convexLanguage L) {x : Fin 1 → K | x 0 ∈ B}
    convert defBad using 1
    ext t
    simp [B,up,h₁,not_lt]
  have equiv (x : K) (v : K) : Function.update (up x) i v = up v := by
    funext j
    by_cases eq : j = i
    · subst j
      simp [up]
    · simp [up,Function.update_of_ne eq]
  have actual (x : K) (d : K) (hd : HasOrderDerivativeAt h₁ x d) : orderPartial i h (up x) = d := by
    apply orderPartial_eq_of_derivative
    simpa only [equiv,up,Function.update_self,h₁] using hd
  have finiteEF : E_f.Finite :=
    finite_nondifferentiable_of_mixed_unary_branches O weak pure f₁ b db₁ (fun x => cover (up x)) df₁
  have finiteEG : E_g.Finite := (pure g₁ dg₁).1
  have finiteB := finite_residue_image_of_mixed_unary_branches O F hF weak pure B
    (fun x hx => (O.valuation_le_one_iff _).mp (by simpa [up] using (hx.1 i).le)) h₁
    (fun j x => b j x - g₁ x)
    (fun j => definable_sub_of_definableFunctions F hF (db₁ j) dg₁)
    (fun x _ => by
      obtain ⟨j,hj⟩ := cover (up x)
      exact ⟨j,congrArg (fun v => v - g₁ x) hj⟩)
    (fun _ hx => hx.2.1)
    (fun x hx d hd => actual x d hd ▸ hx.2.2)
    defB (dh.comp (definableMap_field_update x₀ i))
  let p := IsLocalRing.residue O
  have first := ((finiteEF.union finiteEG).preimage Subtype.val_injective.injOn).image p
  apply (first.union finiteB).subset
  rintro _ ⟨y,hy,rfl⟩
  have eq : (Subtype.val : O → K) ∘ Function.update a i y = up y := by
    funext j
    by_cases eq : j = i
    · subst j
      simp [up]
    · simp [up, x₀,Function.update_of_ne eq]
  have upValue : (up (y : K)) i = y.val := by simp [up]
  simp only [mem_ofPred_eq,eq,derivativeComparisonFailure,fieldPartialExists,equiv,upValue] at hy
  rcases hy.2 with hBad | hBad | hBad
  · exact Or.inl ⟨y,Or.inl hBad,rfl⟩
  · exact Or.inl ⟨y,Or.inr hBad,rfl⟩
  · exact Or.inr ⟨y,⟨hy.1,hBad⟩,rfl⟩

end Slices

section ResidueComparison

variable [TopologicalSpace K] [OrderTopology K] [L.Structure (Residue O)]
  [hO : Fact (IsOrderConvex O)] {E : Type*} (power : E → RV0 O → RV0 O)

noncomputable local instance comparisonResidueOrder : LinearOrder (Residue O) :=
  residueLinearOrder O hO.out
local instance comparisonResidueRing : IsOrderedRing (Residue O) := residue_isOrderedRing O hO.out
noncomputable local instance comparisonResidueTopology : TopologicalSpace (Residue O) :=
  residueOrderTopology O hO.out

/-- For a residue-contracted component, the ordinary pure lift agrees
with the original first partial on every representative off a
lower-dimensional set. The exceptions also include every point where
the original partial fails to exist. -/
theorem compare_first_partial_to_residue
    (weak : HasValuedUnaryConvexity L O) (pure : HasPureUnaryCalculus (K := K) L)
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO.out power))
    (tame : ∀ B : Set (Fin n → Residue O), (univ : Set (Residue O)).Definable L B →
      interior B = ∅ → IsNowhereDense B)
    (bound : letI := rvOrderTopology O hO.out
      letI := convexStructure O L
      ∀ B : Set (Fin n → K), (univ : Set K).Definable (convexLanguage L) B →
        projectionDimensionWithBot (rvBoundary (fun a => rv O ∘ a) B) < (n : WithBot ℕ))
    (i : Fin n) (W : Set (Fin n → Residue O)) (dW : (univ : Set (Residue O)).Definable L W)
    (nonzero : ∀ t ∈ W, ∀ j, t j ≠ 0)
    (f g : (Fin n → K) → K) {P : Set K} (defg : P.DefinableFun L g)
    {J : Type*} [Finite J] (branches : J → (Fin n → K) → K)
    (defs : ∀ j, (univ : Set K).DefinableFun L (branches j))
    (cover : ∀ x, ∃ j, branches j x = f x)
    (slope : (Fin n → Residue O) → Residue O)
    (reduceValue : ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W →
      ∃ u v : O, (u : K) = f (Subtype.val ∘ a) ∧ (v : K) = g (Subtype.val ∘ a) ∧
        IsLocalRing.residue O u = IsLocalRing.residue O v)
    (reducePartial : ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W →
      ∃ u : O, (u : K) = orderPartial i g (Subtype.val ∘ a) ∧
        IsLocalRing.residue O u = slope (IsLocalRing.residue O ∘ a)) :
    letI := convexStructure O L
    (univ : Set K).DefinableFun (convexLanguage L) f →
    ∃ B ⊆ W, (univ : Set (Residue O)).Definable L B ∧ IsNowhereDense B ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ W \ B →
        ∃ u : O, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y))
          (a i : K) u ∧ IsLocalRing.residue O u = slope (IsLocalRing.residue O ∘ a) := by
  letI := convexStructure O L
  letI := rvOrderTopology O hO.out
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  intro df
  let p := IsLocalRing.residue O
  let S := derivativeComparisonFailure O i f g
  let A := {x : Fin n → O | Subtype.val ∘ x ∈ S}
  have inclusion_image : (fun x : Fin n → O => Subtype.val ∘ x) '' A = S := by
    ext z
    refine ⟨fun ⟨a,ha,h⟩ => h ▸ ha,fun hz => ?_⟩
    let a (j : Fin n) : O := ⟨z j,(O.valuation_le_one_iff _).mp (hz.1 j).le⟩
    exact ⟨a,hz,rfl⟩
  have defS : (univ : Set K).Definable (convexLanguage L) S :=
    definable_derivativeComparisonFailure O F hF i f g df
      (Set.Definable.map_expansion (defg.mono (subset_univ _)) LHom.sumInl)
  have nz (a : Fin n → O) (ha : a ∈ A) (j : Fin n) : p (a j) ≠ 0 := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    exact (O.valuation_eq_one_iff (a j)).mpr (ha.1 j)
  obtain ⟨defA,bd,interiorTame⟩ := residue_labels_of_rv_boundary_dim O power A nz _
    (inclusion_image.symm ▸ blockDefinable_vf_of_valued O hO.out power F hF defS) induced tame
    (inclusion_image.symm ▸ bound S defS)
  have thin : IsNowhereDense ((fun x => p ∘ x) '' A) :=
    nowhereDense_image_of_finite_coordinate_slices p IsLocalRing.residue_surjective i A
      (finite_derivativeComparisonFailure_slice O F hF weak pure i f g P defg branches defs cover df)
      bd interiorTame
  let B := W ∩ ((fun x => p ∘ x) '' A)
  refine ⟨B,inter_subset_left,dW.inter defA,thin.mono inter_subset_right,fun a ha => ?_⟩
  let x : Fin n → K := Subtype.val ∘ a
  have no : x ∉ S := fun h => ha.2 ⟨ha.1,a,h,rfl⟩
  have units (j : Fin n) : O.valuation (x j) = 1 :=
    (O.valuation_eq_one_iff (a j)).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (nonzero _ ha.1 j))
  obtain ⟨d,hd⟩ : fieldPartialExists i f x := by
    by_contra missing
    exact no ⟨units,Or.inl missing⟩
  obtain ⟨e,he⟩ : fieldPartialExists i g x := by
    by_contra missing
    exact no ⟨units,Or.inr (Or.inl missing)⟩
  obtain ⟨u,v,hu,hv,uv⟩ := reduceValue a ha.1
  have val : O.valuation (f x - g x) < 1 := by
    rw [← hv]
    exact (subtraction_small_iff_same_residue O _ v).mpr ⟨u,hu,uv⟩
  have der : HasOrderDerivativeAt (fun y => f (Function.update x i y) - g (Function.update x i y))
      (x i) (d - e) := orderDerivative_sub hd he
  have small : O.valuation (d - e) < 1 := by
    by_contra h
    exact no ⟨units,Or.inr (Or.inr ⟨val,
      (orderPartial_eq_of_derivative (i := i) (f := fun x => f x - g x) (x := x) der).symm ▸ le_of_not_gt h⟩)⟩
  obtain ⟨s,hs,red⟩ := reducePartial a ha.1
  rw [orderPartial_eq_of_derivative he] at hs
  obtain ⟨r,hr,same⟩ := (subtraction_small_iff_same_residue O d s).mp (hs.symm ▸ small)
  exact ⟨r,hr.symm ▸ hd,same.trans red⟩

local instance comparisonResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

/-- Corollary 3.33 from the canonically interpreted model. The only
valued-field results used here are 2.16, 3.3 and 3.26, together with
the ordinary residue section and tame-topology results. -/
theorem residue_orientation_of_definable_graphs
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
    (orientation : HasPeterzilStarchenkoOrientation (k := Residue O) L)
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le)
    {P J : Type v} [Finite P] (names : P → K) (labels : J → RV0 O)
    (φ : Fin n → SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) J))
    (qe : ∀ j, ∃ ψ : SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) J), ψ.IsQF ∧
      ∀ v, ψ.realize (canonicalStructure (L := L) O hO.out power) v ↔
        (φ j).realize (canonicalStructure (L := L) O hO.out power) v)
    {ε : K} (he : 0 < ε) (small : O.valuation ε < 1)
    (critical : ∀ T : Finset (L.Term (Option (P ⊕ Fin n))),
      ∃ (N : ℕ) (C : ((P ⊕ Fin n) → K) → Finset K),
        (∅ : Set K).Definable L {v : Option (P ⊕ Fin n) → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ N) ∧
        ∀ a (j : T), criticalSet (fun y => j.val.realize (Option.elim · y a)) ⊆ C a)
    {I : QuotientInterpretation (convexLanguage L) L E}
    (f : (Fin n → K) → Fin n → K)
    (defφ : ∀ j a y, (φ j).realize (canonicalStructure (L := L) O hO.out power)
      (graphAssignment O (Sum.elim names a) labels y) ↔ y = f a j)
    (U : Set (Fin n → Residue O)) (g : (Fin n → Residue O) → Fin n → Residue O)
    (dU : (univ : Set (Residue O)).Definable L U) (dg : (univ : Set (Residue O)).DefinableMap L g)
    (openU : IsOpen U) (connected : DefinablyConnectedDomain L U)
    (cont : ContinuousOn g U) (inj : LocallyInjectiveOn g U)
    (nonzero : ∀ t ∈ U, ∀ j, t j ≠ 0)
    (contracts : ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U →
      ∀ j, ∃ u : O, (u : K) = f (Subtype.val ∘ a) j ∧
        IsLocalRing.residue O u = g ((IsLocalRing.residue O) ∘ a) j) :
    letI := convexStructure O L
    ∀ (R : RealizesQuotientInterpretation I (A := K) (canonicalStructure (L := L) O hO.out power)),
      (∀ x, R.rep .vf x = x) →
      ∃ V ⊆ U, (univ : Set (Residue O)).Definable L V ∧ projectionDimensionWithBot V < (n : WithBot ℕ) ∧
        (∀ (a : Fin n → O), IsLocalRing.residue O ∘ a ∈ U \ V → ∀ i j,
          ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j) (a i : K) d) ∧
        ((∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U \ V →
          0 < (orderJacobian f (Subtype.val ∘ a)).det) ∨
          (∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U \ V →
            (orderJacobian f (Subtype.val ∘ a)).det < 0)) := by
  classical
  letI := convexStructure O L
  intro R idVF
  let p := IsLocalRing.residue O
  let W := U ∩ regularLocus g 1
  obtain ⟨defSing,thinSing,sign⟩ := orientation univ U g dU dg openU connected cont inj
  have dW : (univ : Set (Residue O)).Definable L W := by
    convert dU.sdiff defSing using 1
    ext t
    simp [W]
  obtain ⟨G,defG,redG⟩ := exists_pure_lift_on_regular_locus O F hFR hF e integral sectionEq dg
  have args : (univ : Set K).DefinableMap L (fun a : Fin n → K => Sum.elim names a) := by
    intro j
    rcases j with j | j
    · exact L.definableFun_const _ (mem_univ (names j))
    · exact DefinableFun.proj L
  have compare (ij : Fin n × Fin n) :
      ∃ B ⊆ W, (univ : Set (Residue O)).Definable L B ∧ IsNowhereDense B ∧
        ∀ a : Fin n → O, p ∘ a ∈ W \ B →
          ∃ u : O, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) ij.1 y) ij.2)
            (a ij.1 : K) u ∧
            p u = orderJacobian g (p ∘ a) ij.2 ij.1 := by
    obtain ⟨N,candidates,dCandidates,select⟩ :=
      pure_field_candidates_of_qe O hO.out power F hF only (φ ij.2) (qe ij.2) he small critical
    have covers (a : Fin n → K) : ∃ l, candidates l (Sum.elim names a) = f a ij.2 :=
      select _ labels (f a ij.2) (defφ ij.2 a)
    have df := field_definableFun_of_sorted_graph O hO.out power names labels (fun a => f a ij.2)
      (φ ij.2) (defφ ij.2) R idVF
    obtain ⟨B,subB,dB,tB,good⟩ := compare_first_partial_to_residue O F hF power weak pure induced
      tame bound ij.1 W dW (fun t ht => nonzero t ht.1)
      (fun a => f a ij.2) (fun a => G a ij.2) (defG ij.2)
      (fun l a => candidates l (Sum.elim names a))
      (fun l => (dCandidates l).of_empty.comp args) covers (fun t => orderJacobian g t ij.2 ij.1)
      (fun a ha => by
        obtain ⟨u,hu,redU⟩ := contracts a ha.1 ij.2
        obtain ⟨v,hv,redV⟩ := (redG a ha.2).1 ij.2
        exact ⟨u,v,hu,hv,redU.trans redV.symm⟩)
      (fun a ha => (redG a ha.2).2 ij.1 ij.2) df
    exact ⟨B,subB,dB,tB,good⟩
  choose B sub dB thin good using compare
  let S := U \ regularLocus g 1
  let E := S ∪ ⋃ ij, B ij
  have defE : (univ : Set (Residue O)).Definable L E := defSing.union (definable_iUnion_of_finite dB)
  have thinE : IsNowhereDense E := (tame _ defSing thinSing).union (IsNowhereDense.iUnion thin)
  have subE : E ⊆ U := union_subset sdiff_subset (iUnion_subset fun ij => (sub ij).trans inter_subset_left)
  have dimE : projectionDimensionWithBot E < (n : WithBot ℕ) := dimensionWithBot_lt_arity_iff.mpr
    (eq_empty_of_subset_empty ((interior_mono subset_closure).trans thinE.subset))
  have regular (a : Fin n → O) (ha : p ∘ a ∈ U \ E) : p ∘ a ∈ W := by
    refine ⟨ha.1,?_⟩
    by_contra hn
    exact ha.2 (Or.inl ⟨ha.1,hn⟩)
  have goodPartial (a : Fin n → O) (ha : p ∘ a ∈ U \ E) (i j : Fin n) :=
    good (i,j) a ⟨regular a ha,fun h => ha.2 (Or.inr (mem_iUnion_of_mem (i,j) h))⟩
  refine ⟨E,subE,defE,dimE,?_,?_⟩
  · intro a ha i j
    obtain ⟨u,hu,_⟩ := goodPartial a ha i j
    exact ⟨u,hu⟩
  have J (a : Fin n → O) (ha : p ∘ a ∈ U \ E) :
      ∃ d : O, (d : K) = (orderJacobian f (Subtype.val ∘ a)).det ∧
        p d = (orderJacobian g (p ∘ a)).det := by
    choose part fieldPart redPart using goodPartial a ha
    let M : Matrix (Fin n) (Fin n) O := fun j i => part i j
    have ef : O.subtype.mapMatrix M = orderJacobian f (Subtype.val ∘ a) := by
      ext j i
      exact (orderPartial_eq_of_derivative (i := i) (f := fun x => f x j)
        (x := Subtype.val ∘ a) (fieldPart i j)).symm
    have er : p.mapMatrix M = orderJacobian g (p ∘ a) := by
      ext j i
      exact redPart i j
    exact ⟨M.det,by change O.subtype M.det = _; rw [RingHom.map_det,ef],by rw [RingHom.map_det,er]⟩
  rcases sign with pos | neg
  · left
    intro a ha
    obtain ⟨d,eq,red⟩ := J a ha
    have strict := pos _ (regular a ha)
    rw [← red,← p.map_zero] at strict
    exact eq ▸ ((residue_lt_residue_iff O hO.out).mp strict).1
  · right
    intro a ha
    obtain ⟨d,eq,red⟩ := J a ha
    have strict := neg _ (regular a ha)
    rw [← red,← p.map_zero] at strict
    exact eq ▸ ((residue_lt_residue_iff O hO.out).mp strict).1

end ResidueComparison

end GeneralizedEuler.Section3
