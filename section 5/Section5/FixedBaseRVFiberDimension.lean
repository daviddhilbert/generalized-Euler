module

public import Section4.MixedRVFiberDimension
public import Section4.BaseAndDimension
public import Section2.RVDefinableEquivalence
public import Section5.MixedGraphIsomorphisms
public import Section5.MixedFiniteFamilies
public import Section3.CriticalFamilies
public import Section2.ResidueTopology
import all Section2.SortedDefinability
import all Section4.BaseAndDimension

set_option linter.style.haveILetI false

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open FirstOrder FirstOrder.Language Set

universe u

local notation "All" => (fun _ => Set.univ)

section Specialization

variable {X : TCsort → Type u} {L : Language} {E : Type*}
  {M : SortedStructure L E X} {S : SortedSubstructure M}

/-- Naming a VF tuple in a mixed formula specializes the formula
to a set of leading-term tuples. -/
private theorem fix_field_coordinates {I : Type} {n : ℕ}
    {A : Set (SortedAssignment X (MixedVariables n I))}
    (dA : SortedDefinableOver M All A) (a : Fin n → X .vf) :
    SortedDefinableOver M All {w : SortedAssignment X (RVVariables I) |
      (fun s => match s with | .vf => a | .rv => w .rv) ∈ A} := by
  obtain ⟨φ,eval⟩ := dA
  let ren : ∀ s, (Set.univ : Set (X s)) ⊕ MixedVariables n I s →
      (Set.univ : Set (X s)) ⊕ RVVariables I s
    | .vf => Sum.elim Sum.inl (fun i => .inl ⟨a i,mem_univ _⟩)
    | .rv => id
  refine ⟨φ.relabel ren,fun w => ?_⟩
  rw [SortedFormula.realize_relabel]
  let v : SortedAssignment X (MixedVariables n I) := fun s => match s with | .vf => a | .rv => w .rv
  have eq : (fun s => Sum.elim Subtype.val (w s) ∘ ren s) =
      fun s => Sum.elim Subtype.val (v s) := by
    funext s i
    cases s <;> cases i <;> rfl
  rw [eq]
  exact eval v

/-- The weakly o-minimal finite-union and definable-bijection laws
(Macpherson–Marker–Steinhorn, Corollary 4.4 and Theorem 4.7).
These are used with ambient parameters as in Convention 2.1. -/
def OrdinaryRVProjectionLaws [TopologicalSpace (X .rv)] (M : SortedStructure L E X) : Prop :=
  (∀ {m : ℕ} {I : Type u} (F : Finset I) (A : I → Set (Fin m → X .rv)) (k : WithBot ℕ),
    (∀ i ∈ F, isRVSet M (⟨All,fun _ _ _ => mem_univ _⟩ : SortedSubstructure M) (A i)) →
    (∀ i ∈ F, projectionDimensionWithBot (A i) ≤ k) →
    projectionDimensionWithBot (⋃ i ∈ F, A i) ≤ k) ∧
  (∀ {m n : ℕ} {A : Set (Fin m → X .rv)} {B : Set (Fin n → X .rv)},
    RVDefinablyEquivalent M All A B → projectionDimensionWithBot A = projectionDimensionWithBot B)

variable {n m d e : ℕ} {A : Set (SortedAssignment X (MixedVariables n (Fin m)))}
  {B : Set (SortedAssignment X (MixedVariables d (Fin e)))}

private def mixedFiberEquiv (D : Set (SortedAssignment X (MixedVariables n (Fin m)))) :
    D ≃ Σ a : Fin n → X .vf, {r : Fin m → X .rv | (a,r) ∈ mixedTuple '' D} where
  toFun z := ⟨z.val .vf,⟨z.val .rv,mem_image_of_mem _ z.property⟩⟩
  invFun z := ⟨fun | .vf => z.1 | .rv => z.2.val, by
    obtain ⟨w,hw,eq⟩ := z.2.property
    have ew : w = (fun s => match s with | .vf => z.1 | .rv => z.2.val) := by
      funext s i
      cases s
      · exact congrFun (congrArg Prod.fst eq) i
      · exact congrFun (congrArg Prod.snd eq) i
    exact ew ▸ hw⟩
  left_inv z := Subtype.ext (funext fun s => by cases s <;> rfl)
  right_inv z := by cases z; rfl

private theorem slice_graph_definable (iso : MixedGraphIso M S A B)
    (a : Fin n → X .vf) (b : Fin d → X .vf) :
    SortedDefinableOver M All {w : SortedAssignment X (RVVariables (Fin m ⊕ Fin e)) |
      ∃ p : A, p.val .vf = a ∧ (iso.equiv p).val .vf = b ∧
        p.val .rv = w .rv ∘ Sum.inl ∧ (iso.equiv p).val .rv = w .rv ∘ Sum.inr} := by
  let W := MixedVariables (n+d) (Fin m ⊕ Fin e)
  let ren : ∀ s, SumVariables (MixedVariables n (Fin m)) (MixedVariables d (Fin e)) s → W s
    | .vf => finSumFinEquiv
    | .rv => id
  let x : Fin (n+d) → X .vf := Sum.elim a b ∘ finSumFinEquiv.symm
  have g := fix_field_coordinates
    ((iso.definable.mono (fun _ => subset_univ _)).pullback_relabel ren) x
  convert g using 1
  ext w
  have left (i : Fin n) : x (finSumFinEquiv (Sum.inl i)) = a i := by
    simp [x]
  have right (i : Fin d) : x (finSumFinEquiv (Sum.inr i)) = b i := by
    simp [x]
  let src : SortedAssignment X (MixedVariables n (Fin m)) := fun
    | .vf => a
    | .rv => w .rv ∘ Sum.inl
  let dst : SortedAssignment X (MixedVariables d (Fin e)) := fun
    | .vf => b
    | .rv => w .rv ∘ Sum.inr
  have e₀ : (fun s => (match s with | .vf => x | .rv => w .rv) ∘ ren s ∘ Sum.inl) = src := by
    funext s i
    cases s
    · exact left i
    · rfl
  have e₁ : (fun s => (match s with | .vf => x | .rv => w .rv) ∘ ren s ∘ Sum.inr) = dst := by
    funext s i
    cases s
    · exact right i
    · rfl
  change (∃ p : A, _ ∧ _ ∧ _ ∧ _) ↔ ∃ h : (fun s => _ ∘ ren s ∘ Sum.inl) ∈ A, _ = _
  let rewriteSource := fun s => (match s with | .vf => x | .rv => w .rv) ∘ ren s ∘ Sum.inl
  let rewriteTarget := fun s => (match s with | .vf => x | .rv => w .rv) ∘ ren s ∘ Sum.inr
  change _ ↔ ∃ h : rewriteSource ∈ A, (iso.equiv ⟨rewriteSource,h⟩).val = rewriteTarget
  constructor
  · rintro ⟨p,h₁,h₂,h₃,h₄⟩
    have ep : p.val = src := funext fun s => by cases s <;> assumption
    have eq : (iso.equiv p).val = dst := funext fun s => by cases s <;> assumption
    have ep' : p.val = rewriteSource := ep.trans e₀.symm
    refine ⟨ep' ▸ p.property,?_⟩
    rw [show (⟨rewriteSource,ep' ▸ p.property⟩ : A) = p from Subtype.ext ep'.symm]
    exact eq.trans e₁.symm
  · rintro ⟨hf,eq⟩
    have ef := e₀
    have eo := eq.trans e₁
    exact ⟨⟨rewriteSource,hf⟩,congrFun ef .vf,congrFun eo .vf,congrFun ef .rv,congrFun eo .rv⟩

private theorem named_pullback {U V : TCsort → Type}
    {D : Set (SortedAssignment X U)} (defD : SortedDefinableOver M All D)
    (sub : ∀ s, U s → ((Set.univ : Set (X s)) ⊕ V s)) :
    SortedDefinableOver M All {x : SortedAssignment X V |
      (fun s => Sum.elim Subtype.val (x s) ∘ sub s) ∈ D} := by
  obtain ⟨φ,hφ⟩ := defD
  let r (s : TCsort) : ((Set.univ : Set (X s)) ⊕ U s) → ((Set.univ : Set (X s)) ⊕ V s) :=
    Sum.elim Sum.inl (sub s)
  refine ⟨φ.relabel r,fun x => ?_⟩
  rw [SortedFormula.realize_relabel]
  have h : (fun s => Sum.elim Subtype.val (x s) ∘ r s) =
      fun s => Sum.elim Subtype.val (Sum.elim Subtype.val (x s) ∘ sub s) := by
    funext s v
    cases v <;> rfl
  rw [h]
  exact hφ _

private theorem scalar_image_graph_definable (iso : MixedGraphIso M S A B)
    (a : Fin n → X .vf) (i : Fin d) :
    SortedDefinableOver M All {w : SortedAssignment X (MixedVariables 1 (Fin m)) |
      ∃ x : A, x.val .vf = a ∧ x.val .rv = w .rv ∧ (iso.equiv x).val .vf i = w .vf 0} := by
  let Y := MixedVariables 1 (Fin m)
  let Z := MixedVariables d (Fin e)
  let W := SumVariables Y Z
  let ren : ∀ s, SumVariables (MixedVariables n (Fin m)) Z s → ((Set.univ : Set (X s)) ⊕ W s)
    | .vf => Sum.elim (fun j => .inl ⟨a j,mem_univ _⟩) (fun j => .inr (.inr j))
    | .rv => fun j => .inr j
  have g := named_pullback (iso.definable.mono (fun _ => subset_univ _)) ren
  have eq := SortedDefinableOver.coordinate_eq (M := M) (A := All) (Var := W) .vf (.inr i) (.inl 0)
  have p := definable_project_mixed (g.inter eq)
  convert p using 1
  ext w
  let input : SortedAssignment X (MixedVariables n (Fin m)) := fun
    | .vf => a
    | .rv => w .rv
  let act (y : SortedAssignment X Z) := fun s => Sum.elim Subtype.val (Sum.elim (w s) (y s)) ∘ ren s
  have sEq (y : SortedAssignment X Z) : (fun s => act y s ∘ Sum.inl) = input := by
    funext s j
    cases s <;> rfl
  have tEq (y : SortedAssignment X Z) : (fun s => act y s ∘ Sum.inr) = y := by
    funext s j
    cases s <;> rfl
  change (∃ x : A, x.val .vf = a ∧ x.val .rv = w .rv ∧ (iso.equiv x).val .vf i = w .vf 0) ↔
    ∃ y : SortedAssignment X Z, (∃ h : (fun s => act y s ∘ Sum.inl) ∈ A,
      (iso.equiv ⟨_,h⟩).val = (fun s => act y s ∘ Sum.inr)) ∧ y .vf i = w .vf 0
  constructor
  · rintro ⟨x,ha,hr,he⟩
    let y := (iso.equiv x).val
    have ix : x.val = (fun s => act y s ∘ Sum.inl) :=
      (funext fun s => by cases s <;> assumption : x.val = input).trans (sEq y).symm
    refine ⟨y,⟨ix ▸ x.property,?_⟩,he⟩
    have he : (⟨(fun s => act y s ∘ Sum.inl),ix ▸ x.property⟩ : A) = x := Subtype.ext ix.symm
    exact (congrArg (fun z => (iso.equiv z).val) he).trans (tEq y).symm
  · rintro ⟨y,⟨h,eq⟩,ey⟩
    refine ⟨⟨_,h⟩,congrFun (sEq y) .vf,congrFun (sEq y) .rv,?_⟩
    exact (congrFun (congrFun (eq.trans (tEq y)) .vf) i).trans ey

private def fiberIso (iso : MixedGraphIso M S A B) :=
  (mixedFiberEquiv A).symm.trans (iso.equiv.trans (mixedFiberEquiv B))

private theorem mixFiberEquiv_symm_fiberIso (iso : MixedGraphIso M S A B) :
    (fiberIso iso).symm = fiberIso iso.symm := rfl

private theorem dimension_le_of_definable_slice [TopologicalSpace (X .rv)]
    (laws : OrdinaryRVProjectionLaws M) {C : Set (Fin m → X .rv)} {D : Set (Fin e → X .rv)}
    (f : C ↪ D) (graph : SortedDefinableOver M All (rvGraph fun x => (f x).val)) :
    projectionDimensionWithBot C ≤ projectionDimensionWithBot D := by
  let R := Set.range (fun x => (f x).val)
  have injective : Function.Injective (fun x => (f x).val) := Subtype.val_injective.comp f.injective
  have eqv : RVDefinablyEquivalent M All C R :=
    ⟨Equiv.ofInjective _ injective,graph⟩
  rw [laws.2 eqv]
  by_cases h : R.Nonempty
  · have inc : R ⊆ D := by rintro _ ⟨x,rfl⟩; exact (f x).property
    rw [projectionDimensionWithBot,dimensionWithBot_of_nonempty h,
      projectionDimensionWithBot,dimensionWithBot_of_nonempty (h.mono inc)]
    exact WithBot.coe_le_coe.mpr (projectionDimension_mono inc)
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private theorem direction_RV_fiber_bound [Nonempty (X .vf)] [TopologicalSpace (X .rv)]
    (laws : OrdinaryRVProjectionLaws M) (iso : MixedGraphIso M S A B)
    (finite : ∀ a : Fin n → X .vf, (range fun x : {x : A | x.val .vf = a} =>
      (iso.equiv x.val).val .vf).Finite) :
    mixedRVFiberDimension (mixedTuple '' A) ≤ mixedRVFiberDimension (mixedTuple '' B) := by
  let P (a : Fin n → X .vf) := {r | (a,r) ∈ mixedTuple '' A}
  let Q (b : Fin d → X .vf) := {r | (b,r) ∈ mixedTuple '' B}
  let E := fiberIso iso
  apply (isLUB_rvFiberDimension (mixedTuple '' A)).2
  rintro _ ⟨a,rfl⟩
  classical
  have fin : (range fun r : P a => (E ⟨a,r⟩).1).Finite := (finite a).subset (by
    rintro _ ⟨r,rfl⟩
    let x := (mixedFiberEquiv A).symm ⟨a,r⟩
    exact ⟨⟨x,rfl⟩,rfl⟩)
  let slice b := mixedSlice P Q E a b
  have sliceGraph (b : Fin d → X .vf) :
      SortedDefinableOver M All (rvGraph fun x : slice b => (sliceEmbedding P Q E a b x).val) := by
    convert slice_graph_definable iso a b using 1
    ext w
    change (∃ x : slice b, x.val = w .rv ∘ Sum.inl ∧
      (sliceEmbedding P Q E a b x).val = w .rv ∘ Sum.inr) ↔ _
    constructor
    · rintro ⟨x,hx,hy⟩
      obtain ⟨hp,hb⟩ := x.property
      let z := (mixedFiberEquiv A).symm ⟨a,⟨x.val,hp⟩⟩
      have hv : (iso.equiv z).val .vf = b := hb
      have ht : (sliceEmbedding P Q E a b x).val = (iso.equiv z).val .rv := by
        change (hb ▸ (E ⟨a,⟨x.val,hp⟩⟩).2).val = (E ⟨a,⟨x.val,hp⟩⟩).2.val
        generalize (E ⟨a,⟨x.val,hp⟩⟩) = y at hb ⊢
        cases y with
        | mk c q =>
          cases hb
          rfl
      exact ⟨z,rfl,hv,hx,ht.symm.trans hy⟩
    · rintro ⟨z,hz,hb,hr,hy⟩
      have h₀ : (z.val .rv) ∈ P a := by
        exact ⟨z.val,z.property,Prod.ext hz rfl⟩
      have src : (mixedFiberEquiv A).symm ⟨a,⟨z.val .rv,h₀⟩⟩ = z :=
        (mixedFiberEquiv A).symm_apply_eq.mpr (by
          cases hz
          rfl)
      have hv : (E ⟨a,⟨z.val .rv,h₀⟩⟩).1 = b := by
        change (iso.equiv ((mixedFiberEquiv A).symm ⟨a,⟨z.val .rv,h₀⟩⟩)).val .vf = b
        rwa [src]
      refine ⟨⟨z.val .rv,h₀,hv⟩,hr,?_⟩
      change (hv ▸ (E ⟨a,⟨z.val .rv,h₀⟩⟩).2).val = _
      have eo : (E ⟨a,⟨z.val .rv,h₀⟩⟩).2.val = w .rv ∘ Sum.inr := by
        change (iso.equiv ((mixedFiberEquiv A).symm ⟨a,⟨z.val .rv,h₀⟩⟩)).val .rv = _
        rwa [src]
      generalize (E ⟨a,⟨z.val .rv,h₀⟩⟩) = y at hv eo ⊢
      cases y with
      | mk c q =>
        cases hv
        exact eo
  have sliceDef (b : Fin d → X .vf) : SortedDefinableOver M All
      {w : SortedAssignment X (RVVariables (Fin m)) | w .rv ∈ slice b} := by
    have g := sliceGraph b
    let ren : ∀ s, RVVariables (Fin m ⊕ Fin e) s → AddRVCoordinates (RVVariables (Fin m)) (Fin e) s
      | .vf => id
      | .rv => id
    have h := SortedDefinableOver.project_rv_coordinates (g.pullback_relabel ren)
    convert h using 1
    ext w
    change w .rv ∈ slice b ↔ ∃ y : Fin e → X .rv, ∃ p : slice b,
      p.val = w .rv ∧ (sliceEmbedding P Q E a b p).val = y
    exact ⟨fun hw => ⟨_,⟨w .rv,hw⟩,rfl,rfl⟩,fun ⟨_,p,hp,_⟩ => hp ▸ p.property⟩
  change projectionDimensionWithBot (P a) ≤ _
  rw [mixed_fiber_partition P Q E a fin.toFinset
    (fun x => fin.mem_toFinset.mpr ⟨x,rfl⟩)]
  apply laws.1 _ slice _ (fun b _ => sliceDef b)
  intro b _
  exact (dimension_le_of_definable_slice laws (sliceEmbedding P Q E a b) (sliceGraph b)).trans
    ((isLUB_rvFiberDimension (mixedTuple '' B)).1 (mem_range_self b))

/-- Specialize a mixed definable set at any full field tuple, with the
coordinates of that tuple named as parameters. -/
theorem fixed_field_RV_fiber_definable (A : Set (SortedAssignment X (MixedVariables n (Fin m))))
    (dA : SortedDefinableOver M S.carrier A) (x : Fin n → X .vf) :
    isRVSet M (⟨All,fun _ _ _ => mem_univ _⟩ : SortedSubstructure M)
      {r | (x,r) ∈ mixedTuple '' A} := by
  have fixed := fix_field_coordinates (dA.mono (fun _ => subset_univ _)) x
  unfold isRVSet
  convert fixed using 1
  ext r
  constructor
  · rintro ⟨q,hq,h⟩
    have eq : q = fun s => match s with | .vf => x | .rv => r .rv := by
      funext s j
      cases s
      · exact congrFun (congrArg Prod.fst h) j
      · exact congrFun (congrArg Prod.snd h) j
    change (fun s => match s with | .vf => x | .rv => r .rv) ∈ A
    exact eq ▸ hq
  · intro h
    exact ⟨_,h,rfl⟩

end Specialization

section CanonicalField

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]
    {L : Language.{u,u}} [L.Structure K] {E : Type u}
    (O : ValuationSubring K) (hO : IsOrderConvex O) [L.Structure (Residue O)]
    (power : E → RV0 O → RV0 O)
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ eq : n = 2, eq ▸ r = F.le)
    (qe : ∀ {W : TCsort → Type u} (φ : SortedFormula L E W),
        ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v,
          ψ.realize (canonicalStructure (L := L) O hO power) v ↔ φ.realize (canonicalStructure (L := L) O hO power) v)
    {ε : K} (ep : 0 < ε) (small : O.valuation ε < 1)
    (omin : IsOMinimal (K := K) L)
    (continuity : ∀ g : K → K, (univ : Set K).DefinableFun L (fun v : Fin 1 → K => g (v 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn g B)
    (uniform : ∀ U : (((univ : Set K) : Type u) → K) → Finset K,
      (∅ : Set K).Definable L {w : Option ((univ : Set K) : Type u) → K | w none ∈ U (w ∘ some)} →
      ∃ N, ∀ a, (U a).card ≤ N)

local notation "M₀" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

variable {S : SortedSubstructure (canonicalStructure (L := L) O hO power)} {n m d e : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables d (Fin e)))}

include F hF only qe ep small omin continuity uniform in
private theorem finite_field_projection_on_RV_fiber (iso : MixedGraphIso M₀ S A B) (a : Fin n → K) :
    (range fun x : {x : A | x.val .vf = a} => (iso.equiv x.val).val .vf).Finite := by
  have bound (i : Fin d) : (range fun x : {x : A | x.val .vf = a} => (iso.equiv x.val).val .vf i).Finite := by
    obtain ⟨φ,eval⟩ := scalar_image_graph_definable iso a i
    let I := (univ : Set K)
    let J := (univ : Set (RV0 O)) ⊕ Fin m
    let W := FunctionGraphVars I J
    let ren : ∀ s, (univ : Set (Z s)) ⊕ MixedVariables 1 (Fin m) s → W s
      | .vf => Sum.elim some (fun _ => none)
      | .rv => id
    let φ' := φ.relabel ren
    obtain ⟨N,g,_,covers⟩ := pure_field_candidates_of_qe O hO power F hF only φ' (qe φ') ep small
      (fun T => critical_family_of_ominimality F hF T omin continuity uniform)
    apply (finite_range (fun j => g j Subtype.val)).subset
    rintro _ ⟨x,rfl⟩
    let y := (iso.equiv x.val).val .vf i
    let r : J → RV0 O := Sum.elim Subtype.val (x.val.val .rv)
    have unique (v : K) : φ'.realize M₀ (graphAssignment O Subtype.val r v) ↔ v = y := by
      let w : SortedAssignment Z (MixedVariables 1 (Fin m)) := fun
        | .vf => fun _ => v
        | .rv => x.val.val .rv
      have assignments : (fun s => graphAssignment O Subtype.val r v s ∘ ren s) =
          fun s => Sum.elim Subtype.val (w s) := by
        funext s t
        cases s <;> cases t <;> rfl
      rw [show φ' = _ from rfl,SortedFormula.realize_relabel,assignments,← eval w]
      change (∃ z : A, z.val .vf = a ∧ z.val .rv = x.val.val .rv ∧ (iso.equiv z).val .vf i = v) ↔ v = y
      constructor
      · rintro ⟨z,h₁,h₂,h₃⟩
        have same : z = x.val := Subtype.ext (funext fun s => by
          cases s
          · exact h₁.trans x.property.symm
          · exact h₂)
        exact h₃.symm.trans (congrArg (fun z : A => (iso.equiv z).val .vf i) same)
      · rintro rfl
        exact ⟨x.val,x.property,rfl,rfl⟩
    exact covers Subtype.val r y unique
  apply (Set.Finite.pi (fun i => bound i)).subset
  rintro _ ⟨x,rfl⟩ i hi
  exact mem_range_self x

include F hF only qe ep small omin continuity uniform in
/-- Lemma 4.2 for mixed definable bijections over one fixed two-sorted
base. Finite field images are derived from QE and the pure branches
of Lemma 3.3. The dimension laws are those of the ordinary weakly
o-minimal RV structure. -/
theorem fixed_base_mixed_RV_fiber_dimension
    (laws : letI := rvOrderTopology O hO; OrdinaryRVProjectionLaws M₀)
    (iso : MixedGraphIso M₀ S A B) :
    letI := rvOrderTopology O hO
    mixedRVFiberDimension (mixedTuple '' A) = mixedRVFiberDimension (mixedTuple '' B) := by
  letI := rvOrderTopology O hO
  exact le_antisymm
    (direction_RV_fiber_bound laws iso
      (finite_field_projection_on_RV_fiber O hO power F hF only qe ep small omin continuity uniform iso))
    (direction_RV_fiber_bound laws iso.symm
      (finite_field_projection_on_RV_fiber O hO power F hF only qe ep small omin continuity uniform iso.symm))

end CanonicalField

end GeneralizedEuler.Section5
