module

public import Section5.LiftBoundaryDimension
public import Section2.ResidueTopology

/-! Definability of RV coordinate projections and their images. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder

universe z

variable {L : Language} {E : Type*} {X : TCsort → Type z}
  {M : SortedStructure L E X} {S : SortedSubstructure M}
  {n k : ℕ}

/-- A tuple of selected coordinates, in the order of the selection. -/
@[expose] def projectLabels (p : Fin k → Fin n) (a : labelAssignment n X) :
    labelAssignment k X :=
  rvTupleAssignment (a .rv ∘ p)

theorem projectLabels_definable (p : Fin k → Fin n) :
    DefinableRelation M S.carrier (fun a b => projectLabels p a = b) := by
  let V := SumVariables (RVVariables (Fin n)) (RVVariables (Fin k))
  have h := SortedDefinableOver.iInter (fun i : Fin k =>
    SortedDefinableOver.coordinate_eq (M := M) (A := S.carrier) (Var := V) .rv
      (.inl (p i)) (.inr i))
  unfold DefinableRelation
  convert h using 1
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro eq i
    exact congrFun (congrFun eq .rv) i
  · intro eq
    funext s i
    cases s with
    | vf => exact i.elim
    | rv => exact eq i

theorem projectLabels_image_definable (p : Fin k → Fin n)
    {A : Set (labelAssignment n X)} (hA : SortedDefinableOver M S.carrier A) :
    SortedDefinableOver M S.carrier (projectLabels p '' A) :=
  (projectLabels_definable p).image hA

set_option linter.style.haveILetI false in
/-- The union law used in the RV lifting induction follows from induced
residue definability and the o-minimal closure law. -/
theorem canonical_labelProjectionDimension_union_le
    {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
    (O : ValuationSubring K) (hO : IsOrderConvex O) [L.Structure (Residue O)]
    (P : E → RV0 O → RV0 O)
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O hO P))
    (residueTame : letI := residueOrderTopology O hO
      ∀ k (R : Set (Fin k → Residue O)), (Set.univ : Set (Residue O)).Definable L R →
        interior R = ∅ → IsNowhereDense R)
    {S : SortedSubstructure (canonicalStructure (L := L) O hO P)}
    {A B : Set (labelAssignment n (CanonicalSort O))}
    (defA : SortedDefinableOver (canonicalStructure (L := L) O hO P) S.carrier A)
    (defB : SortedDefinableOver (canonicalStructure (L := L) O hO P) S.carrier B) :
    letI := rvOrderTopology O hO
    labelProjectionDimension (A ∪ B) ≤ max (labelProjectionDimension A) (labelProjectionDimension B) := by
  letI := rvOrderTopology O hO
  let M := canonicalStructure (L := L) O hO P
  have tame (C : Set (labelAssignment n (CanonicalSort O))) (defC : SortedDefinableOver M S.carrier C)
      (k : ℕ) (p : Fin k ↪ Fin n) :
      let D := coordinateProjection p '' (rvTupleAssignment ⁻¹' C)
      interior D = ∅ → IsNowhereDense D := by
    intro D hD
    have project := (projectLabels_image_definable p defC).mono (B := fun _ => Set.univ)
      (fun _ => Set.subset_univ _)
    have hp : {v : labelAssignment k (CanonicalSort O) | v .rv ∈ D} = projectLabels p '' C := by
      ext v
      constructor
      · rintro ⟨a, ha, h⟩
        refine ⟨rvTupleAssignment a, ha, ?_⟩
        funext s i
        cases s with
        | vf => exact i.elim
        | rv => exact congrFun h i
      · rintro ⟨a, ha, rfl⟩
        refine ⟨a .rv, ?_, rfl⟩
        have he : rvTupleAssignment (a .rv) = a := by
          funext s i
          cases s with
          | vf => exact i.elim
          | rv => rfl
        exact he.symm ▸ ha
    exact rv_nowhereDense_of_empty_interior O hO P induced residueTame D (hp.symm ▸ project) hD
  exact projectionDimensionWithBot_union_le (X := RV0 O) (tame A defA) (tame B defB)

end GeneralizedEuler.Section5
