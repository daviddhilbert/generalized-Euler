module

public import Section5.SaturatedFixedBase
public import Section4.FixedBaseTensorPresentation
import all Section4.ValuePullback
import all Section4.SignedValueGeneration
import all Section4.SignedRectangleFactors

/-! Realize types of unsigned values by pulling their formulas back to
positive leading terms and using the saturation of the RV sort. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language
open GeneralizedEuler.Section4.ValueObject

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  {J H : Language} [J.Structure (Additive O.ValueGroupˣ)] [H.Structure (SignedValueGroup O)]
  (G : Set (Additive O.ValueGroupˣ)) (A : Set (SignedValueGroup O))

local notation "N" => canonicalStructure (L := L) O hO power

local instance : H.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (H.Structure (SignedValueGroup O))

theorem realizes_unsigned_value_types_of_rv_saturation
    (interpret : SignedInterpretation (J := J) (H := H) G A)
    (defSharp : ∀ {n} {D : Set (Fin n → SignedValueGroup O)}, A.Definable H D →
      isRVSet N S (sharp N (signedLabel O hO) D))
    (n : ℕ)
    (sat : RealizesFinitelySatisfiableTypes N (WithBase S.carrier (RVVariables (Fin n)))
      (BaseAssignments S.carrier (RVVariables (Fin n))))
    (Δ : Set (J[[G]].Formula (Fin n)))
    (finite : ∀ C : Finset (J[[G]].Formula (Fin n)), (C : Set _) ⊆ Δ →
      ∃ x : Fin n → Additive O.ValueGroupˣ, ∀ φ ∈ C, φ.Realize x) :
    ∃ x : Fin n → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x := by
  classical
  let D (φ : Δ) : Set (Fin n → Additive O.ValueGroupˣ) := {x | φ.val.Realize x}
  let Θ (φ : Δ) : Set (Fin n → SignedValueGroup O) := (fun x => positiveValueLabel O ∘ x) '' D φ
  let R (φ : Δ) := sharp N (signedLabel O hO) (Θ φ)
  have defD (φ : Δ) : G.Definable J (D φ) := ⟨φ.val,rfl⟩
  have defR (φ : Δ) : isRVSet N S (R φ) :=
    defSharp (signed_stratum_definable G A interpret (fun _ => (1 : SignTypeˣ)) (D φ) (defD φ))
  have hFinite (C : Finset Δ) : ∃ t, ∀ φ ∈ C, t ∈ R φ := by
    let F := C.image (Subtype.val : Δ → J[[G]].Formula (Fin n))
    have sub : (F : Set _) ⊆ Δ := by
      intro φ hφ
      obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hφ
      exact ψ.property
    obtain ⟨x,hx⟩ := finite F sub
    choose t ht using fun i : Fin n => positiveValueMap_surjective O (x i).toMul
    let y (i : Fin n) := positiveRVToRV0 O (t i)
    have proj : signedLabel O hO ∘ y = positiveValueLabel O ∘ x := by
      funext i
      exact (signedLabel_code O hO (t i)).trans (congrArg (positiveValueLabel O) (congrArg Additive.ofMul (ht i)))
    refine ⟨y, fun φ hφ => ?_⟩
    change (∀ i, y i ≠ 0) ∧ signedLabel O hO ∘ y ∈ Θ φ
    exact ⟨fun i => (positiveRVToRV0_pos O (t i)).ne_zero O,
      ⟨x, hx φ.val (Finset.mem_image_of_mem _ hφ), proj.symm⟩⟩
  obtain ⟨y,hy⟩ := realizes_rv_family S sat R defR hFinite
  let decode (t : SignedValueGroup O) : Additive O.ValueGroupˣ := Additive.ofMul t.2
  refine ⟨decode ∘ signedLabel O hO ∘ y, fun φ hφ => ?_⟩
  obtain ⟨x,hx,eq⟩ := (hy ⟨φ,hφ⟩).2
  have code : decode ∘ signedLabel O hO ∘ y = x := by
    funext i
    exact (congrArg decode (congrFun eq i)).symm
  rw [code]
  exact hx

end GeneralizedEuler.Section5
