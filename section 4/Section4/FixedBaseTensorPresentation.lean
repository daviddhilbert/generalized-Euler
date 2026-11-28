module

public import Section4.Proposition421
public import Section4.FixedBaseValueSection
public import Section4.SignedValueGeneration

/-! The tensor presentation with its value section and its old value
and residue parameter sets constructed from the fixed base. -/

public section

namespace GeneralizedEuler.Section4

open FirstOrder GeneralizedEuler.Section2 ValueObject

variable {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JG JH JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JH.Structure (Residue O)] [JS.Structure (SignedValueGroup O)]
  (hO : IsOrderConvex O) (P : F → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := J) O hO P))
  (v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)),
    positiveRVToRV0 O (e • x).toMul = P e (positiveRVToRV0 O x.toMul))

local notation "M" => canonicalStructure (L := J) O hO P
local notation "G" => fixedBaseValueSubmodule O S v powers
local notation "B" => fixedBaseResidueParameters O S

local instance : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

include hv in
theorem proposition_4_21_fixed_base
    (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
    (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
    (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
    (A : Set (SignedValueGroup O))
    (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
      isRVSet M S (sharp M (signedLabel O hO) D))
    (liftIso : ∀ {k} (D C : Set (Fin k → SignedValueGroup O)), A.Definable JS D → A.Definable JS C →
      ∀ e : D ≃ C, A.Definable JS {w : Fin k ⊕ Fin k → SignedValueGroup O |
        ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
      RVDefinablyEquivalent M S.carrier (sharp M (signedLabel O hO) D) (sharp M (signedLabel O hO) C))
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (he : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O)))
    (witness : ∀ {n} (D : Set (Fin n → RV0 O)), isRVSet M S D → D.Nonempty →
      ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
    (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO
      (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
    (neg : rv O (-1) ∈ S.carrier .rv)
    (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
      ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
        ∀ x, q.realize M x ↔ φ.realize M x)
    (sat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
      (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
        ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
    (rvSat : ∀ {n} (D : ℕ → Set (Fin n → RV0 O)), (∀ i, isRVSet M S (D i)) → Antitone D →
      (∀ i, (D i).Nonempty) → ∃ y, ∀ i, y ∈ D i) :
    Function.Bijective (balancedRectangleMap M S (signedLabel O hO) A defSharp liftIso 1 he) := by
  obtain ⟨s, hs, reps, base⟩ := exists_fixedBase_linearValueSection O S v hv powers neg
  exact proposition_4_21 O v hv s hs G B hO P g agrees units clamp powers S A defSharp liftIso
    interpret he witness primitives base reps neg qe sat rvSat

end GeneralizedEuler.Section4
