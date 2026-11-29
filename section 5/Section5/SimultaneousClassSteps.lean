module

public import Section5.ElementaryClassSteps

/-! Elementary blowups of several homogeneous summands performed at
once. A centripetal transformation in arity at least two may meet RV
fibers with different numbers of nonzero leading terms. It then blows
up one summand in each such degree, which is a sequence of elementary
class steps. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (hneg : rv O (-1) ∈ S.carrier .rv)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "cls" => objectClass 𝓜 S
local notation "pt" => residuePointClass O hO power S
local notation "mult" => multiplierClass O hO power S hneg
local notation "step" => ElementaryClassStep O hO power S hneg

/-- Elementary blowups in pairwise distinct degrees, performed at once:
a blowup of an object of `RV[≤k]` acting on each of its homogeneous
summands. -/
@[expose] def SimultaneousClassStep (a b : RVSemiring 𝓜 S) : Prop :=
  ∃ (N : ℕ) (W : Fin N → GradedObject 𝓜 S) (rest : RVSemiring 𝓜 S),
    Function.Injective (fun i => (W i).1) ∧
      a = ∑ i, cls (W i) * pt + rest ∧ b = ∑ i, cls (W i) * (1 + mult) + rest

/-- The elementary blowups of finitely many summands, taken one after
another, form a blowup whose length is their number. -/
theorem elementary_steps_of_sum (N : ℕ) (W : Fin N → GradedObject 𝓜 S) (rest : RVSemiring 𝓜 S) :
    BlowupSteps step N (∑ i, cls (W i) * pt + rest) (∑ i, cls (W i) * (1 + mult) + rest) := by
  induction N generalizing rest with
  | zero =>
    change _ = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ N ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    refine ⟨cls (W 0) * (1 + mult) + (∑ i : Fin N, cls (W i.succ) * pt + rest),
      Or.inr ⟨W 0, ∑ i : Fin N, cls (W i.succ) * pt + rest, by rw [add_assoc], rfl⟩, ?_⟩
    have h := ih (fun i => W i.succ) (cls (W 0) * (1 + mult) + rest)
    have e₁ : cls (W 0) * (1 + mult) + (∑ i : Fin N, cls (W i.succ) * pt + rest) =
        ∑ i : Fin N, cls (W i.succ) * pt + (cls (W 0) * (1 + mult) + rest) :=
      add_left_comm _ _ _
    have e₂ : cls (W 0) * (1 + mult) + ∑ i : Fin N, cls (W i.succ) * (1 + mult) + rest =
        ∑ i : Fin N, cls (W i.succ) * (1 + mult) + (cls (W 0) * (1 + mult) + rest) :=
      (add_assoc _ _ _).trans (add_left_comm _ _ _)
    rw [e₁, e₂]
    exact h

theorem SimultaneousClassStep.of_elementary {a b : RVSemiring 𝓜 S} (h : step a b) :
    SimultaneousClassStep O hO power S hneg a b := by
  rcases h with rfl | ⟨W, rest, ha, hb⟩
  · exact ⟨0, Fin.elim0, a, fun i => i.elim0, by simp, by simp⟩
  · exact ⟨1, fun _ => W, rest, fun i j _ => Subsingleton.elim i j, by simp [ha], by simp [hb]⟩

/-- A simultaneous step is a blowup of length the number of degrees it
touches. -/
theorem SimultaneousClassStep.blowupSteps {a b : RVSemiring 𝓜 S}
    (h : SimultaneousClassStep O hO power S hneg a b) : ∃ m, BlowupSteps step m a b := by
  obtain ⟨N, W, rest, _, rfl, rfl⟩ := h
  exact ⟨N, elementary_steps_of_sum O hO power S hneg N W rest⟩

/-- A blowup of length `n` by simultaneous steps is a blowup by
elementary steps. -/
theorem simultaneous_blowupSteps_elementary {n : ℕ} {a b : RVSemiring 𝓜 S}
    (h : BlowupSteps (SimultaneousClassStep O hO power S hneg) n a b) :
    ∃ m, BlowupSteps step m a b := by
  induction n generalizing a with
  | zero => exact ⟨0, h⟩
  | succ n ih =>
    obtain ⟨c, hc, tail⟩ := h
    obtain ⟨l, hl⟩ := hc.blowupSteps
    obtain ⟨m, hm⟩ := ih tail
    exact ⟨l + m, blowupSteps_trans step hl hm⟩

end GeneralizedEuler.Section5
