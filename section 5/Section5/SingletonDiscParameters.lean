module

public import Section5.NamedDiscDefinitions
import all Section3.DiscParameters
import all Section2.DiscCodes
import all Section2.GeneratedSubstructure
import all Section2.SortedFormulaSubstitution
import all Section2.RVMonomials

/-! A singleton disc code names exactly its center. Remove these codes
by adjoining their centers without changing any definable tests. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

variable {n : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem zero_radius_disc_rep {closed : Fin n → Bool} {D : Fin n → DiscCode O}
    {c : Fin n → K} {t : Fin n → RV0 O} (rep : representsDiscTuple O closed D c t)
    {i : Fin n} (zero : unsignedValue O (t i) = 0) : closed i = true ∧ (D i).points O = {c i} := by
  have ne : ((D i).points O).Nonempty := by
    refine Quotient.inductionOn (motive := fun d : DiscCode O => (d.points O).Nonempty) (D i) ?_
    intro d
    cases d with
    | openDisc c r nz => exact ⟨c,mem_openDisc_center O nz c⟩
    | closedDisc c r => exact ⟨c,mem_closedDisc_center O r c⟩
  have eq := rep i
  rw [zero] at eq
  cases h : closed i
  · rw [h] at eq
    change (D i).points O = openDisc O (c i) 0 at eq
    obtain ⟨x,hx⟩ := ne
    have impossible : O.valuation (x-c i) < 0 := (show x ∈ openDisc O (c i) 0 from eq ▸ hx)
    exact (not_lt_of_ge zero_le impossible).elim
  · rw [h] at eq
    exact ⟨rfl,eq.trans (closedDiscCode_zero_points O (c i))⟩

private theorem singleton_disc_rep_unique {closed : Fin n → Bool} {D : Fin n → DiscCode O}
    {c : Fin n → K} {t : Fin n → RV0 O} (rep : representsDiscTuple O closed D c t)
    {i : Fin n} {x : K} (tag : closed i = true) (points : (D i).points O = {x}) :
    c i = x ∧ t i = 0 := by
  have eq := rep i
  rw [tag] at eq
  change (D i).points O = closedDisc O (c i) (unsignedValue O (t i)) at eq
  rw [points] at eq
  have atCenter := mem_closedDisc_center O (unsignedValue O (t i)) (c i)
  have ci : c i = x := Set.mem_singleton_iff.mp (eq.symm ▸ atCenter)
  have zero : unsignedValue O (t i) = 0 := by
    by_contra h
    obtain ⟨z,hz⟩ := O.valuation_surjective (unsignedValue O (t i))
    have ne : z ≠ 0 := (map_ne_zero O.valuation).mp (hz.trans_ne h)
    have mem : c i + z ∈ closedDisc O (c i) (unsignedValue O (t i)) := by
      change O.valuation (c i + z - c i) ≤ _
      rw [add_sub_cancel_left,hz]
    have eqx : c i + z = x := Set.mem_singleton_iff.mp (eq.symm ▸ mem)
    exact ne (add_left_cancel (eqx.trans (by rw [add_zero,ci])))
  obtain ⟨z,hz⟩ := rv_surjective O (t i)
  have zz : z = 0 := (map_eq_zero O.valuation).mp ((unsignedValue_rv O z).symm.trans
    ((congrArg (unsignedValue O) hz).trans zero))
  exact ⟨ci,hz.symm.trans (zz ▸ map_zero _)⟩

set_option maxHeartbeats 1000000 in
/-- Replace each singleton code by its center, named in the generated
field base. The unused code slots are filled with the base-definable
closed unit disc to keep the finite index set unchanged. -/
theorem remove_singleton_disc_parameters
    (zS : (0 : K) ∈ S.carrier .vf) (closed : Fin n → Bool) (D : Fin n → DiscCode O)
    (c : Fin n → K) (t : Fin n → RV0 O) (rep : representsDiscTuple O closed D c t) :
    ∃ (p : fieldAssignment n Z) (closed' : Fin n → Bool) (D' : Fin n → DiscCode O)
      (a : Fin n → K) (b : Fin n → RV0 O),
      (∀ i, unsignedValue O (b i) ≠ 0) ∧ representsDiscTuple O closed' D' a b ∧
      ∀ {m : ℕ} (A : Set (fieldAssignment m Z)),
        definableWithDiscParameters (L := L) O hO power S.carrier closed D A ↔
        definableWithDiscParameters (L := L) O hO power
          ((N).termGenerated (namedFieldAssignment S p)).carrier closed' D' A := by
  classical
  let good (i : Fin n) := unsignedValue O (t i) ≠ 0
  let p := fieldTupleAssignment (X := Z) (fun i => if good i then 0 else c i)
  let name := namedFieldAssignment S p
  let B := (N).termGenerated name
  let closed' (i : Fin n) := if good i then closed i else true
  let D' (i : Fin n) := if good i then D i else closedDiscCode O 0 1
  let a (i : Fin n) := if good i then c i else 0
  let b (i : Fin n) := if good i then t i else 1
  have repNew : representsDiscTuple O closed' D' a b := by
    intro i
    by_cases h : good i
    · simpa only [closed',D',a,b,ite_eq_left h] using rep i
    · simp [closed',D',a,b,h]
  refine ⟨p,closed',D',a,b,fun i => ?_,repNew,?_⟩
  · by_cases h : good i
    · simpa only [b,ite_eq_left h] using h
    · simp [b,h]
  intro m A
  let V (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables m Empty s)
  let W (s : TCsort) := (B.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables m Empty s)
  constructor
  · rintro ⟨φ,hφ⟩
    let lift (s : TCsort) (x : S.carrier s) := (N).termGeneratedAssignment name s (.inl x)
    let put (s : TCsort) (i : Fin n) : SortedTerm L E W s :=
      if good i then .var (.inr (.inl i)) else match s with
        | .vf => .var (.inl ((N).termGeneratedAssignment name .vf (.inr i)))
        | .rv => rvZeroTerm
    let sub (s : TCsort) : V s → SortedTerm L E W s :=
      Sum.elim (fun x => .var (.inl (lift s x))) (Sum.elim (put s) (fun j => .var (.inr (.inr j))))
    refine ⟨substituteSortedTerms sub φ,fun x y hxy v => ?_⟩
    let c₀ (i : Fin n) := if good i then x i else c i
    let t₀ (i : Fin n) := if good i then y i else t i
    have oldRep : representsDiscTuple O closed D c₀ t₀ := by
      intro i
      by_cases h : good i
      · simpa only [closed',D',c₀,t₀,ite_eq_left h] using hxy i
      · simpa only [c₀,t₀,ite_eq_right h] using rep i
    let vals (s : TCsort) : W s → Z s := Sum.elim Subtype.val (Sum.elim (discAssignment O x y s) (v s))
    rw [show (substituteSortedTerms sub φ).realize N _ ↔ φ.realize N
      (fun s i => (sub s i).realize N vals) from realize_substituteSortedTerms ..]
    refine (hφ c₀ t₀ oldRep v).trans ?_
    apply Iff.of_eq
    apply congrArg (φ.realize N)
    funext s j
    rcases j with old | (i | j)
    · rfl
    · by_cases h : good i
      · cases s <;> simp [sub,put,h,c₀,t₀,vals,SortedTerm.realize]
      · cases s with
        | vf =>
          change c₀ i = (put .vf i).realize N vals
          simp [put,h,c₀,vals,SortedTerm.realize,name,p,SortedStructure.termGeneratedAssignment]
          change c i = (if good i then 0 else c i)
          simp [h]
        | rv =>
          have hzero : t i = 0 := (singleton_disc_rep_unique rep (zero_radius_disc_rep rep (not_not.mp h)).1
            (zero_radius_disc_rep rep (not_not.mp h)).2).2
          change t₀ i = (put .rv i).realize N vals
          rw [show put .rv i = rvZeroTerm from ite_eq_right h]
          change t₀ i = 0
          simp [t₀,h,hzero]
    · rfl
  · rintro ⟨ψ,hψ⟩
    let origin (s : TCsort) (x : B.carrier s) := x.property.choose
    have evalOrigin (s : TCsort) (x : B.carrier s) : (origin s x).realize N name = x.val :=
      x.property.choose_spec
    let liftName (s : TCsort) : WithBase S.carrier (MixedVariables n Empty) s → SortedTerm L E V s :=
      Sum.elim (fun x => .var (.inl x)) (fun i => match s with
        | .vf => if good i then .var (.inl ⟨0,zS⟩) else .var (.inr (.inl i))
        | .rv => i.elim)
    let renameOrigin (s : TCsort) (x : B.carrier s) := (origin s x).subst liftName
    let newCode (s : TCsort) (i : Fin n) : SortedTerm L E V s :=
      if good i then .var (.inr (.inl i)) else match s with
        | .vf => .var (.inl ⟨0,zS⟩)
        | .rv => .app .rvOne (fun j => j.elim0)
    let sub (s : TCsort) : W s → SortedTerm L E V s :=
      Sum.elim (renameOrigin s) (Sum.elim (newCode s) (fun j => .var (.inr (.inr j))))
    refine ⟨substituteSortedTerms sub ψ,fun x y hxy v => ?_⟩
    let x' (i : Fin n) := if good i then x i else 0
    let y' (i : Fin n) := if good i then y i else 1
    have rp : representsDiscTuple O closed' D' x' y' := by
      intro i
      by_cases h : good i
      · simpa only [closed',D',x',y',ite_eq_left h] using hxy i
      · simp [closed',D',x',y',h]
    let vals (s : TCsort) : V s → Z s := Sum.elim Subtype.val (Sum.elim (discAssignment O x y s) (v s))
    have evalNames : (fun s i => (liftName s i).realize N vals) = name := by
      funext s j
      rcases j with old | i
      · rfl
      · cases s with
        | rv => exact i.elim
        | vf =>
          by_cases h : good i
          · simp [liftName,h,vals,SortedTerm.realize,name,p,fieldTupleAssignment]
          · have eq := zero_radius_disc_rep rep (not_not.mp h)
            have same := (singleton_disc_rep_unique hxy eq.1 eq.2).1
            simp [liftName,h,vals,SortedTerm.realize,name,p,fieldTupleAssignment,discAssignment,same]
    rw [show (substituteSortedTerms sub ψ).realize N _ ↔ ψ.realize N
      (fun s i => (sub s i).realize N vals) from realize_substituteSortedTerms ..]
    refine (hψ x' y' rp v).trans ?_
    apply Iff.of_eq
    apply congrArg (ψ.realize N)
    funext s j
    rcases j with old | (i | j)
    · change old.val = ((origin s old).subst liftName).realize N vals
      rw [SortedTerm.realize_subst,evalNames]
      exact (evalOrigin s old).symm
    · by_cases h : good i
      · cases s <;> simp [sub,newCode,h,x',y',vals,SortedTerm.realize]
      · cases s with
        | vf => simp [sub,newCode,h,x',vals,SortedTerm.realize]
        | rv =>
          change y' i = (newCode .rv i).realize N vals
          rw [show newCode .rv i = .app .rvOne (fun j => j.elim0) from ite_eq_right h]
          change y' i = 1
          simp [y',h]
    · rfl

end GeneralizedEuler.Section5
