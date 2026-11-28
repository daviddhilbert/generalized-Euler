module

public import Section5.VFDefinableRank
public import Section5.DefinableCovers
public import Section2.DimensionFormulas
import all Section2.Dimension

/-! Lemma 2.26 over the original base. Terms in a coordinate basis
give the local charts. Saturation selects a finite fixed-base cover. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder FirstOrder.Language

universe z

private theorem definable_singleton_field_coordinate
    {L : Language} {E : Type*} {X : TCsort → Type z} {M : SortedStructure L E X}
    {A : ∀ s, Set (X s)} {n : ℕ} {R : Type} [Finite R]
    {a : SortedAssignment X (MixedVariables n R)} (d : SortedDefinableOver M A {a}) (i : Fin n) :
    SortedDefinableOver M A {v : fieldAssignment 1 X | v .vf 0 = a .vf i} := by
  let V := MixedVariables n R
  let P := MixedVariables 1 Empty
  have relation : DefinableRelation M A
      (fun x : SortedAssignment X V => fun y : SortedAssignment X P => y .vf 0 = x .vf i) :=
    SortedDefinableOver.coordinate_eq (Var := SumVariables V P) .vf (.inr 0) (.inl i)
  convert relation.image d using 1
  ext y
  change y .vf 0 = a .vf i ↔ ∃ x ∈ ({a} : Set (SortedAssignment X V)), y .vf 0 = x .vf i
  simp

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {L : Language.{z,z}} [L.Structure K] {E : Type z} {O : ValuationSubring K}
  [L.Structure (Residue O)] {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  {n m : ℕ}

local notation "N" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
local notation "V" => MixedVariables n (Fin m)
local notation "VFTuple" => MixedTuple Z n (Fin m)

noncomputable section

set_option linter.style.haveILetI false in
private theorem exists_fixed_base_vf_chart_embedding
    (recovery : UnaryRecoveryHypotheses S)
    (D : Set (SortedAssignment Z V)) (d : SortedDefinableOver N S.carrier D)
    (bound : ∀ a ∈ D, ((vfTermMatroid S recovery).eRk (Set.range (a .vf))).toNat ≤
      vfDimension (mixedTuple '' D))
    (padding : S.carrier .vf) (tag : ℕ ↪ RV0 O) (tags : ∀ i, tag i ∈ S.carrier .rv) :
    let U := mixedTuple '' D
    let k := vfDimension U
    ∃ f : U ↪ (Fin k → K) × ((Fin m → RV0 O) × RV0 O),
      SortedDefinableOver N S.carrier {a : SortedAssignment Z (ChartGraphVariables n (Fin m) k) |
        ∃ x : U, x.val = chartInput a ∧ f x = chartOutput a} := by
  classical
  letI := valuedStructureOfSorted N ∅
  let U := mixedTuple '' D
  let k := vfDimension U
  let B := vfTermMatroid S recovery
  let J := convexLanguage L
  let Names := (S.carrier .vf : Type z) ⊕ Fin k
  let Code := (Fin k ↪ Fin n) × (Fin n → J.Term Names)
  let named (p : Fin k ↪ Fin n) (x : Fin n → K) : Names → K := Sum.elim Subtype.val (x ∘ p)
  let chart (c : Code) : Set (SortedAssignment Z V) :=
    {a | ∀ j, a .vf j = (c.2 j).realize (named c.1 (a .vf))}
  have defChart (c : Code) : SortedDefinableOver N S.carrier (chart c) := by
    let t (i : Names) : SortedTerm L E (WithBase S.carrier V) .vf :=
      .var (Sum.map id c.1 i)
    have one (j : Fin n) :
        SortedDefinableOver N S.carrier {a : SortedAssignment Z V |
          a .vf j = (c.2 j).realize (named c.1 (a .vf))} := by
      refine ⟨.equal (.var (.inr j)) (liftValuedTerm t (c.2 j)),fun a => ?_⟩
      change a .vf j = _ ↔ a .vf j =
        (liftValuedTerm t (c.2 j)).realize N (fun s => Sum.elim Subtype.val (a s))
      rw [realize_liftValuedTerm N (∅ : Set K)]
      have eq : (fun i => (t i).realize N (fun s => Sum.elim Subtype.val (a s))) = named c.1 (a .vf) := by
        funext i
        cases i <;> rfl
      rw [eq]
    convert SortedDefinableOver.iInter one using 1
    ext a
    simp only [chart, Set.mem_ofPred_eq, Set.mem_iInter]
  have kn : k ≤ n := by
    unfold k U vfDimension
    exact Finset.sup_le (fun j hj => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have pointwise : ∀ a ∈ D, ∃ c, a ∈ chart c := by
    intro a ha
    have rankFinite : B.eRk (Set.range (a .vf)) ≠ ⊤ :=
      ((B.eRk_le_encard _).trans_lt (Set.finite_range _).encard_lt_top).ne
    have rk : B.eRk (Set.range (a .vf)) ≤ (k : ℕ∞) := by
      rw [← ENat.natCast_toNat_eq_self.mpr rankFinite]
      exact_mod_cast bound a ha
    have ground : B.E = Set.univ := vfTermMatroid_ground S recovery
    obtain ⟨p, sub⟩ := exists_coordinate_basis_of_rank_le B ground (a .vf) kn rk
    have surj : ∀ x : ↥(S.carrier .vf ∪ Set.range (a .vf ∘ p)), ∃ i : Names, named p (a .vf) i = x.val := by
      intro x
      rcases x.property with h | ⟨i, hi⟩
      · exact ⟨.inl ⟨x.val,h⟩,rfl⟩
      · exact ⟨.inr i,hi⟩
    choose index val using surj
    have eq : named p (a .vf) ∘ index = Subtype.val := funext val
    have terms (j : Fin n) : ∃ t : J.Term Names, a .vf j = t.realize (named p (a .vf)) := by
      have mem := sub (Set.mem_range_self j)
      change a .vf j ∈ (vfTermMatroid S recovery).closure (Set.range (a .vf ∘ p)) at mem
      rw [vfTermMatroid_closure] at mem
      obtain ⟨t, ht⟩ := Substructure.mem_closure_iff_exists_term.mp mem
      exact ⟨t.relabel index, by rw [Term.realize_relabel, eq, ht]⟩
    choose t ht using terms
    exact ⟨(p,t),ht⟩
  obtain ⟨C, cover⟩ := finite_definable_cover (recovery.saturated n (Fin m) inferInstance) D d chart defChart pointwise
  let idx := (Fintype.equivFin {c : Code // c ∈ C}).symm
  let code (i : Fin (Fintype.card {c : Code // c ∈ C})) := (idx i).val
  let pieces (i : Fin (Fintype.card {c : Code // c ∈ C})) := mixedTuple '' chart (code i)
  have injective : Function.Injective (mixedTuple (X := Z) (n := n) (R := Fin m)) := by
    intro a b eq
    funext s i
    cases s
    · exact congrFun (congrArg Prod.fst eq) i
    · exact congrFun (congrArg Prod.snd eq) i
  have defImage {A : Set (SortedAssignment Z V)} (defA : SortedDefinableOver N S.carrier A) :
      SortedDefinableOver N S.carrier {a | mixedTuple a ∈ mixedTuple '' A} := by
    convert defA using 1
    ext a
    exact ⟨fun ⟨b, hb, he⟩ => injective he ▸ hb, fun ha => ⟨a,ha,rfl⟩⟩
  apply exists_definable_embedding_of_projection_cover U pieces (defImage d) (fun i => defImage (defChart (code i)))
    ?_ (fun _ => k) (fun _ => le_rfl) (fun i => (code i).1) ?_ padding (Fin.valEmbedding.trans tag)
    (fun i => tags i.val)
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨c,hc,ht⟩ := cover a ha
    exact ⟨idx.symm ⟨c,hc⟩, ⟨a,by simpa only [code, Equiv.apply_symm_apply],rfl⟩⟩
  · intro i x hx y hy same
    obtain ⟨a, ha, rfl⟩ := hx.2
    obtain ⟨b, hb, rfl⟩ := hy.2
    change (coordinateProjection (code i).1 (a .vf), a .rv) =
      (coordinateProjection (code i).1 (b .vf), b .rv) at same
    have vfEq : coordinateProjection (code i).1 (a .vf) = coordinateProjection (code i).1 (b .vf) :=
      congrArg Prod.fst same
    have rvEq : a .rv = b .rv := congrArg Prod.snd same
    have eq : named (code i).1 (a .vf) = named (code i).1 (b .vf) := by
      change Sum.elim Subtype.val (coordinateProjection (code i).1 (a .vf)) =
        Sum.elim Subtype.val (coordinateProjection (code i).1 (b .vf))
      rw [vfEq]
    change (a .vf, a .rv) = (b .vf, b .rv)
    refine Prod.ext ?_ rvEq
    funext j
    exact (ha j).trans ((congrArg (fun v => ((code i).2 j).realize v) eq).trans (hb j).symm)

set_option linter.style.haveILetI false in
/-- Lemma 2.26 with the rank and chart construction over the same base.
The only dimension input is the ordinary rank theorem on the field sort. -/
theorem leastVFArity_of_vfProjectionRank
    (recovery : UnaryRecoveryHypotheses S)
    (rank : HasVFProjectionRankBySingletons (L := L) (hO := hO) (power := power))
    {D : Set (SortedAssignment Z V)} (d : SortedDefinableOver N S.carrier D) (ne : D.Nonempty)
    (sat : ∀ y : Fin m → RV0 O,
      let A := ((N).termGenerated (namedTuple S (rvTermAssignment («Z» := Z) y))).carrier
      RealizesFinitelySatisfiableTypes N (WithBase A (MixedVariables n Empty))
        (BaseAssignments A (MixedVariables n Empty)))
    (padding : S.carrier .vf) (tag : ℕ ↪ RV0 O) (tags : ∀ i, tag i ∈ S.carrier .rv) :
    IsLeast (definableMixedEmbeddingArities N S.carrier (mixedTuple '' D)) (vfDimension (mixedTuple '' D)) := by
  letI := valuedStructureOfSorted N ∅
  let B := vfTermMatroid S recovery
  have rankAt (y : Fin m → RV0 O) := vf_fiber_projection_rank S recovery rank d y (sat y)
  have upper := exists_fixed_base_vf_chart_embedding S recovery D d
    (fun a ha => ((rankAt (a .rv)).1 _ ⟨a,ha,rfl⟩).trans (projectionDimension_fiber_le_vfDimension _ _))
    padding tag tags
  apply isLeast_definableMixedEmbeddingArities_of_chart_embedding N S.carrier _ (ne.image mixedTuple)
    upper B (fun y => (rankAt y).2)
  intro j R _ a b defA
  rintro _ ⟨i,rfl⟩
  change a .vf i ∈ (vfTermMatroid S recovery).closure (Set.range (b .vf))
  rw [vfTermMatroid_closure]
  by_contra outside
  obtain ⟨x, different, same⟩ := recovery.move j (b .vf) (a .vf i) outside
  exact undefinable_vf_singleton_of_sameUnaryType different same (definable_singleton_field_coordinate defA i)

end

end GeneralizedEuler.Section5
