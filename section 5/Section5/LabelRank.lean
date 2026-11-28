module

public import Section5.ProjectionPartitions
public import Section2.DimensionLower
public import Section2.RVGeneratedClosure
public import Section2.Pregeometry

/-! The RV projection rank of Remark 2.27 implies the two dimension
conditions in the lifting induction. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder

universe z

variable {L : Language} {E : Type*} {X : TCsort → Type z}
  {M : SortedStructure L E X} (S : SortedSubstructure M)

/-- The relative RV pregeometry and the characterization of projection
dimension by the ranks of points. -/
structure RVProjectionRank [TopologicalSpace (X .rv)] where
  matroid : Matroid (X .rv)
  ground : matroid.E = Set.univ
  closure_of_definable : ∀ n (p : labelAssignment n X) (r : X .rv),
    SortedDefinableOver M (fun s => S.carrier s ∪ Set.range (p s))
      {a : labelAssignment 1 X | a .rv 0 = r} →
    r ∈ matroid.closure (Set.range (p .rv))
  term_of_closure : ∀ n (p : labelAssignment n X),
    matroid.closure (Set.range (p .rv)) ⊆
      (M.termGenerated (fun s => Sum.elim (Subtype.val : S.carrier s → X s) (p s))).carrier .rv
  projection : ∀ n (A : Set (labelAssignment n X)), SortedDefinableOver M S.carrier A →
    (∀ a ∈ A, ((matroid.eRk (Set.range (a .rv))).toNat : WithBot ℕ) ≤ labelProjectionDimension A) ∧
    (A.Nonempty → ∃ a ∈ A, ((matroid.eRk (Set.range (a .rv))).toNat : WithBot ℕ) = labelProjectionDimension A)

private theorem labelAssignment_eta {n : ℕ} (a : labelAssignment n X) :
    rvTupleAssignment (a .rv) = a := by
  funext s i
  cases s with
  | vf => exact i.elim
  | rv => rfl

private theorem interior_empty_of_omitted_coordinate
    [LinearOrder (X .rv)] [TopologicalSpace (X .rv)] [OrderTopology (X .rv)]
    [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]
    {n k : ℕ} (hk : k < n) (p : Fin k ↪ Fin n) (A : Set (labelAssignment n X))
    (inj : Set.InjOn (projectLabels p) A) : interior (rvTupleAssignment ⁻¹' A) = ∅ := by
  classical
  have nonsurj : ¬ Function.Surjective p := by
    intro surj
    have eq := Fintype.card_congr (Equiv.ofBijective p ⟨p.injective, surj⟩)
    exact hk.ne (by simpa using eq)
  unfold Function.Surjective at nonsurj
  push Not at nonsurj
  obtain ⟨j, hj⟩ := nonsurj
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  let f (y : X .rv) := Function.update a j y
  have cf : Continuous f := continuous_const.update j continuous_id
  have atA : a j ∈ f ⁻¹' interior (rvTupleAssignment ⁻¹' A) := by simpa [f] using ha
  obtain ⟨l, u, hlu, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage cf).mem_nhds atA)
  obtain ⟨b, hab, hbu⟩ := exists_between hlu.2
  have hb := interior_subset (sub ⟨hlu.1.trans hab, hbu⟩)
  have eq : f b ∘ p = a ∘ p := by
    funext i
    have ne : p i ≠ j := fun he => hj i he
    exact Function.update_of_ne ne b a
  have ha' : rvTupleAssignment a ∈ A := (interior_subset : interior (rvTupleAssignment ⁻¹' A) ⊆ _) ha
  have hb' : rvTupleAssignment (f b) ∈ A := hb
  have same := inj hb' ha' (congrArg rvTupleAssignment eq)
  have coordinate : f b j = a j := congrFun (congrFun same .rv) j
  exact hab.ne (by simpa [f] using coordinate.symm)

/-- A definable RV set with interior contains a tuple of full rank.
Otherwise compactness covers it by finitely many injective projections
omitting a coordinate. Each of those pieces is nowhere dense. -/
theorem rv_full_rank_of_interior
    [LinearOrder (X .rv)] [TopologicalSpace (X .rv)] [OrderTopology (X .rv)]
    [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]
    (B : Matroid (X .rv)) (ground : B.E = Set.univ)
    (terms : ∀ n (a : labelAssignment n X), B.closure (Set.range (a .rv)) ⊆
      (M.termGenerated (fun s => Sum.elim (Subtype.val : S.carrier s → X s) (a s))).carrier .rv)
    {n : ℕ} (sat : RealizesFinitelySatisfiableTypes M (WithBase S.carrier (RVVariables (Fin n)))
      (BaseAssignments S.carrier (RVVariables (Fin n))))
    (tame : ∀ {C : Set (labelAssignment n X)}, SortedDefinableOver M S.carrier C →
      interior (rvTupleAssignment ⁻¹' C) = ∅ → IsNowhereDense (rvTupleAssignment ⁻¹' C))
    {A : Set (labelAssignment n X)} (defA : SortedDefinableOver M S.carrier A)
    (openA : (interior (rvTupleAssignment ⁻¹' A)).Nonempty) :
    ∃ a ∈ A, B.eRk (Set.range (a .rv)) = n := by
  have bound (a : labelAssignment n X) : B.eRk (Set.range (a .rv)) ≤ (n : ℕ∞) := by
    apply (B.eRk_le_encard _).trans
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (by simp)
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := openA
    exact ⟨rvTupleAssignment a, (interior_subset : interior (rvTupleAssignment ⁻¹' A) ⊆ _) ha,
      le_antisymm (bound _) (by simp)⟩
  | succ k =>
    by_contra no
    push Not at no
    have pointwise (a : labelAssignment (k+1) X) (ha : a ∈ A) :
        ∃ (p : Fin k ↪ Fin (k+1)) (C : Set (labelAssignment (k+1) X)),
        SortedDefinableOver M S.carrier C ∧ a ∈ projectionUnique p C := by
      have le : B.eRk (Set.range (a .rv)) ≤ (k : ℕ∞) := by
        have lt := lt_of_le_of_ne (bound a) (no a ha)
        have finite := ne_top_of_le_ne_top (by simp) (bound a)
        rw [← ENat.natCast_toNat finite] at lt ⊢
        exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast lt)
      obtain ⟨p, dep⟩ := exists_coordinate_basis_of_rank_le B ground (a .rv) (Nat.le_succ k) le
      obtain ⟨C, defC, uniq⟩ := projectionUnique_of_termGenerated (S := S) p a
        (fun j => terms k (projectLabels p a) (dep (Set.mem_range_self j)))
      exact ⟨p, C, defC, uniq⟩
    obtain ⟨N, P, proj, defP, _, cover, inj⟩ := definable_injective_projection_partition sat A defA pointwise
    have thin (i : Fin N) : IsNowhereDense (rvTupleAssignment ⁻¹' P i) :=
      tame (defP i) (interior_empty_of_omitted_coordinate (Nat.lt_succ_self k) (proj i) (P i) (inj i))
    have nd := IsNowhereDense.iUnion thin
    rw [← Set.preimage_iUnion, cover] at nd
    have sub := interior_mono (subset_closure : rvTupleAssignment ⁻¹' A ⊆ _)
    exact ((openA.mono sub).ne_empty nd).elim

/-- Construct the RV rank from relative term closure. The upper bound uses
the injective coordinate charts of Macpherson, Marker and Steinhorn,
Theorem 4.11. Saturation and the nowhere dense lemma give attainment. -/
def rvProjectionRank_of_termClosure
    [LinearOrder (X .rv)] [TopologicalSpace (X .rv)] [OrderTopology (X .rv)]
    [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]
    (exchange : ∀ (R : Set (X .rv)) (a b : X .rv),
      a ∈ S.rvClosure (insert b R) → a ∉ S.rvClosure R → b ∈ S.rvClosure (insert a R))
    (closed : ∀ (R : Set (X .rv)) (r : X .rv), SortedDefinableOver M (S.adjoinRV R).carrier
      {v : ∀ s, RVVariables Unit s → X s | v .rv () = r} → r ∈ S.rvClosure R)
    (sat : ∀ n, RealizesFinitelySatisfiableTypes M (WithBase S.carrier (RVVariables (Fin n)))
      (BaseAssignments S.carrier (RVVariables (Fin n))))
    (tame : ∀ {n} {C : Set (labelAssignment n X)}, SortedDefinableOver M S.carrier C →
      interior (rvTupleAssignment ⁻¹' C) = ∅ → IsNowhereDense (rvTupleAssignment ⁻¹' C))
    (cells : ∀ {n} (A : Set (labelAssignment n X)), SortedDefinableOver M S.carrier A →
      ∀ a ∈ A, ∃ (k : ℕ) (p : Fin k ↪ Fin n) (C : Set (labelAssignment n X)),
        SortedDefinableOver M S.carrier C ∧ C ⊆ A ∧ a ∈ C ∧ Set.InjOn (projectLabels p) C ∧
        (interior (coordinateProjection p '' (rvTupleAssignment ⁻¹' C))).Nonempty) :
    RVProjectionRank S := by
  let B := matroidOfExchangeClosure S.rvClosure exchange (fun _ _ => S.rvClosure_finite)
  have closure (R : Set (X .rv)) : B.closure R = S.rvClosure R :=
    matroidOfExchangeClosure_closure _ _ _ _
  have ground : B.E = Set.univ := matroidOfExchangeClosure_ground _ _ _
  have dcl (n : ℕ) (p : labelAssignment n X) (r : X .rv)
      (h : SortedDefinableOver M (fun s => S.carrier s ∪ Set.range (p s))
        {a : labelAssignment 1 X | a .rv 0 = r}) : r ∈ B.closure (Set.range (p .rv)) := by
    rw [closure]
    apply closed
    let rename (s : TCsort) : RVVariables (Fin 1) s → RVVariables Unit s :=
      match s with
      | .vf => PEmpty.elim
      | .rv => fun _ => ()
    have d := h.pullback_relabel rename
    have d' : SortedDefinableOver M (S.adjoinRV (Set.range (p .rv))).carrier
        {v : ∀ s, RVVariables Unit s → X s | v .rv () = r} := by
      apply d.mono
      intro s y hy
      rcases hy with hy | ⟨i, rfl⟩
      · exact S.subset_adjoinRV _ s hy
      · cases s with
        | vf => exact i.elim
        | rv => exact S.subset_adjoinRV_rv _ (Set.mem_range_self i)
    exact d'
  have terms (n : ℕ) (p : labelAssignment n X) : B.closure (Set.range (p .rv)) ⊆
      (M.termGenerated (fun s => Sum.elim (Subtype.val : S.carrier s → X s) (p s))).carrier .rv := by
    rw [closure]
    change (S.adjoinRV (Set.range (p .rv))).carrier .rv ⊆ _
    rw [S.adjoinRV_range]
    have hp : rvTermAssignment (p .rv) = p := by
      funext s i
      cases s with
      | vf => exact i.elim
      | rv => rfl
    rw [hp]
  refine ⟨B, ground, dcl, terms, ?_⟩
  intro n A defA
  let D := rvTupleAssignment ⁻¹' A
  let d := projectionDimension D
  have toTuple {a : labelAssignment n X} (ha : a ∈ A) : a .rv ∈ D :=
    labelAssignment_eta a ▸ ha
  have dim (ne : A.Nonempty) : labelProjectionDimension A = (d : WithBot ℕ) :=
    dimensionWithBot_of_nonempty (ne.elim fun a ha => ⟨a .rv, toTuple ha⟩) d
  have upper (a : labelAssignment n X) (ha : a ∈ A) :
      (B.eRk (Set.range (a .rv))).toNat ≤ d := by
    obtain ⟨k, p, C, defC, sub, hc, inj, op⟩ := cells A defA a ha
    let f : C ↪ labelAssignment k X := ⟨fun q => projectLabels p q.val,
      fun q r eq => Subtype.ext (inj q.property r.property eq)⟩
    have graph : SortedDefinableOver M S.carrier
        {v : SortedAssignment X (SumVariables (RVVariables (Fin n)) (RVVariables (Fin k))) |
          ∃ a : C, a.val = (fun s => v s ∘ Sum.inl) ∧ f a = (fun s => v s ∘ Sum.inr)} := by
      have h := (defC.pullback_relabel (fun _ => Sum.inl)).inter (projectLabels_definable (S := S) p)
      convert h using 1
      ext v
      change (∃ a : C, a.val = (fun s => v s ∘ Sum.inl) ∧ f a = (fun s => v s ∘ Sum.inr)) ↔
        (fun s => v s ∘ Sum.inl) ∈ C ∧ projectLabels p (fun s => v s ∘ Sum.inl) = (fun s => v s ∘ Sum.inr)
      constructor
      · rintro ⟨⟨q, hq⟩, eq, he⟩
        change q = _ at eq
        exact ⟨eq ▸ hq, eq ▸ he⟩
      · rintro ⟨hq, he⟩
        exact ⟨⟨_, hq⟩, rfl, he⟩
    have one := graph.singleton_of_embedding_graph f ⟨a, hc⟩
    have dep : Set.range (a .rv) ⊆ B.closure (Set.range ((projectLabels p a) .rv)) := by
      rintro _ ⟨j, rfl⟩
      apply dcl k (projectLabels p a)
      let q (_ : Fin 1) := j
      have defProj : DefinableRelation M (fun s => S.carrier s ∪ Set.range (projectLabels p a s))
          (fun v w => projectLabels q v = w) :=
        (projectLabels_definable (M := M) (S := S) q).mono (fun _ => Set.subset_union_left)
      have h := defProj.image one
      convert h using 1
      ext v
      constructor
      · intro eq
        refine ⟨a, rfl, ?_⟩
        funext s i
        cases s with
        | vf => exact i.elim
        | rv =>
          change a .rv j = v .rv i
          rw [Subsingleton.elim i (0 : Fin 1)]
          exact eq.symm
      · rintro ⟨_, rfl, he⟩
        exact (congrFun (congrFun he .rv) 0).symm
    have hcard : (Set.range ((projectLabels p a) .rv)).encard ≤ (k : ℕ∞) := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans_eq (by simp)
    have le := ((B.eRk_mono dep).trans_eq (B.eRk_closure_eq _)).trans
      ((B.eRk_le_encard _).trans hcard)
    exact (by simpa using ENat.toNat_le_toNat le (by simp) : _ ≤ k).trans
      (le_projectionDimension ⟨p, op.mono (interior_mono (Set.image_mono (Set.preimage_mono sub)))⟩)
  refine ⟨fun a ha => (dim ⟨a, ha⟩).symm ▸ WithBot.coe_le_coe.mpr (upper a ha), ?_⟩
  intro ne
  obtain ⟨p, op⟩ := hasInteriorProjection_projectionDimension (ne.elim fun a ha => ⟨a .rv, toTuple ha⟩)
  have j : rvTupleAssignment ⁻¹' (projectLabels p '' A) = coordinateProjection p '' D := by
    ext v
    constructor
    · rintro ⟨a, ha, e⟩
      exact ⟨a .rv, toTuple ha, congrFun e .rv⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨rvTupleAssignment a, ha, rfl⟩
  obtain ⟨b, ⟨a, ha, rfl⟩, full⟩ := rv_full_rank_of_interior S B ground terms (sat d) tame
    (projectLabels_image_definable p defA) (j.symm ▸ op)
  have le : (d : ℕ∞) ≤ B.eRk (Set.range (a .rv)) :=
    full ▸ B.eRk_mono (by rintro _ ⟨i, rfl⟩; exact Set.mem_range_self (p i))
  have finite := ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.finite_range (a .rv)))
    (B.eRk_le_encard _)
  refine ⟨a, ha, ?_⟩
  rw [dim ne]
  apply congrArg (fun m : ℕ => (m : WithBot ℕ))
  exact (upper a ha).antisymm (by simpa using ENat.toNat_le_toNat le finite)

namespace RVProjectionRank

variable [TopologicalSpace (X .rv)] (rank : RVProjectionRank S)

include rank in
private theorem rank_ne_top {n : ℕ} (a : labelAssignment n X) :
    rank.matroid.eRk (Set.range (a .rv)) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr (Set.finite_range (a .rv)))
    (rank.matroid.eRk_le_encard _)

include rank in
theorem pointwiseBasis {n k : ℕ} (hk : k ≤ n)
    {A : Set (labelAssignment n X)} (defA : SortedDefinableOver M S.carrier A)
    (dim : labelProjectionDimension A ≤ (k : WithBot ℕ))
    {a : labelAssignment n X} (ha : a ∈ A) :
    ∃ p : Fin k ↪ Fin n, ∃ B : Set (labelAssignment n X),
      SortedDefinableOver M S.carrier B ∧ a ∈ projectionUnique p B := by
  have h := WithBot.coe_le_coe.mp (((rank.projection n A defA).1 a ha).trans dim)
  have le : rank.matroid.eRk (Set.range (a .rv)) ≤ (k : ℕ∞) := by
    rw [← ENat.natCast_toNat (rank_ne_top S rank a)]
    exact_mod_cast h
  obtain ⟨p, hp⟩ := exists_coordinate_basis_of_rank_le rank.matroid rank.ground (a .rv) hk le
  obtain ⟨B, defB, hB⟩ := projectionUnique_of_termGenerated (S := S) p a
    (fun j => rank.term_of_closure k (projectLabels p a) (hp (Set.mem_range_self j)))
  exact ⟨p, B, defB, hB⟩

include rank in
theorem preimage_le {n : ℕ} {U V : Set (labelAssignment n X)} (e : U ≃ V)
    (graph : DefinableRelation M S.carrier (fun a b => ∃ ha : a ∈ U, (e ⟨a, ha⟩).val = b))
    {C : Set (labelAssignment n X)} (defC : SortedDefinableOver M S.carrier C) :
    labelProjectionDimension (rvPreimage e C) ≤ labelProjectionDimension C := by
  classical
  obtain emp | ne := (rvPreimage e C).eq_empty_or_nonempty
  · simp [emp, labelProjectionDimension]
  obtain ⟨a, ha, hdim⟩ := (rank.projection n _ (rvPreimage_definable e graph defC)).2 ne
  obtain ⟨hU, hC⟩ := ha
  let b := e ⟨a, hU⟩
  let A (s : TCsort) := S.carrier s ∪ Set.range (b.val s)
  let f : U ↪ labelAssignment n X := ⟨fun u => (e u).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have defF : SortedDefinableOver M S.carrier
      {v : SortedAssignment X (SumVariables (RVVariables (Fin n)) (RVVariables (Fin n))) |
        ∃ u : U, u.val = (fun s => v s ∘ Sum.inl) ∧ f u = (fun s => v s ∘ Sum.inr)} := by
    unfold DefinableRelation at graph
    convert graph using 1
    ext v
    constructor
    · rintro ⟨⟨u, hu⟩, rfl, he⟩
      exact ⟨hu, he⟩
    · rintro ⟨h, he⟩
      exact ⟨⟨_, h⟩, rfl, he⟩
  have defPoint : SortedDefinableOver M A ({a} : Set (labelAssignment n X)) :=
    defF.singleton_of_embedding_graph f ⟨a, hU⟩
  have coord (j : Fin n) : a .rv j ∈ rank.matroid.closure (Set.range (b.val .rv)) := by
    apply rank.closure_of_definable n b.val
    let p (_ : Fin 1) := j
    have defProj : DefinableRelation M A (fun a b => projectLabels p a = b) :=
      (projectLabels_definable (M := M) (S := S) p).mono (B := A) (fun _ => Set.subset_union_left)
    have h := defProj.image defPoint
    convert h using 1
    ext v
    constructor
    · intro hv
      refine ⟨a, rfl, ?_⟩
      funext s l
      cases s with
      | vf => exact l.elim
      | rv =>
        have hl : l = 0 := Subsingleton.elim _ _
        exact hl.symm ▸ hv.symm
    · rintro ⟨x, rfl, he⟩
      exact (congrFun (congrFun he .rv) 0).symm
  have sub : Set.range (a .rv) ⊆ rank.matroid.closure (Set.range (b.val .rv)) := by
    rintro _ ⟨j, rfl⟩
    exact coord j
  have le := (rank.matroid.eRk_mono sub).trans_eq (rank.matroid.eRk_closure_eq _)
  rw [← hdim]
  exact (WithBot.coe_le_coe.mpr (ENat.toNat_le_toNat le (rank_ne_top S rank b.val))).trans
    ((rank.projection n C defC).1 b.val hC)

end RVProjectionRank

end GeneralizedEuler.Section5
