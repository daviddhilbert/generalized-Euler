module

public import Section5.FixedBaseRatioDefinability
import all Section3.SliceExceptions
import all Section5.UnaryResidueRefinement
import all Section2.ResidueTopology

/-! Remark 3.30 with the finite exception and every interval definable
over the original base. The old common refinement shows that only
finitely many labels fail the scale-free test. The new intervals are cut
out of the good labels by counting the finitely many failures to the
left, so they need no parameters outside the base. -/

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Filter
open scoped Topology

universe u

section ResidueOrder

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] {E : Type u} (O : ValuationSubring K)
  [convexRing : Fact (IsOrderConvex O)] [L.Structure (Residue O)] (power : E → RV0 O → RV0 O)

local notation "convexity" => convexRing.out
local notation "Z" => CanonicalSort O
local notation "k" => Residue O
local notation "p" => IsLocalRing.residue O

noncomputable local instance fixedBaseUnaryRefinementLinearOrder1 : LinearOrder k := residueLinearOrder O convexity
local instance fixedBaseUnaryRefinementIsOrderedRing2 : IsOrderedRing k := residue_isOrderedRing O convexity
noncomputable local instance fixedBaseUnaryRefinementTopologicalSpace3 : TopologicalSpace k := residueOrderTopology O convexity
local instance fixedBaseUnaryRefinementOrderTopology4 : OrderTopology k := ⟨rfl⟩

section Rank

variable {O}


theorem rankAtLeast_mono {Y : Set k} {j : ℕ} {x x' : k} (h : x ≤ x')
    (hx : x ∈ rankAtLeast Y j) : x' ∈ rankAtLeast Y j := by
  cases j with
  | zero => trivial
  | succ j =>
    obtain ⟨y,hy,hyx,hyj⟩ := hx
    exact ⟨y,hy,hyx.trans_le h,hyj⟩


theorem rankAtLeast_succ_subset {Y : Set k} (j : ℕ) : rankAtLeast Y (j+1) ⊆ rankAtLeast Y j := by
  induction j with
  | zero => intro _ _; trivial
  | succ j ih =>
    rintro x ⟨y,hy,hyx,hyj⟩
    exact ⟨y,hy,hyx,ih hyj⟩


theorem rankAtLeast_anti {Y : Set k} {i j : ℕ} (h : i ≤ j) : rankAtLeast Y j ⊆ rankAtLeast Y i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (rankAtLeast_succ_subset _).trans ih


theorem rankAtLeast_bound {Y : Set k} (fY : Y.Finite) {j : ℕ} {x : k}
    (hx : x ∈ rankAtLeast Y j) : j ≤ (Y ∩ Iio x).ncard := by
  induction j generalizing x with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨y,hy,hyx,hyj⟩ := hx
    have h₁ := ih hyj
    have h₂ : (Y ∩ Iio y).ncard < (Y ∩ Iio x).ncard := by
      refine Set.ncard_lt_ncard ⟨fun t ht => ⟨ht.1,(mem_Iio.mp ht.2).trans hyx⟩,fun hsub => ?_⟩
        (fY.inter_of_left _)
      exact lt_irrefl y (mem_Iio.mp (hsub ⟨hy,hyx⟩).2)
    omega


theorem exists_rank {Y : Set k} (fY : Y.Finite) (x : k) :
    ∃ j, j ≤ Y.ncard ∧ x ∈ rankAtLeast Y j ∧ x ∉ rankAtLeast Y (j+1) := by
  classical
  have top : x ∉ rankAtLeast Y (Y.ncard + 1) := fun h => by
    have h₁ := rankAtLeast_bound fY h
    have h₂ := Set.ncard_le_ncard (inter_subset_left : Y ∩ Iio x ⊆ Y) fY
    omega
  have ex : ∃ j, x ∉ rankAtLeast Y (j+1) := ⟨_,top⟩
  refine ⟨Nat.find ex,Nat.find_min' ex top,?_,Nat.find_spec ex⟩
  rcases hj : Nat.find ex with _ | j
  · trivial
  · have := Nat.find_min ex (show j < Nat.find ex by omega)
    exact not_not.mp this


theorem rank_unique {Y : Set k} {x : k} {i j : ℕ}
    (hi : x ∈ rankAtLeast Y i ∧ x ∉ rankAtLeast Y (i+1))
    (hj : x ∈ rankAtLeast Y j ∧ x ∉ rankAtLeast Y (j+1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.2 (rankAtLeast_anti h hj.1)).elim
  · exact h
  · exact (hj.2 (rankAtLeast_anti h hi.1)).elim


theorem rank_no_point {Y : Set k} {j : ℕ} {x x' y : k} (hx : x ∈ rankAtLeast Y j)
    (hx' : x' ∉ rankAtLeast Y (j+1)) (hy : y ∈ Y) (hxy : x ≤ y) (hyx' : y < x') : False :=
  hx' ⟨y,hy,hyx',rankAtLeast_mono hxy hx⟩


theorem rank_locally_constant {Y : Set k} (fY : Y.Finite) {x : k} (hx : x ∉ Y) :
    ∃ l u, l < x ∧ x < u ∧ ∀ x', l < x' → x' < u → ∀ j, (x' ∈ rankAtLeast Y j ↔ x ∈ rankAtLeast Y j) := by
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (fY.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨l,u,hl,hu,fun x' h₁ h₂ j => ?_⟩
  cases j with
  | zero => exact iff_of_true trivial trivial
  | succ j =>
    have side (y : k) (hy : y ∈ Y) : y ≤ l ∨ u ≤ y := by
      by_contra h
      push Not at h
      exact sub ⟨h.1,h.2⟩ hy
    constructor
    · rintro ⟨y,hy,hyx,hyj⟩
      refine ⟨y,hy,?_,hyj⟩
      rcases side y hy with h | h
      · exact h.trans_lt hl
      · exact absurd (hyx.trans h₂) (not_lt.mpr h)
    · rintro ⟨y,hy,hyx,hyj⟩
      refine ⟨y,hy,?_,hyj⟩
      rcases side y hy with h | h
      · exact h.trans_lt h₁
      · exact absurd (hyx.trans hu) (not_lt.mpr h)

end Rank

/-- Remark 3.30 over the original base. The finite exception and every
interval of the common refinement are definable over the base names in
the residue sort, and every interval carries the charts of the
original refinement. -/
theorem fixed_base_unary_residue_refinement_of_contractions
    (S : SortedSubstructure (canonicalStructure (L := L) O convexity power)) (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := k) F)
    (omin : IsOMinimal (K := k) L) (monotonicity : UnaryResidueMonotonicity (L := L) O)
    (induced : HasInducedResidueDefinability O (canonicalStructure (L := L) O convexity power))
    (atm : ResidueAtoms (O := O) S)
    (A B : Set K) {m : ℕ} (D : Fin m → Set K) (fin : B.Finite)
    (cover : ∀ x ∈ A \ B, ∃ i, x ∈ D i) (disjoint : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (branches : ∀ i, D i ⊆ A ∧ (D i).OrdConnected ∧
      SortedDefinableOver (canonicalStructure (L := L) O convexity power) S.carrier
        {w : fieldAssignment 1 Z | w .vf 0 ∈ D i})
    (dA : SortedDefinableOver (canonicalStructure (L := L) O convexity power) S.carrier
      {w : fieldAssignment 1 Z | w .vf 0 ∈ A})
    (unit : ∀ x ∈ A, O.valuation x = 1)
    (bad : Set k) (fbad : bad.Finite)
    (dbad : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ bad))
    (R : Bool → k → RV0 O)
    (graph : ∀ b, SortedDefinableOver (canonicalStructure (L := L) O convexity power) S.carrier
      {w : ∀ s, RVVariables (Fin 1 ⊕ Unit) s → Z s |
        ∃ a : k, (a ≠ 0 ∧ a ∉ bad) ∧ w .rv (.inl 0) = residueRV O a ∧
          w .rv (.inr ()) = R b a})
    (finiteValues : ∀ b, ((unsignedValue O ∘ R b) '' {r | r ≠ 0 ∧ r ∉ bad}).Finite) :
    ∃ (X : Set k) (n : ℕ) (U : Fin n → Set k),
      X ⊆ unaryResidueLabels O A ∧ X.Finite ∧
      ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ X) ∧
      (∀ r ∈ unaryResidueLabels O A \ X, ∃! j, r ∈ U j) ∧
      ∀ j, (U j).Nonempty ∧ U j ⊆ unaryResidueLabels O A \ X ∧
        IsOpen (U j) ∧ (U j).OrdConnected ∧
        ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ U j) ∧
        U j ⊆ {r | r ≠ 0 ∧ r ∉ bad} ∧ Nonempty (UnaryResidueChart O D R (U j)) := by
  classical
  obtain ⟨X₀,n₀,U₀,_,x₀Fin,_,labels₀,parts₀⟩ :=
    unary_residue_refinement_of_contractions O power S F hF omin monotonicity induced A B D fin cover
      branches unit bad fbad R graph finiteValues
  let Safe : Set k := {r | r ≠ 0 ∧ r ∉ bad}
  let P (i : Fin m) : Set k := twoSidedLabels p ((Subtype.val : O → K) ⁻¹' D i)
  let W : Set k := Safe ∩ ⋃ i, P i
  have convex (i : Fin m) : ((Subtype.val : O → K) ⁻¹' D i).OrdConnected :=
    (branches i).2.1.preimage_mono fun _ _ h => h
  have pull (i : Fin m) (x : O) (hx : p x ∈ P i) : (x : K) ∈ D i :=
    preimage_twoSidedLabels_subset (residue_monotone O convexity) (convex i) hx
  have Pdisj (i j : Fin m) (ne : i ≠ j) (r : k) (hi : r ∈ P i) (hj : r ∈ P j) : False := by
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective r
    subst hx
    exact Set.disjoint_left.mp (disjoint i j ne) (pull i x hi) (pull j x hj)
  have Popen (i : Fin m) : IsOpen (P i) := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨⟨x,hx,lo⟩,y,hy,hi⟩
    exact Filter.mem_of_superset (Ioo_mem_nhds lo hi) (fun t ht => ⟨⟨x,hx,ht.1⟩,y,hy,ht.2⟩)
  have Pconn (i : Fin m) : (P i).OrdConnected :=
    ⟨fun _ ⟨⟨x,hx,lo⟩,_⟩ _ ⟨_,y,hy,hi⟩ _ hz => ⟨⟨x,hx,lo.trans_le hz.1⟩,y,hy,hz.2.trans_lt hi⟩⟩
  have wA : W ⊆ unaryResidueLabels O A := by
    intro r hr
    obtain ⟨i,hi⟩ := mem_iUnion.mp hr.2
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective r
    subst hx
    exact ⟨x,(branches i).1 (pull i x hi),rfl⟩
  have oldW (j : Fin n₀) : U₀ j ⊆ W := by
    obtain ⟨_,_,op,_,_,safe,⟨C⟩⟩ := parts₀ j
    intro r hr
    refine ⟨safe hr,mem_iUnion.mpr ⟨C.branch,?_⟩⟩
    obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hr)
    obtain ⟨a,ha,har⟩ := exists_between hl
    obtain ⟨b,hrb,hb⟩ := exists_between hu
    obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective a
    obtain ⟨y,hy⟩ := IsLocalRing.residue_surjective b
    subst hx hy
    exact ⟨⟨x,C.pullback x (hsub ⟨ha,har.trans hu⟩),har⟩,y,C.pullback y (hsub ⟨hl.trans hrb,hb⟩),hrb⟩
  let G : Set k := {r | RatioGood O Safe W R r}
  have oldGood (j : Fin n₀) (r : k) (hr : r ∈ U₀ j) : r ∈ G := by
    obtain ⟨_,_,op,_,_,safe,⟨C⟩⟩ := parts₀ j
    exact ratioGood_of_chart C op (oldW j) safe hr
  have GW : G ⊆ W := fun r ⟨l,u,hl,hu,hW,_⟩ => hW r hl hu
  have Gopen : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨l,u,hl,hu,hW,hg⟩
    exact Filter.mem_of_superset (Ioo_mem_nhds hl hu) (fun t ⟨h₁,h₂⟩ => ⟨l,u,h₁,h₂,hW,hg⟩)
  have GA : G ⊆ unaryResidueLabels O A := GW.trans wA
  let X := unaryResidueLabels O A \ G
  have fX : X.Finite := by
    refine x₀Fin.subset ?_
    rintro r ⟨hA,hG⟩
    by_contra h
    obtain ⟨j,hj,_⟩ := labels₀ r ⟨hA,h⟩
    exact hG (oldGood j r hj)
  -- definability over the base
  have dLabels := unaryResidueLabels_definable (S := S) A dA unit
  have dSafe : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ Safe) :=
    atm.ne_zero.and dbad.not
  have dP (i : Fin m) : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ P i) :=
    twoSidedLabels_definable atm (D i) (unaryResidueLabels_definable (S := S) (D i) (branches i).2.2
      (fun x hx => unit x ((branches i).1 hx)))
  have dUnion : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ ⋃ i, P i) :=
    (ResidueDefinableOver.exists_fin dP).of_iff fun _ => mem_iUnion.symm
  have dW : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ W) :=
    dSafe.and dUnion
  have dRatio (a : Bool) := labelRatio_definable (S := S) Safe (R a) (graph a)
  have dG : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ G) :=
    ratioGood_definable atm dW dRatio
  have dX : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ X) :=
    dLabels.and dG.not
  -- the finitely many failures and their counts
  let Y : Set k := (⋃ i, P i) \ G
  have fY : Y.Finite := by
    refine ((fbad.insert 0).union fX).subset ?_
    rintro r ⟨hP,hG⟩
    by_cases hs : r ∈ Safe
    · exact Or.inr ⟨wA ⟨hs,hP⟩,hG⟩
    · left
      by_cases h0 : r = 0
      · exact Or.inl h0
      · exact Or.inr (by_contra fun hb => hs ⟨h0,hb⟩)
  have dY : ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ Y) :=
    dUnion.and dG.not
  let N := Y.ncard
  let piece (q : Fin m × Fin (N+1)) : Set k :=
    P q.1 ∩ G ∩ (rankAtLeast Y q.2.val \ rankAtLeast Y (q.2.val+1))
  have pieceG (q : Fin m × Fin (N+1)) : piece q ⊆ G := fun _ h => h.1.2
  have pieceP (q : Fin m × Fin (N+1)) : piece q ⊆ P q.1 := fun _ h => h.1.1
  have pieceOpen (q : Fin m × Fin (N+1)) : IsOpen (piece q) := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    have hY : r ∉ Y := fun h => h.2 hr.1.2
    obtain ⟨l,u,hl,hu,loc⟩ := rank_locally_constant fY hY
    filter_upwards [(Popen q.1).mem_nhds hr.1.1,Gopen.mem_nhds hr.1.2,Ioo_mem_nhds hl hu]
      with t ht₁ ht₂ ⟨ht₃,ht₄⟩
    exact ⟨⟨ht₁,ht₂⟩,(loc t ht₃ ht₄ _).mpr hr.2.1,fun h => hr.2.2 ((loc t ht₃ ht₄ _).mp h)⟩
  have pieceConn (q : Fin m × Fin (N+1)) : (piece q).OrdConnected := by
    refine ⟨fun x hx x' hx' z hz => ?_⟩
    have zP : z ∈ P q.1 := (Pconn q.1).out hx.1.1 hx'.1.1 hz
    have zj : z ∈ rankAtLeast Y q.2.val := rankAtLeast_mono hz.1 hx.2.1
    have zj' : z ∉ rankAtLeast Y (q.2.val+1) := fun h => hx'.2.2 (rankAtLeast_mono hz.2 h)
    have zG : z ∈ G := by
      rcases eq_or_lt_of_le hz.2 with e | lt
      · exact e ▸ hx'.1.2
      · by_contra hG
        exact rank_no_point hx.2.1 hx'.2.2 ⟨mem_iUnion.mpr ⟨q.1,zP⟩,hG⟩ hz.1 lt
    exact ⟨⟨zP,zG⟩,zj,zj'⟩
  have pieceDef (q : Fin m × Fin (N+1)) :
      ResidueDefinableOver O convexity power S (fun v : Fin 1 → k => v 0 ∈ piece q) :=
    ((dP q.1).and dG).and ((rankAtLeast_definable atm dY _).and (rankAtLeast_definable atm dY _).not)
  have locate (r : k) (hr : r ∈ G) : ∃ q, r ∈ piece q := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (GW hr).2
    obtain ⟨j,hjN,hj,hj'⟩ := exists_rank fY r
    exact ⟨(i,⟨j,Nat.lt_succ_of_le hjN⟩),⟨hi,hr⟩,hj,hj'⟩
  have unique (q q' : Fin m × Fin (N+1)) (r : k) (h : r ∈ piece q) (h' : r ∈ piece q') :
      q = q' := by
    have e₁ : q.1 = q'.1 := by
      by_contra ne
      exact Pdisj _ _ ne r h.1.1 h'.1.1
    have e₂ : q.2 = q'.2 := Fin.ext (rank_unique h.2 h'.2)
    exact Prod.ext e₁ e₂
  -- definability with arbitrary parameters, for definable connectedness
  have dE (a : Bool) (s : k) :
      (univ : Set k).Definable₁ L {t | ∃ z, 0 < z ∧ labelRatio O Safe (R a) s t z} :=
    definable_fix_first O (Q := fun s t => ∃ z, 0 < z ∧ labelRatio O Safe (R a) s t z)
      ((positiveRatio_definable atm (dRatio a)).toDefinable induced) s
  have dT (a : Bool) (τ : Fin 3) :
      (univ : Set k).Definable₁ L (localRatioType O Safe (R a) τ) :=
    (localRatioType_definable atm (dRatio a) τ).toDefinable induced
  have dM (a : Bool) (τ : Fin 3) (s : k) : (univ : Set k).Definable₁ L
      {x | ∀ y, s < y → y ≤ x → ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe (R a) s y z} :=
    definable_fix_first O (Q := fun s x => ∀ y, s < y → y ≤ x →
        ∃ z, z ∈ ratioType O τ ∧ labelRatio O Safe (R a) s y z)
      ((ratioMonotone_definable atm (dRatio a) τ).toDefinable induced) s
  let Ix := {q : Fin m × Fin (N+1) // (piece q).Nonempty}
  let e := Fintype.equivFin Ix
  refine ⟨X,Fintype.card Ix,fun j => piece (e.symm j).val,sdiff_subset,fX,dX,?_,?_⟩
  · rintro r ⟨hA,hX⟩
    have hG : r ∈ G := by
      by_contra h
      exact hX ⟨hA,h⟩
    obtain ⟨q,hq⟩ := locate r hG
    let i : Ix := ⟨q,r,hq⟩
    refine ⟨e i,?_,fun j hj => ?_⟩
    · change r ∈ piece (e.symm (e i)).val
      rw [e.symm_apply_apply]
      exact hq
    · rw [←e.apply_symm_apply j]
      exact congrArg e (Subtype.ext (unique _ _ r hj hq))
  · intro j
    let q := (e.symm j).val
    have ne : (piece q).Nonempty := (e.symm j).property
    refine ⟨ne,fun r hr => ⟨GA (pieceG q hr),fun hx => hx.2 (pieceG q hr)⟩,pieceOpen q,pieceConn q,
      pieceDef q,fun r hr => (GW (pieceG q hr)).1,?_⟩
    exact chart_of_ratioGood omin D R q.1 ne (pieceOpen q) (pieceConn q)
      (fun x hx => pull q.1 x (pieceP q hx)) inter_subset_left (fun r hr => pieceG q hr) dE dT dM

end ResidueOrder

end GeneralizedEuler.Section5
