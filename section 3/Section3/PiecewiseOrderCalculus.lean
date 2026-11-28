module

public import Section3.PureResidueLifts
public import Section3.PiecewiseFunctions
import all Section3.ReducedJets
import all Section3.SmoothSlices
import all Section2.TorsorDerivative

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set Filter FirstOrder
open scoped Topology

/-- Any point of an order-convex set strictly between two of its points
is interior. Hence the convex piece has at most two included endpoints. -/
theorem finite_noninterior_of_ordConnected {K : Type*} [LinearOrder K] [TopologicalSpace K]
    [OrderTopology K] {C : Set K} (conv : C.OrdConnected) : (C \ interior C).Finite := by
  let E := C \ interior C
  have middle (a b c : K) (ha : a ∈ C) (hc : c ∈ C) (hab : a < b) (hbc : b < c) :
      b ∈ interior C :=
    interior_maximal (fun _ hx => conv.out ha hc ⟨hx.1.le,hx.2.le⟩) isOpen_Ioo ⟨hab,hbc⟩
  by_cases h : E.Nontrivial
  · obtain ⟨a,ha,b,hb,hn⟩ := h
    wlog hab : a < b generalizing a b
    · exact this b hb a ha hn.symm (lt_of_le_of_ne (le_of_not_gt hab) hn.symm)
    apply (Set.finite_singleton b).insert a |>.subset
    intro x hx
    rcases lt_trichotomy x a with hl | rfl | hr
    · exact (ha.2 (middle x a b hx.1 hb.1 hl hab)).elim
    · simp
    rcases lt_trichotomy x b with hb' | rfl | hc
    · exact (hx.2 (middle a x b ha.1 hb.1 hr hb')).elim
    · simp
    · exact (hb.2 (middle a b x ha.1 hx.1 hab hc)).elim
  · apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra ne
    exact h ⟨a,ha,b,hb,ne⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

omit [TopologicalSpace K] [OrderTopology K] in
theorem orderDerivative_sub {f g : K → K} {x a b : K}
    (df : HasOrderDerivativeAt f x a) (dg : HasOrderDerivativeAt g x b) :
    HasOrderDerivativeAt (fun y => f y - g y) x (a - b) := by
  intro eps heps
  obtain ⟨u,hu,hf⟩ := df (eps/2) (div_pos heps zero_lt_two)
  obtain ⟨v,hv,hg⟩ := dg (eps/2) (div_pos heps zero_lt_two)
  refine ⟨min u v,lt_min hu hv,fun h hn hs => ?_⟩
  have h₁ := hf h hn (hs.trans_le (min_le_left _ _))
  have h₂ := hg h hn (hs.trans_le (min_le_right _ _))
  change |((f (x+h) - g (x+h)) - (f x - g x)) / h - (a - b)| < eps
  have eq : ((f (x+h) - g (x+h)) - (f x - g x)) / h - (a - b) =
      ((f (x+h) - f x)/h - a) - ((g (x+h) - g x)/h - b) := by ring
  rw [eq]
  have le : ∀ u v : K, |u-v| ≤ |u| + |v| := fun u v => by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le u 0 v
  refine (le _ _).trans_lt ?_
  linarith

/-- Functions that agree throughout an open interval have the same
intrinsic order derivative at its points. -/
theorem derivative_of_eqOn_open {f g : K → K} {U : Set K} (op : IsOpen U)
    {x d : K} (hx : x ∈ U) (agrees : EqOn f g U) (deriv : HasOrderDerivativeAt f x d) :
    HasOrderDerivativeAt g x d := by
  obtain ⟨δ,hd,box⟩ := interval_around op hx
  exact derivative_of_agreement_near deriv hd (fun h hh => agrees (box h hh))

/-- In a finite convex cover by pure branches, their finitely many
included endpoints and their pure singular points account for every
possible failure of order differentiability on the covered field set. -/
theorem finite_nondifferentiable_of_convex_branches
    {J : Type*} [Finite J] {D : Set K} {f : K → K} (C : J → Set K) (g : J → K → K)
    (cover : D ⊆ ⋃ j, C j) (conv : ∀ j, (C j).OrdConnected)
    (agree : ∀ j, EqOn f (g j) (C j))
    (pure : ∀ j, {x : K | ¬ ∃ d, HasOrderDerivativeAt (g j) x d}.Finite) :
    {x ∈ D | ¬ ∃ d, HasOrderDerivativeAt f x d}.Finite := by
  apply (finite_iUnion (fun j => (finite_noninterior_of_ordConnected (conv j)).union (pure j))).subset
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hx.1)
  apply mem_iUnion_of_mem j
  by_cases hi : x ∈ interior (C j)
  · right
    rintro ⟨d,hd⟩
    exact hx.2 ⟨d,derivative_of_eqOn_open isOpen_interior hi
      ((agree j).symm.mono interior_subset) hd⟩
  · exact Or.inl ⟨hj,hi⟩

/-- The pure one-variable regularity and mean value theorem used on
each branch, as in van den Dries, *Tame Topology*, Chapters 3 and 7. -/
@[expose] def HasPureUnaryCalculus (L : Language) [L.Structure K] : Prop :=
  ∀ g : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => g (a 0)) →
    {x : K | ¬ ∃ d, HasOrderDerivativeAt g x d}.Finite ∧
    ∀ a b : K, a < b → (∀ x ∈ Icc a b, ∃ d, HasOrderDerivativeAt g x d) →
      ∃ c ∈ Ioo a b, ∃ d, HasOrderDerivativeAt g c d ∧ g b - g a = (b - a) * d

/-- If a unary field function is infinitesimal on a locus where its
derivative is noninfinitesimal, a convex pure branch of that locus has
only finitely many residue labels. The smooth pure branch supplies the
mean-value point, so no mean value theorem for mixed functions is used. -/
theorem finite_residue_image_on_pure_branch {L : Language} [L.Structure K]
    (O : ValuationSubring K) (pure : HasPureUnaryCalculus (K := K) L)
    (f g : K → K) {C : Set K} (conv : C.OrdConnected) (inO : C ⊆ (O : Set K))
    (dg : (univ : Set K).DefinableFun L (fun a : Fin 1 → K => g (a 0)))
    (agree : EqOn f g C)
    (small : ∀ x ∈ C, O.valuation (f x) < 1)
    (large : ∀ x ∈ C, ∀ d, HasOrderDerivativeAt f x d → 1 ≤ O.valuation d)
    (diff : ∀ x ∈ C, ∃ d, HasOrderDerivativeAt g x d) :
    (IsLocalRing.residue O '' ((Subtype.val : O → K) ⁻¹' C)).Finite := by
  classical
  let B : Set O := (Subtype.val : O → K) ⁻¹' C
  let slope (x : O) : K := if h : x.val ∈ C then (diff x.val h).choose else 0
  have deriv (x : O) (hx : x ∈ B) : HasOrderDerivativeAt g x.val (slope x) := by
    dsimp only [slope]
    rw [dite_eq_left (show (x : K) ∈ C from hx)]
    exact (diff x.val hx).choose_spec
  have enough : (IsLocalRing.residue O '' {x : O | (x : K) ∈ interior C}).Finite := by
    let A : Set O := (Subtype.val : O → K) ⁻¹' interior C
    have sub (a : O) (h : a ∈ A) : a ∈ B := by
      change (a : K) ∈ C
      exact interior_subset (show (a : K) ∈ interior C from h)
    have convex : A.OrdConnected := by
      refine ⟨fun a ha b hb c hc => ?_⟩
      rcases hc.1.eq_or_lt with eq | lo
      · exact eq ▸ ha
      rcases hc.2.eq_or_lt with eq | hi
      · exact eq.symm ▸ hb
      exact interior_maximal
        (fun _ hy => conv.out (sub _ ha) (sub _ hb) ⟨hy.1.le,hy.2.le⟩) isOpen_Ioo ⟨lo,hi⟩
    apply finite_residue_image_of_infinitesimal_secants O A (fun x => f x) slope
      ⟨1,fun _ => A,fun _ => convex,Subset.antisymm
        (subset_iUnion (fun _ : Fin 1 => A) 0) (iUnion_subset fun _ => Subset.rfl)⟩
    · exact fun x hx => small x (sub _ hx)
    · exact fun x hx => large x (sub _ hx) _ (derivative_of_eqOn_open isOpen_interior hx
        (agree.symm.mono interior_subset) (deriv x (sub _ hx)))
    · intro x y seg ne
      have hx : x ∈ A := seg left_mem_uIcc
      have hy : y ∈ A := seg right_mem_uIcc
      have different : (x : K) ≠ (y : K) := fun he => ne (congrArg _ (Subtype.ext he))
      have calculate (a b : O) (ha : a ∈ A) (hb : b ∈ A) (h : (a : K) < (b : K)) :
          ∃ c ∈ uIcc a b, f b - f a = ((b : K) - a) * slope c := by
        have all (t : K) (ht : t ∈ Icc (a : K) b) : ∃ d, HasOrderDerivativeAt g t d :=
          diff t (conv.out (sub _ ha) (sub _ hb) ht)
        obtain ⟨c,hc,d,hd,eq⟩ := (pure g dg).2 (a : K) b h all
        have hcC := conv.out (sub _ ha) (sub _ hb) ⟨hc.1.le,hc.2.le⟩
        let c' : O := ⟨c,inO hcC⟩
        have hc' : c' ∈ uIcc a b := by
          rw [uIcc_of_le (show a ≤ b from h.le)]
          exact ⟨hc.1.le,hc.2.le⟩
        have slopeEq := (deriv c' hcC).unique hd
        exact ⟨c',hc',by rwa [agree (sub _ hb),agree (sub _ ha),slopeEq]⟩
      rcases different.lt_or_gt with lt | gt
      · exact calculate x y hx hy lt
      · obtain ⟨c,hc,eq⟩ := calculate y x hy hx gt
        exact ⟨c, uIcc_comm y x ▸ hc, by linarith only [congrArg Neg.neg eq]⟩
  have endpoints : ((Subtype.val : O → K) ⁻¹' (C \ interior C)).Finite :=
    (finite_noninterior_of_ordConnected conv).preimage (by exact Subtype.val_injective.injOn)
  apply ((endpoints.image (IsLocalRing.residue O)).union enough).subset
  rintro _ ⟨a,ha,rfl⟩
  by_cases h : (a : K) ∈ interior C
  · exact Or.inr ⟨a,h,rfl⟩
  · exact Or.inl ⟨a,⟨ha,h⟩,rfl⟩

end GeneralizedEuler.Section3
