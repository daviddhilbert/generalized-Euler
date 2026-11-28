module

public import Section5.CanonicalSaturatedIntegration
public import Section5.RelativeLinearIntegral

/-! Fubini for an arbitrary finite graded relative family. Each summand of
the total lift is projected separately. The inner representatives are
combined over the projection of the given field domain, including where
some or all of the summands have empty fibers. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {X : TCsort → Type z} {L : Language} {E : Type*}
  {M : SortedStructure L E X} {S : SortedSubstructure M} {q b n : ℕ}

@[expose] def retainedFieldTuple (e : Fin (b+n) ≃ Fin q) (x : fieldAssignment q X) :
    fieldAssignment b X :=
  fieldTupleAssignment (x .vf ∘ e ∘ finSumFinEquiv ∘ Sum.inl)

theorem retainedFieldDomain_definable (e : Fin (b+n) ≃ Fin q)
    {D : Set (fieldAssignment q X)} (d : SortedDefinableOver M S.carrier D) :
    SortedDefinableOver M S.carrier (retainedFieldTuple e '' D) := by
  let V := MixedVariables q Empty
  let P := MixedVariables b Empty
  let U := MixedVariables n Empty
  let indices (s : TCsort) : V s → SumVariables P U s :=
    match s with | .vf => finSumFinEquiv.symm ∘ e.symm | .rv => Empty.elim
  have defB := d.pullback_relabel indices
  have defP := definable_project_mixed defB
  convert defP using 1
  ext p
  change (∃ x ∈ D, retainedFieldTuple e x = p) ↔
    ∃ u : fieldAssignment n X, (fun s => appendAssignments p u s ∘ indices s) ∈ D
  constructor
  · rintro ⟨x, hx, rfl⟩
    let u := fieldTupleAssignment (x .vf ∘ e ∘ finSumFinEquiv ∘ Sum.inr)
    refine ⟨u, ?_⟩
    convert hx using 1
    funext s i
    cases s with
    | vf =>
      change Sum.elim (x .vf ∘ e ∘ finSumFinEquiv ∘ Sum.inl)
        (x .vf ∘ e ∘ finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv.symm (e.symm i)) = x .vf i
      have ev (j : Fin b ⊕ Fin n) :
          Sum.elim (x .vf ∘ e ∘ finSumFinEquiv ∘ Sum.inl)
            (x .vf ∘ e ∘ finSumFinEquiv ∘ Sum.inr) j = x .vf (e (finSumFinEquiv j)) := by
        cases j <;> rfl
      rw [ev, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    | rv => exact i.elim
  · rintro ⟨u, hu⟩
    refine ⟨_, hu, ?_⟩
    funext s i
    cases s with
    | vf =>
      change Sum.elim (p .vf) (u .vf)
        (finSumFinEquiv.symm (e.symm (e (finSumFinEquiv (.inl i))))) = p .vf i
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    | rv => exact i.elim

/-- Keep the chosen base coordinates at the front of a total lift, with
all lift coordinates following the remaining base coordinates. -/
def liftProjectionPermutation (e : Fin (b+n) ≃ Fin q) (k : ℕ) :
    Fin (b+(n+k)) ≃ Fin (q+k) :=
  (finSumFinEquiv.symm.trans ((Equiv.refl (Fin b)).sumCongr
    (finSumFinEquiv.symm : Fin (n+k) ≃ Fin n ⊕ Fin k))).trans
    (((Equiv.sumAssoc (Fin b) (Fin n) (Fin k)).symm.trans
      ((finSumFinEquiv.trans e).sumCongr (Equiv.refl (Fin k)))).trans finSumFinEquiv)

private theorem liftProjectionPermutation_inl (e : Fin (b+n) ≃ Fin q) (k : ℕ) (j : Fin b) :
    (liftProjectionPermutation e k) (finSumFinEquiv (.inl j)) =
      finSumFinEquiv (.inl (e (finSumFinEquiv (.inl j)))) := by
  simp [liftProjectionPermutation]

/-- A point of the projection is named over its generated base, so the
corresponding restriction of the domain is definable over that base. -/
private theorem retainedFieldFiber_definable (e : Fin (b+n) ≃ Fin q)
    {D : Set (fieldAssignment q X)} (d : SortedDefinableOver M S.carrier D) (p : fieldAssignment b X) :
    SortedDefinableOver M (M.termGenerated (namedTuple S p)).carrier
      {x ∈ D | retainedFieldTuple e x = p} := by
  let P := MixedVariables b Empty
  let T := M.termGenerated (namedTuple S p)
  have sub (s : TCsort) : S.carrier s ⊆ T.carrier s := fun x hx =>
    (M.termGeneratedAssignment (namedTuple S p) s (.inl ⟨x,hx⟩)).property
  have eq := definable_scheme_at_fiber p _ (DefinableRelation.diagonal (M := M) (A := S.carrier) (U := P))
  have named : SortedDefinableOver M T.carrier {y : fieldAssignment b X | y = p} := by
    convert eq using 1
    ext y
    change y = p ↔ p = y
    exact eq_comm
  let take (s : TCsort) : P s → MixedVariables q Empty s :=
    match s with | .vf => e ∘ finSumFinEquiv ∘ Sum.inl | .rv => Empty.elim
  convert (d.mono sub).inter (named.pullback_relabel take) using 1
  ext x
  have same : (fun s => x s ∘ take s) = retainedFieldTuple e x := by
    funext s i
    cases s
    · rfl
    · exact i.elim
  change (x ∈ D ∧ retainedFieldTuple e x = p) ↔ (x ∈ D ∧ (fun s => x s ∘ take s) = p)
  rw [same]

private theorem splitFieldSpace_fiber_iso
    {m : ℕ} (e : Fin (b+n) ≃ Fin q)
    (A : Set (SortedAssignment X (MixedVariables q (Fin m)))) (p : fieldAssignment b X)
    (d : SortedDefinableOver M S.carrier
      {a ∈ A | retainedFieldTuple e (fieldTupleAssignment (a .vf)) = p}) :
    MixedDefinablyEquivalent M S {a ∈ A | retainedFieldTuple e (fieldTupleAssignment (a .vf)) = p}
      {u | appendAssignments p u ∈ splitFieldSpace e A} := by
  let V := MixedVariables q (Fin m)
  let U := MixedVariables n (Fin m)
  let tail (s : TCsort) : U s → V s :=
    match s with | .vf => e ∘ finSumFinEquiv ∘ Sum.inr | .rv => id
  let f (a : SortedAssignment X V) : SortedAssignment X U := fun s => a s ∘ tail s
  let g (u : SortedAssignment X U) : SortedAssignment X V :=
    fun s => appendAssignments p u s ∘ splitFieldCoordinates e s
  have gf (a : SortedAssignment X V) (h : retainedFieldTuple e (fieldTupleAssignment (a .vf)) = p) :
      g (f a) = a := by
    funext s j
    cases s with
    | vf =>
      let i := finSumFinEquiv.symm (e.symm j)
      have hj : j = e (finSumFinEquiv i) := by simp [i]
      rw [hj]
      change Sum.elim (p .vf) (f a .vf)
        (finSumFinEquiv.symm (e.symm (e (finSumFinEquiv i)))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases i with
      | inl i => exact (congrFun (congrFun h .vf) i).symm
      | inr i => rfl
    | rv => rfl
  have fg (u : SortedAssignment X U) : f (g u) = u := by
    funext s i
    cases s with
    | vf =>
      change Sum.elim (p .vf) (u .vf)
        (finSumFinEquiv.symm (e.symm (e (finSumFinEquiv (.inr i))))) = u .vf i
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    | rv => rfl
  have retained (u : SortedAssignment X U) :
      retainedFieldTuple e (fieldTupleAssignment (g u .vf)) = p := by
    funext s i
    cases s with
    | vf =>
      change Sum.elim (p .vf) (u .vf)
        (finSumFinEquiv.symm (e.symm (e (finSumFinEquiv (.inl i))))) = p .vf i
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    | rv => exact i.elim
  apply mixed_projection_equivalent tail _ _ d
  refine ⟨fun a ha => ?_,fun a ha a' ha' ee => ?_,fun u hu => ?_⟩
  · change g (f a) ∈ A
    rw [gf a ha.2]
    exact ha.1
  · exact (gf a ha.2).symm.trans ((congrArg g ee).trans (gf a' ha'.2))
  · exact ⟨g u, ⟨hu,retained u⟩,fg u⟩

/-- Extend an inner-integral representative by empty fibers on the rest
of the projected field domain. -/
theorem projection_representativeOn_total_class [TopologicalSpace (X .vf)]
    {r m : ℕ} (e : Fin (b+n) ≃ Fin r)
    {A : Set (SortedAssignment X (MixedVariables r (Fin m)))}
    (d : SortedDefinableOver M S.carrier A)
    (finite : ∀ x : Fin r → X .vf, {y | (x,y) ∈ mixedTuple '' A}.Finite)
    {D : Set (fieldAssignment b X)} (defD : SortedDefinableOver M S.carrier D)
    (sub : fieldProjection (splitFieldSpace e A) ⊆ D)
    (zero : S.carrier .rv)
    (C : GradedLiftCover M S (fieldProjection (splitFieldSpace e A)) (splitFieldSpace e A) zero) :
    (C.representativeOn D).totalLiftClass defD = fieldClass M S (mixedFieldObject S A d finite) := by
  let B := splitFieldSpace e A
  have defB := splitFieldSpace_definable e d
  have defP := fieldProjection_definable defB
  let fib (p : fieldAssignment b X) (_ : p ∈ fieldProjection B) :=
    splitFieldSpace_finite_fibers e finite p
  have eq := C.representativeOn_total_class sub defD defP defB fib
  let F := mixedFieldObject S (totalMixedSet (onlyOver (fieldProjection B) B))
    (totalMixedSet_definable (onlyOver_definable defP defB)) (totalMixedSet_finite fib)
  exact eq.trans (fieldClass_of_iso M S (A := F) (B := mixedFieldObject S A d finite)
    (splitFieldSpace_total_iso e d).symm)

namespace RelativeRVFunctionRepresentative

variable {D : Set (fieldAssignment b X)} {zero : S.carrier .rv}

/-- Flatten a finite family of representatives, preserving its tagged sum. -/
def taggedSum {ι : Type} [Fintype ι] (F : ι → RelativeRVFunctionRepresentative M S b D zero) :
    RelativeRVFunctionRepresentative M S b D zero where
  count := Fintype.card (Σ i : ι, Fin (F i).count)
  object j :=
    let i := (Fintype.equivFin (Σ i : ι, Fin (F i).count)).symm j
    (F i.1).object i.2
  valid p hp j :=
    let i := (Fintype.equivFin (Σ i : ι, Fin (F i).count)).symm j
    (F i.1).valid p hp i.2

theorem taggedSum_totalLiftClass [TopologicalSpace (X .vf)] {ι : Type} [Fintype ι]
    (F : ι → RelativeRVFunctionRepresentative M S b D zero)
    (d : SortedDefinableOver M S.carrier D) :
    (taggedSum F).totalLiftClass d = ∑ i, (F i).totalLiftClass d := by
  classical
  unfold totalLiftClass
  rw [← Fintype.sum_sigma']
  apply Fintype.sum_equiv (Fintype.equivFin (Σ i : ι, Fin (F i).count)).symm
  intro i
  rfl

theorem taggedSum_fiberClass {ι : Type} [Fintype ι]
    (F : ι → RelativeRVFunctionRepresentative M S b D zero)
    (hzero : zero.val = M.funMap .rvZero (fun j => j.elim0)) (p : D) :
    (taggedSum F).fiberClass hzero p = ∑ i, (F i).fiberClass hzero p := by
  classical
  unfold fiberClass
  rw [← Fintype.sum_sigma']
  apply Fintype.sum_equiv (Fintype.equivFin (Σ i : ι, Fin (F i).count)).symm
  intro i
  rfl

end RelativeRVFunctionRepresentative

section Projection

variable {D : Set (fieldAssignment q X)} {zero : S.carrier .rv}
  (F : RelativeRVFunctionRepresentative M S q D zero) (e : Fin (b+n) ≃ Fin q)

@[expose] def RelativeRVFunctionRepresentative.totalLiftCarrier (i : Fin F.count) :=
  totalMixedSet (onlyOver D (F.liftPiece i).carrier)

theorem RelativeRVFunctionRepresentative.totalLiftCarrier_definable
    (d : SortedDefinableOver M S.carrier D) (i : Fin F.count) :
    SortedDefinableOver M S.carrier (F.totalLiftCarrier i) :=
  totalMixedSet_definable (onlyOver_definable d (F.liftPiece i).definable)

theorem RelativeRVFunctionRepresentative.totalLiftCarrier_finite (i : Fin F.count)
    (x : Fin (q + (F.object i).data.degree) → X .vf) :
    {r | (x,r) ∈ mixedTuple '' F.totalLiftCarrier i}.Finite :=
  totalMixedSet_finite (fun p hp => F.liftPiece_finite i ⟨p,hp⟩) x

@[expose] def RelativeRVFunctionRepresentative.splitLiftCarrier (i : Fin F.count) :=
  splitFieldSpace (liftProjectionPermutation e (F.object i).data.degree) (F.totalLiftCarrier i)

theorem splitLiftCarrier_base (i : Fin F.count) :
    fieldProjection (F.splitLiftCarrier e i) ⊆ retainedFieldTuple e '' D := by
  intro p hp
  obtain ⟨u,hu⟩ := hp
  let k := (F.object i).data.degree
  let v := fun s => appendAssignments p u s ∘ splitFieldCoordinates (liftProjectionPermutation e k) s
  let x : fieldAssignment q X := fieldTupleAssignment (v .vf ∘ finSumFinEquiv ∘ Sum.inl)
  have h : v ∈ F.totalLiftCarrier i := hu
  refine ⟨x, ?_, ?_⟩
  · convert h.2 using 1
    funext s j
    cases s
    · rfl
    · exact j.elim
  · funext s j
    cases s with
    | vf =>
      change v .vf (finSumFinEquiv (.inl (e (finSumFinEquiv (.inl j))))) = p .vf j
      rw [← liftProjectionPermutation_inl]
      change appendAssignments p u .vf
        (finSumFinEquiv.symm ((liftProjectionPermutation e k).symm
          ((liftProjectionPermutation e k) (finSumFinEquiv (.inl j))))) = p .vf j
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    | rv => exact j.elim

private theorem splitLiftCarrier_fiber_iso {T : SortedSubstructure M}
    (sub : ∀ s, S.carrier s ⊆ T.carrier s) (p : fieldAssignment b X) (i : Fin F.count)
    (d : SortedDefinableOver M T.carrier {x ∈ D | retainedFieldTuple e x = p}) :
    MixedDefinablyEquivalent M T (onlyOver {x ∈ D | retainedFieldTuple e x = p} (F.liftPiece i).carrier)
      {u | appendAssignments p u ∈ F.splitLiftCarrier e i} := by
  let D' := {x ∈ D | retainedFieldTuple e x = p}
  let A := onlyOver D' (F.liftPiece i).carrier
  let e' := liftProjectionPermutation e (F.object i).data.degree
  have restrict : totalMixedSet A = {a ∈ F.totalLiftCarrier i |
      retainedFieldTuple e' (fieldTupleAssignment (a .vf)) = p} := by
    ext a
    let x : fieldAssignment q X := fun s => a s ∘ (totalCoordinates s).symm ∘ Sum.inl
    have eq : retainedFieldTuple e' (fieldTupleAssignment (a .vf)) = retainedFieldTuple e x := by
      funext s j
      cases s with
      | vf => exact congrArg (a .vf) (liftProjectionPermutation_inl e _ j)
      | rv => exact j.elim
    change (_ ∧ (x ∈ D ∧ retainedFieldTuple e x = p)) ↔
      ((_ ∧ x ∈ D) ∧ retainedFieldTuple e' (fieldTupleAssignment (a .vf)) = p)
    rw [eq, and_assoc]
    rfl
  have defA := onlyOver_definable d ((F.liftPiece i).definable.mono sub)
  have split := splitFieldSpace_fiber_iso e' (F.totalLiftCarrier i) p
    (restrict ▸ totalMixedSet_definable defA)
  have reindex : MixedDefinablyEquivalent M T A (totalMixedSet A) :=
    mixed_reindex_equivalent totalCoordinates A defA
  exact (restrict ▸ reindex).trans split

end Projection

section Canonical

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  {J : Language.{z,z}} [J.Structure K] {O : ValuationSubring K} [J.Structure (Residue O)]
  {I : Type z} [Field I] {hO : IsOrderConvex O} {power : I → RV0 O → RV0 O}
  {B : SortedSubstructure (canonicalStructure (L := J) O hO power)}
  {neg : rv O (-1) ∈ B.carrier .rv}

local notation "N" => canonicalStructure (L := J) O hO power
local notation "Z" => CanonicalSort O

variable (H : FixedBaseProjectionIntegration B neg)
  {D : Set (fieldAssignment q (CanonicalSort O))}
  (d : SortedDefinableOver (canonicalStructure (L := J) O hO power) B.carrier D)
  (F : RelativeRVFunctionRepresentative (canonicalStructure (L := J) O hO power) B q D (baseRVZero B))
  (e : Fin (b+n) ≃ Fin q)

private def componentCover (i : Fin F.count) :
    GradedLiftCover N B (fieldProjection (F.splitLiftCarrier e i)) (F.splitLiftCarrier e i)
      (baseRVZero B) :=
  H.cover (liftProjectionPermutation e (F.object i).data.degree) (F.totalLiftCarrier i)
    (F.totalLiftCarrier_definable d i) (F.totalLiftCarrier_finite i)

/-- The inner integral on the projection of the original domain. A
summand with no support at a retained point contributes an empty fiber. -/
def projectedRelativeRepresentative :
    RelativeRVFunctionRepresentative N B b (retainedFieldTuple e '' D) (baseRVZero B) :=
  RelativeRVFunctionRepresentative.taggedSum
    (fun i => (componentCover H d F e i).representativeOn (retainedFieldTuple e '' D))

omit [Field I] in
theorem projectedRelativeRepresentative_total_class :
    (projectedRelativeRepresentative H d F e).totalLiftClass (retainedFieldDomain_definable e d) =
      F.totalLiftClass d := by
  unfold projectedRelativeRepresentative
  rw [RelativeRVFunctionRepresentative.taggedSum_totalLiftClass]
  apply Finset.sum_congr rfl
  intro i _
  exact projection_representativeOn_total_class
    (liftProjectionPermutation e (F.object i).data.degree) (F.totalLiftCarrier_definable d i)
    (F.totalLiftCarrier_finite i) (retainedFieldDomain_definable e d)
    (splitLiftCarrier_base F e i) (baseRVZero B) (componentCover H d F e i)

@[expose] def splitLiftFiberObject (p : fieldAssignment b (CanonicalSort O)) (i : Fin F.count) :
    VFObject N (relativeBase B p) :=
  mixedFieldObject _ _ (definable_scheme_at_fiber p _
    (splitFieldSpace_definable (liftProjectionPermutation e (F.object i).data.degree)
      (F.totalLiftCarrier_definable d i)))
    (splitFieldSpace_finite_fibers (liftProjectionPermutation e (F.object i).data.degree)
      (F.totalLiftCarrier_finite i) p)

omit [Field I] in
/-- At a retained point the representative is the sum of the positive
integrals of the corresponding total lift fibers. -/
theorem projectedRelativeRepresentative_fiber_class (p : retainedFieldTuple e '' D) :
    (positiveLiftEquiv (relativeBase B p.val) (relativeBase_neg B neg p.val) (H.generated b p.val))
      (relativeFunctionFiberClass B neg _ (projectedRelativeRepresentative H d F e) p) =
    ∑ i : Fin F.count, fieldClass N (relativeBase B p.val) (splitLiftFiberObject d F e p.val i) := by
  let T := relativeBase B p.val
  let Q := gradedBlowupCongruence O hO power T (relativeBase_neg B neg p.val)
  let lift := positiveLiftEquiv T (relativeBase_neg B neg p.val) (H.generated b p.val)
  let reps (i : Fin F.count) := (componentCover H d F e i).representativeOn (retainedFieldTuple e '' D)
  have hz : (baseRVZero B).val = (canonicalStructure (L := J) O hO power).funMap .rvZero
      (fun i => i.elim0) := rfl
  change lift (Q.mk' ((RelativeRVFunctionRepresentative.taggedSum reps).fiberClass hz p)) = _
  refine (congrArg (fun a => lift (Q.mk' a))
    (RelativeRVFunctionRepresentative.taggedSum_fiberClass reps hz p)).trans ?_
  let value := lift.toRingHom.comp Q.mk'
  refine (map_sum value (fun i => (reps i).fiberClass hz p) Finset.univ).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have h := relativeFunctionFiberClass_lift B neg _ (reps i) p (H.generated b p.val)
  change lift (Q.mk' ((reps i).fiberClass rfl p)) = _ at h
  refine h.trans ?_
  exact (componentCover H d F e i).representativeOn_fiber_lift_class rfl
    (splitFieldSpace_definable (liftProjectionPermutation e (F.object i).data.degree)
      (F.totalLiftCarrier_definable d i)) p (fun u hu => ⟨u,hu⟩)
    (splitFieldSpace_finite_fibers (liftProjectionPermutation e (F.object i).data.degree)
      (F.totalLiftCarrier_finite i) p.val)

omit [Field I] in
/-- A uniform fiberwise isomorphism preserves every selected coordinate.
For each retained point, restrict that isomorphism over the generated
base and drop the now fixed coordinates. -/
private theorem projectedRelativeRepresentative_congr
    (G : RelativeRVFunctionRepresentative N B q D (baseRVZero B))
    (same : (relativeFunctionSetoid B neg D).r F G) :
    (Quotient.mk _ (projectedRelativeRepresentative H d F e) :
      RelativePositiveFunction B neg (retainedFieldTuple e '' D)) =
    Quotient.mk _ (projectedRelativeRepresentative H d G e) := by
  have fiberIso (x : fieldAssignment q Z) (hx : x ∈ D) :
      (RelativeMixedCarrier.fibers F.liftPiece x).Iso (RelativeMixedCarrier.fibers G.liftPiece x) := by
    let lift := H.generated q x
    have eq := congrArg (positiveLiftEquiv _ _ lift) (same ⟨x,hx⟩)
    apply F.fiberLiftIso_of_fiber_lift_eq rfl G x hx
    exact (relativeFunctionFiberClass_lift B neg D F ⟨x,hx⟩ lift).symm.trans
      (eq.trans (relativeFunctionFiberClass_lift B neg D G ⟨x,hx⟩ lift))
  obtain ⟨W,valid⟩ := uniform_relative_mixed_iso_scheme F.liftPiece G.liftPiece (H.saturation q) D d fiberIso
  apply Quotient.sound
  intro p
  apply (positiveLiftEquiv _ _ (H.generated b p.val)).injective
  rw [projectedRelativeRepresentative_fiber_class, projectedRelativeRepresentative_fiber_class]
  let T := relativeBase B p.val
  let D' := {x ∈ D | retainedFieldTuple e x = p.val}
  have defD' : SortedDefinableOver N T.carrier D' := retainedFieldFiber_definable e d p.val
  have sub (s : TCsort) : B.carrier s ⊆ T.carrier s := fun x hx =>
    ((N).termGeneratedAssignment (namedTuple B p.val) s (.inl ⟨x,hx⟩)).property
  exact equal_relative_total_classes_of_scheme D' defD' (W.extendBase sub)
    (fun x hx => valid x hx.1) (splitLiftFiberObject d F e p.val) (splitLiftFiberObject d G e p.val)
    (fun i => splitLiftCarrier_fiber_iso F e sub p.val i defD')
    (fun j => splitLiftCarrier_fiber_iso G e sub p.val j defD')

/-- Positive integration along any selected field coordinates of a
relative function over the fixed base. -/
def relativePositivePushforward (f : RelativePositiveFunction B neg D) :
    RelativePositiveFunction B neg (retainedFieldTuple e '' D) :=
  Quotient.lift (fun A => Quotient.mk _ (projectedRelativeRepresentative H d A e))
    (fun A G same => projectedRelativeRepresentative_congr H d A e G same) f

omit [Field I] in
theorem relativePositivePushforward_mk :
    relativePositivePushforward H d e (Quotient.mk _ F) =
      Quotient.mk _ (projectedRelativeRepresentative H d F e) := by
  unfold relativePositivePushforward
  rfl

/-- The fiber of the original domain, retaining the fixed coordinates
in its tuple. The base names their values. -/
@[expose] def retainedFieldFiber (p : fieldAssignment b (CanonicalSort O)) :
    Set (fieldAssignment q (CanonicalSort O)) :=
  {x ∈ D | retainedFieldTuple e x = p}

include d in
omit [TopologicalSpace K] [Field I] in
theorem retainedFieldFiber_definable_over_generated (p : fieldAssignment b (CanonicalSort O)) :
    SortedDefinableOver N (relativeBase B p).carrier (retainedFieldFiber (D := D) e p) :=
  retainedFieldFiber_definable e d p

/-- Restrict the representative to one projection fiber and name the
retained coordinates in the base of the restricted function. -/
@[expose] def retainedFiberRepresentative (p : fieldAssignment b (CanonicalSort O)) :
    RelativeRVFunctionRepresentative N (relativeBase B p) q
      (retainedFieldFiber (D := D) e p) (baseRVZero (relativeBase B p)) where
  count := F.count
  object i :=
    (F.object i).extendBase (fun s x hx => ((N).termGeneratedAssignment (namedTuple B p) s (.inl ⟨x,hx⟩)).property)
  valid x hx i := F.valid x hx.1 i

omit [Field I] in
/-- The value of the pushforward at a retained tuple is the positive
integral of the restricted function over the base generated by that tuple. -/
theorem projectedRelativeRepresentative_eq_fiber_integral
    (p : retainedFieldTuple e '' D)
    (atPoint : FixedBaseProjectionIntegration (relativeBase B p.val) (relativeBase_neg B neg p.val)) :
    relativeFunctionFiberClass B neg _ (projectedRelativeRepresentative H d F e) p =
      relativePositiveIntegral (relativeBase B p.val) (relativeBase_neg B neg p.val)
        (retainedFieldFiber (D := D) e p.val) atPoint.original (atPoint.saturation q)
        (retainedFieldFiber_definable_over_generated d e p.val) (fun x => atPoint.generated q x.val)
        (Quotient.mk _ (retainedFiberRepresentative F e p.val)) := by
  let T := relativeBase B p.val
  let nT := relativeBase_neg B neg p.val
  let lift := positiveLiftEquiv T nT (H.generated b p.val)
  apply lift.injective
  rw [projectedRelativeRepresentative_fiber_class,relativePositiveIntegral_mk]
  -- The lift is independent of the proofs used to construct its inverse.
  have sameLift (x) :
      positiveLiftEquiv T nT (H.generated b p.val) x = positiveLiftEquiv T nT atPoint.original x := by
    obtain ⟨a,rfl⟩ := (gradedBlowupCongruence O hO power T nT).mk'_surjective x
    rw [positiveLiftEquiv_mk, positiveLiftEquiv_mk]
  rw [sameLift, RingEquiv.apply_symm_apply]
  unfold RelativeRVFunctionRepresentative.totalLiftClass
  apply Finset.sum_congr rfl
  intro i _
  have sub (s : TCsort) : B.carrier s ⊆ T.carrier s := fun x hx =>
    ((N).termGeneratedAssignment (namedTuple B p.val) s (.inl ⟨x,hx⟩)).property
  let defD := retainedFieldFiber_definable_over_generated d e p.val
  apply fieldClass_of_iso N T
  exact (splitLiftCarrier_fiber_iso F e sub p.val i defD).symm.trans
    ((retainedFiberRepresentative F e p.val).totalLiftObject_iso defD i)

omit [Field I] in
/-- Fubini on the quotient of relative functions, with the same
outer integral for every coordinate projection. -/
theorem relativePositiveIntegral_pushforward (f : RelativePositiveFunction B neg D) :
    relativePositiveIntegral B neg _ H.original (H.saturation b) (retainedFieldDomain_definable e d)
        (fun p => H.generated b p.val) (relativePositivePushforward H d e f) =
      relativePositiveIntegral B neg D H.original (H.saturation q) d (fun p => H.generated q p.val) f := by
  refine Quotient.inductionOn f (fun A => ?_)
  rw [relativePositivePushforward_mk, relativePositiveIntegral_mk, relativePositiveIntegral_mk,
    projectedRelativeRepresentative_total_class]

omit [Field I] in
theorem relativePositiveIntegral_pushforward_eq {b' n' : ℕ} (e' : Fin (b'+n') ≃ Fin q)
    (f : RelativePositiveFunction B neg D) :
    relativePositiveIntegral B neg _ H.original (H.saturation b) (retainedFieldDomain_definable e d)
        (fun p => H.generated b p.val) (relativePositivePushforward H d e f) =
    relativePositiveIntegral B neg _ H.original (H.saturation b') (retainedFieldDomain_definable e' d)
        (fun p => H.generated b' p.val) (relativePositivePushforward H d e' f) :=
  (relativePositiveIntegral_pushforward H d e f).trans (relativePositiveIntegral_pushforward H d e' f).symm

end Canonical

end GeneralizedEuler.Section5
