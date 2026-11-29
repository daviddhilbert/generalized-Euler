module

public import Section5.GradedBlowupCongruence
public import Section5.MarkedBlowupLocus
import all Section4.RVTaggedEquivalence

/-! Definitions 5.27 and 5.31 on actual objects. An object of `RV[*]`
is a finite tagged disjoint union of graded objects, so its part of
degree `d` is the tagged union of its components of degree `d`. An
elementary blowup cuts a locus out of this part and replaces it by the
two strata of the elementary blowup of an object isomorphic to the
locus. Two objects are related by `isp` if they have isomorphic
blowups. The relation is the common-blowup congruence on classes. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

section General

variable {L : Language} {E : Type*} {X : TCsort → Type z}
  (M : SortedStructure L E X) (S : SortedSubstructure M)

/-- An object of `RV[*]`: a finite tagged disjoint union of graded
objects. Its components may have different degrees. -/
abbrev RVTaggedObject := Σ n : ℕ, Fin n → GradedObject M S

namespace RVTaggedObject

variable {M S}

/-- The class of an object of `RV[*]` in `K₊ RV[*]`. -/
@[expose] def toClass (U : RVTaggedObject M S) : RVSemiring M S :=
  ∑ l, objectClass M S (U.2 l)

/-- A morphism of `RV[*]`: a definable bijection of the tagged carriers
that preserves the degree of every point. -/
@[expose] def Iso (U V : RVTaggedObject M S) : Prop :=
  ∃ e : (taggedGradedFamily M S U.2).Points ≃ (taggedGradedFamily M S V.2).Points,
    (∀ x, (V.2 (e x).1).1 = (U.2 x.1).1) ∧
    ∀ i j, isRVSet M S (RVFamily.graphPiece (taggedGradedFamily M S U.2) (taggedGradedFamily M S V.2) e i j)

/-- The object lies in `RV[≤ k]`: every nonempty component has degree
at most `k`. Empty components are zero objects in every degree. -/
@[expose] def DegreeAtMost (k : ℕ) (U : RVTaggedObject M S) : Prop :=
  ∀ l, (U.2 l).2.carrier.Nonempty → (U.2 l).1 ≤ k

/-- Restrict every component to a definable subset. -/
@[expose] def restrictEach (U : RVTaggedObject M S) (C : ∀ l, Set (Fin (U.2 l).2.arity → X .rv))
    (sub : ∀ l, C l ⊆ (U.2 l).2.carrier) (hC : ∀ l, isRVSet M S (C l)) : RVTaggedObject M S :=
  ⟨U.1,fun l => ⟨(U.2 l).1,ObjectLift.restrictTags (U.2 l).2 (sub l) (hC l)⟩⟩

/-- A degree-preserving isomorphism gives equal classes. -/
theorem Iso.toClass_eq {U V : RVTaggedObject M S} (h : U.Iso V) : U.toClass = V.toClass := by
  obtain ⟨e,preserve,graph⟩ := h
  let back := RVFamily.inverse_graph _ _ e graph
  have preserve' (y : (taggedGradedFamily M S V.2).Points) : (U.2 (e.symm y).1).1 = (V.2 y.1).1 := by
    have h := preserve (e.symm y)
    rw [e.apply_symm_apply] at h
    exact h.symm
  unfold toClass
  calc ∑ i, objectClass M S (U.2 i)
      = ∑ i, ∑ j, objectClass M S ⟨(U.2 i).1,sourceCutObject U.2 V.2 e graph i j⟩ :=
        Finset.sum_congr rfl fun i _ => sourceCutObject_sum U.2 V.2 e graph i
    _ = ∑ j, ∑ i, objectClass M S ⟨(V.2 j).1,sourceCutObject V.2 U.2 e.symm back j i⟩ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          sourceCutObject_match U.2 V.2 e graph preserve i j
    _ = ∑ j, objectClass M S (V.2 j) :=
        Finset.sum_congr rfl fun j _ => (sourceCutObject_sum V.2 U.2 e.symm back j).symm

/-- Conversely, equal classes are realized by an isomorphism. -/
theorem iso_of_toClass_eq {U V : RVTaggedObject M S} (h : U.toClass = V.toClass) : U.Iso V :=
  equal_graded_classes_tagged_iso M S U.2 V.2 h

theorem iso_iff_toClass_eq {U V : RVTaggedObject M S} : U.Iso V ↔ U.toClass = V.toClass :=
  ⟨Iso.toClass_eq,iso_of_toClass_eq⟩

theorem toClass_append {a b : ℕ} (u : Fin a → GradedObject M S) (v : Fin b → GradedObject M S) :
    toClass (⟨a+b,Fin.append u v⟩ : RVTaggedObject M S) =
      toClass (⟨a,u⟩ : RVTaggedObject M S) + toClass (⟨b,v⟩ : RVTaggedObject M S) := by
  change ∑ l : Fin (a+b), objectClass M S (Fin.append u v l) = ∑ l, objectClass M S (u l) + ∑ l, objectClass M S (v l)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem degreeAtMost_append {k a b : ℕ} {u : Fin a → GradedObject M S} {v : Fin b → GradedObject M S}
    (hu : DegreeAtMost k (⟨a,u⟩ : RVTaggedObject M S)) (hv : DegreeAtMost k (⟨b,v⟩ : RVTaggedObject M S)) :
    DegreeAtMost k (⟨a+b,Fin.append u v⟩ : RVTaggedObject M S) := by
  intro l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · show (Fin.append u v (Fin.castAdd b i)).2.carrier.Nonempty → (Fin.append u v (Fin.castAdd b i)).1 ≤ k
    rw [Fin.append_left]
    exact hu i
  · show (Fin.append u v (Fin.natAdd a i)).2.carrier.Nonempty → (Fin.append u v (Fin.natAdd a i)).1 ≤ k
    rw [Fin.append_right]
    exact hv i

/-- The product in `RV[*]`: the tagged union of the products of the
components. -/
@[expose] def prod (U V : RVTaggedObject M S) : RVTaggedObject M S :=
  ⟨U.1 * V.1,fun l => ⟨(U.2 (finProdFinEquiv.symm l).1).1 + (V.2 (finProdFinEquiv.symm l).2).1,
    RVObject.cartesianProduct (U.2 (finProdFinEquiv.symm l).1).2 (V.2 (finProdFinEquiv.symm l).2).2⟩⟩

theorem toClass_prod (U V : RVTaggedObject M S) : (U.prod V).toClass = U.toClass * V.toClass := by
  change ∑ l : Fin (U.1 * V.1), objectClass M S ⟨_,RVObject.cartesianProduct (U.2 (finProdFinEquiv.symm l).1).2
    (V.2 (finProdFinEquiv.symm l).2).2⟩ = (∑ i, objectClass M S (U.2 i)) * ∑ j, objectClass M S (V.2 j)
  rw [Finset.sum_mul_sum,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun l => RVObject.cartesianProduct_class _ _)

/-- Every element of the additive span of the classes of degree at most
`k` is the class of an object of `RV[≤ k]`. -/
theorem exists_of_mem_closure {k : ℕ} {x : RVSemiring M S}
    (hx : x ∈ AddSubmonoid.closure {y | ∃ W : GradedObject M S, W.1 ≤ k ∧ y = objectClass M S W}) :
    ∃ U : RVTaggedObject M S, U.DegreeAtMost k ∧ U.toClass = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨W,hW,rfl⟩ := hy
    exact ⟨⟨1,fun _ => W⟩,fun _ _ => hW,by simp [toClass]⟩
  | zero => exact ⟨⟨0,Fin.elim0⟩,fun l => l.elim0,by simp [toClass]⟩
  | add a b _ _ ha hb =>
    obtain ⟨U,hU,rfl⟩ := ha
    obtain ⟨V,hV,rfl⟩ := hb
    exact ⟨⟨U.1+V.1,Fin.append U.2 V.2⟩,degreeAtMost_append hU hV,toClass_append U.2 V.2⟩

theorem toClass_mem_closure {k : ℕ} {U : RVTaggedObject M S} (hU : U.DegreeAtMost k) :
    U.toClass ∈ AddSubmonoid.closure {y | ∃ W : GradedObject M S, W.1 ≤ k ∧ y = objectClass M S W} := by
  apply AddSubmonoid.sum_mem _ fun l _ => ?_
  by_cases ne : (U.2 l).2.carrier.Nonempty
  · exact AddSubmonoid.subset_closure ⟨U.2 l,hU l ne,rfl⟩
  · have zero : objectClass M S (U.2 l) = 0 :=
      scissors_sound M S (.zero (U.2 l).2 (Set.not_nonempty_iff_eq_empty.1 ne))
    rw [zero]
    exact AddSubmonoid.zero_mem _

end RVTaggedObject

variable {M S}

/-- The tagged points of `U i` that a tagged bijection sends into the
target tags are isomorphic to the family of graph cuts of the target. -/
theorem single_tag_cut_iso {I J : Type} [Fintype I] [Fintype J]
    (U : I → GradedObject M S) (V : J → GradedObject M S)
    (e : (taggedGradedFamily M S U).Points ≃ (taggedGradedFamily M S V).Points)
    (graph : ∀ i j, isRVSet M S (RVFamily.graphPiece
      (taggedGradedFamily M S U) (taggedGradedFamily M S V) e i j)) (i : I) :
    RVFamily.Iso (taggedGradedFamily M S (fun _ : Fin 1 => U i))
      (taggedGradedFamily M S (fun j => (⟨(V j).1,sourceCutObject V U e.symm
        (RVFamily.inverse_graph _ _ e graph) j i⟩ : GradedObject M S))) := by
  classical
  let A := taggedGradedFamily M S U
  let B := taggedGradedFamily M S V
  let T1 := taggedGradedFamily M S (fun _ : Fin 1 => U i)
  let T2 := taggedGradedFamily M S (fun j => (⟨(V j).1,sourceCutObject V U e.symm
        (RVFamily.inverse_graph _ _ e graph) j i⟩ : GradedObject M S))
  -- forget the cut condition
  let φ : T2.Points → B.Points := fun y => ⟨y.1,⟨y.2.val,sourceGraphCut_subset B A e.symm y.1 i y.2.property⟩⟩
  have φinj : Function.Injective φ := by
    rintro ⟨j,y⟩ ⟨j',y'⟩ h
    obtain ⟨rfl,h2⟩ := Sigma.mk.inj_iff.mp h
    have h3 := congrArg Subtype.val (eq_of_heq h2)
    have : y = y' := Subtype.ext h3
    rw [this]
  let toFun : T1.Points → T2.Points := fun x =>
    ⟨(e ⟨i,x.2⟩).1,⟨(e ⟨i,x.2⟩).2.val,(e ⟨i,x.2⟩).2,rfl,by
      change (e.symm (e ⟨i,x.2⟩)).1 = i
      rw [e.symm_apply_apply]⟩⟩
  have φto (x : T1.Points) : φ (toFun x) = e ⟨i,x.2⟩ := rfl
  have bij : Function.Bijective toFun := by
    constructor
    · rintro ⟨t,x⟩ ⟨t',x'⟩ h
      have h1 : e ⟨i,x⟩ = e ⟨i,x'⟩ := by
        rw [← φto ⟨t,x⟩,← φto ⟨t',x'⟩,h]
      have h2 := Sigma.mk.inj_iff.mp (e.injective h1)
      have ht : t = t' := Subsingleton.elim (α := Fin 1) _ _
      subst ht
      rw [eq_of_heq h2.2]
    · rintro ⟨j,y⟩
      obtain ⟨u,hu,hi⟩ := y.property
      generalize hz : e.symm ⟨j,u⟩ = z at hi
      obtain ⟨i',a⟩ := z
      change i' = i at hi
      subst hi
      refine ⟨⟨(0 : Fin 1),a⟩,φinj ?_⟩
      rw [φto]
      change e ⟨i',a⟩ = ⟨j,⟨y.val,_⟩⟩
      rw [← hz,e.apply_symm_apply]
      congr 1
      exact Subtype.ext hu
  let e' := Equiv.ofBijective toFun bij
  unfold RVFamily.Iso
  refine ⟨e',fun t j => ?_⟩
  suffices h : RVFamily.graphPiece T1 T2 e' t j = RVFamily.graphPiece A B e i j by
    rw [h]; exact graph i j
  ext w
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    refine ⟨x,⟨y.val,sourceGraphCut_subset B A e.symm j i y.property⟩,hx,hy,?_⟩
    have h' := congrArg φ h
    exact (φto ⟨t,x⟩).symm.trans h'
  · rintro ⟨x,y,hx,hy,h⟩
    have mem : y.val ∈ sourceGraphCut B A e.symm j i :=
      ⟨y,rfl,by rw [← h,e.symm_apply_apply]⟩
    refine ⟨x,⟨y.val,mem⟩,hx,hy,φinj ?_⟩
    exact (φto ⟨t,x⟩).trans h

end General

section Canonical

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  (hneg : rv O (-1) ∈ S.carrier .rv)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "cls" => objectClass 𝓜 S
local notation "p" => residuePointClass O hO power S
local notation "q" => multiplierClass O hO power S hneg
local notation "step" => ElementaryClassStep O hO power S hneg

/-- The result of an elementary blowup (Definition 5.27): the
complements `D l` of the locus are kept, and the two strata of the
elementary blowup `U♭` of `U` are added, the zero multiplier in degree
`d` and the nonzero infinitesimal multipliers in degree `d+1`. -/
@[expose] def elementaryBlowupResult (U : RVTaggedObject 𝓜 S)
    (D : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O)) (subD : ∀ l, D l ⊆ (U.2 l).2.carrier)
    (hD : ∀ l, isRVSet 𝓜 S (D l)) {d : ℕ} (V : RVObject 𝓜 S (d+1)) (j : Fin (d+1))
    (finiteDelete : ∀ t : Fin d → RV0 O, {u ∈ Set.range V.label | u ∘ j.succAbove = t}.Finite)
    {m : ℕ} (idx : Fin m ≃ Fin V.arity ⊕ Fin 1) : RVTaggedObject 𝓜 S :=
  ⟨U.1+2,Fin.append (fun l : Fin U.1 => (U.restrictEach D subD hD).2 l)
    ![⟨d,zeroBlowupObject V j finiteDelete⟩,⟨d+1,positiveBlowupObject O hO power S V idx hneg j finiteDelete⟩]⟩

/-- Definition 5.27 for an object `U` of `RV[*]`. The locus `C` lies in
the part of degree `d+1`, which is the tagged union of the components of
degree `d+1`; so `C` is given by subsets `C l` of these components, with
complements `D l`. The object `V ∈ RV[d+1]` has an elementary blowup in
coordinate `j`: the projection deleting `j` is finite-to-one on the
image of its structure map. The morphism `F : V → C` is a definable
bijection onto the tagged locus. The blowup `U♭_F` replaces `C` by `V♭`.
Empty loci are allowed. -/
@[expose] def ObjectBlowupStep (U W : RVTaggedObject 𝓜 S) : Prop :=
  ∃ (d : ℕ) (V : RVObject 𝓜 S (d+1)) (j : Fin (d+1))
    (finiteDelete : ∀ t : Fin d → RV0 O, {u ∈ Set.range V.label | u ∘ j.succAbove = t}.Finite)
    (m : ℕ) (idx : Fin m ≃ Fin V.arity ⊕ Fin 1)
    (C D : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O))
    (subC : ∀ l, C l ⊆ (U.2 l).2.carrier) (subD : ∀ l, D l ⊆ (U.2 l).2.carrier)
    (hC : ∀ l, isRVSet 𝓜 S (C l)) (hD : ∀ l, isRVSet 𝓜 S (D l)),
    (∀ l, Disjoint (C l) (D l) ∧ C l ∪ D l = (U.2 l).2.carrier) ∧
    (∀ l, (C l).Nonempty → (U.2 l).1 = d+1) ∧
    RVFamily.Iso (taggedGradedFamily 𝓜 S (fun _ : Fin 1 => (⟨d+1,V⟩ : GradedObject 𝓜 S)))
      (taggedGradedFamily 𝓜 S (U.restrictEach C subC hC).2) ∧
    W = elementaryBlowupResult O hO power S hneg U D subD hD V j finiteDelete idx

local notation "objStep" => ObjectBlowupStep O hO power S hneg

/-- Definition 5.31: `U` and `V` have isomorphic blowups. -/
@[expose] def ObjectIsp (U V : RVTaggedObject 𝓜 S) : Prop :=
  ∃ (U' V' : RVTaggedObject 𝓜 S) (m n : ℕ),
    BlowupSteps objStep m U U' ∧ BlowupSteps objStep n V V' ∧ U'.Iso V'

/-- Definition 5.31, `isp[k]`: pairs of objects of `RV[≤ k]` with
isomorphic blowups. Blowups of objects of `RV[≤ k]` stay in `RV[≤ k]`
by `ObjectBlowupStep.degreeAtMost`. -/
@[expose] def ObjectIspAtMost (k : ℕ) (U V : RVTaggedObject 𝓜 S) : Prop :=
  U.DegreeAtMost k ∧ V.DegreeAtMost k ∧ ObjectIsp O hO power S hneg U V

theorem elementaryBlowupResult_toClass (U : RVTaggedObject 𝓜 S)
    (D : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O)) (subD : ∀ l, D l ⊆ (U.2 l).2.carrier)
    (hD : ∀ l, isRVSet 𝓜 S (D l)) {d : ℕ} (V : RVObject 𝓜 S (d+1)) (j : Fin (d+1))
    (finiteDelete : ∀ t : Fin d → RV0 O, {u ∈ Set.range V.label | u ∘ j.succAbove = t}.Finite)
    {m : ℕ} (idx : Fin m ≃ Fin V.arity ⊕ Fin 1) :
    (elementaryBlowupResult O hO power S hneg U D subD hD V j finiteDelete idx).toClass =
      (U.restrictEach D subD hD).toClass + (cls ⟨d,zeroBlowupObject V j finiteDelete⟩ +
        cls ⟨d+1,positiveBlowupObject O hO power S V idx hneg j finiteDelete⟩) := by
  unfold elementaryBlowupResult
  rw [RVTaggedObject.toClass_append]
  congr 1
  simp [RVTaggedObject.toClass,Fin.sum_univ_two]

/-- Blowups do not raise degrees. -/
theorem ObjectBlowupStep.degreeAtMost {U W : RVTaggedObject 𝓜 S} (h : objStep U W) {k : ℕ}
    (hU : U.DegreeAtMost k) : W.DegreeAtMost k := by
  obtain ⟨d,V,j,fd,m,idx,C,D,subC,subD,hC,hD,part,deg,iso,rfl⟩ := h
  have key : V.carrier.Nonempty → d + 1 ≤ k := by
    rintro ⟨v,hv⟩
    obtain ⟨F,_⟩ := iso
    obtain ⟨l,y⟩ := F ⟨(0 : Fin 1),⟨v,hv⟩⟩
    have mem : y.val ∈ C l := y.property
    have hl := deg l ⟨y.val,mem⟩
    have hk := hU l ⟨y.val,subC l mem⟩
    omega
  unfold elementaryBlowupResult
  refine RVTaggedObject.degreeAtMost_append ?_ ?_
  · intro i ne
    exact hU i ⟨ne.some,subD i ne.some_mem⟩
  · intro i
    fin_cases i
    · rintro ⟨x,hx⟩
      have := key ⟨x,hx⟩
      change d ≤ k
      omega
    · rintro ⟨x,hx⟩
      exact key ⟨_,hx.1⟩

theorem isRVSet_emptySet {n : ℕ} : isRVSet 𝓜 S (∅ : Set (Fin n → RV0 O)) := ⟨.falsum,fun _ => Iff.rfl⟩

/-- An elementary blowup of objects gives an elementary step of their
classes: `[C] = [V] = [W][1]` is replaced by `[V♭] = [W](1_K + [RV°°])`. -/
theorem ObjectBlowupStep.classStep {U W : RVTaggedObject 𝓜 S} (h : objStep U W) :
    step U.toClass W.toClass := by
  obtain ⟨d,V,j,fd,m,idx,C,D,subC,subD,hC,hD,part,deg,iso,rfl⟩ := h
  have cutEach (l : Fin U.1) : cls (U.2 l) =
      cls ((U.restrictEach C subC hC).2 l) + cls ((U.restrictEach D subD hD).2 l) := by
    unfold objectClass
    rw [← map_add]
    apply scissors_sound 𝓜 S
    exact RVRelation.cut (U.2 l).2 _ _ (C l) (D l) (hC l) (hD l) (part l).1 (part l).2
      ⟨Equiv.refl _,definable_identity_label 𝓜 S (hC l)⟩ ⟨Equiv.refl _,definable_identity_label 𝓜 S (hD l)⟩
  have locus : (U.restrictEach C subC hC).toClass = cls ⟨d+1,V⟩ := by
    have hiso : RVTaggedObject.Iso (⟨1,fun _ => ⟨d+1,V⟩⟩ : RVTaggedObject 𝓜 S) (U.restrictEach C subC hC) := by
      obtain ⟨F,graph⟩ := iso
      exact ⟨F,fun x => deg _ ⟨(F x).2.val,(F x).2.property⟩,graph⟩
    have h := hiso.toClass_eq
    simp only [RVTaggedObject.toClass,Finset.univ_unique,Finset.sum_singleton] at h
    exact h.symm
  have source : U.toClass = cls ⟨d+1,V⟩ + (U.restrictEach D subD hD).toClass := by
    rw [← locus]
    change ∑ l : Fin U.1, cls (U.2 l) = ∑ l : Fin U.1, cls ((U.restrictEach C subC hC).2 l) +
      ∑ l : Fin U.1, cls ((U.restrictEach D subD hD).2 l)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => cutEach l
  rw [source,elementaryBlowupResult_toClass,add_comm ((U.restrictEach D subD hD).toClass)]
  exact elementaryClassStep_of_blowup O hO power S hneg V j idx fd _

/-- The identity step, blowing up the empty locus. -/
theorem objectBlowupStep_empty (U : RVTaggedObject 𝓜 S) :
    ∃ W, objStep U W ∧ W.toClass = U.toClass := by
  classical
  let V : RVObject 𝓜 S (0+1) := ObjectLift.restrictTags (residuePointObject O hO power S)
    (Set.empty_subset _) (isRVSet_emptySet O hO power S)
  have fd : ∀ t : Fin 0 → RV0 O, {u ∈ Set.range V.label | u ∘ (0 : Fin 1).succAbove = t}.Finite := by
    intro t
    apply Set.Finite.subset (Set.finite_empty)
    rintro _ ⟨⟨x,_⟩,_⟩
    exact x.property
  let C : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O) := fun _ => ∅
  let D : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O) := fun l => (U.2 l).2.carrier
  have subC : ∀ l, C l ⊆ (U.2 l).2.carrier := fun _ => Set.empty_subset _
  have subD : ∀ l, D l ⊆ (U.2 l).2.carrier := fun _ => subset_rfl
  have hC : ∀ l, isRVSet 𝓜 S (C l) := fun _ => isRVSet_emptySet O hO power S
  have hD : ∀ l, isRVSet 𝓜 S (D l) := fun l => (U.2 l).2.definable
  let idx : Fin (V.arity+1) ≃ Fin V.arity ⊕ Fin 1 := finSumFinEquiv.symm
  refine ⟨elementaryBlowupResult O hO power S hneg U D subD hD V 0 fd idx,
    ⟨0,V,0,fd,_,idx,C,D,subC,subD,hC,hD,fun l => ⟨Set.empty_disjoint _,Set.empty_union _⟩,
      fun l ne => absurd ne Set.not_nonempty_empty,?_,rfl⟩,?_⟩
  · let A := taggedGradedFamily 𝓜 S (fun _ : Fin 1 => (⟨0+1,V⟩ : GradedObject 𝓜 S))
    let B := taggedGradedFamily 𝓜 S (U.restrictEach C subC hC).2
    have : IsEmpty A.Points := ⟨fun x => x.2.property⟩
    have : IsEmpty B.Points := ⟨fun x => x.2.property⟩
    unfold RVFamily.Iso
    refine ⟨Equiv.equivOfIsEmpty _ _,fun i j => ?_⟩
    have empty : RVFamily.graphPiece A B (Equiv.equivOfIsEmpty _ _) i j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro _ ⟨x,_⟩
      exact x.property
    rw [empty]
    exact ⟨.falsum,fun _ => Iff.rfl⟩
  · rw [elementaryBlowupResult_toClass]
    have z1 : cls ⟨0,zeroBlowupObject V 0 fd⟩ = 0 :=
      scissors_sound 𝓜 S (.zero _ rfl)
    have z2 : cls ⟨0+1,positiveBlowupObject O hO power S V idx hneg 0 fd⟩ = 0 := by
      apply scissors_sound 𝓜 S (.zero _ _)
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨hx,_⟩
      exact hx
    rw [z1,z2,add_zero,add_zero]
    unfold RVTaggedObject.toClass
    refine Finset.sum_congr rfl fun l _ => ?_
    apply scissors_sound 𝓜 S
    apply RVRelation.iso
    exact ⟨Equiv.refl _,definable_identity_label 𝓜 S (U.2 l).2.definable⟩

/-- One step of Lemma 5.29 and Corollary 5.30 on actual objects: an
elementary step of classes that starts at the class of `U` is realized
by one elementary blowup of `U`. The locus is the part of `U` that an
isomorphism with the marked presentation sends into the raised center. -/
theorem exists_objectStep_of_classStep {a b : RVSemiring 𝓜 S} (h : step a b)
    (U : RVTaggedObject 𝓜 S) (hU : U.toClass = a) :
    ∃ W, objStep U W ∧ W.toClass = b := by
  classical
  rcases h with rfl | ⟨Wc,rest,ha,hb⟩
  · obtain ⟨W,hW,eq⟩ := objectBlowupStep_empty O hO power S hneg U
    exact ⟨W,hW,eq.trans hU⟩
  obtain ⟨r,R,hR⟩ := positive_class_represented 𝓜 S rest
  let Z := markBlowupLocus O hO power S Wc R
  have classes : ∑ o, cls (Z o) = ∑ l, cls (U.2 l) := by
    rw [markBlowupLocus_class O hO power S Wc R,← hR,← ha,← hU]
    rfl
  obtain ⟨e,preserve,graph⟩ := equal_graded_classes_tagged_iso 𝓜 S Z U.2 classes
  let back := RVFamily.inverse_graph _ _ e graph
  have preserve' (y : (taggedGradedFamily 𝓜 S U.2).Points) : (Z (e.symm y).1).1 = (U.2 y.1).1 := by
    have h := preserve (e.symm y)
    rw [e.apply_symm_apply] at h
    exact h.symm
  let A := taggedGradedFamily 𝓜 S Z
  let B := taggedGradedFamily 𝓜 S U.2
  let nz := canonical_rvUnit_nonzero (L := L) O hO power
  let V : RVObject 𝓜 S (Wc.1+1) := appendUnitLabel Wc.2 nz
  let fd := appendUnitLabel_finite_deletion Wc.2 nz
  let idx : Fin (V.arity+1) ≃ Fin V.arity ⊕ Fin 1 := finSumFinEquiv.symm
  let C : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O) := fun l => sourceGraphCut B A e.symm l none
  let D : ∀ l, Set (Fin (U.2 l).2.arity → RV0 O) := fun l =>
    ⋃ i : Fin r, sourceGraphCut B A e.symm l (some i)
  have subC : ∀ l, C l ⊆ (U.2 l).2.carrier := fun l => sourceGraphCut_subset B A e.symm l none
  have subD : ∀ l, D l ⊆ (U.2 l).2.carrier := fun l =>
    Set.iUnion_subset fun i => sourceGraphCut_subset B A e.symm l (some i)
  have hC : ∀ l, isRVSet 𝓜 S (C l) := fun l => sourceGraphCut_definable B A e.symm l none (back l none)
  have hD : ∀ l, isRVSet 𝓜 S (D l) := fun l =>
    isRVSet_iUnion fun i => sourceGraphCut_definable B A e.symm l (some i) (back l (some i))
  have part (l : Fin U.1) : Disjoint (C l) (D l) ∧ C l ∪ D l = (U.2 l).2.carrier := by
    obtain ⟨disj,cover⟩ := sourceGraphCut_partition B A e.symm l
    refine ⟨Set.disjoint_iUnion_right.2 fun i => disj (Option.some_ne_none i).symm,?_⟩
    have cover' : (⋃ o : Option (Fin r), sourceGraphCut B A e.symm l o) = (U.2 l).2.carrier := cover
    exact (Set.iUnion_option (fun o : Option (Fin r) => sourceGraphCut B A e.symm l o)).symm.trans cover'
  have deg (l : Fin U.1) : (C l).Nonempty → (U.2 l).1 = Wc.1+1 := by
    rintro ⟨y,u,_,hi⟩
    have h := preserve' ⟨l,u⟩
    rw [hi] at h
    exact h.symm
  have iso : RVFamily.Iso (taggedGradedFamily 𝓜 S (fun _ : Fin 1 => (⟨Wc.1+1,V⟩ : GradedObject 𝓜 S)))
      (taggedGradedFamily 𝓜 S (U.restrictEach C subC hC).2) :=
    single_tag_cut_iso Z U.2 e graph none
  refine ⟨elementaryBlowupResult O hO power S hneg U D subD hD V (Fin.last Wc.1) fd idx,
    ⟨Wc.1,V,Fin.last Wc.1,fd,_,idx,C,D,subC,subD,hC,hD,part,deg,iso,rfl⟩,?_⟩
  have zero : cls ⟨Wc.1,zeroBlowupObject V (Fin.last Wc.1) fd⟩ = cls Wc :=
    appendUnitLabel_zero_class Wc.2 nz
  have pos : cls ⟨Wc.1+1,positiveBlowupObject O hO power S V idx hneg (Fin.last Wc.1) fd⟩ = cls Wc * q := by
    rw [positiveBlowup_class_factor O hO power S V idx hneg (Fin.last Wc.1) fd,zero]
    rfl
  have restEq : (U.restrictEach D subD hD).toClass = rest := by
    have each (l : Fin U.1) : cls ((U.restrictEach D subD hD).2 l) =
        ∑ i : Fin r, cls ⟨(U.2 l).1,sourceCutObject U.2 Z e.symm back l (some i)⟩ := by
      have disj : Pairwise (fun i i' : Fin r => Disjoint (sourceGraphCut B A e.symm l (some i))
          (sourceGraphCut B A e.symm l (some i'))) := fun i i' ne =>
        (sourceGraphCut_partition B A e.symm l).1 (fun eq => ne (Option.some_injective _ eq))
      exact restrictTags_union_class (U.2 l).2 (fun i => sourceGraphCut B A e.symm l (some i))
        (fun i => sourceGraphCut_definable B A e.symm l (some i) (back l (some i)))
        (fun i => sourceGraphCut_subset B A e.symm l (some i)) disj
    change ∑ l : Fin U.1, cls ((U.restrictEach D subD hD).2 l) = rest
    rw [hR]
    calc ∑ l : Fin U.1, cls ((U.restrictEach D subD hD).2 l)
        = ∑ l : Fin U.1, ∑ i : Fin r, cls ⟨(U.2 l).1,sourceCutObject U.2 Z e.symm back l (some i)⟩ :=
          Finset.sum_congr rfl fun l _ => each l
      _ = ∑ i : Fin r, ∑ l : Fin U.1, cls ⟨(Z (some i)).1,sourceCutObject Z U.2 e graph (some i) l⟩ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
            sourceCutObject_match U.2 Z e.symm back preserve' l (some i)
      _ = ∑ i : Fin r, cls (R i) :=
          Finset.sum_congr rfl fun i _ => (sourceCutObject_sum Z U.2 e graph (some i)).symm
  rw [elementaryBlowupResult_toClass,restEq,zero,pos,hb]
  ring

/-- Chains of class steps from the class of `U` are realized by
blowups of `U` of the same length. -/
theorem exists_objectSteps_of_classSteps {n : ℕ} {a c : RVSemiring 𝓜 S}
    (h : BlowupSteps step n a c) (U : RVTaggedObject 𝓜 S) (hU : U.toClass = a) :
    ∃ W, BlowupSteps objStep n U W ∧ W.toClass = c := by
  induction n generalizing a U with
  | zero =>
    have e : a = c := h
    exact ⟨U,rfl,hU.trans e⟩
  | succ n ih =>
    obtain ⟨b,hab,tail⟩ := h
    obtain ⟨W,hW,hWb⟩ := exists_objectStep_of_classStep O hO power S hneg hab U hU
    obtain ⟨W',hW',hc⟩ := ih tail W hWb
    exact ⟨W',⟨W,hW,hW'⟩,hc⟩

theorem BlowupSteps.toClassSteps {n : ℕ} {U W : RVTaggedObject 𝓜 S}
    (h : BlowupSteps objStep n U W) : BlowupSteps step n U.toClass W.toClass := by
  induction n generalizing U with
  | zero =>
    have e : U = W := h
    exact congrArg RVTaggedObject.toClass e
  | succ n ih =>
    obtain ⟨V,hV,tail⟩ := h
    exact ⟨V.toClass,hV.classStep O hO power S hneg,ih tail⟩

/-- Lemma 5.29 on objects: if `[U] = [V]` and `U₁`, `V₁` are blowups of
`U`, `V` of lengths `m`, `n`, then `U₁`, `V₁` have blowups of lengths
`n`, `m` that are isomorphic. -/
theorem object_blowup_exact_grid {U V U₁ V₁ : RVTaggedObject 𝓜 S} {m n : ℕ} (iso : U.Iso V)
    (hU : BlowupSteps objStep m U U₁) (hV : BlowupSteps objStep n V V₁) :
    ∃ U₂ V₂, BlowupSteps objStep n U₁ U₂ ∧ BlowupSteps objStep m V₁ V₂ ∧ U₂.Iso V₂ := by
  have cU := BlowupSteps.toClassSteps O hO power S hneg hU
  have cV := BlowupSteps.toClassSteps O hO power S hneg hV
  rw [← iso.toClass_eq] at cV
  obtain ⟨c,h₁,h₂⟩ := graded_blowup_exact_grid O hO power S hneg cU cV
  obtain ⟨U₂,sU,eU⟩ := exists_objectSteps_of_classSteps O hO power S hneg h₁ U₁ rfl
  obtain ⟨V₂,sV,eV⟩ := exists_objectSteps_of_classSteps O hO power S hneg h₂ V₁ rfl
  exact ⟨U₂,V₂,sU,sV,RVTaggedObject.iso_of_toClass_eq (eU.trans eV.symm)⟩

/-- Definition 5.31 agrees with the common-blowup congruence on classes
(the remark after Proposition 5.39): `U` and `V` have isomorphic
blowups if and only if their classes are related by the congruence
generated by `([1], 1_K + [RV°°])`. -/
theorem objectIsp_iff_congruence (U V : RVTaggedObject 𝓜 S) :
    ObjectIsp O hO power S hneg U V ↔
      gradedBlowupCongruence O hO power S hneg U.toClass V.toClass := by
  constructor
  · rintro ⟨U',V',m,n,hU,hV,iso⟩
    refine ⟨U'.toClass,m,n,BlowupSteps.toClassSteps O hO power S hneg hU,?_⟩
    rw [iso.toClass_eq]
    exact BlowupSteps.toClassSteps O hO power S hneg hV
  · rintro ⟨c,m,n,hU,hV⟩
    obtain ⟨U',sU,eU⟩ := exists_objectSteps_of_classSteps O hO power S hneg hU U rfl
    obtain ⟨V',sV,eV⟩ := exists_objectSteps_of_classSteps O hO power S hneg hV V rfl
    exact ⟨U',V',m,n,sU,sV,RVTaggedObject.iso_of_toClass_eq (eU.trans eV.symm)⟩

theorem objectIsp_iff_generated (U V : RVTaggedObject 𝓜 S) :
    ObjectIsp O hO power S hneg U V ↔
      ringConGen (fun a b : RVSemiring 𝓜 S => a = p ∧ b = 1+q) U.toClass V.toClass := by
  rw [objectIsp_iff_congruence,gradedBlowupCongruence_eq_generated]

/-- `isp[k]` is the restriction of the congruence to objects of `RV[≤ k]`. -/
theorem objectIspAtMost_iff (k : ℕ) (U V : RVTaggedObject 𝓜 S) :
    ObjectIspAtMost O hO power S hneg k U V ↔
      U.DegreeAtMost k ∧ V.DegreeAtMost k ∧ gradedBlowupCongruence O hO power S hneg U.toClass V.toClass := by
  unfold ObjectIspAtMost
  rw [objectIsp_iff_congruence]

/-- The blowups witnessing `isp[k]` stay in `RV[≤ k]`. -/
theorem BlowupSteps.degreeAtMost {n k : ℕ} {U W : RVTaggedObject 𝓜 S}
    (h : BlowupSteps objStep n U W) (hU : U.DegreeAtMost k) : W.DegreeAtMost k := by
  induction n generalizing U with
  | zero =>
    have e : U = W := h
    exact e ▸ hU
  | succ n ih =>
    obtain ⟨V,hV,tail⟩ := h
    exact ih tail (hV.degreeAtMost O hO power S hneg hU)

/-- Corollary 5.30: `isp` depends only on the isomorphism classes. -/
theorem objectIsp_congr {U U' V V' : RVTaggedObject 𝓜 S} (hU : U.Iso U') (hV : V.Iso V') :
    ObjectIsp O hO power S hneg U V ↔ ObjectIsp O hO power S hneg U' V' := by
  rw [objectIsp_iff_congruence,objectIsp_iff_congruence,hU.toClass_eq,hV.toClass_eq]

/-- Lemma 5.32 on objects: `isp` is an equivalence relation, and it is
compatible with tagged disjoint union. -/
theorem objectIsp_equivalence : Equivalence (ObjectIsp O hO power S hneg) where
  refl U := (objectIsp_iff_congruence O hO power S hneg U U).2 ((gradedBlowupCongruence O hO power S hneg).refl _)
  symm h := (objectIsp_iff_congruence O hO power S hneg _ _).2
    ((gradedBlowupCongruence O hO power S hneg).symm ((objectIsp_iff_congruence O hO power S hneg _ _).1 h))
  trans h g := (objectIsp_iff_congruence O hO power S hneg _ _).2
    ((gradedBlowupCongruence O hO power S hneg).trans ((objectIsp_iff_congruence O hO power S hneg _ _).1 h)
      ((objectIsp_iff_congruence O hO power S hneg _ _).1 g))

/-- Lemma 5.32 on objects, products: `isp[*]` is compatible with the
product of `RV[*]`. -/
theorem objectIsp_prod {U U' V V' : RVTaggedObject 𝓜 S}
    (h : ObjectIsp O hO power S hneg U V) (g : ObjectIsp O hO power S hneg U' V') :
    ObjectIsp O hO power S hneg (U.prod U') (V.prod V') := by
  rw [objectIsp_iff_congruence,RVTaggedObject.toClass_prod,RVTaggedObject.toClass_prod]
  exact (gradedBlowupCongruence O hO power S hneg).mul ((objectIsp_iff_congruence O hO power S hneg _ _).1 h)
    ((objectIsp_iff_congruence O hO power S hneg _ _).1 g)

theorem objectIsp_append {U U' V V' : RVTaggedObject 𝓜 S}
    (h : ObjectIsp O hO power S hneg U V) (g : ObjectIsp O hO power S hneg U' V') :
    ObjectIsp O hO power S hneg ⟨U.1+U'.1,Fin.append U.2 U'.2⟩ ⟨V.1+V'.1,Fin.append V.2 V'.2⟩ := by
  rw [objectIsp_iff_congruence,RVTaggedObject.toClass_append,RVTaggedObject.toClass_append]
  exact (gradedBlowupCongruence O hO power S hneg).add ((objectIsp_iff_congruence O hO power S hneg _ _).1 h)
    ((objectIsp_iff_congruence O hO power S hneg _ _).1 g)

end Canonical

end GeneralizedEuler.Section5
