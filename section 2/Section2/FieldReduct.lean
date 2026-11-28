module

public import Section2.ConvexLanguage
public import Section2.FieldGeneratedEmbedding
public import Section2.QuotientInterpretation
public import Section2.VFLiftSubstructure

/-! Restricting a sorted embedding to the language of valued fields. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}} {E : Type w}
  {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure K] [L.Structure F]
  (O : ValuationSubring K) (Q : ValuationSubring F) [L.Structure (Residue O)] [L.Structure (Residue Q)]
  (hO : IsOrderConvex O) (hQ : IsOrderConvex Q) (P : E → RV0 O → RV0 O) (PQ : E → RV0 Q → RV0 Q)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO P))

/-- The old VF sort is a substructure in the field language. -/
@[expose]
def vfReductOfSortedSubstructure : L.Substructure K where
  carrier := S.carrier .vf
  fun_mem f x hx := by
    let b (i) : S.carrier .vf := ⟨x i, hx i⟩
    let as := expandHomogeneousArgs (X := fun s => S.carrier s) b
    have hm := S.closed (.vf f) (fun i => (as i).val) (fun i => (as i).property)
    change Structure.funMap f (homogeneousArgs (fun i => (as i).val)) ∈ S.carrier .vf at hm
    rw [homogeneousArgs_map (X := fun s => S.carrier s) (Y := CanonicalSort O)
      (fun _ z => z.val) as, homogeneousArgs_expand] at hm
    exact hm

/-- The field sort of any generated substructure is exactly the
field-language closure of its VF generators. -/
theorem vf_carrier_termGenerated_eq {Var : TCsort → Type*}
    (x : ∀ s, Var s → CanonicalSort O s) :
    ((canonicalStructure (L := L) O hO P).termGenerated x).carrier .vf =
      (Substructure.closure L (Set.range (x .vf)) : Set K) := by
  let M := canonicalStructure (L := L) O hO P
  let B := Substructure.closure L (Set.range (x .vf))
  let full : SortedSubstructure M := ⟨fun _ => Set.univ, fun _ _ _ => Set.mem_univ _⟩
  let C := enlargeVF O hO P full B (fun _ _ => Set.mem_univ _)
  have hx (s : TCsort) (i : Var s) : x s i ∈ C.carrier s := by
    cases s
    · exact Substructure.subset_closure (Set.mem_range_self i)
    · exact Set.mem_univ _
  apply Set.Subset.antisymm
  · exact M.termGenerated_le C (fun s i => ⟨x s i, hx s i⟩) .vf
  · have h : B ≤ vfReductOfSortedSubstructure O hO P (M.termGenerated x) := by
      apply Substructure.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (M.termGeneratedAssignment x .vf i).property
    exact h

/-- If the field-language closure of the field generators has a
VF-generated expansion containing the RV generators, the whole
generated substructure is VF-generated. -/
theorem vfGenerated_termGenerated_of_expansion {Var : TCsort → Type*}
    (x : ∀ s, Var s → CanonicalSort O s)
    (B : SortedSubstructure (canonicalStructure (L := L) O hO P))
    (hB : B.carrier .vf = (Substructure.closure L (Set.range (x .vf)) : Set K))
    (hRV : ∀ i : Var .rv, x .rv i ∈ B.carrier .rv)
    (hGen : B.structureOn.IsVFGenerated) :
    ((canonicalStructure (L := L) O hO P).termGenerated x).structureOn.IsVFGenerated := by
  let M := canonicalStructure (L := L) O hO P
  let D := M.termGenerated x
  have hD : D.carrier .vf = B.carrier .vf := (vf_carrier_termGenerated_eq O hO P x).trans hB.symm
  have hx (s : TCsort) (i : Var s) : x s i ∈ B.carrier s := by
    cases s
    · rw [hB]
      exact Substructure.subset_closure (Set.mem_range_self i)
    · exact hRV i
  have hDB : ∀ s, D.carrier s ⊆ B.carrier s :=
    M.termGenerated_le B (fun s i => ⟨x s i, hx s i⟩)
  intro t
  let tB : B.carrier .rv := ⟨t.val, hDB .rv t.property⟩
  obtain ⟨b, hb⟩ := hGen tB
  let bD : D.carrier .vf := ⟨b.val, hD.symm ▸ b.property⟩
  refine ⟨bD, Subtype.ext ?_⟩
  have h1 := D.inclusion.map_rv bD
  have h2 := B.inclusion.map_rv b
  rw [SortedSubstructure.inclusion_apply, SortedSubstructure.inclusion_apply] at h1 h2
  exact h1.trans (h2.symm.trans (congrArg Subtype.val hb))

/-- Field generators alone give a VF-generated substructure if their
field closure has a VF-generated expansion in the ambient model. -/
theorem vfGenerated_termGenerated_by_field {Var : TCsort → Type*}
    [IsEmpty (Var .rv)] (x : ∀ s, Var s → CanonicalSort O s)
    (B : SortedSubstructure (canonicalStructure (L := L) O hO P))
    (hB : B.carrier .vf = (Substructure.closure L (Set.range (x .vf)) : Set K))
    (hGen : B.structureOn.IsVFGenerated) :
    ((canonicalStructure (L := L) O hO P).termGenerated x).structureOn.IsVFGenerated :=
  vfGenerated_termGenerated_of_expansion O hO P x B hB (fun i => isEmptyElim i) hGen

variable (e : SortedEmbedding S.structureOn (canonicalStructure (L := L) Q hQ PQ))

/-- The old sorted map restricts to an embedding in the field language. -/
@[expose]
def fieldEmbeddingOfSorted : vfReductOfSortedSubstructure O hO P S ↪[L] F where
  toFun := e.toEmbedding .vf
  inj' := (e.toEmbedding .vf).injective
  map_fun' := by
    intro n f x
    let B := vfReductOfSortedSubstructure O hO P S
    let a : Fin n → S.carrier .vf := x
    let as := expandHomogeneousArgs (X := fun s => S.carrier s) a
    have h := e.map_fun (.vf f) as
    change e.toEmbedding .vf (S.structureOn.funMap (.vf f) as) =
      Structure.funMap f (homogeneousArgs (fun i => (e.toEmbedding _).toFun (as i))) at h
    rw [homogeneousArgs_map (fun s => (e.toEmbedding s).toFun) as, homogeneousArgs_expand] at h
    have hf : S.structureOn.funMap (.vf f) as = Structure.funMap (L := L) (M := B) f x := by
      apply Subtype.ext
      change Structure.funMap f (homogeneousArgs (fun i => (as i).val)) =
        B.subtype (Structure.funMap (L := L) (M := B) f x)
      rw [homogeneousArgs_map (X := fun s => S.carrier s) (Y := CanonicalSort O)
        (fun _ z => z.val) as, homogeneousArgs_expand]
      exact (B.subtype.map_fun f x).symm
    rw [hf] at h
    exact h
  map_rel' := by
    intro n r x
    let B := vfReductOfSortedSubstructure O hO P S
    let a : Fin n → S.carrier .vf := x
    let as := expandHomogeneousArgs (X := fun s => S.carrier s) a
    have h := e.map_rel (.vf r) as
    change Structure.RelMap r (homogeneousArgs (fun i => (e.toEmbedding _).toFun (as i))) ↔
      Structure.RelMap r (homogeneousArgs (fun i => (as i).val)) at h
    rw [homogeneousArgs_map (fun s => (e.toEmbedding s).toFun) as, homogeneousArgs_expand,
      homogeneousArgs_map (X := fun s => S.carrier s) (Y := CanonicalSort O)
        (fun _ z => z.val) as, homogeneousArgs_expand] at h
    exact h.trans (B.subtype.map_rel r x)

/-- A new named leading term supplies a matching cut and thereby a field
embedding of its simple extension, under the uniform unary cell descriptions. -/
theorem exists_fieldEmbedding_of_prescribedRV_lift
    (t : S.carrier .rv) (ht : t.val ∉ rv O '' S.carrier .vf) (a : K) (ha : rv O a = t.val) :
    let A := vfReductOfSortedSubstructure O hO P S
    let k := fieldEmbeddingOfSorted O Q hO hQ P PQ S e
    (∀ b : F, rv Q b = e.toEmbedding .rv t → ∀ φ : L.Formula (A ⊕ Unit),
      ∃ (n : ℕ) (cells : Fin n → UnaryCellCode A),
        (φ.Realize (Sum.elim Subtype.val (fun _ => a)) ↔
          a ∈ ⋃ i, (cells i).asSet (Subtype.val : A → K)) ∧
        (φ.Realize (Sum.elim k (fun _ => b)) ↔ b ∈ ⋃ i, (cells i).asSet k)) →
    ∃ b : F,
      ∃ f : Substructure.closure L (Set.range (Sum.elim (Subtype.val : A → K)
        (fun _ : Unit => a))) ↪[L] F,
        rv Q b = e.toEmbedding .rv t ∧
        f ⟨a, Substructure.subset_closure ⟨.inr (), rfl⟩⟩ = b ∧
        ∀ c : A, f ⟨c.val, Substructure.subset_closure ⟨.inl c, rfl⟩⟩ = k c := by
  let A := vfReductOfSortedSubstructure O hO P S
  let k := fieldEmbeddingOfSorted O Q hO hQ P PQ S e
  change _ → ∃ b : F, _
  intro hcells
  obtain ⟨b, hb, hcut⟩ := exists_prescribedLift_sameCut O hO P Q hQ PQ e t ht ha
  obtain ⟨f, hf, hbase⟩ := exists_simpleFieldEmbedding_of_same_cut A k a b hcut (hcells b hb)
  exact ⟨b, f, hb, hf, hbase⟩

set_option linter.style.haveILetI false in
/-- Adding the valuation-ring relation leaves the old field carrier and
its closure under function symbols unchanged. -/
@[expose]
def convexReductOfSortedSubstructure :
    letI := convexStructure O L
    (convexLanguage L).Substructure K := by
  letI := convexStructure O L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  let B := vfReductOfSortedSubstructure O hO P S
  refine ⟨S.carrier .vf, ?_⟩
  intro n f a ha
  change L.Functions n ⊕ ringPredicateLanguage.Functions n at f
  cases f with
  | inl f =>
    change Structure.funMap ((LHom.sumInl : L →ᴸ convexLanguage L).onFunction f) a ∈ S.carrier .vf
    rw [LHom.map_onFunction (LHom.sumInl : L →ᴸ convexLanguage L)]
    exact B.fun_mem f a ha
  | inr f => exact f.elim

set_option linter.style.haveILetI false in
/-- The field restriction of an old sorted embedding preserves the
valued-field language used in Lemma 2.20 and Theorem 2.16. -/
@[expose]
def valuedFieldEmbeddingOfSorted (minusOne : S.carrier .vf)
    (hminus : minusOne.val = -1) (hminus' : e.toEmbedding .vf minusOne = -1) :
    letI := convexStructure O L
    letI := convexStructure Q L
    convexReductOfSortedSubstructure O hO P S ↪[convexLanguage L] F := by
  letI := convexStructure O L
  letI := convexStructure Q L
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn K := convexStructure_expansion O
  letI : (LHom.sumInl : L →ᴸ convexLanguage L).IsExpansionOn F := convexStructure_expansion Q
  let B := convexReductOfSortedSubstructure O hO P S
  let C := vfReductOfSortedSubstructure O hO P S
  let f := fieldEmbeddingOfSorted O Q hO hQ P PQ S e
  refine { toFun := e.toEmbedding .vf, inj' := (e.toEmbedding .vf).injective
           map_fun' := ?_, map_rel' := ?_ }
  · intro n g x
    change L.Functions n ⊕ ringPredicateLanguage.Functions n at g
    cases g with
    | inl g =>
      let gc := (LHom.sumInl : L →ᴸ convexLanguage L).onFunction g
      have heq : Structure.funMap (L := convexLanguage L) (M := B) gc x =
          Structure.funMap (L := L) (M := C) g x := by
        apply Subtype.ext
        have h := B.subtype.map_fun gc x
        have hg : Structure.funMap (L := convexLanguage L) (M := K) gc (B.subtype ∘ x) =
            Structure.funMap (L := L) g (B.subtype ∘ x) :=
          (LHom.sumInl : L →ᴸ convexLanguage L).map_onFunction g _
        exact h.trans (hg.trans (C.subtype.map_fun g x).symm)
      change e.toEmbedding .vf (Structure.funMap (L := convexLanguage L) (M := B) gc x) =
        Structure.funMap ((LHom.sumInl : L →ᴸ convexLanguage L).onFunction g)
          ((e.toEmbedding .vf).toFun ∘ x)
      rw [heq, LHom.map_onFunction (LHom.sumInl : L →ᴸ convexLanguage L)]
      exact f.map_fun g x
    | inr g => exact g.elim
  · intro n r x
    change L.Relations n ⊕ ringPredicateLanguage.Relations n at r
    cases r with
    | inl r =>
      let rc := (LHom.sumInl : L →ᴸ convexLanguage L).onRelation r
      have hB := B.subtype.map_rel rc x
      change Structure.RelMap ((LHom.sumInl : L →ᴸ convexLanguage L).onRelation r) (B.subtype ∘ x) ↔
        Structure.RelMap (M := B) rc x at hB
      rw [LHom.map_onRelation (LHom.sumInl : L →ᴸ convexLanguage L)] at hB
      change Structure.RelMap ((LHom.sumInl : L →ᴸ convexLanguage L).onRelation r)
        ((e.toEmbedding .vf).toFun ∘ x) ↔ Structure.RelMap (M := B) rc x
      rw [LHom.map_onRelation (LHom.sumInl : L →ᴸ convexLanguage L)]
      exact (f.map_rel r x).trans ((C.subtype.map_rel r x).symm.trans hB)
    | inr r =>
      cases r
      let rc := (LHom.sumInr : ringPredicateLanguage →ᴸ convexLanguage L).onRelation RingPredicate.mem
      have hB := B.subtype.map_rel rc x
      change Structure.RelMap (L := convexLanguage L) rc ((e.toEmbedding .vf).toFun ∘ x) ↔
        Structure.RelMap (M := B) rc x
      exact (convexStructure_mem Q _).trans
        ((mem_valuationRing_iff_of_sortedEmbedding O hO P Q hQ PQ S e minusOne (x 0)
          hminus hminus').trans ((convexStructure_mem O _).symm.trans hB))

universe a

set_option linter.style.haveILetI false in
/-- Once every named RV element has a field representative in the base,
the sorted embedding is already partial elementary. This is the
VF-generated case of the argument in Theorem 2.16. -/
theorem realize_iff_of_vfGeneratedEmbedding (hgen : S.structureOn.IsVFGenerated)
    (minusOne : S.carrier .vf) (hminus : minusOne.val = -1) (hminus' : e.toEmbedding .vf minusOne = -1)
    {T : (convexLanguage L).Theory} (hQE : EliminatesQuantifiers T)
    (I : QuotientInterpretation (convexLanguage L) L E)
    {Var : TCsort → Type a} (φ : SortedFormula L E Var) (x : ∀ s, Var s → S.carrier s) :
    letI := convexStructure O L
    letI := convexStructure Q L
    ∀ (_ : K ⊨ T) (_ : F ⊨ T)
      (RK : RealizesQuotientInterpretation I (A := K) (canonicalStructure O hO P))
      (RF : RealizesQuotientInterpretation I (A := F) (canonicalStructure Q hQ PQ)),
      (∀ a, RK.rep .vf a = a) → (∀ a, RK.rep .rv a = rv O a) →
      (∀ a, RF.rep .vf a = a) → (∀ a, RF.rep .rv a = rv Q a) →
      (φ.realize (canonicalStructure O hO P) (fun s i => (x s i).val) ↔
        φ.realize (canonicalStructure Q hQ PQ) (fun s i => e.toEmbedding s (x s i))) := by
  letI := convexStructure O L
  letI := convexStructure Q L
  intro hTK hTF RK RF hKVF hKRV hFVF hFRV
  letI := hTK
  letI := hTF
  let B := convexReductOfSortedSubstructure O hO P S
  let p := B.subtype
  let q : B ↪[convexLanguage L] F :=
    valuedFieldEmbeddingOfSorted O Q hO hQ P PQ S e minusOne hminus hminus'
  have hq (b : B) : q b = e.toEmbedding .vf b := by rfl
  let r (i : Var .rv) : S.carrier .vf := (hgen (x .rv i)).choose
  have hr (i : Var .rv) : S.structureOn.rvMap (r i) = x .rv i := (hgen (x .rv i)).choose_spec
  let names : TaggedVar Var → B
    | ⟨.vf, i⟩ => x .vf i
    | ⟨.rv, i⟩ => r i
  have hLeft : RK.assignment (p ∘ names) = fun s i => (x s i).val := by
    funext s i
    rw [RealizesQuotientInterpretation.assignment_apply]
    cases s with
    | vf => exact hKVF _
    | rv =>
      have h := S.inclusion.map_rv (r i)
      rw [hr, canonicalStructure_rvMap, SortedSubstructure.inclusion_apply,
        SortedSubstructure.inclusion_apply] at h
      change RK.rep .rv (r i).val = (x .rv i).val
      rw [hKRV, h]
  have hRight : RF.assignment (q ∘ names) = fun s i => e.toEmbedding s (x s i) := by
    funext s i
    rw [RealizesQuotientInterpretation.assignment_apply]
    cases s with
    | vf =>
      change RF.rep .vf (q (x .vf i)) = e.toEmbedding .vf (x .vf i)
      rw [hFVF]
      exact hq (x .vf i)
    | rv =>
      have h := e.map_rv (r i)
      rw [hr, canonicalStructure_rvMap] at h
      change RF.rep .rv (q (r i)) = e.toEmbedding .rv (x .rv i)
      rw [hFRV]
      exact (congrArg (rv Q) (hq (r i))).trans h.symm
  have h := sortedFormula_iff_of_common_field_representatives I hQE RK RF p q names φ
  rwa [hLeft, hRight] at h

end GeneralizedEuler.Section2
