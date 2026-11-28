module

public import Section3.CanonicalHigherDerivatives
public import Section3.ValueChartLocus
import all Section3.RegularOrientation
import all Section3.ReducedJets

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {n m : ℕ}

/-- Changing the underlying map away from an open set leaves its jet
on that open set unchanged. -/
noncomputable def OrderJetOn.congr_on_open {f g : (Fin n → K) → Fin m → K} {p : ℕ}
    {U W : Set (Fin n → K)} (J : OrderJetOn f p U) (op : IsOpen W) (sub : W ⊆ U)
    (eq : EqOn f g W) : OrderJetOn g p W := by
  let entry (w : List (Fin n)) := if w = [] then g else J.entry w
  refine ⟨entry,by simp [entry],?_,?_⟩
  · intro w hw
    by_cases h : w = []
    · subst w
      simpa only [entry,ite_true] using ((J.continuous [] (by simp)).mono sub).congr
        (fun x hx => by rw [J.base]; exact (eq hx).symm)
    · simpa only [entry,ite_eq_right h] using (J.continuous w hw).mono sub
  · intro w hw x hx i j
    have der := J.derivative w hw x (sub hx) i j
    by_cases h : w = []
    · subst w
      simp only [List.cons_ne_nil,entry,ite_false,ite_true]
      rw [J.base] at der
      have cont : Continuous (Function.update x i) := continuous_pi (fun k => by
        by_cases hk : k = i
        · subst k; simp only [Function.update_self]; exact continuous_id
        · simpa only [Function.update_of_ne hk] using (continuous_const : Continuous (fun _ : K => x k)))
      have mem : x i ∈ (Function.update x i) ⁻¹' W := by simpa using hx
      obtain ⟨δ,pos,box⟩ := interval_around (op.preimage cont) mem
      exact derivative_of_agreement_near der pos (fun h hh => congrFun (eq (box h hh)) j)
    · simpa only [entry,List.cons_ne_nil,ite_eq_right h,ite_false] using der

variable {L : Language} [L.Structure K] (O : ValuationSubring K)
  (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)

include hF in
/-- Finite pure branches give almost-everywhere smoothness of a mixed
map. The union property is the finite-union dimension theorem for
weakly o-minimal structures (Macpherson–Marker–Steinhorn, Corollary 4.4).
The smooth patches are the ordinary o-minimal differentiability theorem
(van den Dries, Tame Topology, §7.3). -/
theorem definable_mixed_order_jets_of_pure_branches
    (p : ℕ) {I : Type*} [Finite I] (f : (Fin n → K) → Fin m → K)
    (branch : I → (Fin n → K) → Fin m → K)
    (defs : ∀ i, (univ : Set K).DefinableMap L (branch i))
    (cover : ∀ x, ∃ i, branch i x = f x)
    (smooth : ∀ g : (Fin n → K) → Fin m → K, (univ : Set K).DefinableMap L g →
      ∃ V : Set (Fin n → K), (univ : Set K).Definable L V ∧ IsOpen V ∧
        interior Vᶜ = ∅ ∧ Nonempty (OrderJetOn g p V)) :
    letI := convexStructure O L
    (univ : Set K).DefinableMap (convexLanguage L) f →
    (∀ {k : ℕ} (D : Fin k → Set (Fin n → K)),
      (∀ i, (univ : Set K).Definable (convexLanguage L) (D i)) →
      (∀ i, interior (D i) = ∅) → interior (⋃ i, D i) = ∅) →
    ∃ U : Set (Fin n → K), (univ : Set K).Definable (convexLanguage L) U ∧ IsOpen U ∧
      projectionDimensionWithBot Uᶜ < (n : WithBot ℕ) ∧
      ∀ x ∈ U, ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧
        ∃ g, (univ : Set K).DefinableMap L g ∧ EqOn g f W ∧ Nonempty (OrderJetOn g p W) := by
  letI := convexStructure O L
  let J := convexLanguage L
  let incl : L →ᴸ J := LHom.sumInl
  letI : incl.IsExpansionOn K := convexStructure_expansion O
  intro df thinUnion
  classical
  choose V dV opV thinV jetV using fun i => smooth (branch i) (defs i)
  let D (i : I) := {x | branch i x = f x}
  have defD (i : I) : (univ : Set K).Definable J (D i) := by
    have each (j : Fin m) := Set.DefinableFun.ofPred_eq
      (Set.Definable.map_expansion (defs i j) incl) (df j)
    convert definable_iInter_of_finite each using 1
    ext x
    simp only [D,mem_ofPred_eq,mem_iInter]
    exact funext_iff
  have defInt (i : I) : (univ : Set K).Definable J (interior (D i)) :=
    definable_fiber_interior F.valued (hF.valued O) (fun _ y => y ∈ D i) ((defD i).preimage_comp Sum.inr)
  let W (i : I) := interior (D i) ∩ V i
  let U := ⋃ i, W i
  have dW (i : I) : (univ : Set K).Definable J (W i) := (defInt i).inter ((dV i).map_expansion incl)
  have oW (i : I) : IsOpen (W i) := isOpen_interior.inter (opV i)
  let B (i : I) := (D i \ interior (D i)) ∪ (V i)ᶜ
  have dB (i : I) : (univ : Set K).Definable J (B i) :=
    ((defD i).sdiff (defInt i)).union ((dV i).map_expansion incl).compl
  have tD (i : I) : interior (D i \ interior (D i)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (interior_subset hx).2 (interior_mono sdiff_subset hx)
  have tB (i : I) : interior (B i) = ∅ := by
    let Q (b : Fin 2) := ![D i \ interior (D i), (V i)ᶜ] b
    have dQ (b : Fin 2) : (univ : Set K).Definable J (Q b) := by
      fin_cases b
      · exact (defD i).sdiff (defInt i)
      · exact ((dV i).map_expansion incl).compl
    have tQ (b : Fin 2) : interior (Q b) = ∅ := by fin_cases b; exacts [tD i,thinV i]
    have eq : B i = ⋃ b, Q b := by
      ext x
      simp only [B,mem_union,mem_iUnion]
      exact ⟨fun h => h.elim (fun ht => ⟨0,ht⟩) (fun hf => ⟨1,hf⟩),
        fun ⟨b,h⟩ => by fin_cases b; exacts [Or.inl h,Or.inr h]⟩
    rw [eq]
    exact thinUnion Q dQ tQ
  have thinB : interior (⋃ i, B i) = ∅ := by
    obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin I
    have eq : (⋃ i, B i) = ⋃ j, B (e.symm j) := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i,hi⟩ => ⟨e i,by simpa using hi⟩,fun ⟨j,hj⟩ => ⟨e.symm j,hj⟩⟩
    rw [eq]
    exact thinUnion _ (fun j => dB (e.symm j)) (fun j => tB (e.symm j))
  have sub : Uᶜ ⊆ ⋃ i, B i := by
    intro x hx
    obtain ⟨i,hi⟩ := cover x
    apply mem_iUnion_of_mem i
    by_cases h : x ∈ interior (D i)
    · exact Or.inr (fun hv => hx (mem_iUnion_of_mem i ⟨h,hv⟩))
    · exact Or.inl ⟨hi,h⟩
  have small : projectionDimensionWithBot Uᶜ < (n : WithBot ℕ) := dimensionWithBot_lt_arity_iff.mpr
    (eq_empty_of_subset_empty ((interior_mono sub).trans thinB.subset))
  refine ⟨U,definable_iUnion_of_finite dW,isOpen_iUnion oW,small,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨J⟩ := jetV i
  exact ⟨W i,subset_iUnion W i,oW i,hi,branch i,defs i,
    (fun y hy => show y ∈ D i from interior_subset hy.1),
    ⟨J.congr_on_open (oW i) inter_subset_right (fun _ _ => rfl)⟩⟩

include hF in
/-- Compose the scalar branch theorem with generic ordinary smoothness
in every output coordinate. -/
theorem definable_mixed_order_jets
    (p : ℕ) (f : (Fin n → K) → Fin m → K)
    (smooth : ∀ g : (Fin n → K) → Fin m → K, (univ : Set K).DefinableMap L g →
      ∃ V : Set (Fin n → K), (univ : Set K).Definable L V ∧ IsOpen V ∧
        interior Vᶜ = ∅ ∧ Nonempty (OrderJetOn g p V)) :
    letI := convexStructure O L
    (∀ h : (Fin n → K) → K, (univ : Set K).DefinableFun (convexLanguage L) h →
        ∃ (N : ℕ) (branch : Fin N → (Fin n → K) → K),
          (∀ i, (univ : Set K).DefinableFun L (branch i)) ∧ ∀ x, ∃ i, branch i x = h x) →
    (univ : Set K).DefinableMap (convexLanguage L) f →
    (∀ {k : ℕ} (D : Fin k → Set (Fin n → K)),
      (∀ i, (univ : Set K).Definable (convexLanguage L) (D i)) →
      (∀ i, interior (D i) = ∅) → interior (⋃ i, D i) = ∅) →
    ∃ U : Set (Fin n → K), (univ : Set K).Definable (convexLanguage L) U ∧ IsOpen U ∧
      projectionDimensionWithBot Uᶜ < (n : WithBot ℕ) ∧
      ∀ x ∈ U, ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧
        ∃ g, (univ : Set K).DefinableMap L g ∧ EqOn g f W ∧ Nonempty (OrderJetOn g p W) := by
  letI := convexStructure O L
  intro branches df un
  choose N b db cover using fun j : Fin m => branches (fun a => f a j) (df j)
  let H := (j : Fin m) → Fin (N j)
  let branch (i : H) (x : Fin n → K) (j : Fin m) := b j (i j) x
  have found (x : Fin n → K) : ∃ i, branch i x = f x := by
    choose i hi using fun j => cover j x
    exact ⟨i,funext hi⟩
  exact definable_mixed_order_jets_of_pure_branches O F hF p f branch (fun i j => db j (i j))
    found smooth df (fun _ => un _)

include hF in
/-- For a locally injective mixed square map, generic smoothness and the
ordinary constant-rank theorem give the generic full-rank locus. -/
theorem definable_mixed_regularLocus_dimension [IsTopologicalRing K]
    (p : ℕ) (f : (Fin n → K) → Fin n → K) (A : Set (Fin n → K))
    (inj : LocallyInjectiveOn f A)
    (smooth : ∀ g : (Fin n → K) → Fin n → K, (univ : Set K).DefinableMap L g →
      ∃ V : Set (Fin n → K), (univ : Set K).Definable L V ∧ IsOpen V ∧
        interior Vᶜ = ∅ ∧ Nonempty (OrderJetOn g (p+1) V))
    (fibers : ∀ g : (Fin n → K) → Fin n → K, (univ : Set K).DefinableMap L g →
      ∀ W, IsOpen W → W.Nonempty → ∀ (J : OrderJetOn g (p+1) W) r, r < n →
      (∀ x ∈ W, (J.jacobian x).rank = r) → ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ g x = g y) :
    letI := convexStructure O L
    (∀ h : (Fin n → K) → K, (univ : Set K).DefinableFun (convexLanguage L) h →
        ∃ (N : ℕ) (branch : Fin N → (Fin n → K) → K),
          (∀ i, (univ : Set K).DefinableFun L (branch i)) ∧ ∀ x, ∃ i, branch i x = h x) →
    (univ : Set K).DefinableMap (convexLanguage L) f →
    (∀ {k : ℕ} (D : Fin k → Set (Fin n → K)),
      (∀ i, (univ : Set K).Definable (convexLanguage L) (D i)) →
      (∀ i, interior (D i) = ∅) → interior (⋃ i, D i) = ∅) →
    projectionDimensionWithBot (A \ regularLocus f (p+1)) < (n : WithBot ℕ) ∧
    projectionDimensionWithBot (A \ regularLocus f 0) < (n : WithBot ℕ) := by
  letI := convexStructure O L
  intro branches df un
  obtain ⟨U,_,_,small,jets⟩ := definable_mixed_order_jets O F hF (p+1) f smooth branches df (fun _ => un _)
  have dense (B : Set (Fin n → K)) (op : IsOpen B) (ne : B.Nonempty) (sub : B ⊆ A) :
      ∃ x ∈ B, x ∈ regularLocus f (p+1) ∧ ContinuousAt f x := by
    have meet : (B ∩ U).Nonempty := by
      by_contra no
      have sub : B ⊆ Uᶜ := fun x hx hu => no ⟨x,hx,hu⟩
      have h := interior_maximal sub op
      rw [dimensionWithBot_lt_arity_iff.mp small] at h
      exact ne.ne_empty (eq_empty_of_subset_empty h)
    obtain ⟨a,ha,hu⟩ := meet
    obtain ⟨W,_,opW,mem,g,dg,same,⟨J⟩⟩ := jets a hu
    obtain ⟨D,dOpen,aD,injD⟩ := inj a (sub ha)
    let B₀ := (B ∩ W) ∩ D
    have opB : IsOpen B₀ := (op.inter opW).inter dOpen
    let J₀ := J.congr_on_open opB (inter_subset_left.trans inter_subset_right) (fun _ _ => rfl)
    obtain ⟨C,cs,oc,⟨c,hc⟩,J',rank⟩ :=
      exists_constant_rank_patch opB ⟨a,⟨ha,mem⟩,aD⟩ J₀
    have full : (J'.jacobian c).rank = n := by
      by_contra no
      have le : (J'.jacobian c).rank ≤ n := by simpa using (J'.jacobian c).rank_le_card_width
      obtain ⟨x,hx,y,hy,ne,eq⟩ := fibers g dg C oc ⟨c,hc⟩ J' _ (lt_of_le_of_ne le no)
        (fun z hz => rank z hz c hc)
      exact ne (injD ⟨sub (cs hx).1.1,(cs hx).2⟩ ⟨sub (cs hy).1.1,(cs hy).2⟩
        ((same (cs hx).1.2).symm.trans (eq.trans (same (cs hy).1.2))))
    let Jf := J'.congr_on_open oc Subset.rfl (fun _ hz => same (cs hz).1.2)
    have jac : Jf.jacobian c = J'.jacobian c := by
      ext i j
      simp [Jf,OrderJetOn.congr_on_open,OrderJetOn.jacobian]
    have reg : c ∈ regularLocus f (p+1) := ⟨C,oc,hc,Jf,by simpa [jac] using full⟩
    have cont := (Jf.continuous [] (by simp) _ hc).continuousAt (oc.mem_nhds hc)
    rw [Jf.base] at cont
    exact ⟨c,(cs hc).1.1,reg,cont⟩
  have dim (R : Set (Fin n → K))
      (h : ∀ x, x ∈ regularLocus f (p+1) → ContinuousAt f x → x ∈ R) :
      projectionDimensionWithBot (A \ R) < (n : WithBot ℕ) := by
    apply dimensionWithBot_lt_arity_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro ne
    obtain ⟨x,hx,hr,hc⟩ := dense _ isOpen_interior ne (interior_subset.trans sdiff_subset)
    exact (interior_subset hx).2 (h x hr hc)
  exact ⟨dim _ (fun _ h _ => h),dim _ (fun _ _ h => h)⟩

end GeneralizedEuler.Section3
