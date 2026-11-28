module

public import Section5.TaggedTwoCellCenters
public import Section5.TaggedCenterFiniteness
public import Section5.TerminalSelectedEquivalence
public import Section5.TerminalTagPartitions
public import Section5.TaggedTranslationRefinements

/-! Lemma 5.25 for tagged families of 2-cells of all three types.

Let `A ⊆ VF² × RV^m` be a family whose fibers over the RV tags are 2-cells
in the sense of Definition 5.19. Both orders use standard contractions in the
sense of Definition 5.22, whose foci depend on the RV tags.

In the order contracting the first coordinate first, the first focus is a
fixed-base definable center of the first projection on a product tag and
the inverse of the positioning function on a balanced tag. The second focus
is a center of the second projection. In the other order the first focus is
a center of the second projection on a product tag and the positioning
function on a balanced tag, and the second focus is a center of the first
projection. On the product tags the two terminal families agree after
exchanging the two new labels. On the balanced tags they record the two
paradigms and the leading terms about the two centers, which correspond under
the positioning function. The definable partition of the tags into product
and balanced tags gives exact equality of the graded terminal classes. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4 FirstOrder
  FirstOrder.Language

universe z

/-- Exchange the two new labels of a terminal family with two contracted
coordinates. -/
@[expose] def swapNewLabels (T : Type) : Unit ⊕ (Unit ⊕ T) ≃ Unit ⊕ (Unit ⊕ T) where
  toFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr t) => .inr (.inr t)
  invFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr t) => .inr (.inr t)
  left_inv := by rintro (u | (u | t)) <;> rfl
  right_inv := by rintro (u | (u | t)) <;> rfl

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power)) {k : ℕ}

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The correspondence of leading terms about the two centers induced by the
positioning function is fixed-base definable. -/
theorem TwoCellCenterData.correspondence_definable {A : RetainedFieldFamily 𝓜 S 2 k}
    {G : TwoCellFamily A} (C : TwoCellCenterData G)
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F) :
    SortedDefinableOver 𝓜 S.carrier {w : SortedAssignment Z (RVVariables (A.tags ⊕ Fin 2)) |
      ∃ x, (x,w .rv ∘ Sum.inl) ∈ A.factorProjection 0 ∧
        rv O (G.position x (w .rv ∘ Sum.inl) - C.centerE (w .rv ∘ Sum.inl)) = w .rv (.inr 0) ∧
        rv O (x - C.centerD (w .rv ∘ Sum.inl)) = w .rv (.inr 1)} := by
  let R := RVVariables (A.tags ⊕ Fin 2)
  let W := MixedVariables 4 Empty
  let T := SumVariables R W
  let fD : ∀ s, MixedVariables 1 A.tags s → T s
    | .vf => fun _ => .inr 0
    | .rv => fun i => .inl (.inl i)
  let fP : ∀ s, SumVariables (MixedVariables 1 A.tags) (MixedVariables 1 Empty) s → T s
    | .vf => Sum.elim (fun _ => .inr 0) (fun _ => .inr 1)
    | .rv => Sum.elim (fun i => .inl (.inl i)) Empty.elim
  let fE : ∀ s, SumVariables (RVVariables A.tags) (MixedVariables 1 Empty) s → T s
    | .vf => Sum.elim PEmpty.elim (fun _ => .inr 2)
    | .rv => Sum.elim (fun i => .inl (.inl i)) Empty.elim
  let fC : ∀ s, SumVariables (RVVariables A.tags) (MixedVariables 1 Empty) s → T s
    | .vf => Sum.elim PEmpty.elim (fun _ => .inr 3)
    | .rv => Sum.elim (fun i => .inl (.inl i)) Empty.elim
  let v (j : Fin 4) : SortedTerm L E (WithBase S.carrier T) .vf := .var (.inr (.inr j))
  have dom := (A.factorProjection_mixed_definable 0).pullback_relabel fD
  have pos := G.positionDef
  have ce := C.centerEDef
  have cd := C.centerDDef
  unfold DefinableRelation at pos ce cd
  have l₁ := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := T)
    .rv (.inl (.inr 0)) (rvOfVF (subVF F (v 1) (v 2)))
  have l₂ := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := T)
    .rv (.inl (.inr 1)) (rvOfVF (subVF F (v 0) (v 3)))
  convert definable_project_mixed (dom.inter ((pos.pullback_relabel fP).inter ((ce.pullback_relabel fE).inter
    ((cd.pullback_relabel fC).inter (l₁.inter l₂))))) using 1
  ext w
  have ev (y : SortedAssignment Z W) (i j : Fin 4) :
      (rvOfVF (subVF F (v i) (v j))).realize 𝓜 (fun s => Sum.elim Subtype.val (Sum.elim (w s) (y s))) =
        rv O (y .vf i - y .vf j) := by
    rw [eval_rvOfVF O hO power,eval_subVF O hO power F minusOne hm hF]
    rfl
  let q := w .rv ∘ Sum.inl
  change (∃ x, (x,q) ∈ A.factorProjection 0 ∧ rv O (G.position x q - C.centerE q) = w .rv (.inr 0) ∧
      rv O (x - C.centerD q) = w .rv (.inr 1)) ↔
    ∃ y : SortedAssignment Z W, (y .vf 0,q) ∈ A.factorProjection 0 ∧ G.position (y .vf 0) q = y .vf 1 ∧
      C.centerE q = y .vf 2 ∧ C.centerD q = y .vf 3 ∧
      w .rv (.inr 0) = (rvOfVF (subVF F (v 1) (v 2))).realize 𝓜
        (fun s => Sum.elim Subtype.val (Sum.elim (w s) (y s))) ∧
      w .rv (.inr 1) = (rvOfVF (subVF F (v 0) (v 3))).realize 𝓜
        (fun s => Sum.elim Subtype.val (Sum.elim (w s) (y s)))
  simp only [ev]
  constructor
  · rintro ⟨x,hx,e₁,e₂⟩
    let y : SortedAssignment Z W
      | .vf => ![x,G.position x q,C.centerE q,C.centerD q]
      | .rv => Empty.elim
    exact ⟨y,hx,rfl,rfl,rfl,e₁.symm,e₂.symm⟩
  · rintro ⟨y,hx,p,e,d,h₁,h₂⟩
    refine ⟨y .vf 0,hx,?_,?_⟩
    · rw [h₁,← p,← e]
    · rw [h₂,← d]

/-- Lemma 5.25 for a tagged family of 2-cells, given compatible fixed-base
definable centers of its projections. Both orders consist of two tagged
translation heads. -/
theorem TwoCellCenterData.tagged_translation_orders
    (head : HeadPreparationHypotheses O hO power S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    {A : RetainedFieldFamily 𝓜 S 2 k} {G : TwoCellFamily A} (C : TwoCellCenterData G)
    (zero : S.carrier .rv) (hz : zero.val = 0) :
    ∃ (H₁ : TaggedTranslationHead S A) (H₂ : TaggedTranslationHead S (H₁.toTagged head).target)
      (J₁ : TaggedTranslationHead S (A.permuteVF (Equiv.swap 0 1)))
      (J₂ : TaggedTranslationHead S (J₁.toTagged head).target)
      (a : ℕ) (idx : Fin a ≃ (H₂.toTagged head).target.tags) (idy : Fin a ≃ (J₂.toTagged head).target.tags),
      (H₂.toTagged head).target.terminalGradedClass idx zero hz =
        (J₂.toTagged head).target.terminalGradedClass idy zero hz := by
  classical
  let F := head.fieldTerms
  let minusOne := head.minusOne
  let hm := head.minusOne_realizes
  let hF := head.fieldTerms_realize
  let : Finite A.tags := A.finiteTags
  let fp0 := A.factorProjection 0
  let fp1 := A.factorProjection 1
  let prod := A.productFibers
  have prodMixed : SortedDefinableOver 𝓜 S.carrier
      {a : SortedAssignment Z (MixedVariables 1 A.tags) | a .rv ∈ prod} := by
    let take : (s : TCsort) → RVVariables A.tags s → MixedVariables 1 A.tags s
      | .vf => PEmpty.elim
      | .rv => id
    exact A.productFibers_definable.pullback_relabel take
  let Lx (q : A.tags → RV0 O) (l : RV0 O) : Prop :=
    if q ∈ prod then ∃ x, (x,q) ∈ fp0 ∧ rv O (x - C.centerD q) = l else l = C.opposite q
  let Ly (q : A.tags → RV0 O) (l : RV0 O) : Prop :=
    if q ∈ prod then ∃ y, (y,q) ∈ fp1 ∧ rv O (y - C.centerE q) = l else l = G.paradigm q
  have LxP (q : A.tags → RV0 O) (hq : q ∈ prod) (l : RV0 O) :
      Lx q l ↔ ∃ x, (x,q) ∈ fp0 ∧ rv O (x - C.centerD q) = l := iff_of_eq (ite_eq_left hq)
  have LxN (q : A.tags → RV0 O) (hq : q ∉ prod) (l : RV0 O) : Lx q l ↔ l = C.opposite q :=
    iff_of_eq (ite_eq_right hq)
  have LyP (q : A.tags → RV0 O) (hq : q ∈ prod) (l : RV0 O) :
      Ly q l ↔ ∃ y, (y,q) ∈ fp1 ∧ rv O (y - C.centerE q) = l := iff_of_eq (ite_eq_left hq)
  have LyN (q : A.tags → RV0 O) (hq : q ∉ prod) (l : RV0 O) : Ly q l ↔ l = G.paradigm q :=
    iff_of_eq (ite_eq_right hq)
  -- the order contracting the first coordinate first
  let c₁ (b : Fin 1 → K) (q : A.tags → RV0 O) : K := if q ∈ prod then C.centerD q else C.inverse (b 0) q
  have defC₁ : DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (MixedVariables 1 A.tags))
      (b : fieldAssignment 1 Z) => c₁ (a .vf) (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph prodMixed (fun a => c₁ (a .vf) (a .rv)) (fun a => C.centerD (a .rv))
      (fun a => C.inverse (a .vf 0) (a .rv)) (tag_function_mixed_graph C.centerD id C.centerDDef)
      C.inverseDef (fun a ha => by exact ite_eq_left ha) (fun a ha => by exact ite_eq_right ha)
  have fin₁ := finite_tagged_center_range O hO power S head he small c₁ defC₁
  have stable₁ : ∀ b q x y, rv O (x - c₁ b q) = rv O (y - c₁ b q) →
      ((x,b,q) ∈ A.verticalCarrier ↔ (y,b,q) ∈ A.verticalCarrier) := by
    intro b q x y h
    rw [A.verticalCarrier_pairFiber,A.verticalCarrier_pairFiber]
    by_cases hq : q ∈ prod
    · rw [show c₁ b q = C.centerD q from ite_eq_left hq] at h
      rw [A.pairFiber_iff_product hq,A.pairFiber_iff_product hq]
      exact and_congr_left' (C.centersD q x y h)
    · rw [show c₁ b q = C.inverse (b 0) q from ite_eq_right hq] at h
      rw [C.reverse q hq,C.reverse q hq,h]
  let X₁ := TaggedHeadContractionData.ofTranslation hO power S A F minusOne hm hF c₁ defC₁ fin₁ stable₁
  let H₁ : TaggedTranslationHead S A := ⟨c₁,defC₁,fin₁,stable₁⟩
  have mem₁ (b : Fin 1 → K) (h : Unit ⊕ A.tags → RV0 O) :
      (b,h) ∈ X₁.target.carrier ↔ (b 0,h ∘ Sum.inr) ∈ fp1 ∧ Lx (h ∘ Sum.inr) (h (.inl ())) := by
    rw [TaggedHeadContractionData.ofTranslation_target_mem]
    by_cases hq : h ∘ Sum.inr ∈ prod
    · rw [show c₁ b (h ∘ Sum.inr) = C.centerD (h ∘ Sum.inr) from ite_eq_left hq,LxP _ hq]
      simp only [A.verticalCarrier_pairFiber,A.pairFiber_iff_product hq]
      constructor
      · rintro ⟨x,⟨hx,hy⟩,e⟩
        exact ⟨hy,x,hx,e⟩
      · rintro ⟨hy,x,hx,e⟩
        exact ⟨x,⟨hx,hy⟩,e⟩
    · rw [show c₁ b (h ∘ Sum.inr) = C.inverse (b 0) (h ∘ Sum.inr) from ite_eq_right hq,LxN _ hq]
      simp only [A.verticalCarrier_pairFiber,C.reverse _ hq]
      constructor
      · rintro ⟨x,⟨hy,e₁⟩,e₂⟩
        exact ⟨hy,e₂.symm.trans e₁⟩
      · rintro ⟨hy,e⟩
        obtain ⟨z,hz'⟩ := rv_surjective O (h (.inl ()))
        refine ⟨z + C.inverse (b 0) (h ∘ Sum.inr),⟨hy,?_⟩,?_⟩
        · rw [add_sub_cancel_right,hz',e]
        · rw [add_sub_cancel_right,hz']
  let c₂ (_ : Fin 0 → K) (h : Unit ⊕ A.tags → RV0 O) : K := C.centerE (h ∘ Sum.inr)
  have defC₂ : DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (MixedVariables 0 X₁.target.tags))
      (b : fieldAssignment 1 Z) => c₂ (a .vf) (a .rv) = b .vf 0) :=
    tag_function_mixed_graph C.centerE (Sum.inr : A.tags → Unit ⊕ A.tags) C.centerEDef
  let : Finite X₁.target.tags := X₁.target.finiteTags
  have fin₂ := finite_tagged_center_range O hO power S head he small (I := X₁.target.tags) c₂ defC₂
  have stable₂ : ∀ b h x y, rv O (x - c₂ b h) = rv O (y - c₂ b h) →
      ((x,b,h) ∈ X₁.target.verticalCarrier ↔ (y,b,h) ∈ X₁.target.verticalCarrier) := by
    intro b h x y e
    change (Fin.cons x b,h) ∈ X₁.target.carrier ↔ (Fin.cons y b,h) ∈ X₁.target.carrier
    rw [mem₁,mem₁]
    exact and_congr_left' (C.centersE _ x y e)
  let X₂ := TaggedHeadContractionData.ofTranslation hO power S X₁.target F minusOne hm hF c₂ defC₂ fin₂ stable₂
  let H₂ : TaggedTranslationHead S (H₁.toTagged head).target := ⟨c₂,defC₂,fin₂,stable₂⟩
  have memX (h : Unit ⊕ (Unit ⊕ A.tags) → RV0 O) :
      (Fin.elim0,h) ∈ X₂.target.carrier ↔
        (∃ y, (y,h ∘ Sum.inr ∘ Sum.inr) ∈ fp1 ∧
          rv O (y - C.centerE (h ∘ Sum.inr ∘ Sum.inr)) = h (.inl ())) ∧
          Lx (h ∘ Sum.inr ∘ Sum.inr) (h (.inr (.inl ()))) := by
    refine (TaggedHeadContractionData.ofTranslation_target_mem hO power S X₁.target F minusOne hm hF
      c₂ defC₂ fin₂ stable₂ Fin.elim0 h).trans ?_
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨m,l⟩ := (mem₁ (Fin.cons y Fin.elim0) (h ∘ Sum.inr)).1 hy
      exact ⟨⟨y,m,e⟩,l⟩
    · rintro ⟨⟨y,m,e⟩,l⟩
      exact ⟨y,(mem₁ (Fin.cons y Fin.elim0) (h ∘ Sum.inr)).2 ⟨m,l⟩,e⟩
  -- the order contracting the second coordinate first
  let c₃ (b : Fin 1 → K) (q : A.tags → RV0 O) : K := if q ∈ prod then C.centerE q else G.position (b 0) q
  have defC₃ : DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (MixedVariables 1 A.tags))
      (b : fieldAssignment 1 Z) => c₃ (a .vf) (a .rv) = b .vf 0) :=
    DefinableRelation.cases_graph prodMixed (fun a => c₃ (a .vf) (a .rv)) (fun a => C.centerE (a .rv))
      (fun a => G.position (a .vf 0) (a .rv)) (tag_function_mixed_graph C.centerE id C.centerEDef)
      G.positionDef (fun a ha => by exact ite_eq_left ha) (fun a ha => by exact ite_eq_right ha)
  have fin₃ := finite_tagged_center_range O hO power S head he small c₃ defC₃
  have stable₃ : ∀ b q x y, rv O (x - c₃ b q) = rv O (y - c₃ b q) →
      ((x,b,q) ∈ (A.permuteVF (Equiv.swap 0 1)).verticalCarrier ↔
        (y,b,q) ∈ (A.permuteVF (Equiv.swap 0 1)).verticalCarrier) := by
    intro b q x y h
    rw [A.swapped_verticalCarrier_pairFiber,A.swapped_verticalCarrier_pairFiber]
    by_cases hq : q ∈ prod
    · rw [show c₃ b q = C.centerE q from ite_eq_left hq] at h
      rw [A.pairFiber_iff_product hq,A.pairFiber_iff_product hq]
      exact and_congr_right' (C.centersE q x y h)
    · rw [show c₃ b q = G.position (b 0) q from ite_eq_right hq] at h
      rw [G.shapes q]
      change (b 0 ∈ A.firstDomain q ∧ rv O (x - G.position (b 0) q) = G.paradigm q) ↔
        (b 0 ∈ A.firstDomain q ∧ rv O (y - G.position (b 0) q) = G.paradigm q)
      rw [h]
  let Y₁ := TaggedHeadContractionData.ofTranslation hO power S (A.permuteVF (Equiv.swap 0 1)) F minusOne hm hF
    c₃ defC₃ fin₃ stable₃
  let J₁ : TaggedTranslationHead S (A.permuteVF (Equiv.swap 0 1)) := ⟨c₃,defC₃,fin₃,stable₃⟩
  have mem₃ (b : Fin 1 → K) (h : Unit ⊕ A.tags → RV0 O) :
      (b,h) ∈ Y₁.target.carrier ↔ (b 0,h ∘ Sum.inr) ∈ fp0 ∧ Ly (h ∘ Sum.inr) (h (.inl ())) := by
    refine (TaggedHeadContractionData.ofTranslation_target_mem hO power S (A.permuteVF (Equiv.swap 0 1)) F
      minusOne hm hF c₃ defC₃ fin₃ stable₃ b h).trans ?_
    change (∃ x, (x,b,h ∘ (Sum.inr : A.tags → Unit ⊕ A.tags)) ∈ (A.permuteVF (Equiv.swap 0 1)).verticalCarrier ∧
      rv O (x - c₃ b (h ∘ (Sum.inr : A.tags → Unit ⊕ A.tags))) = h (.inl ())) ↔ _
    by_cases hq : h ∘ Sum.inr ∈ prod
    · rw [show c₃ b (h ∘ Sum.inr) = C.centerE (h ∘ Sum.inr) from ite_eq_left hq,LyP _ hq]
      simp only [A.swapped_verticalCarrier_pairFiber,A.pairFiber_iff_product hq]
      constructor
      · rintro ⟨y,⟨hx,hy⟩,e⟩
        exact ⟨hx,y,hy,e⟩
      · rintro ⟨hx,y,hy,e⟩
        exact ⟨y,⟨hx,hy⟩,e⟩
    · rw [show c₃ b (h ∘ Sum.inr) = G.position (b 0) (h ∘ Sum.inr) from ite_eq_right hq,LyN _ hq]
      simp only [A.swapped_verticalCarrier_pairFiber,G.shapes]
      change (∃ y, (b 0 ∈ A.firstDomain (h ∘ Sum.inr) ∧
          rv O (y - G.position (b 0) (h ∘ Sum.inr)) = G.paradigm (h ∘ Sum.inr)) ∧
          rv O (y - G.position (b 0) (h ∘ Sum.inr)) = h (.inl ())) ↔
        b 0 ∈ A.firstDomain (h ∘ Sum.inr) ∧ h (.inl ()) = G.paradigm (h ∘ Sum.inr)
      constructor
      · rintro ⟨y,⟨hx,e₁⟩,e₂⟩
        exact ⟨hx,e₂.symm.trans e₁⟩
      · rintro ⟨hx,e⟩
        obtain ⟨z,hz'⟩ := rv_surjective O (h (.inl ()))
        refine ⟨z + G.position (b 0) (h ∘ Sum.inr),⟨hx,?_⟩,?_⟩
        · rw [add_sub_cancel_right,hz',e]
        · rw [add_sub_cancel_right,hz']
  let c₄ (_ : Fin 0 → K) (h : Unit ⊕ A.tags → RV0 O) : K := C.centerD (h ∘ Sum.inr)
  have defC₄ : DefinableRelation 𝓜 S.carrier (fun (a : SortedAssignment Z (MixedVariables 0 Y₁.target.tags))
      (b : fieldAssignment 1 Z) => c₄ (a .vf) (a .rv) = b .vf 0) :=
    tag_function_mixed_graph C.centerD (Sum.inr : A.tags → Unit ⊕ A.tags) C.centerDDef
  let : Finite Y₁.target.tags := Y₁.target.finiteTags
  have fin₄ := finite_tagged_center_range O hO power S head he small (I := Y₁.target.tags) c₄ defC₄
  have stable₄ : ∀ b h x y, rv O (x - c₄ b h) = rv O (y - c₄ b h) →
      ((x,b,h) ∈ Y₁.target.verticalCarrier ↔ (y,b,h) ∈ Y₁.target.verticalCarrier) := by
    intro b h x y e
    change (Fin.cons x b,h) ∈ Y₁.target.carrier ↔ (Fin.cons y b,h) ∈ Y₁.target.carrier
    rw [mem₃,mem₃]
    exact and_congr_left' (C.centersD _ x y e)
  let Y₂ := TaggedHeadContractionData.ofTranslation hO power S Y₁.target F minusOne hm hF c₄ defC₄ fin₄ stable₄
  let J₂ : TaggedTranslationHead S (J₁.toTagged head).target := ⟨c₄,defC₄,fin₄,stable₄⟩
  have memY (h : Unit ⊕ (Unit ⊕ A.tags) → RV0 O) :
      (Fin.elim0,h) ∈ Y₂.target.carrier ↔
        (∃ x, (x,h ∘ Sum.inr ∘ Sum.inr) ∈ fp0 ∧
          rv O (x - C.centerD (h ∘ Sum.inr ∘ Sum.inr)) = h (.inl ())) ∧
          Ly (h ∘ Sum.inr ∘ Sum.inr) (h (.inr (.inl ()))) := by
    refine (TaggedHeadContractionData.ofTranslation_target_mem hO power S Y₁.target F minusOne hm hF
      c₄ defC₄ fin₄ stable₄ Fin.elim0 h).trans ?_
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨m,l⟩ := (mem₃ (Fin.cons x Fin.elim0) (h ∘ Sum.inr)).1 hx
      exact ⟨⟨x,m,e⟩,l⟩
    · rintro ⟨⟨x,m,e⟩,l⟩
      exact ⟨x,(mem₃ (Fin.cons x Fin.elim0) (h ∘ Sum.inr)).2 ⟨m,l⟩,e⟩
  -- comparison of the terminal classes
  let T := Unit ⊕ (Unit ⊕ A.tags)
  let idx : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨H₁,H₂,J₁,J₂,_,idx,idx,?_⟩
  show X₂.target.terminalGradedClass idx zero hz = Y₂.target.terminalGradedClass idx zero hz
  let Dp : Set (T → RV0 O) := {h | h ∘ Sum.inr ∘ Sum.inr ∈ prod}
  let Dn : Set (T → RV0 O) := {h | h ∘ Sum.inr ∘ Sum.inr ∈ prodᶜ}
  have defDp : isRVSet 𝓜 S Dp := isRVSet_precomp (Sum.inr ∘ Sum.inr) A.productFibers_definable
  have defDn : isRVSet 𝓜 S Dn := isRVSet_precomp (Sum.inr ∘ Sum.inr) A.productFibers_definable.compl
  let D : Bool → Set (T → RV0 O)
    | true => Dp
    | false => Dn
  have defD : ∀ i, isRVSet 𝓜 S (D i) := by
    intro i
    cases i
    exacts [defDn,defDp]
  have disj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact Set.disjoint_left.2 (fun _ a b => a b)
    · exact Set.disjoint_left.2 (fun _ a b => b a)
    · exact (ne rfl).elim
  have cover (h : T → RV0 O) : ∃ i, h ∈ D i := by
    by_cases hq : h ∘ Sum.inr ∘ Sum.inr ∈ prod
    exacts [⟨true,hq⟩,⟨false,hq⟩]
  rw [X₂.target.terminalGradedClass_tag_partition idx zero hz D defD disj (fun h _ => cover h),
    Y₂.target.terminalGradedClass_tag_partition idx zero hz D defD disj (fun h _ => cover h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases i
  · -- the balanced tags
    let old (s : Fin (Nat.card T) → RV0 O) : A.tags → RV0 O := s ∘ idx.symm ∘ Sum.inr ∘ Sum.inr
    let slotNew (s : Fin (Nat.card T) → RV0 O) : RV0 O := s (idx.symm (.inl ()))
    let slotPar (s : Fin (Nat.card T) → RV0 O) : RV0 O := s (idx.symm (.inr (.inl ())))
    let Corr (q : A.tags → RV0 O) (l l' : RV0 O) : Prop :=
      ∃ x, (x,q) ∈ fp0 ∧ rv O (G.position x q - C.centerE q) = l ∧ rv O (x - C.centerD q) = l'
    let XL := (X₂.target.restrictTags Dn defDn).terminalLabels idx
    let YL := (Y₂.target.restrictTags Dn defDn).terminalLabels idx
    have labX (s : Fin (Nat.card T) → RV0 O) : s ∈ XL ↔ old s ∉ prod ∧
        (∃ y, (y,old s) ∈ fp1 ∧ rv O (y - C.centerE (old s)) = slotNew s) ∧ slotPar s = C.opposite (old s) := by
      change ((Fin.elim0,s ∘ idx.symm) ∈ X₂.target.carrier ∧ old s ∉ prod) ↔ _
      rw [memX]
      constructor
      · rintro ⟨⟨hy,hl⟩,hq⟩
        exact ⟨hq,hy,(LxN _ hq _).1 hl⟩
      · rintro ⟨hq,hy,hl⟩
        exact ⟨⟨hy,(LxN _ hq _).2 hl⟩,hq⟩
    have labY (s : Fin (Nat.card T) → RV0 O) : s ∈ YL ↔ old s ∉ prod ∧
        (∃ x, (x,old s) ∈ fp0 ∧ rv O (x - C.centerD (old s)) = slotNew s) ∧ slotPar s = G.paradigm (old s) := by
      change ((Fin.elim0,s ∘ idx.symm) ∈ Y₂.target.carrier ∧ old s ∉ prod) ↔ _
      rw [memY]
      constructor
      · rintro ⟨⟨hx,hl⟩,hq⟩
        exact ⟨hq,hx,(LyN _ hq _).1 hl⟩
      · rintro ⟨hq,hx,hl⟩
        exact ⟨⟨hx,(LyN _ hq _).2 hl⟩,hq⟩
    have extT (s s' : Fin (Nat.card T) → RV0 O) (h₁ : slotNew s = slotNew s') (h₂ : slotPar s = slotPar s')
        (h₃ : old s = old s') : s = s' := by
      funext j
      rw [← idx.symm_apply_apply j]
      generalize idx j = w
      rcases w with ⟨⟩ | ⟨⟩ | i
      · exact h₁
      · exact h₂
      · exact congrFun h₃ i
    let build (n p : RV0 O) (q : A.tags → RV0 O) : Fin (Nat.card T) → RV0 O :=
      Sum.elim (fun _ => n) (Sum.elim (fun _ => p) q) ∘ idx
    have buildOld (n p : RV0 O) (q : A.tags → RV0 O) : old (build n p q) = q := by
      funext i
      change Sum.elim (fun _ => n) (Sum.elim (fun _ => p) q) (idx (idx.symm (.inr (.inr i)))) = q i
      rw [idx.apply_symm_apply]
      rfl
    have buildNew (n p : RV0 O) (q : A.tags → RV0 O) : slotNew (build n p q) = n := by
      change Sum.elim (fun _ => n) (Sum.elim (fun _ => p) q) (idx (idx.symm (.inl ()))) = n
      rw [idx.apply_symm_apply]
      rfl
    have buildPar (n p : RV0 O) (q : A.tags → RV0 O) : slotPar (build n p q) = p := by
      change Sum.elim (fun _ => n) (Sum.elim (fun _ => p) q) (idx (idx.symm (.inr (.inl ())))) = p
      rw [idx.apply_symm_apply]
      rfl
    let R (s s' : Fin (Nat.card T) → RV0 O) : Prop :=
      s ∈ XL ∧ s' ∈ YL ∧ old s = old s' ∧ Corr (old s) (slotNew s) (slotNew s')
    have defR : SortedDefinableOver 𝓜 S.carrier
        {w : SortedAssignment Z (RVVariables (Fin (Nat.card T) ⊕ Fin (Nat.card T))) |
          R (w .rv ∘ Sum.inl) (w .rv ∘ Sum.inr)} := by
      let ρ₁ : ∀ s, RVVariables (Fin (Nat.card T)) s → RVVariables (Fin (Nat.card T) ⊕ Fin (Nat.card T)) s
        | .vf => id
        | .rv => Sum.inl
      let ρ₂ : ∀ s, RVVariables (Fin (Nat.card T)) s → RVVariables (Fin (Nat.card T) ⊕ Fin (Nat.card T)) s
        | .vf => id
        | .rv => Sum.inr
      let ρ₄ : ∀ s, RVVariables (A.tags ⊕ Fin 2) s → RVVariables (Fin (Nat.card T) ⊕ Fin (Nat.card T)) s
        | .vf => id
        | .rv => Sum.elim (fun i => Sum.inl (idx.symm (.inr (.inr i))))
            (Fin.cases (Sum.inl (idx.symm (.inl ()))) (fun _ => Sum.inr (idx.symm (.inl ()))))
      let N := Nat.card T
      have s₁ : SortedDefinableOver 𝓜 S.carrier
          {w : SortedAssignment Z (RVVariables (Fin N ⊕ Fin N)) | w .rv ∘ Sum.inl ∈ XL} :=
        ((X₂.target.restrictTags Dn defDn).terminalLabels_definable idx).pullback_relabel ρ₁
      have s₂ : SortedDefinableOver 𝓜 S.carrier
          {w : SortedAssignment Z (RVVariables (Fin N ⊕ Fin N)) | w .rv ∘ Sum.inr ∈ YL} :=
        ((Y₂.target.restrictTags Dn defDn).terminalLabels_definable idx).pullback_relabel ρ₂
      have s₃ : SortedDefinableOver 𝓜 S.carrier
          {w : SortedAssignment Z (RVVariables (Fin N ⊕ Fin N)) | ∀ i : A.tags,
            w .rv (Sum.inl (idx.symm (.inr (.inr i)))) = w .rv (Sum.inr (idx.symm (.inr (.inr i))))} := by
        have h := SortedDefinableOver.iInter (fun i : A.tags =>
          SortedDefinableOver.coordinate_eq (M := 𝓜) (A := S.carrier)
            (Var := RVVariables (Fin N ⊕ Fin N)) .rv
            (Sum.inl (idx.symm (.inr (.inr i)))) (Sum.inr (idx.symm (.inr (.inr i)))))
        convert h using 1
        ext w
        exact ⟨fun h => Set.mem_iInter.2 h,fun h => Set.mem_iInter.1 h⟩
      have s₄ : SortedDefinableOver 𝓜 S.carrier
          {w : SortedAssignment Z (RVVariables (Fin N ⊕ Fin N)) |
            Corr (old (w .rv ∘ Sum.inl)) (slotNew (w .rv ∘ Sum.inl)) (slotNew (w .rv ∘ Sum.inr))} :=
        (C.correspondence_definable S F minusOne hm hF).pullback_relabel ρ₄
      convert s₁.inter (s₂.inter (s₃.inter s₄)) using 1
      ext w
      constructor
      · rintro ⟨a,b,c,d⟩
        exact ⟨a,b,fun i => congrFun c i,d⟩
      · rintro ⟨a,b,c,d⟩
        exact ⟨a,b,funext c,d⟩
    show (X₂.target.restrictTags Dn defDn).terminalGradedClass idx zero hz =
      (Y₂.target.restrictTags Dn defDn).terminalGradedClass idx zero hz
    refine RetainedFieldFamily.terminalGradedClass_of_label_relation (X₂.target.restrictTags Dn defDn)
      (Y₂.target.restrictTags Dn defDn) idx idx R defR
      (fun _ _ h => h.1) (fun _ _ h => h.2.1) ?_ ?_ ?_ ?_ (Equiv.refl _) zero hz ?_
    · -- every balanced terminal point of the first order has a partner
      intro s hs
      obtain ⟨hq,⟨y,hy,ey⟩,ep⟩ := (labX s).1 hs
      obtain ⟨hx,fx⟩ := C.onto _ hq y hy
      let x := C.inverse y (old s)
      refine ⟨build (rv O (x - C.centerD (old s))) (G.paradigm (old s)) (old s),hs,?_,(buildOld _ _ _).symm,?_⟩
      · rw [labY,buildOld,buildNew,buildPar]
        exact ⟨hq,⟨x,hx,rfl⟩,rfl⟩
      · rw [buildNew]
        exact ⟨x,hx,by rw [fx,ey],rfl⟩
    · intro s' hs'
      obtain ⟨hq,⟨x,hx,ex⟩,ep⟩ := (labY s').1 hs'
      have hy := C.maps _ hq x hx
      refine ⟨build (rv O (G.position x (old s') - C.centerE (old s'))) (C.opposite (old s')) (old s'),?_,hs',
        buildOld _ _ _,?_⟩
      · rw [labX,buildOld,buildNew,buildPar]
        exact ⟨hq,⟨_,hy,rfl⟩,rfl⟩
      · rw [buildOld,buildNew]
        exact ⟨x,hx,rfl,ex⟩
    · rintro s s₁ s₂ ⟨hs,h₁,o₁,x₁,hx₁,e₁,f₁⟩ ⟨_,h₂,o₂,x₂,hx₂,e₂,f₂⟩
      have hq := ((labX s).1 hs).1
      refine extT _ _ ?_ ?_ (o₁.symm.trans o₂)
      · rw [← f₁,← f₂]
        exact (C.compatible _ hq x₁ x₂ hx₁ hx₂).1 (e₁.trans e₂.symm)
      · rw [((labY s₁).1 h₁).2.2,((labY s₂).1 h₂).2.2,← o₁,← o₂]
    · rintro s₁ s₂ s' ⟨h₁,hs,o₁,x₁,hx₁,e₁,f₁⟩ ⟨h₂,_,o₂,x₂,hx₂,e₂,f₂⟩
      have hq := ((labX s₁).1 h₁).1
      have eq : old s₁ = old s₂ := o₁.trans o₂.symm
      rw [← eq] at hx₂ e₂ f₂
      refine extT _ _ ?_ ?_ eq
      · rw [← e₁,← e₂]
        exact (C.compatible _ hq x₁ x₂ hx₁ hx₂).2 (f₁.trans f₂.symm)
      · rw [((labX s₁).1 h₁).2.2,((labX s₂).1 h₂).2.2,eq]
    · rintro s s' ⟨hs,hs',o,x,hx,e,f⟩ i
      have hq := ((labX s).1 hs).1
      change s (idx.symm (X₂.target.select i)) ≠ zero.val ↔ s' (idx.symm (Y₂.target.select i)) ≠ zero.val
      rw [hz]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [X₂.target_select_last,Y₂.target_select_last]
        change slotNew s ≠ 0 ↔ slotNew s' ≠ 0
        rw [← e,← f]
        exact not_congr (C.compatibleZero _ hq x hx)
      · rw [X₂.target_select_castSucc,Y₂.target_select_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [X₁.target_select_last,Y₁.target_select_last]
          change slotPar s ≠ 0 ↔ slotPar s' ≠ 0
          rw [((labX s).1 hs).2.2,((labY s').1 hs').2.2,← o]
          exact not_congr (C.opposite_zero _)
        · rw [X₁.target_select_castSucc,Y₁.target_select_castSucc]
          change old s (A.select j) ≠ 0 ↔ old s' (A.select j) ≠ 0
          rw [o]
  · -- the product tags
    let e : X₂.target.tags ≃ Y₂.target.tags := swapNewLabels A.tags
    let order := Equiv.swap (Fin.castSucc (Fin.last k)) (Fin.last (k+1))
    show (X₂.target.restrictTags Dp defDp).terminalGradedClass idx zero hz =
      (Y₂.target.restrictTags Dp defDp).terminalGradedClass idx zero hz
    refine RetainedFieldFamily.terminalGradedClass_selected_equiv (X₂.target.restrictTags Dp defDp)
      (Y₂.target.restrictTags Dp defDp) e idx idx order ?_ ?_ zero hz
    · intro h
      change ((Fin.elim0,h) ∈ X₂.target.carrier ∧ h ∘ Sum.inr ∘ Sum.inr ∈ prod) ↔
        ((Fin.elim0,h ∘ e.symm) ∈ Y₂.target.carrier ∧ h ∘ Sum.inr ∘ Sum.inr ∈ prod)
      constructor
      · rintro ⟨hm,hq⟩
        obtain ⟨hy,hl⟩ := (memX h).1 hm
        exact ⟨(memY (h ∘ e.symm)).2 ⟨(LxP _ hq _).1 hl,(LyP _ hq _).2 hy⟩,hq⟩
      · rintro ⟨hm,hq⟩
        obtain ⟨hx,hl⟩ := (memY (h ∘ e.symm)).1 hm
        exact ⟨(memX h).2 ⟨(LyP _ hq _).1 hl,(LxP _ hq _).2 hx⟩,hq⟩
    · intro i
      change e (X₂.target.select i) = Y₂.target.select (order i)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have o : order (Fin.last (k+1)) = Fin.castSucc (Fin.last k) := Equiv.swap_apply_right _ _
        rw [o,X₂.target_select_last,Y₂.target_select_castSucc,Y₁.target_select_last]
        rfl
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · have o : order (Fin.castSucc (Fin.last k)) = Fin.last (k+1) := Equiv.swap_apply_left _ _
          rw [o,X₂.target_select_castSucc,Y₂.target_select_last,X₁.target_select_last]
          rfl
        · have avoid₁ : Fin.castSucc (Fin.castSucc j) ≠ Fin.castSucc (Fin.last k) := fun h =>
            Fin.castSucc_ne_last j (Fin.castSucc_injective _ h)
          have avoid₂ : Fin.castSucc (Fin.castSucc j) ≠ Fin.last (k+1) := Fin.castSucc_ne_last _
          have o : order (Fin.castSucc (Fin.castSucc j)) = Fin.castSucc (Fin.castSucc j) :=
            Equiv.swap_apply_of_ne_of_ne avoid₁ avoid₂
          rw [o,X₂.target_select_castSucc,Y₂.target_select_castSucc,X₁.target_select_castSucc,
            Y₁.target_select_castSucc]
          rfl

/-- Lemma 5.25 for an arbitrary tagged family of 2-cells in the sense of
Definition 5.19, with fibers of all three types. There are standard
contractions in the sense of Definition 5.22 in both orders whose graded
terminal classes are equal. The foci depend on the RV tags: the positioning
function, its inverse, and fixed-base definable centers of the two
projections. -/
theorem tagged_two_cell_contraction_orders
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (A : RetainedFieldFamily 𝓜 S 2 k) (G : TwoCellFamily A)
    (zero : S.carrier .rv) (hz : zero.val = 0) :
    ∃ (U V : RetainedFieldFamily 𝓜 S 0 (k+2)) (a b : ℕ) (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
      TaggedHeadContractionRun A U ∧ TaggedHeadContractionRun (A.permuteVF (Equiv.swap 0 1)) V ∧
        U.terminalGradedClass idx zero hz = V.terminalGradedClass idy zero hz := by
  have neg : head.minusOne.realize (Empty.elim : Empty → K) ∈ vfReductOfSortedSubstructure O hO power S :=
    Term.realize_mem _ _ (fun i => i.elim)
  obtain ⟨C⟩ := G.exists_centerData S head chart he small ⟨_,neg⟩
  obtain ⟨H₁,H₂,J₁,J₂,a,idx,idy,eq⟩ := C.tagged_translation_orders S head he small zero hz
  exact ⟨_,_,a,a,idx,idy,.next (H₁.toTagged head) (.next (H₂.toTagged head) (.done _)),
    .next (J₁.toTagged head) (.next (J₂.toTagged head) (.done _)),eq⟩

/-- The standard contractions of the tagged form of Lemma 5.25 are related
to the comparison of ordinary contraction runs used for the main theorem:
their graded terminal classes are equal to each other, and each agrees with
the terminal class of every ordinary run in the same order up to the
common-blowup congruence. -/
theorem tagged_two_cell_contraction_orders_commonBlowup
    (neg : rv O (-1) ∈ S.carrier .rv) (hyp : FieldwiseContractionHypotheses S)
    (head : HeadPreparationHypotheses O hO power S) (chart : PositioningChartHypotheses S)
    {eps : K} (he : eps ≠ 0) (small : O.valuation eps < 1)
    (zeroVF : S.carrier .vf) (hzVF : zeroVF.val = 0)
    (A : RetainedFieldFamily 𝓜 S 2 k) (G : TwoCellFamily A) :
    ∃ (U V : RetainedFieldFamily 𝓜 S 0 (k+2)) (a b : ℕ) (idx : Fin a ≃ U.tags) (idy : Fin b ≃ V.tags),
      TaggedHeadContractionRun A U ∧ TaggedHeadContractionRun (A.permuteVF (Equiv.swap 0 1)) V ∧
      U.terminalGradedClass idx (baseRVZero S) rfl = V.terminalGradedClass idy (baseRVZero S) rfl ∧
      (∀ (W : RetainedFieldFamily 𝓜 S 0 (k+2)), HeadContractionRun A W →
        ∀ (c : ℕ) (iw : Fin c ≃ W.tags), terminalCommonBlowup S neg W U iw idx) ∧
      (∀ (W : RetainedFieldFamily 𝓜 S 0 (k+2)), HeadContractionRun (A.permuteVF (Equiv.swap 0 1)) W →
        ∀ (c : ℕ) (iw : Fin c ≃ W.tags), terminalCommonBlowup S neg W V iw idy) := by
  obtain ⟨C⟩ := G.exists_centerData S head chart he small zeroVF
  obtain ⟨H₁,H₂,J₁,J₂,a,idx,idy,eq⟩ := C.tagged_translation_orders S head he small (baseRVZero S) rfl
  refine ⟨_,_,a,a,idx,idy,.next (H₁.toTagged head) (.next (H₂.toTagged head) (.done _)),
    .next (J₁.toTagged head) (.next (J₂.toTagged head) (.done _)),eq,?_,?_⟩
  · intro W w c iw
    exact H₁.refinement_commonBlowup S neg hyp head zeroVF hzVF H₂ w iw idx
  · intro W w c iw
    exact J₁.refinement_commonBlowup S neg hyp head zeroVF hzVF J₂ w iw idy

end GeneralizedEuler.Section5
