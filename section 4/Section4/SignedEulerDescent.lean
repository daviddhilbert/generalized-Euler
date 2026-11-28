module

public import Section4.SignedValueGeneration
public import Section4.ValueDescent
import all Section4.SignedValueGeneration
import all Section4.ValueScissors

/-! An Euler measure on unsigned values gives an Euler measure on
signed values by summing the sign strata. A signed isomorphism is cut
by both sign tuples before applying the unsigned measure. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4.ValueObject

open FirstOrder Set

variable {Z : Type} [Fintype Z] {V : Type*} {J H : Language} [J.Structure V] [H.Structure (Z × V)]
  {G : Set V} {A : Set (Z × V)} (interpret : SignedInterpretation (J := J) (H := H) G A)
  {R : Type*} [CommSemiring R] (μ : PieceMeasure J G R)

private def signWeight {k} (D : Set (Fin k → Z × V)) (h : A.Definable H D) : R :=
  ∑ b : Fin k → Z, μ.weight (signInsert b ⁻¹' D) ((interpret D).mp h b)

private theorem weight_congr {k} {D C : Set (Fin k → V)}
    (hd : G.Definable J D) (hc : G.Definable J C) (eq : D = C) : μ.weight D hd = μ.weight C hc := by
  subst C
  rfl

private theorem signWeight_iso {k} (D C : Set (Fin k → Z × V))
    (hd : A.Definable H D) (hc : A.Definable H C) (e : D ≃ C)
    (graph : A.Definable H {w : Fin k ⊕ Fin k → Z × V |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}) :
    signWeight interpret μ D hd = signWeight interpret μ C hc := by
  classical
  let I := Fin k → Z
  let T (b c : I) : Set (Fin k ⊕ Fin k → V) :=
    signInsert (Sum.elim b c) ⁻¹' {w | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}
  have dT (b c : I) : G.Definable J (T b c) := (interpret _).mp graph _
  let P (b c : I) : Set (Fin k → V) := {x | ∃ y : Fin k → V, Sum.elim x y ∈ T b c}
  let Q (b c : I) : Set (Fin k → V) := {y | ∃ x : Fin k → V, Sum.elim x y ∈ T b c}
  have dP (b c : I) : G.Definable J (P b c) := (dT b c).exists_of_finite
  have dQ (b c : I) : G.Definable J (Q b c) := by
    convert ((dT b c).preimage_comp (Sum.swap : Fin k ⊕ Fin k → Fin k ⊕ Fin k)).exists_of_finite using 1
    ext y
    have swap (x : Fin k → V) : Sum.elim y x ∘ (Sum.swap : Fin k ⊕ Fin k → _) = Sum.elim x y := by
      funext i
      cases i <;> rfl
    exact exists_congr fun x => by change _ ↔ Sum.elim y x ∘ Sum.swap ∈ T b c; rw [swap]
  have law (b c : I) (x y : Fin k → V) : Sum.elim x y ∈ T b c ↔
      ∃ p : D, p.val = signInsert b x ∧ (e p).val = signInsert c y := Iff.rfl
  have coverP (b : I) : (⋃ c : I, P b c) = signInsert b ⁻¹' D := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨c, y, hy⟩
      obtain ⟨p, hp, _⟩ := (law b c x y).mp hy
      change signInsert b x ∈ D
      exact hp ▸ p.property
    · intro h
      let p : D := ⟨signInsert b x,h⟩
      exact ⟨Prod.fst ∘ (e p).val, Prod.snd ∘ (e p).val, (law _ _ _ _).mpr ⟨p,rfl,rfl⟩⟩
  have coverQ (c : I) : (⋃ b : I, Q b c) = signInsert c ⁻¹' C := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨b, x, hx⟩
      obtain ⟨p, _, hp⟩ := (law b c x y).mp hx
      change signInsert c y ∈ C
      exact hp ▸ (e p).property
    · intro h
      let q : C := ⟨signInsert c y,h⟩
      let p := e.symm q
      exact ⟨Prod.fst ∘ p.val, Prod.snd ∘ p.val,
        (law _ _ _ _).mpr ⟨p,rfl,congrArg Subtype.val (e.apply_symm_apply q)⟩⟩
  have disP (b : I) : Pairwise fun c c' => Disjoint (P b c) (P b c') := by
    intro c c' h
    apply Set.disjoint_left.mpr
    rintro x ⟨y, hy⟩ ⟨y', hy'⟩
    obtain ⟨p,hp,hq⟩ := (law b c x y).mp hy
    obtain ⟨p',hp',hq'⟩ := (law b c' x y').mp hy'
    have eq : p = p' := Subtype.ext (hp.trans hp'.symm)
    subst p'
    exact h (funext fun i => congrArg Prod.fst (congrFun (hq.symm.trans hq') i))
  have disQ (c : I) : Pairwise fun b b' => Disjoint (Q b c) (Q b' c) := by
    intro b b' h
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx⟩ ⟨x',hx'⟩
    obtain ⟨p,hp,hq⟩ := (law b c x y).mp hx
    obtain ⟨p',hp',hq'⟩ := (law b' c x' y).mp hx'
    have eq : p = p' := e.injective (Subtype.ext (hq.trans hq'.symm))
    subst p'
    exact h (funext fun i => congrArg Prod.fst (congrFun (hp.symm.trans hp') i))
  have matchWeight (b c : I) : μ.weight (P b c) (dP b c) = μ.weight (Q b c) (dQ b c) := by
    have uniqueR (x : Fin k → V) {y z : Fin k → V}
        (hy : Sum.elim x y ∈ T b c) (hz : Sum.elim x z ∈ T b c) : y = z := by
      obtain ⟨p,hp,hq⟩ := (law b c x y).mp hy
      obtain ⟨p',hp',hq'⟩ := (law b c x z).mp hz
      have eq : p = p' := Subtype.ext (hp.trans hp'.symm)
      subst p'
      exact signInsert_inj c (hq.symm.trans hq')
    have uniqueL (y : Fin k → V) {x z : Fin k → V}
        (hx : Sum.elim x y ∈ T b c) (hz : Sum.elim z y ∈ T b c) : x = z := by
      obtain ⟨p,hp,hq⟩ := (law b c x y).mp hx
      obtain ⟨p',hp',hq'⟩ := (law b c z y).mp hz
      have eq : p = p' := e.injective (Subtype.ext (hq.trans hq'.symm))
      subst p'
      exact signInsert_inj b (hp.symm.trans hp')
    let forwardMap (x : P b c) : Q b c := ⟨x.property.choose, x.val, x.property.choose_spec⟩
    let back (y : Q b c) : P b c := ⟨y.property.choose, y.val, y.property.choose_spec⟩
    let m : P b c ≃ Q b c := ⟨forwardMap, back,
      fun x => Subtype.ext (uniqueL (forwardMap x).val (forwardMap x).property.choose_spec x.property.choose_spec),
      fun y => Subtype.ext (uniqueR (back y).val (back y).property.choose_spec y.property.choose_spec)⟩
    apply μ.iso _ _ _ _ m
    convert dT b c using 1
    ext w
    change (∃ x : P b c, x.val = w ∘ Sum.inl ∧ (m x).val = w ∘ Sum.inr) ↔ w ∈ T b c
    have rejoin : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by funext i; cases i <;> rfl
    constructor
    · rintro ⟨x,hx,hy⟩
      have hh := x.property.choose_spec
      change Sum.elim x.val (m x).val ∈ T b c at hh
      rwa [hx,hy,rejoin] at hh
    · intro h
      have law : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ T b c := rejoin.symm ▸ h
      let x : P b c := ⟨w ∘ Sum.inl,w ∘ Sum.inr,law⟩
      exact ⟨x,rfl,uniqueR x.val x.property.choose_spec law⟩
  unfold signWeight
  calc
    _ = ∑ b : I, ∑ c : I, μ.weight (P b c) (dP b c) :=
      Finset.sum_congr rfl (fun b _ => μ.partition _ _ (P b) (dP b) (disP b) (coverP b))
    _ = ∑ b : I, ∑ c : I, μ.weight (Q b c) (dQ b c) :=
      Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => matchWeight b c))
    _ = ∑ c : I, ∑ b : I, μ.weight (Q b c) (dQ b c) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun c _ => (μ.partition _ _ (fun b => Q b c)
      (fun b => dQ b c) (disQ c) (coverQ c)).symm)

/-- An unsigned measure extends across all sign strata, with the full
scissor, bijection and product relations of the signed value semiring. -/
def signedPieceMeasure : PieceMeasure H A R where
  weight := signWeight interpret μ
  empty k := by
    unfold signWeight
    exact Finset.sum_eq_zero fun b _ => μ.empty k
  one := by
    unfold signWeight
    rw [Finset.sum_eq_single (fun i => i.elim0)]
    · exact μ.one
    · intro s _ ne
      exact (ne (Subsingleton.elim ..)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  cut D C hd hc disj := by
    unfold signWeight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => μ.cut _ _ _ _ (disj.preimage _))
  iso D C hd hc e gr := signWeight_iso interpret μ D C hd hc e gr
  prod {k l} D C hd hc := by
    let e : (Fin (k+l) → Z) ≃ (Fin k → Z) × (Fin l → Z) :=
      (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Z)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
    have section_eq (b : Fin (k+l) → Z) :
        signInsert b ⁻¹' cartesian D C = cartesian (signInsert (e b).1 ⁻¹' D) (signInsert (e b).2 ⁻¹' C) := by
      ext x
      rfl
    unfold signWeight
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Fintype.sum_equiv e
    intro b
    have changeWeight := weight_congr μ ((interpret _).mp (cartesian_definable hd hc) b)
      (cartesian_definable ((interpret D).mp hd (e b).1) ((interpret C).mp hc (e b).2)) (section_eq b)
    exact changeWeight.trans (μ.prod _ _ _ _)

/-- A single stratum has the same weight as its unsigned part. -/
theorem signedPieceMeasure_stratum {k} (b : Fin k → Z) (D : Set (Fin k → V)) (hd : G.Definable J D) :
    (signedPieceMeasure interpret μ).weight (signInsert b '' D)
        (signed_stratum_definable G A interpret b D hd) = μ.weight D hd := by
  classical
  have same (c : Fin k → Z) (h : c ≠ b) : signInsert c ⁻¹' (signInsert b '' D) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,e⟩ => h (funext fun i => (congrArg Prod.fst (congrFun e i)).symm)
  change (∑ c : Fin k → Z, μ.weight (signInsert c ⁻¹' (signInsert b '' D)) _) = _
  rw [Finset.sum_eq_single b]
  · exact weight_congr μ _ hd ((signInsert_inj b).preimage_image D)
  · intro c _ h
    exact (weight_congr μ _ _ (same c h)).trans (μ.empty k)
  · simp

end GeneralizedEuler.Section4.ValueObject
