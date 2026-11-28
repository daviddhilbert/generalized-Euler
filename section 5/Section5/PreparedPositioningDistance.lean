module

public import Section5.UnaryFunctions
public import Section5.PositioningDistance
public import Section5.DefinableRelations
public import Section5.LiftBoundaryDimension
public import Section5.UnaryFieldwiseContractions

/-! Lemma 5.16. The distance from a field point to the inverse image of
its positioned fiber is one fixed-base definable RV label. Unary
preparation of its graph gives one special bijection on whose terminal
fibers the distance is constant. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The relation between a field point `a` and the leading term of
`a - c`, where `c ∈ D` and `f c` lies in the fiber `A_a`. When `f` is a
bijection from `D` this records `rv(a - f⁻¹(A_a))`. -/
@[expose] def positioningDistanceGraph (A : Set (K × K)) (D : Set K) (f : K → K) :
    Set ((K × (Empty → RV0 O)) × (Unit → RV0 O)) :=
  {p | ∃ b c, (p.1.1, b) ∈ A ∧ c ∈ D ∧ f c = b ∧ rv O (p.1.1 - c) = p.2 ()}

set_option linter.style.haveILetI false in
/-- The distance graph is definable over the fixed base whenever `A`
and the graph of `f` on `D` are. -/
theorem positioningDistanceGraph_definable
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (F : FieldTerms (convexLanguage L))
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (A : Set (K × K)) (D : Set K) (f : K → K)
    (defA : SortedDefinableOver 𝓜 S.carrier {w : fieldAssignment 2 Z | (w .vf 0, w .vf 1) ∈ A})
    (defF : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ D ∧ f (x .vf 0) = y .vf 0)) :
    SortedDefinableOver 𝓜 S.carrier
      {a : ∀ s, MixedVariables 1 (Empty ⊕ Unit) s → CanonicalSort O s |
        ((a .vf 0, a .rv ∘ Sum.inl), a .rv ∘ Sum.inr) ∈ positioningDistanceGraph O A D f} := by
  let V := MixedVariables 1 (Empty ⊕ Unit)
  let W := MixedVariables 2 Empty
  let U := SumVariables V W
  -- `a` is `.inl 0`, the fiber point `b` is `.inr 0`, and `c` is `.inr 1`.
  let ρA : ∀ s, MixedVariables 2 Empty s → U s
    | .vf => ![Sum.inl 0, Sum.inr 0]
    | .rv => Empty.elim
  have hA' := defA.pullback_relabel ρA
  let ρF : ∀ s, SumVariables (MixedVariables 1 Empty) (MixedVariables 1 Empty) s → U s
    | .vf => Sum.elim (fun _ => Sum.inr 1) (fun _ => Sum.inr 0)
    | .rv => Sum.elim Empty.elim Empty.elim
  unfold DefinableRelation at defF
  have hF' := defF.pullback_relabel ρF
  let term : SortedTerm L E (WithBase S.carrier U) .rv :=
    rvOfVF (subVF F (.var (.inr (Sum.inl 0))) (.var (.inr (Sum.inr 1))))
  have hR := SortedDefinableOver.coordinate_eq_term (M := 𝓜) (A := S.carrier) (Var := U)
    .rv (Sum.inl (Sum.inr ())) term
  have hW₁ : Finite (W .vf) := inferInstanceAs (Finite (Fin 2))
  have hW₂ : Finite (W .rv) := inferInstanceAs (Finite Empty)
  have hall := definable_project_mixed (hA'.inter (hF'.inter hR))
  have eval (x : SortedAssignment Z U) :
      term.realize 𝓜 (fun s => Sum.elim Subtype.val (x s)) =
        rv O (x .vf (Sum.inl 0) - x .vf (Sum.inr 1)) := by
    simp only [term, eval_rvOfVF O hO power, eval_subVF O hO power F minusOne hm hF,
      SortedTerm.realize, Sum.elim_inr]
  convert hall using 1
  ext a
  constructor
  · rintro ⟨b, c, hab, hc, hfc, hrv⟩
    refine ⟨fieldTupleAssignment ![b, c], ?_, ?_, ?_⟩
    · exact hab
    · exact ⟨hc, hfc⟩
    · change a .rv (Sum.inr ()) = _
      rw [eval]
      exact hrv.symm
  · rintro ⟨y, h₁, h₂, h₃⟩
    refine ⟨y .vf 0, y .vf 1, h₁, h₂.1, h₂.2, ?_⟩
    change a .rv (Sum.inr ()) = _ at h₃
    rw [eval] at h₃
    exact h₃.symm

/-- Lemma 5.16. Let `A ⊆ VF²` be definable over the base with
`pr₁(A) = D₁` and `pr₂(A) = D₂`, and let `f : D₁ → D₂` be a definable
bijection with dtdp, inverse `g`, such that every fiber `A_a` is
`t_a^♯ + f(a)`. Then there is one special bijection `T` on `D₁`,
definable over the base, such that `T(D₁)` is an RV-pullback and, for
each RV-polydisc in `T(D₁)`, the leading term of `a - f⁻¹(b)` is constant
for `a` in its preimage and `b ∈ A_a`. -/
theorem positioning_distance_preparation
    (minusOne : L.Term Empty) (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (F : FieldTerms (convexLanguage L))
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (sat : RealizesFinitelySatisfiableTypes 𝓜 (CenterTestVariables S.carrier (Empty ⊕ Unit))
      (CenterTestAssignments S.carrier (Empty ⊕ Unit)))
    (immediate : ∀ x y : K, (∀ c : S.carrier .vf, rv O (x - c.val) = rv O (y - c.val)) →
      SameUnaryType 𝓜 (S.carrier .vf) x y)
    (A : Set (K × K)) (D₁ D₂ : Set K) (f g : K → K)
    (defA : SortedDefinableOver 𝓜 S.carrier {w : fieldAssignment 2 Z | (w .vf 0, w .vf 1) ∈ A})
    (defF : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ D₁ ∧ f (x .vf 0) = y .vf 0))
    (proj₁ : Prod.fst '' A = D₁) (proj₂ : Prod.snd '' A = D₂)
    (dtdp : DiscToDiscOn O D₁ D₂ f g)
    (fibers : ∀ a ∈ D₁, ∃ t : RV0 O, {b | (a, b) ∈ A} = {b | rv O (b - f a) = t}) :
    ∃ cs : List (S.carrier .vf),
      let P := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
      SortedDefinableOver 𝓜 S.carrier
        {v : SortedAssignment Z (MixedVariables 2 (HistoryIndex cs.length)) |
          P.map (v .vf 0) = (v .vf 1, decodeHistory O cs.length (v .rv))} ∧
      P.map '' D₁ = {p | rv O p.1 = P.lead p.2 ∧ ∃ x ∈ D₁, P.label x = p.2} ∧
      ∀ x ∈ D₁, P.label ⁻¹' {P.label x} ⊆ D₁ ∧
        ∃ s : RV0 O, ∀ a, P.label a = P.label x → ∀ b, (a, b) ∈ A → rv O (a - g b) = s := by
  let G := positioningDistanceGraph O A D₁ f
  obtain ⟨cs, same, mapDef⟩ := unary_graph_preparation O hO power S minusOne hm F hF sat
    immediate G (positioningDistanceGraph_definable O hO power S minusOne hm F hF A D₁ f defA defF)
  let P := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
  let ξ : Empty → RV0 O := Empty.elim
  have memA {a b : K} (h : (a, b) ∈ A) : a ∈ D₁ ∧ b ∈ D₂ :=
    ⟨proj₁ ▸ ⟨(a, b), h, rfl⟩, proj₂ ▸ ⟨(a, b), h, rfl⟩⟩
  have inverse {b : K} (hb : b ∈ D₂) : g b ∈ D₁ ∧ f (g b) = b := by
    obtain ⟨c, hc, rfl⟩ := dtdp.1.surjOn hb
    rw [dtdp.2.1.1 hc]
    exact ⟨hc, rfl⟩
  have inGraph {a b : K} (h : (a, b) ∈ A) : ((a, ξ), fun _ => rv O (a - g b)) ∈ G := by
    obtain ⟨hg, hfg⟩ := inverse (memA h).2
    exact ⟨b, g b, h, hg, hfg, rfl⟩
  -- On the graph over `x ∈ D₁` the recorded value is the distance to any
  -- inverse image of the fiber, by the pointwise lemma.
  have unique {x : K} (hx : x ∈ D₁) {b₀ : K} (h₀ : (x, b₀) ∈ A) {s : Unit → RV0 O}
      (hs : ((x, ξ), s) ∈ G) : s () = rv O (x - g b₀) := by
    obtain ⟨b, c, hb, hc, hfc, hrv⟩ := hs
    change rv O (x - c) = s () at hrv
    obtain ⟨t, ht⟩ := fibers x hx
    have sub : {b | rv O (b - f x) = t} ⊆ D₂ := by
      intro y hy
      rw [← ht] at hy
      exact (memA hy).2
    have hcg : g b = c := by rw [← hfc]; exact dtdp.2.1.1 hc
    obtain ⟨hg₀, hfg₀⟩ := inverse (memA h₀).2
    have label (y : K) (hy : (x, y) ∈ A) : rv O (y - f x) = t := by
      have : y ∈ {b | (x, b) ∈ A} := hy
      rw [ht] at this
      exact this
    have const := positioning_distance_constant O dtdp hx t sub hc hg₀
      (by rw [hfc]; exact label b hb) (by rw [hfg₀]; exact label b₀ h₀)
    rw [← hrv, const]
  -- Membership in the graph over a point determines membership in `D₁`.
  have fiberSub (x : K) (hx : x ∈ D₁) : P.label ⁻¹' {P.label x} ⊆ D₁ := by
    intro y hy
    obtain ⟨t, ht⟩ := fibers x hx
    obtain ⟨w, hw⟩ := rv_surjective O t
    have h₀ : (x, f x + w) ∈ A := by
      change f x + w ∈ {b | (x, b) ∈ A}
      rw [ht]
      change rv O (f x + w - f x) = t
      rw [add_sub_cancel_left, hw]
    have hxG := inGraph h₀
    have eq := same y x ξ hy
    have hyG : (fun _ => rv O (x - g (f x + w))) ∈ {t | ((y, ξ), t) ∈ G} := by
      rw [eq]
      exact hxG
    obtain ⟨b, _, hb, _⟩ := hyG
    exact (memA hb).1
  refine ⟨cs, mapDef, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨P.leading x, x, hx, rfl⟩
    · rintro ⟨hl, x, hx, he⟩
      change P.label x = p.2 at he
      change rv O p.1 = P.lead p.2 at hl
      let y := p.1 + P.offset p.2
      have hy : P.label y = P.label x :=
        P.constant_label (by simpa only [y, he, add_sub_cancel_right] using hl)
      have hmem : y ∈ D₁ := fiberSub x hx hy
      have hy' : P.label y = p.2 := hy.trans he
      refine ⟨y, hmem, Prod.ext ?_ hy'⟩
      change y - P.offset (P.label y) = p.1
      rw [hy']
      exact add_sub_cancel_right _ _
  · intro x hx
    refine ⟨fiberSub x hx, ?_⟩
    obtain ⟨t, ht⟩ := fibers x hx
    obtain ⟨w, hw⟩ := rv_surjective O t
    have h₀ : (x, f x + w) ∈ A := by
      change f x + w ∈ {b | (x, b) ∈ A}
      rw [ht]
      change rv O (f x + w - f x) = t
      rw [add_sub_cancel_left, hw]
    refine ⟨rv O (x - g (f x + w)), fun a ha b hab => ?_⟩
    have haG := inGraph hab
    have eq := same a x ξ ha
    have hxG : (fun _ => rv O (a - g b)) ∈ {t | ((x, ξ), t) ∈ G} := by
      rw [← eq]
      exact haG
    exact unique hx h₀ hxG

/-- Lemma 5.16 with the field terms, saturation, and immediate-type
inputs taken from the unary fieldwise hypotheses, which
`canonical_unary_fieldwise` constructs over every small base of the
canonical model. -/
theorem positioning_distance_preparation_of_fieldwise
    (hyp : UnaryFieldwiseHypotheses (L := L) O hO power S)
    (A : Set (K × K)) (D₁ D₂ : Set K) (f g : K → K)
    (defA : SortedDefinableOver 𝓜 S.carrier {w : fieldAssignment 2 Z | (w .vf 0, w .vf 1) ∈ A})
    (defF : DefinableRelation 𝓜 S.carrier (fun x y : fieldAssignment 1 Z =>
      x .vf 0 ∈ D₁ ∧ f (x .vf 0) = y .vf 0))
    (proj₁ : Prod.fst '' A = D₁) (proj₂ : Prod.snd '' A = D₂)
    (dtdp : DiscToDiscOn O D₁ D₂ f g)
    (fibers : ∀ a ∈ D₁, ∃ t : RV0 O, {b | (a, b) ∈ A} = {b | rv O (b - f a) = t}) :
    ∃ cs : List (S.carrier .vf),
      let P := (UnaryPreparation.regularize (O := O)).prepare Subtype.val cs
      SortedDefinableOver 𝓜 S.carrier
        {v : SortedAssignment Z (MixedVariables 2 (HistoryIndex cs.length)) |
          P.map (v .vf 0) = (v .vf 1, decodeHistory O cs.length (v .rv))} ∧
      P.map '' D₁ = {p | rv O p.1 = P.lead p.2 ∧ ∃ x ∈ D₁, P.label x = p.2} ∧
      ∀ x ∈ D₁, P.label ⁻¹' {P.label x} ⊆ D₁ ∧
        ∃ s : RV0 O, ∀ a, P.label a = P.label x → ∀ b, (a, b) ∈ A → rv O (a - g b) = s :=
  positioning_distance_preparation O hO power S hyp.minusOne hyp.minusOne_realizes
    hyp.fieldTerms hyp.fieldTerms_realize (hyp.satTests (Empty ⊕ Unit) inferInstance)
    hyp.immediate A D₁ D₂ f g defA defF proj₁ proj₂ dtdp fibers

end GeneralizedEuler.Section5
