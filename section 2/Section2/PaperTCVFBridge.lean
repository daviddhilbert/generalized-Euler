module

public import Section2.PaperTCVFAxioms
public import Section2.CanonicalRecovery
public import Section2.PresentedExpansion
public import Section2.TransportLift
public import Section2.TaggedTheory
import all Section2.PresentedExpansion
import all Section2.LeadingTermPresentation

/-! Proposition 2.13 and Theorems 2.14 and 2.16 for arbitrary models of
the axioms (Ax. 1)–(Ax. 10) of Definition 2.7.

Every model of `TCVFAxioms` is isomorphic, by a map that is the identity
on `VF`, to the canonical expansion of its own `T`-convex pair. The proof
follows Proposition 2.13: the leading-term map presents the quotient
`VF^× / (1 + 𝔪)`, the residue functions are recovered from (Ax. 8) on the
continuous symbols of Remark 2.3 and the definitional expansion, and the
powers are fixed by (Ax. 9). Hence every model of the axioms is a model
of the interpreted theory, so completeness and quantifier elimination
transfer. -/

public section

noncomputable section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w c z z' a

variable {L : Language.{u, v}} {E : Type w} [Field E] [LinearOrder E] {G : ℕ → Type c}
  {T : L.Theory} {Tconvex : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

/-- Composition of sorted isomorphisms. -/
private def isoTrans {X : TCsort → Type*} {Y : TCsort → Type*} {Z : TCsort → Type*}
    {M : SortedStructure L E X} {N : SortedStructure L E Y} {P : SortedStructure L E Z}
    (f : SortedIsomorphism M N) (g : SortedIsomorphism N P) : SortedIsomorphism M P :=
  { toSortedEmbedding := g.toSortedEmbedding.comp f.toSortedEmbedding
    surjective := fun s => (g.surjective s).comp (f.surjective s) }

/-- The two sorts of a model, read as the sorts of a presented expansion. -/
private def sortEquiv (X : TCsort → Type z) : ∀ s, X s ≃ PresentedSort (X .vf) (X .rv) s
  | .vf => Equiv.refl _
  | .rv => Equiv.refl _

/-- A tuple of a model, read as a tuple of the presented expansion. -/
private def toPresented (X : TCsort → Type z) {ss : List TCsort} (a : SortedArgs X ss) :
    SortedArgs (PresentedSort (X .vf) (X .rv)) ss :=
  fun i => sortEquiv X (ss.get i) (a i)

private theorem homogeneousArgs_toPresented {X : TCsort → Type z} {s : TCsort} {n : ℕ}
    (a : SortedArgs X (List.replicate n s)) :
    homogeneousArgs (toPresented X a) = sortEquiv X s ∘ homogeneousArgs a :=
  homogeneousArgs_map (fun t => ⇑(sortEquiv X t)) a

set_option linter.style.haveILetI false in
/-- Surjectivity of reduction fixes the continuous residue reduct (Ax. 8),
the definitional expansion of Remark 2.3 fixes the other function symbols,
and order is the only relation. Hence a `T`-structure on the residue field
satisfying (Ax. 6) and (Ax. 8) is unique. -/
theorem residueStructure_eq_of_continuousPresentation {K : Type z} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [L.Structure K]
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (hF : InterpretsOrderedFieldTerms (A := K) F) (hT : K ⊨ T)
    (O : ValuationSubring K) (hO : IsOrderConvex O) (S S' : L.Structure (Residue O))
    (hS : letI := S; Residue O ⊨ T) (hS' : letI := S'; Residue O ⊨ T)
    (hSo : letI := S; letI := residueLinearOrder O hO
      ∀ x : Fin 2 → Residue O, Structure.RelMap F.le x ↔ x 0 ≤ x 1)
    (hS'o : letI := S'; letI := residueLinearOrder O hO
      ∀ x : Fin 2 → Residue O, Structure.RelMap F.le x ↔ x 0 ≤ x 1)
    (hm : letI := S; letI := residueLinearOrder O hO
      letI := Preorder.topology K; letI := Preorder.topology (Residue O)
      MatchesContinuousFunctions L O)
    (hm' : letI := S'; letI := residueLinearOrder O hO
      letI := Preorder.topology K; letI := Preorder.topology (Residue O)
      MatchesContinuousFunctions L O) : S = S' := by
  letI := Preorder.topology K
  letI := residueLinearOrder O hO
  letI := Preorder.topology (Residue O)
  have hC : (letI := S; continuousReduct presentation.name F.le (Residue O)) =
      (letI := S'; continuousReduct presentation.name F.le (Residue O)) := by
    apply continuousResidueStructure_unique O hO _ _ (continuousSymbolTerm presentation.name)
    · letI := S
      letI := continuousReduct presentation.name F.le (Residue O)
      exact residueTermPresentation_of_matching O hm presentation.name
        (fun f => presentation.continuous K hF hT f) (fun _ _ => rfl)
    · letI := S'
      letI := continuousReduct presentation.name F.le (Residue O)
      exact residueTermPresentation_of_matching O hm' presentation.name
        (fun f => presentation.continuous K hF hT f) (fun _ _ => rfl)
    · exact hSo
    · exact hS'o
  letI := (letI := S; continuousReduct presentation.name F.le (Residue O))
  refine residueStructure_eq_of_reduct_definitions O S S' presentation.definition ?_ ?_ ?_
  · intro n f
    letI := S
    exact presentation.defines (Residue O) hS f
  · intro n f
    have hd := (letI := S'; presentation.defines (Residue O) hS' f)
    rw [← hC] at hd
    exact hd
  · intro n r x
    obtain ⟨e, he⟩ := only r
    subst e
    have he' : r = F.le := he
    subst he'
    exact (hSo x).trans (hS'o x).symm

section Model

variable {X : TCsort → Type z} {M : SortedStructure L E X}
  [Field (X .vf)] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)] [L.Structure (X .vf)]
  [CommGroupWithZero (X .rv)] [LinearOrder (X .rv)] {O : ValuationSubring (X .vf)}

namespace TCVFAxioms

variable (h : TCVFAxioms T F graph M O)
include h

theorem rvMap_one : M.rvMap 1 = 1 := by
  have h1 := h.rv_mul 1 1
  rw [one_mul] at h1
  have hne : M.rvMap 1 ≠ 0 := fun h0 => one_ne_zero ((h.rv_eq_zero 1).mp h0)
  exact mul_left_cancel₀ hne (h1.symm.trans (mul_one _).symm)

/-- (Ax. 2) The leading-term map as a homomorphism of monoids with zero. -/
@[expose] def rvHom : X .vf →*₀ X .rv where
  toFun := M.rvMap
  map_zero' := (h.rv_eq_zero 0).mpr rfl
  map_one' := h.rvMap_one
  map_mul' := h.rv_mul

theorem rvHom_apply (x : X .vf) : h.rvHom x = M.rvMap x := rfl

theorem rvMap_inv (x : X .vf) : M.rvMap x⁻¹ = (M.rvMap x)⁻¹ :=
  map_inv₀ h.rvHom x

/-- (Ax. 7) includes order convexity of the valuation ring. -/
theorem isOrderConvex : IsOrderConvex O :=
  letI := Preorder.topology (X .vf)
  h.tConvex.isOrderConvex

/-- (Ax. 3) compares two leading terms through any of their representatives. -/
theorem rvMap_lt_iff (x y : X .vf) :
    M.rvMap x < M.rvMap y ↔ x < y ∧ M.rvMap x ≠ M.rvMap y := by
  constructor
  · intro hlt
    exact ⟨(h.rv_lt _ _).mp hlt x y rfl rfl, hlt.ne⟩
  · rintro ⟨hxy, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exact absurd ((h.rv_lt _ _).mp hgt y x rfl rfl) (not_lt.mpr hxy.le)

/-- (Ax. 4)–(Ax. 6): the valuation units are the field elements whose
leading term lies in `K^×`. -/
theorem valuation_eq_one_iff (ι : Residue O ↪ X .rv) (hZero : ι 0 = 0)
    (hunit : ∀ t : X .rv, M.IsResidueUnit t ↔ t ∈ Set.range ι ∧ t ≠ 0)
    (hred : ∀ x : O, IsLocalRing.residue O x ≠ 0 → ι (IsLocalRing.residue O x) = M.rvMap x)
    (x : X .vf) : O.valuation x = 1 ↔ ∃ r : Residue O, r ≠ 0 ∧ ι r = h.rvHom x := by
  constructor
  · intro hv
    let u : O := ⟨x, (O.valuation_le_one_iff x).mp hv.le⟩
    have hu : IsLocalRing.residue O u ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit u).mpr ((O.valuation_eq_one_iff u).mpr hv)
    exact ⟨_, hu, hred u hu⟩
  · rintro ⟨r, hr, hιr⟩
    rw [rvHom_apply] at hιr
    have hne : M.rvMap x ≠ 0 := fun h0 => hr (ι.injective ((hιr.trans h0).trans hZero.symm))
    have hx0 : x ≠ 0 := fun hx => hne ((h.rv_eq_zero x).mpr hx)
    have hu : M.IsResidueUnit (M.rvMap x) := (hunit _).mpr ⟨⟨r, hιr⟩, hne⟩
    have hu' : M.IsResidueUnit (M.rvMap x⁻¹) := by
      rw [h.rvMap_inv]
      exact h.unit_inv _ hu
    refine (valuation_eq_one_iff_mem_and_inv O x).mpr ⟨hx0, ?_, ?_⟩
    · exact (h.mem_ring x).mpr ⟨x, hu, le_rfl⟩
    · exact (h.mem_ring x⁻¹).mpr ⟨x⁻¹, hu', le_rfl⟩

/-- The leading-term map of a model presents the quotient `VF^× / (1 + 𝔪)`. -/
def leadingTermPresentation (ι : Residue O ↪ X .rv) (hZero : ι 0 = 0)
    (hunit : ∀ t : X .rv, M.IsResidueUnit t ↔ t ∈ Set.range ι ∧ t ≠ 0)
    (hred : ∀ x : O, IsLocalRing.residue O x ≠ 0 → ι (IsLocalRing.residue O x) = M.rvMap x) :
    LeadingTermPresentation (R := X .rv) O :=
  LeadingTermPresentation.ofResidueEmbedding O h.rvHom h.rv_surjective ι
    (by
      have h1 := hred 1 (by simp)
      simpa only [map_one, OneMemClass.coe_one, h.rvMap_one] using h1)
    (h.valuation_eq_one_iff ι hZero hunit hred) hred

private theorem leadingTermPresentation_projection (ι : Residue O ↪ X .rv) (hZero : ι 0 = 0)
    (hunit : ∀ t : X .rv, M.IsResidueUnit t ↔ t ∈ Set.range ι ∧ t ≠ 0)
    (hred : ∀ x : O, IsLocalRing.residue O x ≠ 0 → ι (IsLocalRing.residue O x) = M.rvMap x)
    (x : X .vf) : (h.leadingTermPresentation ι hZero hunit hred).projection x = M.rvMap x := rfl

omit h [Field E] [LinearOrder E] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)] in
private theorem presented_funMap_residue_of_mem [L.Structure (Residue O)]
    (p : LeadingTermPresentation (R := X .rv) O) (ι : Residue O ↪ X .rv)
    (reduce : X .rv → Residue O) (Q : E → X .rv → X .rv) {n : ℕ} (f : L.Functions n)
    (b : SortedArgs (PresentedSort (X .vf) (X .rv)) (List.replicate n .rv))
    (hb : ∀ i, homogeneousArgs (X := PresentedSort (X .vf) (X .rv)) b i ∈ Set.range ι) :
    (presentedStructure (L := L) (E := E) O p ι reduce Q).funMap (.residue f) b =
      ι (Structure.funMap f (reduce ∘ homogeneousArgs (X := PresentedSort (X .vf) (X .rv)) b)) :=
  ite_eq_left hb

omit h [Field E] [LinearOrder E] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)] in
private theorem presented_funMap_residue_of_not_mem [L.Structure (Residue O)]
    (p : LeadingTermPresentation (R := X .rv) O) (ι : Residue O ↪ X .rv)
    (reduce : X .rv → Residue O) (Q : E → X .rv → X .rv) {n : ℕ} (f : L.Functions n)
    (b : SortedArgs (PresentedSort (X .vf) (X .rv)) (List.replicate n .rv))
    (hb : ¬∀ i, homogeneousArgs (X := PresentedSort (X .vf) (X .rv)) b i ∈ Set.range ι) :
    (presentedStructure (L := L) (E := E) O p ι reduce Q).funMap (.residue f) b = 0 :=
  ite_eq_right hb

/-- The identity on both carriers is an isomorphism from a model of the
axioms onto the presented expansion of its own leading-term quotient: the
sorted symbols are the carrier operations, and (Ax. 6) gives the residue
functions extended by zero. -/
def presentedIsomorphism [L.Structure (Residue O)]
    (p : LeadingTermPresentation (R := X .rv) O) (hp : ∀ x, p.projection x = M.rvMap x)
    (ι : Residue O ↪ X .rv)
    (hunit : ∀ t : X .rv, M.IsResidueUnit t ↔ t ∈ Set.range ι ∧ t ≠ 0)
    (hres : ∀ {n} (f : L.Functions n) (a : SortedArgs X (List.replicate n .rv))
      (r : Fin n → Residue O),
      homogeneousArgs a = ι ∘ r → M.funMap (.residue f) a = ι (Structure.funMap f r))
    (hoff : ∀ {n} (f : L.Functions n) (a : SortedArgs X (List.replicate n .rv)),
      (∃ i, homogeneousArgs a i ∉ Set.range ι) → M.funMap (.residue f) a = 0) :
    SortedIsomorphism M
      (presentedStructure (L := L) (E := E) O p ι (Function.invFun ι) M.rvPower) := by
  classical
  refine { toEmbedding := fun s => (sortEquiv X s).toEmbedding
           surjective := fun s => (sortEquiv X s).surjective
           map_fun := ?_
           map_rel := ?_ }
  · intro ss s f a
    cases f with
    | vf f =>
      change M.funMap (.vf f) a = Structure.funMap f (homogeneousArgs (toPresented X a))
      rw [homogeneousArgs_toPresented, h.funMap_vf]
      rfl
    | rvZero =>
      change M.funMap .rvZero a = 0
      exact h.funMap_rvZero a
    | rvOne =>
      change M.funMap .rvOne a = 1
      exact h.funMap_rvOne a
    | rvMul =>
      exact (congrArg (M.funMap .rvMul) (twoRV_eta a)).symm.trans (h.funMap_rvMul _ _)
    | rvInv =>
      exact (congrArg (M.funMap .rvInv) (oneRV_eta a)).symm.trans (h.funMap_rvInv _)
    | residue f =>
      change M.funMap (.residue f) a = (presentedStructure (L := L) (E := E) O p ι
        (Function.invFun ι) M.rvPower).funMap (.residue f) (toPresented X a)
      have key : homogeneousArgs (toPresented X a) = homogeneousArgs a :=
        homogeneousArgs_toPresented a
      by_cases hx : ∀ i, homogeneousArgs a i ∈ Set.range ι
      · have hx' : ∀ i, homogeneousArgs (toPresented X a) i ∈ Set.range ι := by
          rw [key]
          exact hx
        rw [presented_funMap_residue_of_mem p ι _ _ f _ hx', key]
        apply hres f a
        funext i
        exact (Function.invFun_eq (hx i)).symm
      · have hx' : ¬∀ i, homogeneousArgs (toPresented X a) i ∈ Set.range ι := by
          rw [key]
          exact hx
        rw [presented_funMap_residue_of_not_mem p ι _ _ f _ hx']
        exact hoff f a (not_forall.mp hx)
    | power e =>
      change M.funMap (.power e) a = M.rvPower e (a 0)
      exact M.funMap_power e a
    | rv =>
      change M.funMap .rv a = p.projection (a 0)
      rw [hp, M.funMap_rv]
  · intro ss r a
    cases r with
    | vf r =>
      change Structure.RelMap r (homogeneousArgs (toPresented X a)) ↔ M.relMap (.vf r) a
      rw [homogeneousArgs_toPresented, h.relMap_vf]
      rfl
    | residueNonzero =>
      exact ((M.relMap_residueNonzero a).trans (hunit _)).symm
    | rvLE =>
      exact ((iff_of_eq (congrArg (M.relMap .rvLE) (twoRV_eta a))).symm.trans
        (h.relMap_rvLE (a 0) (a 1))).symm

end TCVFAxioms

set_option linter.style.haveILetI false in
/-- Proposition 2.13 for models of Definition 2.7. A model of the axioms
(Ax. 1)–(Ax. 10) is isomorphic to the canonical expansion of its own
`T`-convex pair `(VF, O)`, by a map that is the identity on `VF` and sends
`rv(x)` to the class of `x` in `VF^× / (1 + 𝔪)`. The canonical model has
the given field, order and `L_T`-structure, valuation ring `O`, and the
residue `T`-structure of (Ax. 6). The inputs are the continuous presentation
of Remark 2.3, the fact that order is the only relation symbol, the
residue-model theorem (van den Dries–Lewenberg, Remark 2.16), the named
field powers, and the definition of `T_convex` as the theory of proper
`T`-convex pairs. -/
theorem TCVFAxioms.exists_canonicalQEModel
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (residueModel : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O ho.isOrderConvex))
    (powers : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ pow : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (pow.pow e x : K)))
    (pairModels : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      (letI := Preorder.topology K; IsTConvex L O) → O.valuation.IsNontrivial →
      (letI := convexStructure O L; K ⊨ Tconvex))
    (h : TCVFAxioms T F graph M O) :
    ∃ d : CanonicalQEModel T Tconvex F graph (X .vf), d.satisfiesTCVF ∧
      d.field = ‹Field (X .vf)› ∧ d.order = ‹LinearOrder (X .vf)› ∧
      d.languageStructure = ‹L.Structure (X .vf)› ∧
      (letI := d.field; ∀ x : X .vf, x ∈ d.ring ↔ x ∈ O) ∧
      ∃ e : SortedIsomorphism M d.structureOn,
        (∀ x, e.toEmbedding .vf x = x) ∧
        ∀ x, e.toEmbedding .rv (M.rvMap x) = (letI := d.field; rv d.ring x) := by
  classical
  obtain ⟨S, ι, hZero, hunit, hred, hST, hSF, -, hres, hoff, hmatch, -⟩ := h.residueSort
  have hO : IsOrderConvex O := h.isOrderConvex
  obtain ⟨R⟩ := residueModel (X .vf) O h.tConvex h.orderedTerms h.fieldModel h.nontrivial
  have hSo : letI := S; letI := residueLinearOrder O hO
      ∀ x : Fin 2 → Residue O, Structure.RelMap F.le x ↔ x 0 ≤ x 1 := by
    letI := S
    letI := residueLinearOrder O hO
    exact hSF.le
  have hSR : S = R.structureOn :=
    residueStructure_eq_of_continuousPresentation presentation only h.orderedTerms h.fieldModel
      O hO S R.structureOn hST R.models hSo R.order hmatch R.matching
  subst hSR
  letI := R.structureOn
  letI := Preorder.topology (X .vf)
  haveI : OrderTopology (X .vf) := ⟨rfl⟩
  letI := residueLinearOrder O hO
  letI := Preorder.topology (Residue O)
  let p := h.leadingTermPresentation ι hZero hunit hred
  have hp (x : X .vf) : p.projection x = M.rvMap x := rfl
  obtain ⟨pw, hcont⟩ := powers (X .vf) h.orderedTerms h.fieldModel
  obtain ⟨rvP⟩ := exists_namedRVPowers_of_matching O hO F h.orderedTerms pw hcont hmatch
  have hv := pairModels (X .vf) O h.orderedTerms h.fieldModel h.tConvex h.nontrivial
  let d : CanonicalQEModel T Tconvex F graph (X .vf) :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, h.fieldModel, h.orderedTerms,
      O, hO, hv, R.structureOn, pw, rvP⟩
  have hd : d.satisfiesTCVF :=
    ⟨⟨h.fieldModel, hST, h.nontrivial, h.tConvex, hmatch,
      fun e => ⟨rvP.agrees e, rvP.offPositive e⟩⟩, hSo, R.sections⟩
  have hord (x y : X .vf) :
      p.projection x < p.projection y ↔ x < y ∧ p.projection x ≠ p.projection y :=
    h.rvMap_lt_iff x y
  have hQ (e : E) (x : PositiveField (X .vf)) :
      M.rvPower e (p.projection x.val) = p.projection (pw.pow e x).val := by
    rw [hp, hp]
    exact h.power_pos e x.val (pw.pow e x).val x.property
      ((pw.defines e ![x.val, (pw.pow e x).val]).mpr (totalFieldPower_positive (pw.pow e) x))
  let iso1 := h.presentedIsomorphism p hp ι hunit hres hoff
  let iso2 := canonicalIsomorphismOfMatching (L := L) (E := E) O p hO ι hZero (Function.invFun ι)
    (Function.leftInverse_invFun ι.injective) hred hord pw.pow rvP.pow M.rvPower
    rvP.agrees rvP.offPositive hQ h.power_nonpos
  refine ⟨d, hd, rfl, rfl, rfl, fun _ => Iff.rfl, isoTrans iso1 iso2.symm, fun x => ?_, fun x => ?_⟩
  · have h2 : iso2.toEmbedding .vf x = x := rfl
    exact (congrArg (iso2.symm.toEmbedding .vf) h2).symm.trans (iso2.symm_apply_apply .vf x)
  · have h2 : iso2.toEmbedding .rv (rv O x) = M.rvMap x := p.equiv_rv O x
    exact (congrArg (iso2.symm.toEmbedding .rv) h2).symm.trans (iso2.symm_apply_apply .rv (rv O x))

set_option linter.style.haveILetI false in
/-- Every model of the axioms (Ax. 1)–(Ax. 10) of Definition 2.7 is a model
of the interpreted theory used in Theorems 2.14 and 2.16. -/
theorem TCVFAxioms.realize_interpretedValuedTheory
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (residueModel : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O ho.isOrderConvex))
    (powers : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ pow : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (pow.pow e x : K)))
    (pairModels : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      (letI := Preorder.topology K; IsTConvex L O) → O.valuation.IsNontrivial →
      (letI := convexStructure O L; K ⊨ Tconvex))
    (h : TCVFAxioms T F graph M O) :
    ∀ φ ∈ interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tconvex,
      φ.realize M := by
  obtain ⟨d, hd, -, -, -, -, e, -, -⟩ :=
    h.exists_canonicalQEModel presentation only residueModel powers pairModels
  obtain ⟨R, -, -, hR⟩ := d.realizes_interpretedTheory hd presentation
  intro φ hφ
  exact (e.realize_sentence φ).mpr (hR φ hφ)

set_option linter.style.haveILetI false in
/-- Theorem 2.14 for models of Definition 2.7: any two models of the axioms
(Ax. 1)–(Ax. 10) satisfy the same sorted sentences, given completeness of
`T_convex` (van den Dries–Lewenberg, Corollary 3.13). -/
theorem TCVFAxioms.realize_iff_of_complete
    (presentation : ContinuousFieldPresentation.{u,v,c,z} T F G)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (residueModel : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O ho.isOrderConvex))
    (powers : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ pow : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (pow.pow e x : K)))
    (pairModels : ∀ (K : Type z) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      (letI := Preorder.topology K; IsTConvex L O) → O.valuation.IsNontrivial →
      (letI := convexStructure O L; K ⊨ Tconvex))
    (hT : Tconvex.IsComplete)
    {Y : TCsort → Type z} {N : SortedStructure L E Y}
    [Field (Y .vf)] [LinearOrder (Y .vf)] [IsStrictOrderedRing (Y .vf)] [L.Structure (Y .vf)]
    [CommGroupWithZero (Y .rv)] [LinearOrder (Y .rv)] {O' : ValuationSubring (Y .vf)}
    (hM : TCVFAxioms T F graph M O) (hN : TCVFAxioms T F graph N O') (φ : SortedSentence L E) :
    φ.realize M ↔ φ.realize N :=
  interpretedValuedTheory_realize_iff_of_complete M (presentation.interpretation graph)
    F.minusOne hT N
    (hM.realize_interpretedValuedTheory presentation only residueModel powers pairModels)
    (hN.realize_interpretedValuedTheory presentation only residueModel powers pairModels) φ

end Model

set_option linter.style.haveILetI false in
/-- Theorem 2.16 for models of Definition 2.7: every sorted formula is
equivalent, in all models of the axioms (Ax. 1)–(Ax. 10), to a
quantifier-free formula. The inputs are those of
`exists_qf_equivalent_of_proper_tconvex_inputs`, passed through unchanged,
together with the inputs of `TCVFAxioms.exists_canonicalQEModel`. -/
theorem tcvfAxioms_exists_qf_equivalent [T.IsUniversal] (hQE : EliminatesQuantifiers T)
    (hQEconvex : EliminatesQuantifiers Tconvex)
    (hOM : IsOMinimalFieldTheory.{u, v, max u v w a} T)
    (presentation : ContinuousFieldPresentation.{u,v,c,max u v w a} T F G)
    (hPair : ∀ (K : Type (max u v w a)) (V : (convexLanguage L).Structure K),
      letI := V
      K ⊨ Tconvex → Nonempty (ProperTConvexPair T F K V))
    (hResidue : ∀ (K : Type (max u v w a)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      letI := Preorder.topology K
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
        O.valuation.IsNontrivial →
        Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (hPowers : ∀ (K : Type (max u v w a)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K],
      letI := Preorder.topology K
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T → ∃ powers : NamedFieldPowers K graph,
        ∀ e, Continuous (fun x : PositiveField K => (powers.pow e x : K)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,max u v w a} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,max u v w a} hQE F graph)
    (exchange : ∀ (A : Type (max u v w a)) [L.Structure A] [A ⊨ T],
      HasDefinableClosureExchange L A)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (pairModels : ∀ (K : Type (max u v w a)) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [L.Structure K] (O : ValuationSubring K),
      InterpretsOrderedFieldTerms (A := K) F → K ⊨ T →
      (letI := Preorder.topology K; IsTConvex L O) → O.valuation.IsNontrivial →
      (letI := convexStructure O L; K ⊨ Tconvex))
    {Var : TCsort → Type a} (φ : SortedFormula L E Var) :
    ∃ ψ : SortedFormula L E Var, ψ.IsQF ∧
      ∀ {X : TCsort → Type (max u v w a)} (M : SortedStructure L E X)
        [Field (X .vf)] [LinearOrder (X .vf)] [IsStrictOrderedRing (X .vf)] [L.Structure (X .vf)]
        [CommGroupWithZero (X .rv)] [LinearOrder (X .rv)] (O : ValuationSubring (X .vf)),
        TCVFAxioms T F graph M O → ∀ v : ∀ s, Var s → X s,
          φ.realize M v ↔ ψ.realize M v := by
  obtain ⟨ψ, hψ, hiff⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEconvex hOM
    presentation hPair hResidue hPowers pullback wilkie exchange φ
  refine ⟨ψ, hψ, ?_⟩
  intro X M _ _ _ _ _ _ O hM v
  have nonempty : ∀ s, Nonempty (X s) := by
    intro s
    cases s
    · exact ⟨0⟩
    · exact ⟨0⟩
  exact hiff ⟨X, M, v, nonempty,
    hM.realize_interpretedValuedTheory presentation only hResidue hPowers pairModels⟩

end GeneralizedEuler.Section2
