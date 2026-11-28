module

public import Section3.AtomicFormTheorem
public import Section3.ImaginaryValueChoice
import all Section3.AtomicIntervals
import all Section3.SplittingValues
import all Section3.ValueChoice

/-! Transport the value group along a valued-field symmetry.
The induced action permits intrinsic tests over imaginary parameters. -/

public section

noncomputable section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 Set

variable {K : Type*} [Field K] (O : ValuationSubring K)

theorem valuation_le_ringEquiv_iff (e : K ≃+* K) (ring : RespectsValuationRing O O e.toRingHom)
    (x y : K) : O.valuation (e x) ≤ O.valuation (e y) ↔ O.valuation x ≤ O.valuation y := by
  by_cases hy : y = 0
  · subst y
    rw [map_zero, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero, map_eq_zero]
  · have ehy : e y ≠ 0 := (map_ne_zero e).mpr hy
    have law {a b : K} (hb : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀
        (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hb))]
    rw [law ehy, law hy, ← map_div₀]
    exact ring _

/-- A field automorphism preserving the valuation ring acts by an
ordered group automorphism on the actual value quotient. -/
def valuationRingEquiv (e : K ≃+* K) (ring : RespectsValuationRing O O e.toRingHom) :
    O.ValueGroup ≃*o O.ValueGroup := by
  let p (r : O.ValueGroup) := (O.valuation_surjective r).choose
  have hp (r) : O.valuation (p r) = r := (O.valuation_surjective r).choose_spec
  let f (r : O.ValueGroup) := O.valuation (e (p r))
  have law (x : K) : f (O.valuation x) = O.valuation (e x) := by
    apply le_antisymm
    · exact (valuation_le_ringEquiv_iff O e ring _ _).mpr (hp _).le
    · exact (valuation_le_ringEquiv_iff O e ring _ _).mpr (hp _).ge
  have mono (r s) : f r ≤ f s ↔ r ≤ s := by
    rw [show f r = O.valuation (e (p r)) from rfl, show f s = O.valuation (e (p s)) from rfl,
      valuation_le_ringEquiv_iff O e ring,hp,hp]
  have surj : Function.Surjective f := fun r => ⟨O.valuation (e.symm (p r)),by rw [law,e.apply_symm_apply,hp]⟩
  let iso := Equiv.ofBijective f ⟨fun r s eq => le_antisymm ((mono r s).mp eq.le) ((mono s r).mp eq.ge),surj⟩
  refine { iso with map_mul' := ?_, map_le_map_iff' := fun {r s} => mono r s }
  intro r s
  obtain ⟨x,rfl⟩ := O.valuation_surjective r
  obtain ⟨y,rfl⟩ := O.valuation_surjective s
  change f (O.valuation x * O.valuation y) = f (O.valuation x) * f (O.valuation y)
  rw [← map_mul, law, law, law, map_mul, map_mul]

@[simp] theorem valuationRingEquiv_valuation (e : K ≃+* K)
    (ring : RespectsValuationRing O O e.toRingHom) (x : K) :
    valuationRingEquiv O e ring (O.valuation x) = O.valuation (e x) := by
  let a := (O.valuation_surjective (O.valuation x)).choose
  have h : O.valuation a = O.valuation x := (O.valuation_surjective (O.valuation x)).choose_spec
  change O.valuation (e a) = O.valuation (e x)
  exact le_antisymm ((valuation_le_ringEquiv_iff O e ring _ _).mpr h.le)
    ((valuation_le_ringEquiv_iff O e ring _ _).mpr h.ge)

end GeneralizedEuler.Section3

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)

omit [IsStrictOrderedRing K] in
private theorem invariant_firstComponent (e : K ≃+* K) (ord : StrictMono e)
    {A : Set K} (stable : ∀ x, e x ∈ A ↔ x ∈ A) (x : K) :
    e x ∈ firstComponent A ↔ x ∈ firstComponent A := by
  unfold firstComponent
  simp only [mem_ofPred_eq]
  rw [stable]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y hy z hyz hzx
    exact (stable z).mp (h (e y) ((stable y).mpr hy) (e z) (ord.monotone hyz) (ord.monotone hzx))
  · intro h y hy z hyz hzx
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := e.surjective z
    exact (stable z).mpr (h y ((stable y).mp hy) z (ord.le_iff_le.mp hyz) (ord.le_iff_le.mp hzx))

private theorem invariant_rayPeriod (e : K ≃+* K) {A : Set K}
    (stable : ∀ x, e x ∈ A ↔ x ∈ A) (d : K) : rayPeriod A (e d) ↔ rayPeriod A d := by
  unfold rayPeriod
  constructor
  · intro h x
    simpa only [← map_add,stable] using h (e x)
  · intro h x
    obtain ⟨x,rfl⟩ := e.surjective x
    simpa only [← map_add,stable] using h x

private theorem invariant_endClass (e : K ≃+* K) (ord : StrictMono e)
    {A : Set K} (stable : ∀ x, e x ∈ A ↔ x ∈ A) (x : K) :
    (e x ∈ lowerEndClass A ↔ x ∈ lowerEndClass A) ∧
    ((show Kᵒᵈ from e x) ∈ lowerEndClass (A := Kᵒᵈ) A ↔
      (show Kᵒᵈ from x) ∈ lowerEndClass (A := Kᵒᵈ) A) := by
  constructor
  · change (e x ∈ A ∧ ∀ y ∈ A, e x ≤ y ∨ rayPeriod A (e x-y)) ↔
      (x ∈ A ∧ ∀ y ∈ A, x ≤ y ∨ rayPeriod A (x-y))
    simp only [stable]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h y hy
      simpa only [ord.le_iff_le,← map_sub,invariant_rayPeriod e stable] using h (e y) ((stable y).mpr hy)
    · intro h y hy
      obtain ⟨y,rfl⟩ := e.surjective y
      simpa only [ord.le_iff_le,← map_sub,invariant_rayPeriod e stable] using h y ((stable y).mp hy)
  · change (e x ∈ A ∧ ∀ y ∈ A, y ≤ e x ∨ rayPeriod A (e x-y)) ↔
      (x ∈ A ∧ ∀ y ∈ A, y ≤ x ∨ rayPeriod A (x-y))
    simp only [stable]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h y hy
      simpa only [ord.le_iff_le,← map_sub,invariant_rayPeriod e stable] using h (e y) ((stable y).mpr hy)
    · intro h y hy
      obtain ⟨y,rfl⟩ := e.surjective y
      simpa only [ord.le_iff_le,← map_sub,invariant_rayPeriod e stable] using h y ((stable y).mp hy)

omit [IsStrictOrderedRing K] in
private theorem invariant_orderClosure (e : K ≃+* K) (ord : StrictMono e) {A : Set K}
    (stable : ∀ x, e x ∈ A ↔ x ∈ A) (x : K) :
    ((∃ y ∈ A, y ≤ e x) ↔ ∃ y ∈ A, y ≤ x) ∧
    ((∃ y ∈ A, e x ≤ y) ↔ ∃ y ∈ A, x ≤ y) := by
  constructor
  all_goals
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,(stable z).mp hy,ord.le_iff_le.mp h⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨e y,(stable y).mpr hy,ord.monotone h⟩

include hO in
private theorem invariant_leftEnd (e : K ≃+* K) (ord : StrictMono e)
    {l : ValuativeIntervalEnd (K := K)} {r : Option (ValuativeIntervalEnd (K := K))}
    (nl : IsEndDisc O l.disc) (ne : (valuativeInterval (some l) r).Nonempty)
    (stable : ∀ x, e x ∈ valuativeInterval (some l) r ↔ x ∈ valuativeInterval (some l) r) :
    ∀ x, e x ∈ l.disc ↔ x ∈ l.disc := by
  have ray := upperClosure_valuativeInterval ne
  have inv (x : K) : e x ∈ {x | allowedAbove (some l) x} ↔ x ∈ {x | allowedAbove (some l) x} := by
    rw [← ray]; exact (invariant_orderClosure e ord stable x).1
  obtain ⟨D,b⟩ := l
  cases b
  · let U : Set K := {x | ∃ y ∈ D, x ≤ y}
    have invU (x : K) : e x ∈ U ↔ x ∈ U := by
      simpa [U, allowedAbove, not_lt] using not_congr (inv x)
    intro x
    change e x ∈ D ↔ x ∈ D
    rw [← IsEndDisc.eq_lowerEndClass_lowerRay O hO (show IsEndDisc O D from nl)]
    exact (invariant_endClass e ord invU x).2
  · have invU (x : K) : e x ∈ {t | ∃ y ∈ D, y ≤ t} ↔ x ∈ {t | ∃ y ∈ D, y ≤ t} := inv x
    intro x
    change e x ∈ D ↔ x ∈ D
    rw [← IsEndDisc.eq_lowerEndClass_upperRay O hO (show IsEndDisc O D from nl)]
    exact (invariant_endClass e ord invU x).1

include hO in
private theorem invariant_rightEnd (e : K ≃+* K) (ord : StrictMono e)
    {r : ValuativeIntervalEnd (K := K)} {l : Option (ValuativeIntervalEnd (K := K))}
    (nr : IsEndDisc O r.disc) (ne : (valuativeInterval l (some r)).Nonempty)
    (stable : ∀ x, e x ∈ valuativeInterval l (some r) ↔ x ∈ valuativeInterval l (some r)) :
    ∀ x, e x ∈ r.disc ↔ x ∈ r.disc := by
  have ray := lowerClosure_valuativeInterval ne
  have inv (x : K) : e x ∈ {x | allowedBelow (some r) x} ↔ x ∈ {x | allowedBelow (some r) x} := by
    rw [← ray]; exact (invariant_orderClosure e ord stable x).2
  obtain ⟨D,b⟩ := r
  cases b
  · let U : Set K := {x | ∃ y ∈ D, y ≤ x}
    have invU (x : K) : e x ∈ U ↔ x ∈ U := by
      simpa [U, allowedBelow, not_lt] using not_congr (inv x)
    intro x
    change e x ∈ D ↔ x ∈ D
    rw [← IsEndDisc.eq_lowerEndClass_upperRay O hO (show IsEndDisc O D from nr)]
    exact (invariant_endClass e ord invU x).1
  · have invU (x : K) : e x ∈ {t | ∃ y ∈ D, t ≤ y} ↔ x ∈ {t | ∃ y ∈ D, t ≤ y} := inv x
    intro x
    change e x ∈ D ↔ x ∈ D
    rw [← IsEndDisc.eq_lowerEndClass_lowerRay O hO (show IsEndDisc O D from nr)]
    exact (invariant_endClass e ord invU x).2

end GeneralizedEuler.Section3

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {L : Language} [L.Structure K]
  (O : ValuationSubring K) (hO : IsOrderConvex O)
  {F : OrderedFieldTerms (convexLanguage L)}
  (terms : letI := convexStructure O L; InterpretsOrderedFieldTerms (A := K) F)

include terms in
omit [IsStrictOrderedRing K] in
private theorem definable_value_ray (r : O.ValueGroup) :
    ValueDefinable (L := L) O univ (Ioi r) := by
  let := convexStructure O L
  obtain ⟨t,ht⟩ := O.valuation_surjective r
  have point : (univ : Set K).Definable₁ (convexLanguage L) {t} :=
    Set.Definable.singleton_of_mem _ (mem_univ t)
  have fiber : ValueDefinable (L := L) O univ {r} := by
    have d := definable_section_exists (P := (univ : Set K)) (definable_valuation_equality O terms) point false
    convert d using 1
    ext x
    simp [← ht]
  have d := (definable_value_bounds O univ terms.toInterpretsFieldTerms fiber false).compl
  rwa [show Ioi r = (lowerBounds {r})ᶜ by simp]

include terms in
omit [IsStrictOrderedRing K] in
private theorem uniform_value_test [DenselyOrdered O.ValueGroup] [NoMaxOrder O.ValueGroup]
    {I : Type*} {A : Set K} (e : I → K ≃+* K) (ring : ∀ i, RespectsValuationRing O O (e i).toRingHom)
    (stable : ∀ i x, e i x ∈ A ↔ x ∈ A) (trans : ∀ x ∈ A, ∀ y ∈ A, ∃ i, e i x = y)
    (step : O.ValueGroup) (large : 1 < step) (fix : ∀ i, valuationRingEquiv O (e i) (ring i) step = step)
    (square : ∀ r : O.ValueGroup, ∃ q, q*q = r)
    (cells : ∀ D, ValueDefinable (L := L) O univ D → ∃ C : Finset (Set O.ValueGroup),
      (∀ U ∈ C, IsUnaryCell U) ∧ D = ⋃ U ∈ C, U)
    (defA : letI := convexStructure O L; (univ : Set K).Definable₁ (convexLanguage L) A)
    (R : K → O.ValueGroup → Prop)
    (transport : ∀ i x r, R (e i x) (valuationRingEquiv O (e i) (ring i) r) ↔ R x r)
    (defR : letI := convexStructure O L;
      (univ : Set K).Definable₂ (convexLanguage L) {p | R p.1 (O.valuation p.2)}) :
    ∀ r x, x ∈ A → ∀ y ∈ A, R x r ↔ R y r := by
  let := convexStructure O L
  let bad := {r | (∃ x ∈ A, R x r) ∧ ∃ x ∈ A, ¬R x r}
  have defNot : (univ : Set K).Definable₂ (convexLanguage L)
      {p | ¬ R p.1 (O.valuation p.2)} := defR.compl
  have defBad : ValueDefinable (L := L) O univ bad :=
    (definable_section_exists defR defA true).inter (definable_section_exists defNot defA true)
  refine atomic_tests_with_value O A (fun i => (e i).toEquiv) stable trans
    (fun i => valuationRingEquiv O (e i) (ring i)) step large fix square R transport ?_
  rintro _ (rfl | ⟨r,rfl⟩)
  · exact cells bad defBad
  · exact cells (Ioi r \ bad) ((definable_value_ray O terms r).inter defBad.compl)

include hO terms in
/-- Classify a definable atom with a transitive family of valued-field
symmetries. The symmetries may fix disc codes while moving their centers
and radius representatives. -/
theorem atomic_shape_of_valuation_symmetries
    [DenselyOrdered O.ValueGroup] [NoMaxOrder O.ValueGroup]
    {I : Type*} {A : Set K} (e : I → K ≃+* K) (ord : ∀ i, StrictMono (e i))
    (ring : ∀ i, RespectsValuationRing O O (e i).toRingHom)
    (stable : ∀ i x, e i x ∈ A ↔ x ∈ A) (trans : ∀ x ∈ A, ∀ y ∈ A, ∃ i, e i x = y)
    (step : O.ValueGroup) (large : 1 < step) (fix : ∀ i, valuationRingEquiv O (e i) (ring i) step = step)
    (square : ∀ r : O.ValueGroup, ∃ q, q*q = r)
    (cells : ∀ D, ValueDefinable (L := L) O univ D → ∃ C : Finset (Set O.ValueGroup),
      (∀ U ∈ C, IsUnaryCell U) ∧ D = ⋃ U ∈ C, U)
    (defA : letI := convexStructure O L; (univ : Set K).Definable₁ (convexLanguage L) A)
    (ne : A.Nonempty) (holly : UnaryValuativeSet O A) : IsAtomicShape O A := by
  let := convexStructure O L
  let invariant : Set (Set K) := {D | ∀ i x, e i x ∈ D ↔ x ∈ D}
  let tests : Set (Set K) := {D | ∀ x ∈ A, ∀ y ∈ A, x ∈ D ↔ y ∈ D}
  have uniform : GeneratesType tests A := ⟨ne,fun _ h => h⟩
  have include_invariant : invariant ⊆ tests := by
    intro D d x hx y hy
    obtain ⟨i,hi⟩ := trans x hx y hy
    exact ((show e i x ∈ D ↔ x ∈ D from d i x).symm).trans (hi ▸ Iff.rfl)
  have atom : AtomicOver invariant A := ⟨stable,⟨ne,fun _ d => include_invariant d⟩⟩
  have first : firstComponent A ∈ invariant := fun i => invariant_firstComponent (e i) (ord i) (stable i)
  obtain ⟨pieces,hpieces,_⟩ := existsUnique_hollyDecomposition O hO holly
  have testVal (r : O.ValueGroup) : {x | O.valuation x = r} ∈ tests := by
    apply uniform_value_test O terms e ring stable trans step large fix square cells defA (fun x r => O.valuation x = r) _
      (definable_valuation_equality O terms) r
    intro i x s
    rw [← valuationRingEquiv_valuation O (e i) (ring i)]
    exact ⟨fun h => (valuationRingEquiv O (e i) (ring i)).injective h, congrArg _⟩
  obtain ⟨_,lo,hi,hl,hr,eqA⟩ := atomic_is_valuativeInterval O atom hpieces first
  have ends := atomic_interval_has_finite_ends O hO lo hi (eqA ▸ uniform) testVal
  obtain ⟨l,hl'⟩ := Option.isSome_iff_exists.mp ends.1
  obtain ⟨r,hr'⟩ := Option.isSome_iff_exists.mp ends.2
  subst lo hi A
  have hL := hl l rfl
  have hR := hr r rfl
  have invL (i : I) := invariant_leftEnd O hO (e i) (ord i) hL ne (stable i)
  have invR (i : I) := invariant_rightEnd O hO (e i) (ord i) hR ne (stable i)
  have mid : {x | ∃ y ∈ l.disc, ∃ z ∈ r.disc, 2*x < y+z} ∈ invariant := by
    intro i x
    constructor
    · rintro ⟨y,hy,z,hz,h⟩
      obtain ⟨a,rfl⟩ := (e i).surjective y
      obtain ⟨b,rfl⟩ := (e i).surjective z
      refine ⟨a,(invL i a).mp hy,b,(invR i b).mp hz,(ord i).lt_iff_lt.mp ?_⟩
      simpa only [map_mul,map_add,map_ofNat] using h
    · rintro ⟨a,ha,b,hb,h⟩
      exact ⟨e i a,(invL i a).mpr ha,e i b,(invR i b).mpr hb,by
        simpa only [map_mul,map_add,map_ofNat] using (ord i) h⟩
  have grow {D : Set K} (defD : (univ : Set K).Definable₁ (convexLanguage L) D)
      (invD : D ∈ invariant) (t : O.ValueGroup) : {x | ∃ a ∈ D, x ∈ openDisc O a t} ∈ tests := by
    apply uniform_value_test O terms e ring stable trans step large fix square cells defA
      (fun x r => ∃ a ∈ D, x ∈ openDisc O a r) _ (definable_open_thickening O terms defD) t
    intro i x s
    have cmp (a : K) : e i x ∈ openDisc O (e i a) (valuationRingEquiv O (e i) (ring i) s) ↔
        x ∈ openDisc O a s := by
      change O.valuation (e i x - e i a) < valuationRingEquiv O (e i) (ring i) s ↔ O.valuation (x-a) < s
      rw [← map_sub,← valuationRingEquiv_valuation O (e i) (ring i)]
      exact (valuationRingEquiv O (e i) (ring i)).toOrderIso.lt_iff_lt
    constructor
    · rintro ⟨a,ha,hx⟩
      obtain ⟨b,rfl⟩ := (e i).surjective a
      exact ⟨b,(invD i b).mp ha,(cmp b).mp hx⟩
    · rintro ⟨b,hb,hx⟩
      exact ⟨e i b,(invD i b).mpr hb,(cmp b).mpr hx⟩
  exact atomic_shape_of_bounded_ends O hO hL hR l.included r.included uniform
    (include_invariant invL) (include_invariant invR) (include_invariant mid)
    (grow (definable₁_leftEndDisc O hO terms hL ne defA) invL)
    (grow (definable₁_rightEndDisc O hO terms hR ne defA) invR)

end GeneralizedEuler.Section3
