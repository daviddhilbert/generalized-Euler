module

public import Section5.UnaryNormalization
public import Section5.DefinableOpenDiscTests
public import Section5.DefinableCovers
public import Section3.MixedPartitions
import all Section3.PolydiscImages

/-! The fixed-base mixed disc partition from Section 3 gives the
chart input for normalizing a unary bijection. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language} [L.Structure K] {E : Type*}
  (O : ValuationSubring K) [L.Structure (Residue O)]
  (hO : IsOrderConvex O) (power : E → RV0 O → RV0 O)
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))
  [DenselyOrdered O.ValueGroup] {m n : ℕ}
  {A : Set (K × (Fin m → RV0 O))} {B : Set (K × (Fin n → RV0 O))} (e : A ≃ B)

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O
local notation "U" => MixedVariables 1 Empty

omit [DenselyOrdered O.ValueGroup] in
/-- Failure of the point-or-open conclusion is a first-order condition
on the parameters, center and radius of the disc. -/
theorem bad_unary_image_discs_definable {P : TCsort → Type}
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (A : SortedAssignment Z P → Set K) (f : SortedAssignment Z P → K → K)
    (graph : SortedDefinableOver 𝓜 S.carrier
      {v : SortedAssignment Z (SumVariables (SumVariables P U) U) |
        let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
        v .vf (.inl (.inr 0)) ∈ A p ∧ f p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)}) :
    SortedDefinableOver 𝓜 S.carrier
      {w : SortedAssignment Z (SumVariables P (MixedVariables 2 Empty)) |
        let p : SortedAssignment Z P := fun s i => w s (.inl i)
        let D := openDisc O (w .vf (.inr 0)) (O.valuation (w .vf (.inr 1)))
        w .vf (.inr 1) ≠ 0 ∧ D ⊆ A p ∧ ¬ IsPointOrOpen O (f p '' D)} := by
  let W := SumVariables P (MixedVariables 2 Empty)
  let parameters (w : SortedAssignment Z W) : SortedAssignment Z P := fun s i => w s (.inl i)
  let D (w : SortedAssignment Z W) := openDisc O (w .vf (.inr 0)) (O.valuation (w .vf (.inr 1)))
  let G := SumVariables (SumVariables P U) U
  let renDom : ∀ s, SumVariables P U s → SumVariables W U s :=
    fun _ => Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have dom : SortedDefinableOver 𝓜 S.carrier
      {v : SortedAssignment Z (SumVariables W U) | v .vf (.inr 0) ∈ A (parameters (fun s i => v s (.inl i)))} := by
    have raw := (definable_project_mixed graph).pullback_relabel renDom
    convert raw using 1
    ext v
    let p := parameters (fun s i => v s (.inl i))
    let x := v .vf (.inr 0)
    change x ∈ A p ↔ ∃ y : fieldAssignment 1 Z, x ∈ A p ∧ f p x = y .vf 0
    exact ⟨fun hx => ⟨fieldTupleAssignment (fun _ => f p x), hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  have ball := represented_openDisc_definable O hO power S F minusOne hm hF (V := SumVariables W U)
    (.inr 0) (.inl (.inr 0)) (.inl (.inr 1))
  have sub : SortedDefinableOver 𝓜 S.carrier {w : SortedAssignment Z W | D w ⊆ A (parameters w)} := by
    have raw := definable_forall_assignments (ball.compl.union dom)
    convert raw using 1
    ext w
    change D w ⊆ A (parameters w) ↔ ∀ y : fieldAssignment 1 Z, y .vf 0 ∉ D w ∨ y .vf 0 ∈ A (parameters w)
    exact ⟨fun h y => or_iff_not_imp_left.mpr (fun hy => h (of_not_not hy)),
      fun h y hy => (h (fieldTupleAssignment (fun _ => y))).resolve_left (fun hn => hn hy)⟩
  let renGraph : ∀ s, G s → SumVariables (SumVariables W U) U s :=
    fun _ => Sum.elim (Sum.elim (.inl ∘ .inl ∘ .inl) Sum.inr) (Sum.inl ∘ Sum.inr)
  let renBall : ∀ s, SumVariables W U s → SumVariables (SumVariables W U) U s :=
    fun _ => Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let I (v : SortedAssignment Z (SumVariables W U)) :=
    v .vf (.inr 0) ∈ f (parameters (fun s i => v s (.inl i))) ''
      (D (fun s i => v s (.inl i)) ∩ A (parameters (fun s i => v s (.inl i))))
  have defI : SortedDefinableOver 𝓜 S.carrier {v | I v} := by
    have raw := definable_project_mixed ((graph.pullback_relabel renGraph).inter (ball.pullback_relabel renBall))
    convert raw using 1
    ext v
    let w : SortedAssignment Z W := fun s i => v s (.inl i)
    change I v ↔ ∃ x : fieldAssignment 1 Z,
      (x .vf 0 ∈ A (parameters w) ∧ f (parameters w) (x .vf 0) = v .vf (.inr 0)) ∧ x .vf 0 ∈ D w
    exact ⟨fun ⟨x, ⟨hx, ha⟩, he⟩ => ⟨fieldTupleAssignment (fun _ => x), ⟨ha, he⟩, hx⟩,
      fun ⟨x, ⟨ha, he⟩, hx⟩ => ⟨x .vf 0, ⟨hx, ha⟩, he⟩⟩
  have openI := unary_openDisc_fiber_definable O hO power S F minusOne hm hF _ defI
  have pointI := unary_point_fiber_definable O hO power S _ defI
  have nz := (field_eq_zero_definable O hO power S (V := W) (.inr 1)).compl
  convert nz.inter (sub.inter (pointI.union openI).compl) using 1
  ext w
  change (_ ∧ D w ⊆ A (parameters w) ∧ ¬ IsPointOrOpen O (f (parameters w) '' D w)) ↔ _
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
  refine and_congr_right (fun _ => and_congr_right (fun inc => not_congr ?_))
  let Y := f (parameters w) '' (D w ∩ A (parameters w))
  change IsPointOrOpen O (f (parameters w) '' D w) ↔
    (∃ c, ∀ a : fieldAssignment 1 Z, a .vf 0 ∈ Y ↔ a .vf 0 = c) ∨
    (∃ c r, r ≠ 0 ∧ ∀ a : fieldAssignment 1 Z, a .vf 0 ∈ Y ↔ a .vf 0 ∈ openDisc O c r)
  dsimp only [Y]
  rw [Set.inter_eq_left.mpr inc]
  unfold IsPointOrOpen
  constructor
  · rintro (⟨c, eq⟩ | ⟨c, r, hr, eq⟩)
    · exact Or.inl ⟨c, fun a => by rw [eq]; rfl⟩
    · exact Or.inr ⟨c, r, hr, fun a => by rw [eq]⟩
  · rintro (⟨c, eq⟩ | ⟨c, r, hr, eq⟩)
    · exact Or.inl ⟨c, Set.ext (fun x => eq (fieldTupleAssignment (fun _ => x)))⟩
    · exact Or.inr ⟨c, r, hr, Set.ext (fun x => eq (fieldTupleAssignment (fun _ => x)))⟩

omit [DenselyOrdered O.ValueGroup] in
/-- The bad discs in a definable family can be met by one finite set
of base centers, as soon as each bad disc meets the base. The tests name
only the center from the base, even when the family has RV parameters. -/
theorem finite_base_centers_for_disc_family {P : TCsort → Type}
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (sat : RealizesFinitelySatisfiableTypes 𝓜 (WithBase S.carrier (SumVariables P (MixedVariables 2 Empty)))
      (BaseAssignments S.carrier (SumVariables P (MixedVariables 2 Empty))))
    (D : Set (SortedAssignment (CanonicalSort O) (SumVariables P (MixedVariables 2 Empty))))
    (defD : SortedDefinableOver 𝓜 S.carrier D)
    (point : ∀ w ∈ D, ∃ a : S.carrier .vf,
      a.val ∈ openDisc O (w .vf (.inr 0)) (O.valuation (w .vf (.inr 1)))) :
    ∃ C : Finset (S.carrier .vf), ∀ w ∈ D, ∃ a ∈ C,
      a.val ∈ openDisc O (w .vf (.inr 0)) (O.valuation (w .vf (.inr 1))) := by
  let V := SumVariables P (MixedVariables 2 Empty)
  let T := SumVariables (MixedVariables 1 Empty) V
  let B (a : S.carrier .vf) := {w : SortedAssignment (CanonicalSort O) V |
    a.val ∈ openDisc O (w .vf (.inr 0)) (O.valuation (w .vf (.inr 1)))}
  have defB (a : S.carrier .vf) : SortedDefinableOver 𝓜 S.carrier (B a) := by
    obtain ⟨φ, hφ⟩ := represented_openDisc_definable O hO power S F minusOne hm hF (V := T)
      (.inl 0) (.inr (.inr 0)) (.inr (.inr 1))
    let ren : ∀ s, WithBase S.carrier T s → WithBase S.carrier V s
      | .vf => Sum.elim Sum.inl (Sum.elim (fun _ => .inl a) Sum.inr)
      | .rv => Sum.elim Sum.inl (Sum.elim Empty.elim Sum.inr)
    refine ⟨φ.relabel ren, fun w => ?_⟩
    rw [φ.realize_relabel]
    let p := appendAssignments (fieldTupleAssignment (n := 1) (fun _ => a.val)) w
    have eq : (fun s => Sum.elim Subtype.val (w s) ∘ ren s) = fun s => Sum.elim Subtype.val (p s) := by
      funext s i
      rcases i with c | (q | i)
      · cases s <;> rfl
      · cases s
        · rfl
        · exact q.elim
      · cases s <;> rfl
    rw [eq]
    exact hφ p
  exact finite_definable_cover sat D defD B defB point

/-- One finite list of centers works for the entire unary family.
The pieces record equality to the centers, so no open disc contained
in a piece can contain one of them. -/
theorem unary_disc_image_partition_of_disjoint_base {P : TCsort → Type}
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (sat : RealizesFinitelySatisfiableTypes 𝓜 (WithBase S.carrier (SumVariables P (MixedVariables 2 Empty)))
      (BaseAssignments S.carrier (SumVariables P (MixedVariables 2 Empty))))
    (A : SortedAssignment Z P → Set K) (f : SortedAssignment Z P → K → K)
    (graph : SortedDefinableOver 𝓜 S.carrier
      {v : SortedAssignment Z (SumVariables (SumVariables P U) U) |
        let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
        v .vf (.inl (.inr 0)) ∈ A p ∧ f p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)})
    (disjointImage : ∀ p c r, r ≠ 0 → openDisc O c r ⊆ A p →
      Disjoint (S.carrier .vf) (openDisc O c r) → IsPointOrOpen O (f p '' openDisc O c r)) :
    ∃ (I : Type) (_ : Finite I) (code : K → I),
      (∀ i, SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | code (v .vf 0) = i}) ∧
      ∀ p i c r, r ≠ 0 → openDisc O c r ⊆ {x ∈ A p | code x = i} →
        IsPointOrOpen O (f p '' openDisc O c r) := by
  classical
  have defBad := bad_unary_image_discs_definable O hO power S F minusOne hm hF A f graph
  obtain ⟨C, hits⟩ := finite_base_centers_for_disc_family O hO power S F minusOne hm hF sat _ defBad (by
    intro w ⟨hz, sub, bad⟩
    by_contra! no
    exact bad (disjointImage _ _ _ ((map_ne_zero O.valuation).2 hz) sub
      (Set.disjoint_left.mpr (fun x hx => no ⟨x, hx⟩))))
  let e := Fintype.equivFin C
  let code (x : K) (a : Fin (Fintype.card C)) : Bool := decide (x = (e.symm a).val.val)
  refine ⟨Fin (Fintype.card C) → Bool, inferInstance, code, ?_, ?_⟩
  · intro i
    have defTest (a : Fin (Fintype.card C)) : SortedDefinableOver 𝓜 S.carrier
        {v : fieldAssignment 1 Z | code (v .vf 0) a = i a} := by
      let t := (e.symm a).val
      have test : SortedDefinableOver 𝓜 S.carrier
          {v : fieldAssignment 1 Z | v .vf 0 = t.val} :=
        ⟨.equal (.var (.inr 0)) (.var (.inl t)), fun _ => Iff.rfl⟩
      cases h : i a
      · convert test.compl using 1
        ext v
        change (decide (v .vf 0 = t.val) = false) ↔ v .vf 0 ≠ t.val
        exact decide_eq_false_iff_not
      · convert test using 1
        ext v
        change decide (v .vf 0 = t.val) = true ↔ v .vf 0 = t.val
        simp only [decide_eq_true_eq]
    convert SortedDefinableOver.iInter defTest using 1
    ext v
    exact ⟨fun eq => Set.mem_iInter.mpr (congrFun eq), fun h => funext (Set.mem_iInter.mp h)⟩
  · intro p i c r hr sub
    by_contra bad
    obtain ⟨b, hb⟩ := O.valuation_surjective r
    let w := appendAssignments p (fieldTupleAssignment ![c, b])
    have hw : w ∈ {w : SortedAssignment Z (SumVariables P (MixedVariables 2 Empty)) |
        let q : SortedAssignment Z P := fun s j => w s (.inl j)
        let D := openDisc O (w .vf (.inr 0)) (O.valuation (w .vf (.inr 1)))
        w .vf (.inr 1) ≠ 0 ∧ D ⊆ A q ∧ ¬ IsPointOrOpen O (f q '' D)} := by
      change b ≠ 0 ∧ openDisc O c (O.valuation b) ⊆ A p ∧
        ¬ IsPointOrOpen O (f p '' openDisc O c (O.valuation b))
      rw [hb]
      exact ⟨(map_ne_zero O.valuation).mp (hb.trans_ne hr), fun x hx => (sub hx).1, bad⟩
    obtain ⟨a, ha, inside⟩ := hits w hw
    change a.val ∈ openDisc O c (O.valuation b) at inside
    rw [hb] at inside
    have same : ∀ x ∈ openDisc O c r, x = a.val := by
      intro x hx
      have eq := congrFun ((sub hx).2.trans ((sub inside).2.symm)) (e ⟨a, ha⟩)
      simpa [code] using eq
    obtain ⟨x, hx, y, hy, ne⟩ := openDisc_nontrivial O c hr
    exact ne ((same x hx).trans (same y hy).symm)

theorem unary_chart_partition_of_mixed_disc_partition {I J : Type} [Finite I] [Finite J]
    (f : K × (Fin m → RV0 O) → K × (Fin n → RV0 O))
    (g : K × (Fin n → RV0 O) → K × (Fin m → RV0 O))
    (evalF : ∀ x : A, f x.val = (e x).val) (evalG : ∀ y : B, g y.val = (e.symm y).val)
    (graph : UnaryMixedGraphDefinable O hO power S e)
    (leftIndex : K × (Fin m → RV0 O) → (Fin n → RV0 O) → I)
    (rightIndex : K × (Fin n → RV0 O) → (Fin m → RV0 O) → J)
    (dLeft : ∀ i, SortedDefinableOver 𝓜 S.carrier {v : SortedAssignment (CanonicalSort O) (MixedGraphVars m n) |
      leftIndex (mixedInput v) (mixedOutput v).2 = i})
    (dRight : ∀ j, SortedDefinableOver 𝓜 S.carrier {v : SortedAssignment (CanonicalSort O) (MixedGraphVars m n) |
      rightIndex (mixedOutput v) (mixedInput v).2 = j})
    (forward : ∀ t s i c r, r ≠ 0 → openDisc O c r ⊆
      {x | (x,t) ∈ A ∧ (f (x,t)).2 = s ∧ leftIndex (x,t) s = i} →
      IsPointOrOpen O ((fun x => (f (x,t)).1) '' openDisc O c r))
    (back : ∀ s t j c r, r ≠ 0 → openDisc O c r ⊆
      {y | (y,s) ∈ B ∧ (g (y,s)).2 = t ∧ rightIndex (y,s) t = j} →
      IsPointOrOpen O ((fun y => (g (y,s)).1) '' openDisc O c r)) :
    Nonempty (UnaryChartPartition O hO power S e (I × J)) := by
  have maps : Set.MapsTo f A B := by
    intro x hx
    rw [evalF ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).property
  have backMaps : Set.MapsTo g B A := by
    intro y hy
    rw [evalG ⟨y,hy⟩]
    exact (e.symm ⟨y,hy⟩).property
  have on : Set.BijOn f A B := by
    refine ⟨maps,?_,?_⟩
    · intro x hx y hy he
      exact congrArg Subtype.val (e.injective (Subtype.ext ((evalF ⟨x,hx⟩).symm.trans
        (he.trans (evalF ⟨y,hy⟩)))))
    · intro y hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨x.val,x.property,(evalF x).trans (congrArg Subtype.val hx)⟩
  have inv : Set.InvOn g f A B := by
    constructor
    · intro x hx
      have hx' : f x ∈ B := maps hx
      have e₁ : e ⟨x,hx⟩ = ⟨f x,hx'⟩ := Subtype.ext (evalF ⟨x,hx⟩).symm
      change g (f x) = x
      rw [evalG ⟨f x,hx'⟩,← e₁,e.symm_apply_apply]
    · intro y hy
      have hy' : g y ∈ A := backMaps hy
      have e₂ : e.symm ⟨y,hy⟩ = ⟨g y,hy'⟩ := Subtype.ext (evalG ⟨y,hy⟩).symm
      change f (g y) = y
      rw [evalF ⟨g y,hy'⟩,← e₂,e.apply_symm_apply]
  let W := SumVariables (MixedVariables 1 (Fin m)) (MixedVariables 1 (Fin n))
  let vars : ∀ s, W s → MixedGraphVars m n s
    | .vf => Sum.elim (fun _ => .inl ()) (fun _ => .inr ⟨rfl⟩)
    | .rv => Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
  have defG : SortedDefinableOver 𝓜 S.carrier
      {w : SortedAssignment (CanonicalSort O) (MixedGraphVars m n) | mixedInput w ∈ A ∧ f (mixedInput w) = mixedOutput w} := by
    unfold UnaryMixedGraphDefinable DefinableRelation at graph
    convert graph.pullback_relabel vars using 1
    ext w
    change (mixedInput w ∈ A ∧ f (mixedInput w) = mixedOutput w) ↔
      ∃ ha : mixedInput w ∈ A, (e ⟨mixedInput w,ha⟩).val = mixedOutput w
    exact ⟨fun ⟨h,eq⟩ => ⟨h,(evalF ⟨_,h⟩).symm.trans eq⟩,
      fun ⟨h,eq⟩ => ⟨h,(evalF ⟨_,h⟩).trans eq⟩⟩
  obtain ⟨P,cover,defP,chart⟩ := definable_mixed_discToDisc_partition 𝓜 S.carrier O A B f g on inv defG
    leftIndex rightIndex dLeft dRight forward back
  refine ⟨⟨P,fun x => cover x.val x.property,?_,?_⟩⟩
  · intro i
    let ren : ∀ s, MixedVars m s → MixedVariables 1 (Fin m) s
      | .vf => fun _ => 0
      | .rv => id
    exact (defP i).2.pullback_relabel ren
  · intro i t s
    let D := {x | (x,t) ∈ P i ∧ (f (x,t)).2 = s}
    let F := fun x => (f (x,t)).1
    let G := fun y => (g (y,s)).1
    have eq : unaryChartSourceFiber O e (P i) t s = D := by
      ext x
      constructor
      · rintro ⟨z,eq,hz,he⟩
        exact ⟨eq ▸ hz,by rw [← eq,evalF z]; exact he⟩
      · rintro ⟨hx,hf⟩
        let z : A := ⟨(x,t),(defP i).1 hx⟩
        exact ⟨z,rfl,hx,(congrArg Prod.snd (evalF z)).symm.trans hf⟩
    refine ⟨F,G,eq.symm ▸ chart i t s,?_⟩
    intro x hx ht hs
    have eq : (x.val.1,t) = x.val := Prod.ext rfl ht.symm
    change (f (x.val.1,t)).1 = (e x).val.1
    rw [eq,evalF x]

/-- A mixed bijection has a fixed-base chart partition once both directions
take base-disjoint open discs to a point or an open disc in each label fiber. -/
theorem unary_chart_partition_of_disjoint_base
    (F : FieldTerms (convexLanguage L)) (minusOne : L.Term Empty)
    (hm : minusOne.realize (Empty.elim : Empty → K) = -1)
    (hF : letI := convexStructure O L; InterpretsFieldTerms (K := K) F)
    (sat : RealizesFinitelySatisfiableTypes 𝓜
      (WithBase S.carrier (SumVariables (RVVariables (Fin m ⊕ Fin n)) (MixedVariables 2 Empty)))
      (BaseAssignments S.carrier (SumVariables (RVVariables (Fin m ⊕ Fin n)) (MixedVariables 2 Empty))))
    (f : K × (Fin m → RV0 O) → K × (Fin n → RV0 O))
    (g : K × (Fin n → RV0 O) → K × (Fin m → RV0 O))
    (evalF : ∀ x : A, f x.val = (e x).val) (evalG : ∀ y : B, g y.val = (e.symm y).val)
    (graph : UnaryMixedGraphDefinable O hO power S e)
    (image : let P := RVVariables (Fin m ⊕ Fin n)
      ∀ (D : SortedAssignment Z P → Set K) (h : SortedAssignment Z P → K → K),
        SortedDefinableOver 𝓜 S.carrier
          {v : SortedAssignment Z (SumVariables (SumVariables P U) U) |
            let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
            v .vf (.inl (.inr 0)) ∈ D p ∧ h p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)} →
        ∀ p c r, r ≠ 0 → openDisc O c r ⊆ D p → Disjoint (S.carrier .vf) (openDisc O c r) →
          IsPointOrOpen O (h p '' openDisc O c r)) :
    ∃ (I : Type) (_ : Finite I), Nonempty (UnaryChartPartition O hO power S e I) := by
  let P := RVVariables (Fin m ⊕ Fin n)
  let V := SumVariables (SumVariables P U) U
  let W := SumVariables (MixedVariables 1 (Fin m)) (MixedVariables 1 (Fin n))
  let left (p : SortedAssignment Z P) := p .rv ∘ Sum.inl
  let right (p : SortedAssignment Z P) := p .rv ∘ Sum.inr
  let A' (p : SortedAssignment Z P) := {x | (x,left p) ∈ A ∧ (f (x,left p)).2 = right p}
  let B' (p : SortedAssignment Z P) := {y | (y,right p) ∈ B ∧ (g (y,right p)).2 = left p}
  let F' (p : SortedAssignment Z P) (x : K) := (f (x,left p)).1
  let G' (p : SortedAssignment Z P) (y : K) := (g (y,right p)).1
  let ren (flip : Bool) (s : TCsort) : W s → V s :=
    match s with
    | .vf => if flip then Sum.elim (fun _ => .inr 0) (fun _ => .inl (.inr 0))
        else Sum.elim (fun _ => .inl (.inr 0)) (fun _ => .inr 0)
    | .rv => fun j => .inl (.inl j)
  have source : SortedDefinableOver 𝓜 S.carrier
      {v : SortedAssignment Z V | let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
        v .vf (.inl (.inr 0)) ∈ A' p ∧ F' p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)} := by
    have raw := graph.pullback_relabel (ren false)
    convert raw using 1
    ext v
    let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
    let x := (v .vf (.inl (.inr 0)), left p)
    let y := (v .vf (.inr 0), right p)
    change (x ∈ A ∧ (f x).2 = y.2) ∧ (f x).1 = y.1 ↔ ∃ hx : x ∈ A, (e ⟨x,hx⟩).val = y
    exact ⟨fun ⟨⟨hx, ht⟩, hf⟩ => ⟨hx, (evalF ⟨x,hx⟩).symm.trans (Prod.ext hf ht)⟩,
      fun ⟨hx, he⟩ => ⟨⟨hx, congrArg Prod.snd ((evalF ⟨x,hx⟩).trans he)⟩,
        congrArg Prod.fst ((evalF ⟨x,hx⟩).trans he)⟩⟩
  have target : SortedDefinableOver 𝓜 S.carrier
      {v : SortedAssignment Z V | let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
        v .vf (.inl (.inr 0)) ∈ B' p ∧ G' p (v .vf (.inl (.inr 0))) = v .vf (.inr 0)} := by
    have raw := graph.pullback_relabel (ren true)
    convert raw using 1
    ext v
    let p : SortedAssignment Z P := fun s i => v s (.inl (.inl i))
    let x := (v .vf (.inr 0), left p)
    let y := (v .vf (.inl (.inr 0)), right p)
    change (y ∈ B ∧ (g y).2 = x.2) ∧ (g y).1 = x.1 ↔ ∃ hx : x ∈ A, (e ⟨x,hx⟩).val = y
    have inv : (∃ hy : y ∈ B, (e.symm ⟨y,hy⟩).val = x) ↔ ∃ hx : x ∈ A, (e ⟨x,hx⟩).val = y := by
      constructor
      · rintro ⟨hy, he⟩
        have hx := he ▸ (e.symm ⟨y,hy⟩).property
        have h : (⟨x,hx⟩ : A) = e.symm ⟨y,hy⟩ := Subtype.ext he.symm
        exact ⟨hx, congrArg Subtype.val ((congrArg e h).trans (e.apply_symm_apply ⟨y,hy⟩))⟩
      · rintro ⟨hx, he⟩
        have hy := he ▸ (e ⟨x,hx⟩).property
        have h : (⟨y,hy⟩ : B) = e ⟨x,hx⟩ := Subtype.ext he.symm
        exact ⟨hy, congrArg Subtype.val ((congrArg e.symm h).trans (e.symm_apply_apply ⟨x,hx⟩))⟩
    refine Iff.trans ?_ inv
    exact ⟨fun ⟨⟨hy, ht⟩, hg⟩ => ⟨hy, (evalG ⟨y,hy⟩).symm.trans (Prod.ext hg ht)⟩,
      fun ⟨hy, he⟩ => ⟨⟨hy, congrArg Prod.snd ((evalG ⟨y,hy⟩).trans he)⟩,
        congrArg Prod.fst ((evalG ⟨y,hy⟩).trans he)⟩⟩
  obtain ⟨I, fi, l, defL, goodL⟩ := unary_disc_image_partition_of_disjoint_base O hO power S F minusOne hm hF
    sat A' F' source (image A' F' source)
  obtain ⟨J, fj, r, defR, goodR⟩ := unary_disc_image_partition_of_disjoint_base O hO power S F minusOne hm hF
    sat B' G' target (image B' G' target)
  let labels (t : Fin m → RV0 O) (s : Fin n → RV0 O) : SortedAssignment Z P
    | .vf => PEmpty.elim
    | .rv => Sum.elim t s
  let getLeft : ∀ s, U s → MixedGraphVars m n s
    | .vf => fun _ => .inl ()
    | .rv => Empty.elim
  let getRight : ∀ s, U s → MixedGraphVars m n s
    | .vf => fun _ => .inr ⟨rfl⟩
    | .rv => Empty.elim
  refine ⟨I × J, inferInstance, unary_chart_partition_of_mixed_disc_partition O hO power S e f g evalF evalG graph
    (fun x _ => l x.1) (fun y _ => r y.1) (fun i => (defL i).pullback_relabel getLeft)
    (fun j => (defR j).pullback_relabel getRight) ?_ ?_⟩
  · intro t s i c q hq sub
    exact goodL (labels t s) i c q hq (fun x hx => ⟨⟨(sub hx).1,(sub hx).2.1⟩,(sub hx).2.2⟩)
  · intro s t j c q hq sub
    exact goodR (labels t s) j c q hq (fun x hx => ⟨⟨(sub hx).1,(sub hx).2.1⟩,(sub hx).2.2⟩)

end GeneralizedEuler.Section5
