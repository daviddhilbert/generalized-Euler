module

public import Section3.CanonicalOrientation
public import Section3.CanonicalDifferentialPolynomial
public import Section3.FixedBaseDerivativeFailure
import all Section3.CanonicalDifferentialPolynomial
import all Section3.FixedBaseDerivativeFailure
import all Section3.RegularOrientation
import all Section2.SortedStructure
import all Section2.SortedSyntax
import all Section2.RecoveredValuedField
import all Section2.ResidueTopology

set_option linter.style.haveILetI false

/-! Corollary 3.33 over the original base. The exceptional set of the
canonical orientation theorem uses arbitrary residue parameters. Its
complement contains the interior of the intrinsic sign locus, which is
defined over the original names. -/

public section

namespace GeneralizedEuler.Section3

open GeneralizedEuler.Section2 FirstOrder FirstOrder.Language Set

universe u a z

section Support

variable {L : Language.{u,u}} {E : Type u}

/-- The value of a sorted term depends on finitely many variables. -/
theorem SortedTerm.exists_finite_support {Var : TCsort → Type a} {s : TCsort}
    (t : SortedTerm L E Var s) :
    ∃ S : ∀ r, Set (Var r), (∀ r, (S r).Finite) ∧
      ∀ {X : TCsort → Type z} (M : SortedStructure L E X) (w w' : ∀ r, Var r → X r),
        (∀ r, ∀ x ∈ S r, w r x = w' r x) → t.realize M w = t.realize M w' := by
  induction t with
  | @var s x =>
    refine ⟨fun r => {y | ∃ h : s = r, y = h ▸ x},fun r => ?_,fun M w w' agree => ?_⟩
    · refine Set.Subsingleton.finite (fun y hy y' hy' => ?_)
      obtain ⟨h,rfl⟩ := hy
      obtain ⟨h',rfl⟩ := hy'
      rfl
    · exact agree s x ⟨rfl,rfl⟩
  | app f ts ih =>
    choose S fin good using ih
    refine ⟨fun r => ⋃ i, S i r,fun r => Set.finite_iUnion (fun i => fin i r),
      fun M w w' agree => ?_⟩
    simp only [SortedTerm.realize]
    congr 1
    funext i
    exact good i M w w' (fun r x hx => agree r x (mem_iUnion_of_mem i hx))

/-- The truth value of a sorted formula depends on finitely many free
variables of each sort. -/
theorem SortedFormula.exists_finite_support {Var : TCsort → Type a}
    (φ : SortedFormula L E Var) :
    ∃ S : ∀ r, Set (Var r), (∀ r, (S r).Finite) ∧
      ∀ {X : TCsort → Type z} (M : SortedStructure L E X) (w w' : ∀ r, Var r → X r),
        (∀ r, ∀ x ∈ S r, w r x = w' r x) → (φ.realize M w ↔ φ.realize M w') := by
  induction φ with
  | falsum => exact ⟨fun _ => ∅,fun _ => finite_empty,fun _ _ _ _ => Iff.rfl⟩
  | equal t t' =>
    obtain ⟨S,fin,good⟩ := SortedTerm.exists_finite_support.{u,a,z} t
    obtain ⟨S',fin',good'⟩ := SortedTerm.exists_finite_support.{u,a,z} t'
    refine ⟨fun r => S r ∪ S' r,fun r => (fin r).union (fin' r),fun M w w' agree => ?_⟩
    simp only [SortedFormula.realize]
    rw [good M w w' (fun r x hx => agree r x (Or.inl hx)),
      good' M w w' (fun r x hx => agree r x (Or.inr hx))]
  | rel q ts =>
    choose S fin good using fun i => SortedTerm.exists_finite_support.{u,a,z} (ts i)
    refine ⟨fun r => ⋃ i, S i r,fun r => Set.finite_iUnion (fun i => fin i r),
      fun M w w' agree => ?_⟩
    simp only [SortedFormula.realize]
    have eq : (fun i => (ts i).realize M w) = (fun i => (ts i).realize M w') :=
      funext fun i => good i M w w' (fun r x hx => agree r x (mem_iUnion_of_mem i hx))
    rw [eq]
  | imp φ ψ hφ hψ =>
    obtain ⟨S,fin,good⟩ := hφ
    obtain ⟨S',fin',good'⟩ := hψ
    refine ⟨fun r => S r ∪ S' r,fun r => (fin r).union (fin' r),fun M w w' agree => ?_⟩
    simp only [SortedFormula.realize]
    rw [good M w w' (fun r x hx => agree r x (Or.inl hx)),
      good' M w w' (fun r x hx => agree r x (Or.inr hx))]
  | all s φ ih =>
    obtain ⟨S,fin,good⟩ := ih
    refine ⟨fun r => Sum.inl ⁻¹' S r,fun r => (fin r).preimage Sum.inl_injective.injOn,
      fun M w w' agree => ?_⟩
    simp only [SortedFormula.realize]
    refine forall_congr' fun x => good M _ _ (fun r y hy => ?_)
    rcases y with y | ⟨h⟩
    · exact agree r y hy
    · rfl

end Support

section Terms

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] {E : Type u} (power : E → RV0 O → RV0 O)

local notation "M₀" => canonicalStructure (L := L) O hO power

/-- An ordinary field term, written with the VF symbols of the sorted
language. -/
def liftFieldTerm {W : TCsort → Type u} {α : Type*} (names : α → SortedTerm L E W .vf) :
    L.Term α → SortedTerm L E W .vf
  | .var i => names i
  | .func f ts => .app (.vf f) (expandHomogeneousArgs (fun i => liftFieldTerm names (ts i)))

theorem realize_liftFieldTerm {W : TCsort → Type u} {α : Type*}
    (names : α → SortedTerm L E W .vf) (t : L.Term α) (w : ∀ s, W s → CanonicalSort O s) :
    (liftFieldTerm names t).realize M₀ w = t.realize (fun i => (names i).realize M₀ w) := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change Structure.funMap f (homogeneousArgs (fun j =>
      (expandHomogeneousArgs (fun i => liftFieldTerm names (ts i)) j).realize M₀ w)) = _
    rw [homogeneousArgs_map,homogeneousArgs_expand]
    exact congrArg _ (funext ih)

variable {W : TCsort → Type u} (F : OrderedFieldTerms L)

def vfZeroTerm : SortedTerm L E W .vf := liftFieldTerm Empty.elim F.zero
def vfOneTerm : SortedTerm L E W .vf := liftFieldTerm Empty.elim F.one
def vfSubTerm (x y : SortedTerm L E W .vf) : SortedTerm L E W .vf :=
  liftFieldTerm (Fin.cases x (fun _ => y)) F.sub
def vfMulTerm (x y : SortedTerm L E W .vf) : SortedTerm L E W .vf :=
  liftFieldTerm (Fin.cases x (fun _ => y)) F.mul
def vfAddTerm (x y : SortedTerm L E W .vf) : SortedTerm L E W .vf :=
  vfSubTerm F x (vfSubTerm F (vfZeroTerm F) y)

variable {F} (hF : InterpretsOrderedFieldTerms (A := K) F) (w : ∀ s, W s → CanonicalSort O s)

include hF

theorem realize_vfZeroTerm : (vfZeroTerm (E := E) (W := W) F).realize M₀ w = 0 := by
  rw [vfZeroTerm,realize_liftFieldTerm]
  exact Subsingleton.elim (fun i : Empty => (Empty.elim i : SortedTerm L E W .vf).realize M₀ w)
    (Empty.elim : Empty → K) ▸ hF.zero

theorem realize_vfOneTerm : (vfOneTerm (E := E) (W := W) F).realize M₀ w = 1 := by
  rw [vfOneTerm,realize_liftFieldTerm]
  exact Subsingleton.elim (fun i : Empty => (Empty.elim i : SortedTerm L E W .vf).realize M₀ w)
    (Empty.elim : Empty → K) ▸ hF.one

theorem realize_vfSubTerm (x y : SortedTerm L E W .vf) :
    (vfSubTerm F x y).realize M₀ w = x.realize M₀ w - y.realize M₀ w := by
  rw [vfSubTerm,realize_liftFieldTerm,hF.sub]
  rfl

theorem realize_vfMulTerm (x y : SortedTerm L E W .vf) :
    (vfMulTerm F x y).realize M₀ w = x.realize M₀ w * y.realize M₀ w := by
  rw [vfMulTerm,realize_liftFieldTerm,hF.mul]
  rfl

theorem realize_vfAddTerm (x y : SortedTerm L E W .vf) :
    (vfAddTerm F x y).realize M₀ w = x.realize M₀ w + y.realize M₀ w := by
  rw [vfAddTerm,realize_vfSubTerm O hO power hF,realize_vfSubTerm O hO power hF,realize_vfZeroTerm O hO power hF]
  ring

omit hF in
/-- The Leibniz expansion of a determinant gives a VF term in the
entries, built from the named field operations. -/
theorem exists_det_term {n : ℕ} (m : Fin n → Fin n → SortedTerm L E W .vf) :
    InterpretsOrderedFieldTerms (A := K) F →
    ∃ τ : SortedTerm L E W .vf, ∀ w : ∀ s, W s → CanonicalSort O s,
      τ.realize M₀ w = Matrix.det (fun i j => (m i j).realize M₀ w) := by
  intro hF
  let prodT (l : List (SortedTerm L E W .vf)) := l.foldr (vfMulTerm F) (vfOneTerm F)
  let sumT (l : List (SortedTerm L E W .vf)) := l.foldr (vfAddTerm F) (vfZeroTerm F)
  have hprod (w : ∀ s, W s → CanonicalSort O s) (l : List (SortedTerm L E W .vf)) :
      (prodT l).realize M₀ w = (l.map (fun t => t.realize M₀ w)).prod := by
    induction l with
    | nil => exact realize_vfOneTerm O hO power hF w
    | cons t l ih =>
      change (vfMulTerm F t (prodT l)).realize M₀ w = _
      rw [realize_vfMulTerm O hO power hF,ih,List.map_cons,List.prod_cons]
  have hsum (w : ∀ s, W s → CanonicalSort O s) (l : List (SortedTerm L E W .vf)) :
      (sumT l).realize M₀ w = (l.map (fun t => t.realize M₀ w)).sum := by
    induction l with
    | nil => exact realize_vfZeroTerm O hO power hF w
    | cons t l ih =>
      change (vfAddTerm F t (sumT l)).realize M₀ w = _
      rw [realize_vfAddTerm O hO power hF,ih,List.map_cons,List.sum_cons]
  let signed (σ : Equiv.Perm (Fin n)) (t : SortedTerm L E W .vf) : SortedTerm L E W .vf :=
    if Equiv.Perm.sign σ = 1 then t else vfSubTerm F (vfZeroTerm F) t
  have hsigned (w : ∀ s, W s → CanonicalSort O s) (σ : Equiv.Perm (Fin n))
      (t : SortedTerm L E W .vf) :
      (signed σ t).realize M₀ w = Equiv.Perm.sign σ • t.realize M₀ w := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp only [signed,h,ite_true,one_smul]
    · have ne : Equiv.Perm.sign σ ≠ 1 := by rw [h]; decide
      rw [show signed σ t = vfSubTerm F (vfZeroTerm F) t from ite_eq_right_of_eq_false _ _ (eq_false ne),h,
        realize_vfSubTerm O hO power hF,realize_vfZeroTerm O hO power hF,Units.neg_smul,one_smul,zero_sub]
  let τ := sumT ((Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map
    (fun σ => signed σ (prodT ((List.finRange n).map (fun i => m (σ i) i)))))
  refine ⟨τ,fun w => ?_⟩
  rw [hsum,List.map_map]
  refine Eq.trans ?_ (Matrix.det_apply _).symm
  rw [← Finset.sum_map_toList]
  congr 1
  apply List.map_congr_left
  intro σ _
  simp only [Function.comp_apply,hsigned,hprod,List.map_map]
  rw [Fin.prod_univ_def]
  rfl

end Terms

section Locus

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u,u}} [L.Structure K] (O : ValuationSubring K) (hO : IsOrderConvex O)
  [L.Structure (Residue O)] {E : Type u} (power : E → RV0 O → RV0 O)
  {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort O s)

local notation "M₀" => canonicalStructure (L := L) O hO power

/-- Strict comparison of two VF terms, using the named order. -/
theorem exists_lt_formula (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {W : TCsort → Type u} (σ τ : SortedTerm L E W .vf) :
    ∃ ψ : SortedFormula L E W, ∀ w, ψ.realize M₀ w ↔ σ.realize M₀ w < τ.realize M₀ w := by
  let ts : Fin 2 → SortedTerm L E W .vf := Fin.cases τ (fun _ => σ)
  refine ⟨(SortedFormula.rel (.vf F.le) (expandHomogeneousArgs ts)).neg,fun w => ?_⟩
  rw [SortedFormula.realize_neg]
  change ¬ Structure.RelMap F.le (homogeneousArgs (fun j =>
    (expandHomogeneousArgs ts j).realize M₀ w)) ↔ _
  rw [homogeneousArgs_map,homogeneousArgs_expand,hF.le,not_le]
  rfl

/-- A graph over the original names may be rewritten over finitely many
of its VF names and finitely many of its RV names. -/
theorem exists_finite_graph_formulas {n : ℕ} (f : (Fin n → K) → Fin n → K)
    (source : ∀ j, ∃ G : ScalarFunctionGraphFormula L E V .vf n, ∀ b : Option (Fin n) → K,
      G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f (b ∘ some) j) :
    ∃ (P : Type u) (_ : Finite P) (J : Type u) (names : P → K) (labels : J → RV0 O)
      (φ : Fin n → SortedFormula L E (FunctionGraphVars (P ⊕ Fin n) J)),
      (∀ p, ∃ q, names p = v .vf q) ∧ (∀ j a y, (φ j).realize M₀ (graphAssignment O (Sum.elim names a) labels y) ↔
        y = f a j) := by
  classical
  choose G hG using source
  choose S fin good using fun j => SortedFormula.exists_finite_support.{u,u,u} (G j)
  let Svf : Set (V .vf) := ⋃ j, Sum.inl ⁻¹' S j .vf
  let Srv : Set (V .rv) := ⋃ j, Sum.inl ⁻¹' S j .rv
  have finP : Finite Svf :=
    (Set.finite_iUnion fun j => (fin j .vf).preimage Sum.inl_injective.injOn).to_subtype
  let names (p : Svf) : K := v .vf p.val
  let labels (o : Option Srv) : RV0 O := o.elim 0 (fun p => v .rv p.val)
  let ρ : ∀ s, (V s ⊕ ScalarVariables .vf (Option (Fin n)) s) →
      FunctionGraphVars (Svf ⊕ Fin n) (Option Srv) s
    | .vf, .inl p => if h : p ∈ Svf then some (.inl ⟨p,h⟩) else none
    | .vf, .inr ⟨none,_⟩ => none
    | .vf, .inr ⟨some i,_⟩ => some (.inr i)
    | .rv, .inl p => if h : p ∈ Srv then some ⟨p,h⟩ else none
    | .rv, .inr ⟨_,⟨h⟩⟩ => by cases h
  refine ⟨Svf,finP,Option Srv,names,labels,fun j => (G j).relabel ρ,fun p => ⟨p.val,rfl⟩,
    fun j a y => ?_⟩
  rw [SortedFormula.realize_relabel]
  refine (good j M₀ _ (namedScalarAssignment v (Function.Embedding.refl K) (fun o => o.elim y a))
    (fun r q hq => ?_)).trans (hG j _)
  rcases q with p | ⟨(_ | i),⟨rfl⟩⟩
  · cases r with
    | vf =>
      have h : p ∈ Svf := mem_iUnion_of_mem j hq
      change graphAssignment O (Sum.elim names a) labels y .vf
        (if h : p ∈ Svf then some (.inl ⟨p,h⟩) else none) = v .vf p
      simp only [h,↓reduceDIte]
      rfl
    | rv =>
      have h : p ∈ Srv := mem_iUnion_of_mem j hq
      change labels (if h : p ∈ Srv then some ⟨p,h⟩ else none) = v .rv p
      simp only [h,↓reduceDIte]
      rfl
  · rfl
  · rfl

/-- The locus of residue tuples over which every representative has all
first partials and a determinant passing the given sign test. It uses
only the original names. -/
theorem fixed_base_sign_locus (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {n : ℕ} (U : Set (Fin n → Residue O))
    (dU : SortedDefinableOver M₀ (fun s => range (v s))
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O U})
    (nz : ∀ t ∈ U, ∀ i, t i ≠ 0) (f : (Fin n → K) → Fin n → K)
    (source : ∀ j, ∃ G : ScalarFunctionGraphFormula L E V .vf n, ∀ b : Option (Fin n) → K,
      G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f (b ∘ some) j)
    (test : K → Prop)
    (htest : ∀ {W : TCsort → Type u} (τ : SortedTerm L E W .vf),
      ∃ ψ : SortedFormula L E W, ∀ w, ψ.realize M₀ w ↔ test (τ.realize M₀ w)) :
    SortedDefinableOver M₀ (fun s => range (v s))
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O
        {t ∈ U | ∀ a : Fin n → O, IsLocalRing.residue O ∘ a = t →
          (∀ i j, ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j)
            (a i : K) d) ∧ test (orderJacobian f (Subtype.val ∘ a)).det}} := by
  classical
  choose G hG using source
  have parts (j i : Fin n) := canonical_vf_orderPartial_formula O hO power v F hF
    (fun x => f x j) (G j) (hG j) i
  choose P hP using fun j i => (parts j i).1
  choose D hD using fun j i => (parts j i).2
  let A := AddSortedBlock V .rv n
  let B := AddSortedBlock A .vf n
  let C := AddSortedBlock B .vf (n * n)
  let x (k : Fin n) : B .vf := .inr ⟨k,⟨rfl⟩⟩
  let lab (k : Fin n) : A .rv := .inr ⟨k,⟨rfl⟩⟩
  let idx (j i : Fin n) : Fin (n * n) := finProdFinEquiv (j,i)
  let z (j i : Fin n) : C .vf := .inr ⟨idx j i,⟨rfl⟩⟩
  let dRen (s) : V s ⊕ ScalarVariables .vf (Fin n) s → B s
    | .inl p => .inl (.inl p)
    | .inr ⟨k,h⟩ => .inr ⟨k,h⟩
  let gRen (j i : Fin n) (s) : V s ⊕ ScalarVariables .vf (Option (Fin n)) s → C s
    | .inl p => .inl (.inl (.inl p))
    | .inr ⟨none,⟨h⟩⟩ => h ▸ z j i
    | .inr ⟨some k,⟨h⟩⟩ => h ▸ (Sum.inl (x k) : C .vf)
  let fiber : SortedFormula L E B := SortedFormula.allOf ((List.finRange n).map fun k =>
    SortedFormula.equal (rvOfVF (.var (x k))) (.var (.inl (lab k))))
  let dom : SortedFormula L E B := SortedFormula.allOf ((List.finRange n).map fun j =>
    SortedFormula.allOf ((List.finRange n).map fun i => (D j i).relabel dRen))
  let graphs : SortedFormula L E C := SortedFormula.allOf ((List.finRange n).map fun j =>
    SortedFormula.allOf ((List.finRange n).map fun i => (P j i).relabel (gRen j i)))
  obtain ⟨τ,hτ⟩ := exists_det_term O hO power (W := C) (fun j i => .var (z j i)) hF
  obtain ⟨ψ,hψ⟩ := htest τ
  let φ : SortedFormula L E A :=
    (fiber.imp (dom.conjunction ((graphs.conjunction ψ).exBlock .vf (n * n)))).allBlock .vf n
  let ok (a : Fin n → K) := (∀ i j, ∃ d : K, HasOrderDerivativeAt
    (fun y => f (Function.update a i y) j) (a i) d) ∧ test (orderJacobian f a).det
  have key (t : Fin n → Residue O) :
      φ.realize M₀ (appendSortedBlock v (residueRV O ∘ t)) ↔
        ∀ a : Fin n → K, rv O ∘ a = residueRV O ∘ t → ok a := by
    let p := appendSortedBlock (s := .rv) v (residueRV O ∘ t)
    let u (a : Fin n → K) := appendSortedBlock (s := .vf) p a
    let e (a : Fin n → K) (c : Fin (n * n) → K) := appendSortedBlock (s := .vf) (u a) c
    have fib (a : Fin n → K) : fiber.realize M₀ (u a) ↔ rv O ∘ a = residueRV O ∘ t := by
      rw [SortedFormula.realize_allOf,List.forall_mem_map,funext_iff]
      simp only [List.mem_finRange,forall_const]
      rfl
    have domR (a : Fin n → K) : dom.realize M₀ (u a) ↔ ∀ i j, ∃ d : K, HasOrderDerivativeAt
        (fun y => f (Function.update a i y) j) (a i) d := by
      have eq : (fun s => u a s ∘ dRen s) = namedScalarAssignment v (Function.Embedding.refl K) a := by
        funext s q
        rcases q with q | ⟨i,⟨rfl⟩⟩ <;> rfl
      simp only [dom,SortedFormula.realize_allOf,List.forall_mem_map,List.mem_finRange,forall_const,
        SortedFormula.realize_relabel,eq,hD]
      exact forall_comm
    have graphR (a : Fin n → K) (c : Fin (n * n) → K) : graphs.realize M₀ (e a c) ↔
        ∀ j i, c (idx j i) = orderJacobian f a j i := by
      have eq (j i : Fin n) : (fun s => e a c s ∘ gRen j i s) =
          namedScalarAssignment v (Function.Embedding.refl K) (fun o => o.elim (c (idx j i)) a) := by
        funext s q
        rcases q with q | ⟨(_ | k),⟨rfl⟩⟩ <;> rfl
      simp only [graphs,SortedFormula.realize_allOf,List.forall_mem_map,List.mem_finRange,forall_const,
        SortedFormula.realize_relabel,eq,hP]
      rfl
    have exR (a : Fin n → K) : ((graphs.conjunction ψ).exBlock .vf (n * n)).realize M₀ (u a) ↔
        test (orderJacobian f a).det := by
      rw [SortedFormula.realize_exBlock]
      constructor
      · rintro ⟨c,hc⟩
        rw [SortedFormula.realize_conjunction,graphR,hψ,hτ] at hc
        have same : (fun j i => (SortedTerm.var (z j i) : SortedTerm L E C .vf).realize M₀ (e a c)) =
            orderJacobian f a := by
          ext j i
          exact hc.1 j i
        exact same ▸ hc.2
      · intro h
        let c (k : Fin (n * n)) : K :=
          orderJacobian f a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        have entry (j i : Fin n) : c (idx j i) = orderJacobian f a j i := by
          change orderJacobian f a (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1
            (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2 = _
          rw [Equiv.symm_apply_apply]
        refine ⟨c,?_⟩
        rw [SortedFormula.realize_conjunction,graphR,hψ,hτ]
        refine ⟨entry,?_⟩
        have same : (fun j i => (SortedTerm.var (z j i) : SortedTerm L E C .vf).realize M₀ (e a c)) =
            orderJacobian f a := by
          funext j i
          exact entry j i
        exact same ▸ h
    rw [SortedFormula.realize_allBlock]
    refine forall_congr' fun a => ?_
    change fiber.realize M₀ (u a) → (dom.conjunction _).realize M₀ (u a) ↔ _
    rw [SortedFormula.realize_conjunction,fib,domR,exR]
  let Ok := {t ∈ U | ∀ a : Fin n → O, IsLocalRing.residue O ∘ a = t → ok (Subtype.val ∘ a)}
  have dTest : SortedDefinableOver M₀ (fun s => range (v s))
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s |
        t .rv ∈ {r | φ.realize M₀ (appendSortedBlock v r)}} :=
    BlockDefinable.sortedDefinableOver_rv M₀ v ⟨φ,fun _ => Iff.rfl⟩ (fun s i => ⟨i,rfl⟩)
  convert dU.inter dTest using 1
  ext w
  simp only [mem_inter_iff,mem_ofPred_eq,embeddedResidueSet_eq_image,mem_image]
  constructor
  · rintro ⟨t,⟨ht,all⟩,eq⟩
    refine ⟨⟨t,ht,eq⟩,?_⟩
    rw [← eq,key]
    intro a ha
    obtain ⟨b,rfl,hb⟩ := (representative_iff O a t (nz t ht)).mp ha
    exact all b hb
  · rintro ⟨⟨t,ht,eq⟩,h⟩
    refine ⟨t,⟨ht,fun a ha => ?_⟩,eq⟩
    rw [← eq,key] at h
    exact h _ ((representative_iff O _ t (nz t ht)).mpr ⟨a,rfl,ha⟩)

/-- The test for a positive VF term. -/
theorem exists_pos_formula (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {W : TCsort → Type u} (τ : SortedTerm L E W .vf) :
    ∃ ψ : SortedFormula L E W, ∀ w, ψ.realize M₀ w ↔ 0 < τ.realize M₀ w := by
  obtain ⟨ψ,hψ⟩ := exists_lt_formula O hO power F hF (vfZeroTerm F) τ
  exact ⟨ψ,fun w => (hψ w).trans (by rw [realize_vfZeroTerm O hO power hF])⟩

/-- The test for a negative VF term. -/
theorem exists_neg_formula (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    {W : TCsort → Type u} (τ : SortedTerm L E W .vf) :
    ∃ ψ : SortedFormula L E W, ∀ w, ψ.realize M₀ w ↔ τ.realize M₀ w < 0 := by
  obtain ⟨ψ,hψ⟩ := exists_lt_formula O hO power F hF τ (vfZeroTerm F)
  exact ⟨ψ,fun w => (hψ w).trans (by rw [realize_vfZeroTerm O hO power hF])⟩

theorem embedded_projectionDimensionWithBot {n : ℕ} (R : Set (Fin n → Residue O)) :
    letI := residueOrderTopology O hO
    letI := rvOrderTopology O hO
    projectionDimensionWithBot (embeddedResidueSet O R) = projectionDimensionWithBot R := by
  letI := residueOrderTopology O hO
  letI := rvOrderTopology O hO
  have same := embeddedResidueSet_projectionDimension O hO R
  rw [finiteTupleProjectionDimension_fin,finiteTupleProjectionDimension_fin] at same
  rcases R.eq_empty_or_nonempty with rfl | ne
  · simp only [embeddedResidueSet_eq_image,image_empty,projectionDimensionWithBot,dimensionWithBot_empty]
  · have ne' : (embeddedResidueSet O R).Nonempty := by
      rw [embeddedResidueSet_eq_image]
      exact ne.image _
    simp only [projectionDimensionWithBot,dimensionWithBot_of_nonempty ne,
      dimensionWithBot_of_nonempty ne',same]

/-- An exceptional set chosen with arbitrary parameters is replaced by
the complement of the interior of the intrinsic success locus. That
complement is defined over the original names and lies in the closure
of the given exceptional set. -/
theorem fixed_base_sign_exception (F : OrderedFieldTerms L)
    (hF : InterpretsOrderedFieldTerms (A := K) F) {n : ℕ} (U : Set (Fin n → Residue O))
    (dU : SortedDefinableOver M₀ (fun s => range (v s))
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O U})
    (nz : ∀ t ∈ U, ∀ i, t i ≠ 0) (f : (Fin n → K) → Fin n → K)
    (source : ∀ j, ∃ G : ScalarFunctionGraphFormula L E V .vf n, ∀ b : Option (Fin n) → K,
      G.realize M₀ (namedScalarAssignment v (Function.Embedding.refl K) b) ↔ b none = f (b ∘ some) j)
    (test : K → Prop)
    (htest : ∀ {W : TCsort → Type u} (τ : SortedTerm L E W .vf),
      ∃ ψ : SortedFormula L E W, ∀ w, ψ.realize M₀ w ↔ test (τ.realize M₀ w))
    (V₀ : Set (Fin n → Residue O)) :
    letI := residueLinearOrder O hO
    letI := residueOrderTopology O hO
    IsOpen U → IsNowhereDense V₀ →
    (∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U \ V₀ →
      (∀ i j, ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j)
        (a i : K) d) ∧ test (orderJacobian f (Subtype.val ∘ a)).det) →
    ∃ W ⊆ U, SortedDefinableOver M₀ (fun s => range (v s))
        {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O W} ∧
      IsOpen (U \ W) ∧ projectionDimensionWithBot W < (n : WithBot ℕ) ∧
      ∀ a : Fin n → O, IsLocalRing.residue O ∘ a ∈ U \ W →
        (∀ i j, ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j)
          (a i : K) d) ∧ test (orderJacobian f (Subtype.val ∘ a)).det := by
  letI := residueLinearOrder O hO
  letI := residue_isOrderedRing O hO
  letI := residueOrderTopology O hO
  letI := rvLinearOrder O hO
  letI := rvOrderTopology O hO
  letI : OrderTopology (RV0 O) := ⟨rfl⟩
  letI := rv_denselyOrdered O hO
  letI := (rv_noEndpoints O hO).1
  letI := (rv_noEndpoints O hO).2
  intro openU thin good
  let S := fun s => range (v s)
  let A := {t ∈ U | ∀ a : Fin n → O, IsLocalRing.residue O ∘ a = t →
    (∀ i j, ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j)
      (a i : K) d) ∧ test (orderJacobian f (Subtype.val ∘ a)).det}
  have dA : SortedDefinableOver M₀ S
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O A} :=
    fixed_base_sign_locus O hO power v F hF U dU nz f source test htest
  let A₀ := embeddedResidueSet O A
  let pull : ∀ s, RVVariables (Fin n) s → RVVariables (Fin n ⊕ Fin n) s
    | .vf => id
    | .rv => Sum.inr
  have rvOrder (a b : RV0 O) :
      (M₀).relMap .rvLE (Fin.cases a (Fin.cases b (fun j => j.elim0))) ↔ a ≤ b := Iff.rfl
  have dInt := sorted_rv_fiber_interior (M := (M₀)) (P := S) (n := n) rvOrder
    (fun _ t => t ∈ A₀) (dA.pullback_relabel pull)
  let W := U \ interior A
  have dW : SortedDefinableOver M₀ S
      {t : ∀ s, RVVariables (Fin n) s → CanonicalSort O s | t .rv ∈ embeddedResidueSet O W} := by
    convert dU.inter dInt.compl using 1
    ext u
    rw [mem_inter_iff]
    simp only [mem_ofPred_eq,mem_compl_iff,embeddedResidueSet_eq_image]
    constructor
    · rintro ⟨t,⟨ht,hn⟩,eq⟩
      refine ⟨⟨t,ht,eq⟩,fun h => ?_⟩
      have h' : u .rv ∈ interior A₀ := h
      rw [←eq] at h'
      exact hn ((mem_embedded_residue_interior_iff O hO (nz t ht) A).mp h')
    · rintro ⟨⟨t,ht,eq⟩,hn⟩
      exact ⟨t,⟨ht,fun h => hn (eq ▸ (mem_embedded_residue_interior_iff O hO (nz t ht) A).mpr h)⟩,eq⟩
  have eq : U \ W = interior A := by
    ext t
    constructor
    · intro h
      by_contra hn
      exact h.2 ⟨h.1,hn⟩
    · intro ht
      exact ⟨(interior_subset ht).1,fun h => h.2 ht⟩
  have sub : W ⊆ closure V₀ := by
    intro t ht
    by_contra hn
    apply ht.2
    have inc : U ∩ (closure V₀)ᶜ ⊆ A := fun s hs =>
      ⟨hs.1,fun a ha => good a (by rw [ha]; exact ⟨hs.1,fun h => hs.2 (subset_closure h)⟩)⟩
    exact interior_maximal inc (openU.inter isClosed_closure.isOpen_compl) ⟨ht.1,hn⟩
  refine ⟨W,sdiff_subset,dW,eq ▸ isOpen_interior,dimensionWithBot_lt_arity_iff.mpr ?_,
    fun a ha => (interior_subset (eq ▸ ha)).2 a rfl⟩
  exact eq_empty_of_subset_empty ((interior_mono sub).trans thin.subset)

end Locus

section Canonical

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u}

/-- Corollary 3.33 over the original base. The open set `U`, the map
`f`, and its residue contraction `g` are definable over the names `v`;
the exceptional set `W` of smaller dimension is again definable over
`v`. Peterzil–Starchenko's orientation theorem is the approved input
`HasPeterzilStarchenkoOrientation`. -/
theorem canonical_fixed_base_residue_orientation [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ hO : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O hO.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ powers : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (powers.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F graph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {k} (r : L.Relations k), ∃ eq : k = 2, eq ▸ r = F.le) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    letI := residueLinearOrder d.ring d.convex
    letI := residue_isOrderedRing d.ring d.convex
    letI := residueOrderTopology d.ring d.convex
    letI := rvOrderTopology d.ring d.convex
    HasValuedUnaryConvexity L d.ring →
    HasPureUnaryCalculus (K := K) L →
    HasPeterzilStarchenkoOrientation (k := Residue d.ring) L →
    HasInducedResidueDefinability d.ring d.structureOn →
    (∀ n (B : Set (Fin n → Residue d.ring)), (univ : Set (Residue d.ring)).Definable L B →
      interior B = ∅ → IsNowhereDense B) →
    (∀ h : K → K, (univ : Set K).DefinableFun L (fun a : Fin 1 → K => h (a 0)) →
      ∃ C : Finset (Set K), (⋃ B ∈ C, B) = univ ∧ ∀ B ∈ C, IsUnaryCell B ∧ ContinuousOn h B) →
    ∀ {n : ℕ},
      (∀ {P : Type u} [Finite P] (U : ((P ⊕ Fin n) → K) → Finset K),
        (∅ : Set K).Definable L {w : Option (P ⊕ Fin n) → K | w none ∈ U (w ∘ some)} →
        ∃ N, ∀ a, (U a).card ≤ N) →
    ∀ {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort d.ring s)
      (U : Set (Fin n → Residue d.ring)) (f : (Fin n → K) → Fin n → K)
      (g : (Fin n → Residue d.ring) → Fin n → Residue d.ring),
      SortedDefinableOver d.structureOn (fun s => range (v s))
        {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring U} →
      (∀ j, ∃ G : ScalarFunctionGraphFormula L E V .vf n, ∀ b : Option (Fin n) → K,
        G.realize d.structureOn (namedScalarAssignment v (Function.Embedding.refl K) b) ↔
          b none = f (b ∘ some) j) →
      (∀ j, ∃ G : ScalarFunctionGraphFormula L E V .rv n, ∀ b : Option (Fin n) → Residue d.ring,
        G.realize d.structureOn (namedScalarAssignment v ⟨residueRV d.ring,residueRV_injective d.ring⟩ b) ↔
          b none = g (b ∘ some) j) →
      IsOpen U → DefinablyConnectedDomain L U → ContinuousOn g U → LocallyInjectiveOn g U →
      (∀ t ∈ U, ∀ j, t j ≠ 0) →
      (∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U →
        ∀ j, ∃ u : d.ring, (u : K) = f (Subtype.val ∘ a) j ∧
          IsLocalRing.residue d.ring u = g ((IsLocalRing.residue d.ring) ∘ a) j) →
      ∃ W ⊆ U, SortedDefinableOver d.structureOn (fun s => range (v s))
          {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring W} ∧
        IsOpen (U \ W) ∧
        projectionDimensionWithBot (embeddedResidueSet d.ring W) < (n : WithBot ℕ) ∧
        (∀ (a : Fin n → d.ring), IsLocalRing.residue d.ring ∘ a ∈ U \ W → ∀ i j,
          ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j) (a i : K) d) ∧
        ((∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U \ W →
          0 < (orderJacobian f (Subtype.val ∘ a)).det) ∨
          (∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U \ W →
            (orderJacobian f (Subtype.val ∘ a)).det < 0)) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  letI := residueLinearOrder d.ring d.convex
  letI := residue_isOrderedRing d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  letI := convexStructure d.ring L
  letI : Fact (IsOrderConvex d.ring) := ⟨d.convex⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  intro weak pure orientation induced tame continuity n uniform V v U f g fixedU source target
    openU connected cont inj nonzero contracts
  have dU : (univ : Set (Residue d.ring)).Definable L U :=
    (induced U).mpr (fixedU.mono (fun _ => subset_univ _))
  have dg : (univ : Set (Residue d.ring)).DefinableMap L g := fun j => by
    obtain ⟨G,hG⟩ := target j
    exact ordinary_definable_of_named_residue_formula d.ring d.convex d.rvPowers.pow v
      (Function.tupleGraph (fun t => g t j)) induced G (fun b => (hG b).trans eq_comm)
  obtain ⟨P,finP,J,names,labels,φ,-,defφ⟩ :=
    exists_finite_graph_formulas d.ring d.convex d.rvPowers.pow v f source
  obtain ⟨V₀,-,dV₀,-,dim₀,deriv₀,sign₀⟩ := canonical_residue_orientation d hd hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange tyne only weak pure orientation
    induced tame continuity (P := P) (J := J) uniform names labels φ f defφ U g dU dg openU
    connected cont inj nonzero contracts
  have thin : IsNowhereDense V₀ := by
    apply tame n V₀ dV₀
    rw [← dimensionWithBot_lt_arity_iff,← embedded_projectionDimensionWithBot d.ring d.convex]
    exact dim₀
  have finish (test : K → Prop)
      (htest : ∀ {W : TCsort → Type u} (τ : SortedTerm L E W .vf),
        ∃ ψ : SortedFormula L E W, ∀ w, ψ.realize d.structureOn w ↔ test (τ.realize d.structureOn w))
      (good : ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U \ V₀ →
        test (orderJacobian f (Subtype.val ∘ a)).det) :
      ∃ W ⊆ U, SortedDefinableOver d.structureOn (fun s => range (v s))
          {a : ∀ s, RVVariables (Fin n) s → CanonicalSort d.ring s | a .rv ∈ embeddedResidueSet d.ring W} ∧
        IsOpen (U \ W) ∧
        projectionDimensionWithBot (embeddedResidueSet d.ring W) < (n : WithBot ℕ) ∧
        (∀ (a : Fin n → d.ring), IsLocalRing.residue d.ring ∘ a ∈ U \ W → ∀ i j,
          ∃ d : K, HasOrderDerivativeAt (fun y => f (Function.update (Subtype.val ∘ a) i y) j) (a i : K) d) ∧
        ∀ a : Fin n → d.ring, IsLocalRing.residue d.ring ∘ a ∈ U \ W →
          test (orderJacobian f (Subtype.val ∘ a)).det := by
    obtain ⟨W,subW,dW,oW,dimW,goodW⟩ := fixed_base_sign_exception d.ring d.convex d.rvPowers.pow v
      F d.orderedTerms U fixedU nonzero f source test htest V₀ openU thin
      (fun a ha => ⟨deriv₀ a ha,good a ha⟩)
    refine ⟨W,subW,dW,oW,?_,fun a ha => (goodW a ha).1,fun a ha => (goodW a ha).2⟩
    rwa [embedded_projectionDimensionWithBot d.ring d.convex]
  rcases sign₀ with pos | neg
  · obtain ⟨W,subW,dW,oW,dimW,derW,sgnW⟩ := finish (fun x => 0 < x)
      (fun τ => exists_pos_formula d.ring d.convex d.rvPowers.pow F d.orderedTerms τ) pos
    exact ⟨W,subW,dW,oW,dimW,derW,Or.inl sgnW⟩
  · obtain ⟨W,subW,dW,oW,dimW,derW,sgnW⟩ := finish (fun x => x < 0)
      (fun τ => exists_neg_formula d.ring d.convex d.rvPowers.pow F d.orderedTerms τ) neg
    exact ⟨W,subW,dW,oW,dimW,derW,Or.inr sgnW⟩

end Canonical

end GeneralizedEuler.Section3
