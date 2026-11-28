module

public import Section4.AffineLifts
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.ModelTheory.Definability

public section

noncomputable section

namespace GeneralizedEuler.Section4

open scoped BigOperators
open Set

variable {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
variable {I J : Type*} [Fintype I] [Fintype J]

@[expose] def matrixAffine (A : Matrix J I R) (a : J → V) (x : I → V) : J → V :=
  actRows A x + a

omit [IsDomain R] [Fintype J] in
private theorem actRows_add (A : Matrix J I R) (x y : I → V) :
    actRows A (x+y) = actRows A x + actRows A y := by
  funext r
  simp [actRows,smul_add,Finset.sum_add_distrib]

omit [IsDomain R] [Fintype J] in
private theorem actRows_sub (A : Matrix J I R) (x y : I → V) :
    actRows A (x-y) = actRows A x - actRows A y := by
  funext r
  simp [actRows,smul_sub,Finset.sum_sub_distrib]

omit [IsDomain R] [Fintype J] in
private theorem actRows_single [DecidableEq I] (A : Matrix J I R) (i : I) (x : V) (j : J) :
    actRows A (Pi.single i x) j = A j i • x := by
  simp [actRows,Pi.single_apply,smul_ite]

/-- A two-sided affine description certifies a unit as soon as the domain
contains a nontrivial segment in each coordinate direction. -/
theorem matrix_unit_of_affine_inverse_on_axes [DecidableEq I] [Module.IsTorsionFree R V]
    (A B : Matrix I I R) (a b : I → V) (D : Set (I → V))
    (cancel : ∀ x ∈ D, matrixAffine B b (matrixAffine A a x) = x)
    (directions : ∀ i : I, ∃ x ∈ D, ∃ y ∈ D,
      x i ≠ y i ∧ ∀ j ≠ i, x j = y j) :
    ∃ U : (Matrix I I R)ˣ, U.val = A := by
  have left : B * A = 1 := by
    ext j i
    obtain ⟨x,hx,y,hy,ne,same⟩ := directions i
    have diff : x-y = Pi.single i (x i-y i) := by
      funext k
      by_cases e : k = i
      · subst k; simp
      · simp [e,same k e]
    have cancel' (z : I → V) (hz : z ∈ D) :
        actRows (B*A) z + (actRows B a+b) = z := by
      have h := cancel z hz
      change actRows B (actRows A z+a)+b = z at h
      rwa [actRows_add,← actRows_mul,add_assoc] at h
    have he : actRows (B*A) (x-y) = x-y := by
      rw [actRows_sub]
      calc
        _ = (actRows (B*A) x + (actRows B a+b)) -
              (actRows (B*A) y + (actRows B a+b)) := by abel
        _ = x-y := by rw [cancel' x hx,cancel' y hy]
    have h := congrFun he j
    rw [diff,actRows_single] at h
    have h' : (B*A) j i • (x i-y i) = (1 : Matrix I I R) j i • (x i-y i) := by
      calc
        _ = (Pi.single i (x i-y i) : I → V) j := h
        _ = actRows (1 : Matrix I I R) (Pi.single i (x i-y i)) j := by rw [actRows_one]
        _ = _ := actRows_single _ _ _ _
    have hz : ((B*A) j i - (1 : Matrix I I R) j i) • (x i-y i) = 0 := by
      rw [sub_smul,h',sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ne))
  exact ⟨⟨A,B,mul_eq_one_comm.mp left,left⟩,rfl⟩


@[expose] def deletedCoordinateSplit {n : ℕ} (i : Fin (n+1)) : Fin n ⊕ Fin 1 ≃ Fin (n+1) :=
  finSumFinEquiv.trans (Equiv.swap (finSumFinEquiv (.inr 0)) i)

@[simp] private theorem deletedCoordinateSplit_inr {n : ℕ} (i : Fin (n+1)) (x : Fin 1) :
    deletedCoordinateSplit i (.inr x) = i := by
  rw [Fin.eq_zero x]
  simp [deletedCoordinateSplit]

private theorem deletedCoordinateSplit_inl_ne {n : ℕ} (i : Fin (n+1)) (x : Fin n) :
    deletedCoordinateSplit i (.inl x) ≠ i := by
  intro h
  have contra := (deletedCoordinateSplit i).injective (h.trans (deletedCoordinateSplit_inr i 0).symm)
  cases contra

@[expose] def deleteCoordinate {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → V) : Fin n → V :=
  fun j => x (deletedCoordinateSplit i (.inl j))

omit [IsDomain R] [Fintype J] in
private theorem actRows_reindex {I' J' : Type*} [Fintype I'] [Fintype J']
    (a : I ≃ I') (b : J ≃ J') (A : Matrix J I R) (x : I' → V) (j : J) :
    actRows (Matrix.reindex b a A) x (b j) = actRows A (x ∘ a) j := by
  unfold actRows
  refine Fintype.sum_equiv a.symm _ _ ?_
  intro i
  change A (b.symm (b j)) (a.symm i) • x i = A j (a.symm i) • x (a (a.symm i))
  rw [b.symm_apply_apply,a.apply_symm_apply]

omit [IsDomain R] [Fintype J] in
private theorem actRows_split_row {n : ℕ} (A : Matrix J (Fin (n+1)) R)
    (x : Fin (n+1) → V) (i : Fin (n+1)) (j : J) :
    actRows A x j = (∑ q : Fin n, A j (deletedCoordinateSplit i (.inl q)) • deleteCoordinate i x q) +
      A j i • x i := by
  unfold actRows
  rw [← (deletedCoordinateSplit i).sum_comp (fun k => A j k • x k),Fintype.sum_sum_type]
  simp [deleteCoordinate,Fin.fin_one_eq_zero]

omit [IsDomain R] in
/-- Extend a unit-affine projected map across a source affine graph.
The missing target coordinate uses the original affine row on the graph.
Away from the graph its coefficient on the missing source coordinate is
one, making the resulting matrix invertible over the domain itself. -/
theorem unit_affine_of_projected_graph {n : ℕ} (i j : Fin (n+1))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (a : Fin (n+1) → V)
    (T : (Matrix (Fin n) (Fin n) R)ˣ) (b : Fin n → V)
    (w : Fin n → R) (c : V) :
    ∃ (C : (Matrix (Fin (n+1)) (Fin (n+1)) R)ˣ) (d : Fin (n+1) → V),
      ∀ x : Fin (n+1) → V,
        x i = (∑ q, w q • deleteCoordinate i x q) + c →
        deleteCoordinate j (matrixAffine A a x) = matrixAffine T.val b (deleteCoordinate i x) →
        matrixAffine C.val d x = matrixAffine A a x := by
  let I₀ := deletedCoordinateSplit i
  let J₀ := deletedCoordinateSplit j
  let L : Matrix (Fin 1) (Fin n) R := fun _ q => A j (I₀ (.inl q)) + (A j i - 1)*w q
  let B := Matrix.fromBlocks T.val (0 : Matrix (Fin n) (Fin 1) R) L 1
  let D := Matrix.fromBlocks T.inv (0 : Matrix (Fin n) (Fin 1) R) (-(L * T.inv)) 1
  have mult : B * D = 1 := by
    simp [B,D,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  let C := Matrix.reindex J₀ I₀ B
  let CI := Matrix.reindex I₀ J₀ D
  have multi : C * CI = 1 := by
    change B.submatrix J₀.symm I₀.symm * D.submatrix I₀.symm J₀.symm = 1
    rw [Matrix.submatrix_mul_equiv,mult,Matrix.submatrix_one_equiv]
  let U : (Matrix (Fin (n+1)) (Fin (n+1)) R)ˣ := ⟨C,CI,multi,mul_eq_one_comm.mp multi⟩
  let d := (Sum.elim b (fun _ : Fin 1 => a j + (A j i - 1) • c)) ∘ J₀.symm
  refine ⟨U,d,fun x graph projected => ?_⟩
  funext r
  obtain ⟨r,rfl⟩ := J₀.surjective r
  have rows := actRows_reindex I₀ J₀ B x r
  change actRows C x (J₀ r) + d (J₀ r) = matrixAffine A a x (J₀ r)
  rw [rows]
  cases r with
  | inl r =>
    rw [show d (J₀ (.inl r)) = b r by simp [d]]
    rw [show actRows B (x ∘ I₀) (.inl r) = actRows T.val (deleteCoordinate i x) r by
      unfold actRows
      simp [B,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,deleteCoordinate,I₀]]
    exact (congrFun projected r).symm
  | inr r =>
    rw [Fin.eq_zero r]
    have jEq : J₀ (.inr 0) = j := deletedCoordinateSplit_inr j 0
    rw [show d (J₀ (.inr 0)) = a j + (A j i - 1) • c by simp [d]]
    rw [jEq,matrixAffine,Pi.add_apply,actRows_split_row A x i j]
    have expand : actRows B (x ∘ I₀) (.inr 0) =
        (∑ q, A j (I₀ (.inl q)) • deleteCoordinate i x q) +
        (A j i - 1) • (∑ q, w q • deleteCoordinate i x q) + x i := by
      unfold actRows
      rw [Fintype.sum_sum_type]
      change (∑ q, (A j (I₀ (.inl q)) + (A j i - 1) * w q) • deleteCoordinate i x q) +
        (∑ q : Fin 1, (1 : Matrix (Fin 1) (Fin 1) R) 0 q • x (I₀ (.inr q))) = _
      simp [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum,I₀]
    rw [expand]
    change _ = (∑ q, A j (I₀ (.inl q)) • deleteCoordinate i x q) + A j i • x i + a j
    have add : (A j i - 1) • (∑ q, w q • deleteCoordinate i x q) + (A j i - 1) • c =
        A j i • x i - x i := by
      rw [← smul_add,← graph,sub_smul,one_smul]
    let t := (∑ q, A j (I₀ (.inl q)) • deleteCoordinate i x q)
    let v := (A j i - 1) • (∑ q, w q • deleteCoordinate i x q)
    let z := (A j i - 1) • c
    change t + v + x i + (a j + z) = t + A j i • x i + a j
    calc
      _ = t + (v+z) + x i + a j := by abel
      _ = _ := by rw [show v+z = A j i • x i - x i from add]; abel


section Families

open FirstOrder FirstOrder.Language

variable {J₀ : Language} [J₀.Structure V]

abbrev TupleGraph (V : Type*) (n m : ℕ) := Set ((Fin n → V) × (Fin m → V))

/-- Ordinary definability of a graph in the module expansion. -/
def ModuleGraphDefinable {n m : ℕ} (G : TupleGraph V n m) : Prop :=
  (univ : Set V).Definable J₀ {z : Fin n ⊕ Fin m → V | (z ∘ Sum.inl,z ∘ Sum.inr) ∈ G}

private def graphDomain {n m : ℕ} (G : TupleGraph V n m) : Set (Fin n → V) :=
  {x | ∃ y, (x,y) ∈ G}

@[expose] def graphInverse {n m : ℕ} (G : TupleGraph V n m) : TupleGraph V m n :=
  {p | (p.2,p.1) ∈ G}

@[expose] def graphComp {n m l : ℕ} (G : TupleGraph V n m) (H : TupleGraph V m l) : TupleGraph V n l :=
  {p | ∃ y, (p.1,y) ∈ G ∧ (y,p.2) ∈ H}

@[expose] def graphOnTuple {n m : ℕ} (D : Set (Fin n → V)) (g : (Fin n → V) → (Fin m → V)) :
    TupleGraph V n m := {p | p.1 ∈ D ∧ p.2 = g p.1}

@[expose] def graphFunctional {n m : ℕ} (G : TupleGraph V n m) : Prop :=
  ∀ ⦃x y z⦄, (x,y) ∈ G → (x,z) ∈ G → y = z

/-- The function class in Lemma 4.11, represented by its graphs.
The projection operation is stated on restrictions of identities.
All its closure operations use the natural domains of partial maps. -/
structure PiecewiseAffineGraphClass (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (L : Language) [L.Structure V] where
  member : ∀ {n m : ℕ}, TupleGraph V n m → Prop
  definable : ∀ {n m} {G : TupleGraph V n m}, member G → ModuleGraphDefinable (J₀ := L) G
  identity : ∀ {n} {D : Set (Fin n → V)}, (univ : Set V).Definable L D → member (graphOnTuple D id)
  comp : ∀ {n m l} {G : TupleGraph V n m} {H : TupleGraph V m l},
    member G → member H → member (graphComp G H)
  inverse : ∀ {n m} {G : TupleGraph V n m}, member G → graphFunctional (graphInverse G) → member (graphInverse G)
  coordinate : ∀ {n m} {D : Set (Fin n → V)}, member (graphOnTuple D id) →
    (i : Fin m ↪ Fin n) → member (graphOnTuple D (fun x => x ∘ i))
  affine : ∀ {n m} {G : TupleGraph V n m}, member G →
    ∃ (N : ℕ) (A : Fin N → Matrix (Fin m) (Fin n) R) (b : Fin N → Fin m → V),
      ∀ p ∈ G, ∃ i, matrixAffine (A i) (b i) p.1 = p.2

omit [IsDomain R] [AddCommGroup V] in
private theorem graphDomain_definable {n m : ℕ} {G : TupleGraph V n m}
    (hG : ModuleGraphDefinable (J₀ := J₀) G) : (univ : Set V).Definable J₀ (graphDomain G) := by
  have p := hG.image_comp_sumInl_fin m
  convert p using 1
  ext x
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨Sum.elim x y,hy,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z ∘ Sum.inr,hz⟩

omit [IsDomain R] in
private theorem restrict_graph_member (C : PiecewiseAffineGraphClass R V J₀)
    {n m : ℕ} {G : TupleGraph V n m} {D : Set (Fin n → V)}
    (hG : C.member G) (dD : (univ : Set V).Definable J₀ D) :
    C.member {p | p ∈ G ∧ p.1 ∈ D} := by
  have h := C.comp (C.identity dD) hG
  convert h using 1
  ext p
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨p.1,⟨hd,rfl⟩,hp⟩
  · rintro ⟨x,⟨hd,he⟩,hp⟩
    change x = p.1 at he
    subst x
    exact ⟨hp,hd⟩

omit [IsDomain R] [AddCommGroup V] in
private theorem finite_injective_axis {n : ℕ} {D : Set (Fin (n+1) → V)}
    (h : ¬ ∃ i, InjOn (deleteCoordinate i) D) :
    ∀ i, ∃ x ∈ D, ∃ y ∈ D, x i ≠ y i ∧ ∀ j ≠ i, x j = y j := by
  intro i
  have hn : ¬ InjOn (deleteCoordinate i) D := fun he => h ⟨i,he⟩
  simp only [InjOn,not_forall] at hn
  obtain ⟨x,hx,y,hy,proj,ne⟩ := hn
  have rest (j : Fin (n+1)) (hj : j ≠ i) : x j = y j := by
    obtain ⟨z,rfl⟩ := (deletedCoordinateSplit i).surjective j
    cases z with
    | inl t => exact congrFun proj t
    | inr t => exact (hj (deletedCoordinateSplit_inr i t)).elim
  refine ⟨x,hx,y,hy,fun eq => ne (funext fun j => ?_),rest⟩
  by_cases h : j = i
  · exact h.symm ▸ eq
  · exact rest j h

private def axisProjection {n : ℕ} (i : Fin (n+1)) : Fin n ↪ Fin (n+1) :=
  ⟨fun j => deletedCoordinateSplit i (Sum.inl j),
    (deletedCoordinateSplit i).injective.comp Sum.inl_injective⟩

omit [IsDomain R] in
private theorem project_member (C : PiecewiseAffineGraphClass R V J₀)
    {n : ℕ} {D : Set (Fin (n+1) → V)} (dD : (univ : Set V).Definable J₀ D) (i : Fin (n+1)) :
    C.member (graphOnTuple D (deleteCoordinate i)) :=
  C.coordinate (C.identity dD) (axisProjection i)

abbrev AllAffineGraphsDefinable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (L : Language) [L.Structure V] : Prop :=
  ∀ {n m} (A : Matrix (Fin m) (Fin n) R) (b : Fin m → V),
    ModuleGraphDefinable (J₀ := L) (graphOnTuple univ (matrixAffine A b))

abbrev UnitAffineChart (R V : Type*) [CommRing R] (n : ℕ) :=
  (Matrix (Fin n) (Fin n) R)ˣ × (Fin n → V)

omit [IsDomain R] in
private theorem affine_comparison_definable (terms : AllAffineGraphsDefinable R V J₀)
    {n : ℕ} {G : TupleGraph V n n} (defG : ModuleGraphDefinable (J₀ := J₀) G)
    (A B : Matrix (Fin n) (Fin n) R) (a b : Fin n → V) :
    ModuleGraphDefinable (J₀ := J₀)
      {p | p ∈ G ∧ matrixAffine A a p.1 = p.2 ∧ matrixAffine B b p.2 = p.1} := by
  let sym : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.swap
  unfold ModuleGraphDefinable
  have combined := defG.inter ((terms A a).inter ((terms B b).preimage_comp sym))
  convert combined using 1
  ext p
  simp only [mem_inter_iff,mem_ofPred_eq,graphOnTuple,mem_univ,true_and]
  change (_ ∧ _ = _ ∧ _ = _) ↔ (_ ∧ _ = _ ∧ _ = _)
  tauto

private theorem lift_projected_affine_pieces [Module.IsTorsionFree R V]
    (C : PiecewiseAffineGraphClass R V J₀)
    {n : ℕ} (IH : ∀ {G : TupleGraph V n n}, C.member G → graphFunctional G → graphFunctional (graphInverse G) →
      ∃ F : Finset (UnitAffineChart R V n), ∀ p ∈ G, ∃ q ∈ F, matrixAffine q.1.val q.2 p.1 = p.2)
    {G : TupleGraph V (n+1) (n+1)} (hG : C.member G) (funG : graphFunctional G)
    (injG : graphFunctional (graphInverse G))
    (A B : Matrix (Fin (n+1)) (Fin (n+1)) R) (a b : Fin (n+1) → V)
    (forward : ∀ p ∈ G, matrixAffine A a p.1 = p.2) (backward : ∀ p ∈ G, matrixAffine B b p.2 = p.1) :
    ∃ F : Finset (UnitAffineChart R V (n+1)), ∀ p ∈ G, ∃ q ∈ F, matrixAffine q.1.val q.2 p.1 = p.2 := by
  classical
  by_cases hd : ∃ i, InjOn (deleteCoordinate i) (graphDomain G)
  · by_cases he : ∃ j, InjOn (deleteCoordinate j) (graphDomain (graphInverse G))
    · obtain ⟨i,hi⟩ := hd
      obtain ⟨j,hj⟩ := he
      let D := graphDomain G
      let E := graphDomain (graphInverse G)
      let α := graphOnTuple D (deleteCoordinate i)
      let β := graphOnTuple E (deleteCoordinate j)
      have ha := project_member C (graphDomain_definable (C.definable hG)) i
      have hb := project_member C (graphDomain_definable (C.definable (C.inverse hG injG))) j
      have ai : graphFunctional (graphInverse α) := by
        intro x y z hy hz
        exact hi hy.1 hz.1 (hy.2.symm.trans hz.2)
      have aInv : C.member (graphInverse α) := C.inverse ha ai
      let H := graphComp (graphComp (graphInverse α) G) β
      have hH : C.member H := C.comp (C.comp aInv hG) hb
      have desc {x : Fin n → V} {y : Fin n → V} :
          (x,y) ∈ H ↔ ∃ p ∈ G, deleteCoordinate i p.1 = x ∧ deleteCoordinate j p.2 = y := by
        constructor
        · rintro ⟨z,⟨w,⟨_,hw⟩,h⟩,⟨_,hz⟩⟩
          exact ⟨(w,z),h,hw.symm,hz.symm⟩
        · rintro ⟨⟨w,z⟩,hp,hx,hy⟩
          refine ⟨z,⟨w,⟨⟨z,hp⟩,hx.symm⟩,hp⟩,⟨⟨w,hp⟩,hy.symm⟩⟩
      have hfun : graphFunctional H := by
        intro x y z hy hz
        obtain ⟨p,hp,hx,hy'⟩ := desc.mp hy
        obtain ⟨q,hq,hx',hz'⟩ := desc.mp hz
        have eq : p.1 = q.1 := hi ⟨p.2,hp⟩ ⟨q.2,hq⟩ (hx.trans hx'.symm)
        have eq₂ := funG hp (show (p.1,q.2) ∈ G from eq.symm ▸ hq)
        exact hy'.symm.trans ((congrArg (deleteCoordinate j) eq₂).trans hz')
      have hinj : graphFunctional (graphInverse H) := by
        intro x y z hy hz
        obtain ⟨p,hp,hy',hx⟩ := desc.mp hy
        obtain ⟨q,hq,hz',hx'⟩ := desc.mp hz
        have eq : p.2 = q.2 := hj ⟨p.1,hp⟩ ⟨q.1,hq⟩ (hx.trans hx'.symm)
        have eq₁ := injG (show (p.2,p.1) ∈ graphInverse G from hp)
          (show (p.2,q.1) ∈ graphInverse G from eq.symm ▸ hq)
        exact hy'.symm.trans ((congrArg (deleteCoordinate i) eq₁).trans hz')
      obtain ⟨T,ht⟩ := IH hH hfun hinj
      obtain ⟨N,W,c,hcoords⟩ := C.affine aInv
      choose mat off extension using fun (v : T) (r : Fin N) =>
        unit_affine_of_projected_graph i j A a v.val.1 v.val.2 (W r i) (c r i)
      let pieces := (Finset.univ : Finset (T × Fin N)).image
        (fun q => (mat q.1 q.2,off q.1 q.2))
      refine ⟨pieces,fun p hp => ?_⟩
      obtain ⟨v,hv,hproject⟩ := ht (deleteCoordinate i p.1,deleteCoordinate j p.2)
        (desc.mpr ⟨p,hp,rfl,rfl⟩)
      obtain ⟨r,hrow⟩ := hcoords (deleteCoordinate i p.1,p.1)
        (show (deleteCoordinate i p.1,p.1) ∈ graphInverse α from ⟨⟨p.2,hp⟩,rfl⟩)
      let v' : T := ⟨v,hv⟩
      have eqRow : p.1 i = (∑ q, W r i q • deleteCoordinate i p.1 q) + c r i := by
        have eq := congrFun hrow i
        exact eq.symm
      refine ⟨(mat v' r,off v' r),Finset.mem_image.mpr ⟨(v',r),Finset.mem_univ _,rfl⟩,?_⟩
      rw [extension v' r p.1 eqRow (by rw [forward p hp]; exact hproject.symm),forward p hp]
    · obtain ⟨U,hU⟩ := matrix_unit_of_affine_inverse_on_axes B A b a (graphDomain (graphInverse G))
        (fun y hy => by
          obtain ⟨x,hx⟩ := hy
          rw [backward (x,y) hx,forward (x,y) hx]) (finite_injective_axis he)
      refine ⟨{(U⁻¹,-actRows U.inv b)},fun p hp => ⟨_,Finset.mem_singleton_self _,?_⟩⟩
      have eq := congrArg (actRows U.inv) (backward p hp)
      change actRows U.inv (actRows B p.2+b) = actRows U.inv p.1 at eq
      rw [actRows_add,←actRows_mul,←hU,Units.inv_val,actRows_one] at eq
      change actRows U.inv p.1 + -actRows U.inv b = p.2
      rw [←eq,add_neg_cancel_right]
  · obtain ⟨U,hU⟩ := matrix_unit_of_affine_inverse_on_axes A B a b (graphDomain G)
      (fun x hx => by
        obtain ⟨y,hy⟩ := hx
        rw [forward (x,y) hy,backward (x,y) hy]) (finite_injective_axis hd)
    exact ⟨{(U,a)},fun p hp => ⟨_,Finset.mem_singleton_self _,hU.symm ▸ forward p hp⟩⟩

private theorem exists_unit_affine_cover [Module.IsTorsionFree R V]
    (C : PiecewiseAffineGraphClass R V J₀) (terms : AllAffineGraphsDefinable R V J₀)
    {n : ℕ} {G : TupleGraph V n n} (hG : C.member G) (one : graphFunctional G)
    (two : graphFunctional (graphInverse G)) :
    ∃ F : Finset (UnitAffineChart R V n), ∀ p ∈ G, ∃ q ∈ F, matrixAffine q.1.val q.2 p.1 = p.2 := by
  classical
  induction n with
  | zero =>
    exact ⟨{(1,0)},fun p _ => ⟨_,Finset.mem_singleton_self _,Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨a,A,c,ha⟩ := C.affine hG
    obtain ⟨b,B,d,hb⟩ := C.affine (C.inverse hG two)
    let P (i : Fin a × Fin b) : TupleGraph V (n+1) (n+1) :=
      {p | p ∈ G ∧ matrixAffine (A i.1) (c i.1) p.1 = p.2 ∧ matrixAffine (B i.2) (d i.2) p.2 = p.1}
    have member (i : Fin a × Fin b) : C.member (P i) := by
      have defP := affine_comparison_definable terms (C.definable hG) (A i.1) (B i.2) (c i.1) (d i.2)
      have h := restrict_graph_member C hG (graphDomain_definable defP)
      convert h using 1
      ext p
      constructor
      · intro hp
        exact ⟨hp.1,⟨p.2,hp⟩⟩
      · rintro ⟨hp,y,hy,hf,hg⟩
        change p ∈ G ∧ _
        exact ⟨hp,(one hy hp) ▸ hf,(one hy hp) ▸ hg⟩
    have pieces (i : Fin a × Fin b) := lift_projected_affine_pieces C
      (fun h hf hg => ih h hf hg) (member i)
      (fun {_ _ _} h h' => one h.1 h'.1) (fun {_ _ _} h h' => two h.1 h'.1)
      (A i.1) (B i.2) (c i.1) (d i.2) (fun _ h => h.2.1) (fun _ h => h.2.2)
    choose F hF using pieces
    refine ⟨Finset.univ.biUnion F,fun p hp => ?_⟩
    obtain ⟨i,hi⟩ := ha p hp
    obtain ⟨j,hj⟩ := hb (p.2,p.1) (show (p.2,p.1) ∈ graphInverse G from hp)
    obtain ⟨q,hq,eq⟩ := hF (i,j) p ⟨hp,hi,hj⟩
    exact ⟨q,Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hq⟩,eq⟩

/-- Lemma 4.11 over an arbitrary integral domain. The hypotheses on the
class are those for partial definable maps. The module expansion supplies
the ordinary affine graph formulas. -/
theorem piecewise_invertible_affine_over_domain [Module.IsTorsionFree R V]
    (C : PiecewiseAffineGraphClass R V J₀)
    (terms : AllAffineGraphsDefinable R V J₀)
    {n : ℕ} {G : TupleGraph V n n} (hG : C.member G)
    (one : graphFunctional G) (two : graphFunctional (graphInverse G)) :
    ∃ (P : Finset (UnitAffineChart R V n))
      (D : UnitAffineChart R V n → Set (Fin n → V)),
      (∀ p ∈ P, (univ : Set V).Definable J₀ (D p)) ∧
      (∀ p ∈ P, ∀ x ∈ D p, (x,matrixAffine p.1.val p.2 x) ∈ G) ∧
      G = ⋃ p ∈ P, graphOnTuple (D p) (matrixAffine p.1.val p.2) := by
  obtain ⟨F,cover⟩ := exists_unit_affine_cover C terms hG one two
  let D (p : UnitAffineChart R V n) := {x | (x,matrixAffine p.1.val p.2 x) ∈ G}
  refine ⟨F,D,?_ ,fun p _ x h => h,?_⟩
  · intro p _
    have defInter : ModuleGraphDefinable (J₀ := J₀)
        (G ∩ graphOnTuple univ (matrixAffine p.1.val p.2)) := by
      unfold ModuleGraphDefinable
      exact (C.definable hG).inter (terms p.1.val p.2)
    have defD := graphDomain_definable defInter
    convert defD using 1
    ext x
    refine ⟨fun h => ⟨_,h,mem_univ _,rfl⟩,?_⟩
    rintro ⟨y,hy,_,eq⟩
    change y = matrixAffine p.1.val p.2 x at eq
    change (x,matrixAffine p.1.val p.2 x) ∈ G
    exact eq ▸ hy
  · ext p
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := cover p hp
      exact mem_iUnion₂.mpr ⟨q,hq,show (p.1,matrixAffine q.1.val q.2 p.1) ∈ G from he.symm ▸ hp,he.symm⟩
    · intro hp
      obtain ⟨q,hq,hx,he⟩ := mem_iUnion₂.mp hp
      have eq : (p.1,matrixAffine q.1.val q.2 p.1) = p := Prod.ext rfl he.symm
      exact eq ▸ hx

omit [IsDomain R] in
private theorem allAffineGraphsDefinable_of_module_operations
    (addDef : (univ : Set V).DefinableFun J₀ (fun z : Fin 2 → V => z 0 + z 1))
    (smulDef : ∀ r : R, (univ : Set V).DefinableFun J₀ (fun z : Fin 1 → V => r • z 0)) :
    AllAffineGraphsDefinable R V J₀ := by
  intro n m A b
  have add {f g : (Fin n ⊕ Fin m → V) → V}
      (df : (univ : Set V).DefinableFun J₀ f) (dg : (univ : Set V).DefinableFun J₀ g) :
      (univ : Set V).DefinableFun J₀ (fun z => f z + g z) := by
    refine addDef.comp (g := fun z => ![f z,g z]) ?_
    intro i
    fin_cases i
    · exact df
    · exact dg
  have row (i : Fin m) (J : Finset (Fin n)) :
      (univ : Set V).DefinableFun J₀ (fun (z : Fin n ⊕ Fin m → V) => ∑ j ∈ J, A i j • z (Sum.inl j)) := by
    classical
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (J₀.definableFun_const (Fin n ⊕ Fin m) (Set.mem_univ (0 : V)) :
          (univ : Set V).DefinableFun J₀ (fun _ : Fin n ⊕ Fin m → V => 0))
    | insert j D hj ih =>
      simp only [Finset.sum_insert hj]
      apply add _ ih
      exact (smulDef (A i j)).comp (g := fun (z : Fin n ⊕ Fin m → V) _ => z (Sum.inl j))
        (fun _ => Set.DefinableFun.proj J₀)
  unfold ModuleGraphDefinable
  have formula (i : Fin m) :=
    (Set.DefinableFun.proj (i := Sum.inr i) (A := (univ : Set V)) J₀).ofPred_eq
      (add (row i Finset.univ) (J₀.definableFun_const (Fin n ⊕ Fin m) (Set.mem_univ (b i))))
  convert definable_iInter_of_finite formula using 1
  ext z
  simp only [graphOnTuple,mem_univ,true_and,mem_iInter,mem_ofPred_eq]
  exact ⟨fun h i => congrFun h i,fun h => funext h⟩

/-- The disjoint definable partition in Lemma 4.11. The module language
provides addition and multiplication by each scalar. -/
theorem piecewise_invertible_affine_partition [Module.IsTorsionFree R V]
    (C : PiecewiseAffineGraphClass R V J₀)
    (addDef : (univ : Set V).DefinableFun J₀ (fun z : Fin 2 → V => z 0 + z 1))
    (smulDef : ∀ r : R, (univ : Set V).DefinableFun J₀ (fun z : Fin 1 → V => r • z 0))
    {n : ℕ} {G : TupleGraph V n n} (hG : C.member G)
    (one : graphFunctional G) (two : graphFunctional (graphInverse G)) :
    ∃ (N : ℕ) (q : Fin N → UnitAffineChart R V n) (D : Fin N → Set (Fin n → V)),
      (∀ i, (univ : Set V).Definable J₀ (D i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      G = ⋃ i, graphOnTuple (D i) (matrixAffine (q i).1.val (q i).2) := by
  classical
  obtain ⟨P,U,dU,_,cover⟩ :=
    piecewise_invertible_affine_over_domain C
      (allAffineGraphsDefinable_of_module_operations addDef smulDef) hG one two
  let N := Fintype.card P
  let idx := (Fintype.equivFin P).symm
  let q (i : Fin N) : UnitAffineChart R V n := (idx i).val
  let D (i : Fin N) := U (q i) \ ⋃ j ∈ Finset.univ.filter (· < i), U (q j)
  have d (i : Fin N) : (univ : Set V).Definable J₀ (D i) :=
    (dU (q i) (idx i).property).inter
      (definable_biUnion_finset (fun j => dU (q j) (idx j).property) _).compl
  refine ⟨N,q,D,d,?_,?_⟩
  · have earlier {i j : Fin N} (ord : i < j) : Disjoint (D i) (D j) :=
      Set.disjoint_left.mpr fun _ hx hy =>
        hy.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ord⟩,hx.1⟩)
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim earlier (fun ord => (earlier ord).symm)
  · ext p
    constructor
    · intro h
      obtain ⟨v,hv,hp,eq⟩ := mem_iUnion₂.mp (cover ▸ h)
      let I := Finset.univ.filter (fun i : Fin N => p.1 ∈ U (q i))
      have ne : I.Nonempty :=
        ⟨idx.symm ⟨v,hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [q] using hp⟩⟩
      let i := I.min' ne
      have hi := (Finset.mem_filter.mp (I.min'_mem ne)).2
      have hcut : p.1 ∈ D i := by
        refine ⟨hi,?_⟩
        rintro hprev
        obtain ⟨j,hj,hprev⟩ := mem_iUnion₂.mp hprev
        exact (not_le_of_gt (Finset.mem_filter.mp hj).2)
          (I.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hprev⟩))
      have other := (mem_iUnion₂.mpr ⟨q i,(idx i).property,hi,rfl⟩ :
        (p.1,matrixAffine (q i).1.val (q i).2 p.1) ∈
          ⋃ v ∈ P, graphOnTuple (U v) (matrixAffine v.1.val v.2))
      have same := one h (show (p.1,matrixAffine (q i).1.val (q i).2 p.1) ∈ G from cover.symm ▸ other)
      exact mem_iUnion.mpr ⟨i,hcut,same⟩
    · intro h
      obtain ⟨i,hi,eq⟩ := mem_iUnion.mp h
      rw [cover]
      exact mem_iUnion₂.mpr ⟨q i,(idx i).property,hi.1,eq⟩

end Families

end GeneralizedEuler.Section4
