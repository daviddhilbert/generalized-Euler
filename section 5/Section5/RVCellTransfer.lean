module

public import Section5.LiftBoundaryDimension
public import Section5.LabelProjection
public import Section2.DimensionFormulas
public import Section2.RVReduct

/-! A finite RV chart cover descends to an elementary base. Once the
chart formulas and coordinate lists are fixed, their cover, injectivity
and open-box conditions form a single first-order assertion. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 FirstOrder

universe u v w z

variable {L : Language.{u, v}} {E : Type w} {X : TCsort → Type z}
  {V W : TCsort → Type z} {n k : ℕ}

private abbrev RVBlock (V : TCsort → Type z) (n : ℕ) := AddSortedBlock V .rv n

private abbrev rvVar (i : Fin n) : RVBlock V n .rv := .inr ⟨i, ⟨rfl⟩⟩

private def atTuple (φ : SortedFormula L E (RVBlock V n))
    (names : ∀ s, V s → W s) (tuple : Fin n → W .rv) : SortedFormula L E W :=
  φ.relabel fun s => Sum.elim (names s) fun ⟨i, ⟨h⟩⟩ => h ▸ tuple i

private theorem realize_atTuple (M : SortedStructure L E X) (v : ∀ s, W s → X s)
    (φ : SortedFormula L E (RVBlock V n)) (names : ∀ s, V s → W s) (tuple : Fin n → W .rv) :
    (atTuple φ names tuple).realize M v ↔
      φ.realize M (appendSortedBlock (fun s => v s ∘ names s) (v .rv ∘ tuple)) := by
  rw [atTuple, SortedFormula.realize_relabel]
  apply Eq.to_iff
  congr 1
  funext s i
  rcases i with i | ⟨i, ⟨h⟩⟩
  · rfl
  · cases h
    rfl

private def each (φ : Fin k → SortedFormula L E V) : SortedFormula L E V :=
  .allOf (List.ofFn φ)

private theorem realize_each (M : SortedStructure L E X) (v : ∀ s, V s → X s)
    (φ : Fin k → SortedFormula L E V) :
    (each φ).realize M v ↔ ∀ i, (φ i).realize M v := by
  simp only [each, SortedFormula.realize_allOf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]

private def coordinateEq (a b : V .rv) : SortedFormula L E V :=
  .equal (.var (s := .rv) a) (.var b)

private theorem realize_coordinateEq (M : SortedStructure L E X) (v : ∀ s, V s → X s)
    (a b : V .rv) : (coordinateEq (L := L) (E := E) a b).realize M v ↔ v .rv a = v .rv b :=
  Iff.rfl

private def strict (a b : V .rv) : SortedFormula L E V :=
  (.rel .rvLE (Fin.cases (.var b) (Fin.cases (.var a) (fun i => i.elim0))) :
    SortedFormula L E V).neg

/-- The named RV order agrees with the order used for the topology. -/
@[expose]
def InterpretsRVOrder [LE (X .rv)] (M : SortedStructure L E X) : Prop :=
  ∀ x y : X .rv, M.relMap .rvLE (Fin.cases x (Fin.cases y (fun i => i.elim0))) ↔ x ≤ y

private theorem realize_strict [LinearOrder (X .rv)] {M : SortedStructure L E X}
    (h : InterpretsRVOrder M) (v : ∀ s, V s → X s) (a b : V .rv) :
    (strict (L := L) (E := E) a b).realize M v ↔ v .rv a < v .rv b := by
  have eq : (fun i => (Fin.cases (.var b) (Fin.cases (.var a) (fun i => i.elim0)) i :
      SortedTerm L E V ([.rv, .rv].get i)).realize M v) =
        Fin.cases (v .rv b) (Fin.cases (v .rv a) (fun i => i.elim0)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)) i
  rw [strict, SortedFormula.realize_neg]
  change ¬ M.relMap .rvLE _ ↔ _
  rw [eq, h, not_le]

private def injectiveFormula (φ : SortedFormula L E (RVBlock V n)) (p : Fin k ↪ Fin n) :
    SortedFormula L E V :=
  let x (i : Fin n) : RVBlock (RVBlock V n) n .rv := .inl (rvVar i)
  let y (i : Fin n) : RVBlock (RVBlock V n) n .rv := rvVar i
  let names (s : TCsort) (i : V s) : RVBlock (RVBlock V n) n s := .inl (.inl i)
  let same := each (fun i => coordinateEq (x (p i)) (y (p i)))
  let equal := each (fun i => coordinateEq (x i) (y i))
  let both := (atTuple φ names x).conjunction (atTuple φ names y)
  (((both.conjunction same).imp equal).allBlock .rv n).allBlock .rv n

private theorem realize_injectiveFormula (M : SortedStructure L E X) (v : ∀ s, V s → X s)
    (φ : SortedFormula L E (RVBlock V n)) (p : Fin k ↪ Fin n) :
    (injectiveFormula φ p).realize M v ↔
      Set.InjOn (coordinateProjection p) {x | φ.realize M (appendSortedBlock v x)} := by
  simp only [injectiveFormula, SortedFormula.realize_allBlock, SortedFormula.realize,
    SortedFormula.realize_conjunction, realize_each, realize_coordinateEq, realize_atTuple]
  change (∀ x y : Fin n → X .rv, ((φ.realize M (appendSortedBlock v x) ∧
    φ.realize M (appendSortedBlock v y)) ∧ (∀ i, x (p i) = y (p i))) → ∀ i, x i = y i) ↔ _
  exact ⟨fun h x hx y hy eq => funext (h x y ⟨⟨hx, hy⟩, congrFun eq⟩),
    fun h x y hp => congrFun (h hp.1.1 hp.1.2 (funext hp.2))⟩

private abbrev Bounds (V : TCsort → Type z) (k : ℕ) := RVBlock (RVBlock V k) k

private def boxFormula (φ : SortedFormula L E (RVBlock V n)) (p : Fin k ↪ Fin n) :
    SortedFormula L E V :=
  let a (i : Fin k) : Bounds V k .rv := .inl (rvVar i)
  let b (i : Fin k) : Bounds V k .rv := rvVar i
  let y (i : Fin k) : RVBlock (Bounds V k) k .rv := rvVar i
  let inside : SortedFormula L E (RVBlock (Bounds V k) k) :=
    each (fun i => (strict (.inl (a i)) (y i)).conjunction (strict (y i) (.inl (b i))))
  let names (s : TCsort) (i : V s) : RVBlock (RVBlock (Bounds V k) k) n s :=
    .inl (.inl (.inl (.inl i)))
  let projects : SortedFormula L E (RVBlock (RVBlock (Bounds V k) k) n) :=
    each (fun i => coordinateEq (rvVar (p i)) (.inl (y i)))
  let witness := ((atTuple φ names rvVar).conjunction projects).exBlock .rv n
  let box := (each (fun i => strict (a i) (b i))).conjunction
    ((SortedFormula.imp inside witness).allBlock .rv k)
  (box.exBlock .rv k).exBlock .rv k

private theorem realize_boxFormula [LinearOrder (X .rv)] [TopologicalSpace (X .rv)]
    [OrderTopology (X .rv)] [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]
    {M : SortedStructure L E X} (h : InterpretsRVOrder M) (v : ∀ s, V s → X s)
    (φ : SortedFormula L E (RVBlock V n)) (p : Fin k ↪ Fin n) :
    (boxFormula φ p).realize M v ↔
      (interior (coordinateProjection p '' {x | φ.realize M (appendSortedBlock v x)})).Nonempty := by
  rw [interior_nonempty_iff_box]
  simp only [boxFormula, SortedFormula.realize_exBlock, SortedFormula.realize_allBlock,
    SortedFormula.realize_conjunction, realize_each, realize_strict h, realize_coordinateEq,
    SortedFormula.realize, realize_atTuple, Set.mem_image]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  exact exists_congr fun x => and_congr_right fun _ => ⟨fun h => funext h, fun h => congrFun h⟩

/-- A chart formula together with the coordinates of its projection. -/
structure RVProjectionChart (L : Language.{u,v}) (E : Type w) (V : TCsort → Type z) (n : ℕ) where
  arity : ℕ
  projection : Fin arity ↪ Fin n
  formula : SortedFormula L E (AddSortedBlock V .rv n)

private def chartNames {r : ℕ} (s : TCsort) :
    RVBlock (fun _ => PEmpty) r s → RVBlock V r s
  | .inl i => i.elim
  | .inr i => .inr i

abbrev RVProjectionChart.piece (C : RVProjectionChart L E V n)
    (M : SortedStructure L E X) (v : ∀ s, V s → X s) : Set (Fin n → X .rv) :=
  {x | C.formula.realize M (appendSortedBlock v x)}

/-- The chart part of Macpherson–Marker–Steinhorn, Theorem 4.11. The
input set has a definition in the RV reduct. The finitely many output
charts may use ambient RV parameters, and their coordinate projections
are injective with nonempty interior. -/
@[expose] def HasAmbientRVCellDecomposition [TopologicalSpace (X .rv)] (M : SortedStructure L E X) : Prop :=
  ∀ {P : Type z} {n : ℕ} (A : Set (labelAssignment n X)) (names : P → X .rv)
    (φ : SortedFormula L E (RVVariables (P ⊕ Fin n))), φ.IsRVOnly →
    (∀ x : Fin n → X .rv, rvTupleAssignment x ∈ A ↔ φ.realize M
      (fun s => match s with | .vf => PEmpty.elim | .rv => Sum.elim names x)) →
    ∃ (N r : ℕ) (charts : Fin N → RVProjectionChart L E (AddSortedBlock (fun _ => PEmpty) .rv r) n)
      (params : Fin r → X .rv),
      let v := appendSortedBlock (fun _ => PEmpty.elim) params
      (∀ x : Fin n → X .rv, rvTupleAssignment x ∈ A ↔ ∃ i, x ∈ (charts i).piece M v) ∧
      ∀ i, Set.InjOn (coordinateProjection (charts i).projection) ((charts i).piece M v) ∧
        (interior (coordinateProjection (charts i).projection '' (charts i).piece M v)).Nonempty

private def coverFormula (φ : SortedFormula L E (RVBlock V n))
    (charts : Fin k → RVProjectionChart L E V n) : SortedFormula L E V :=
  let union := SortedFormula.anyOf (List.ofFn fun i => (charts i).formula)
  ((φ.imp union).conjunction (union.imp φ)).allBlock .rv n

private theorem realize_coverFormula (M : SortedStructure L E X) (v : ∀ s, V s → X s)
    (φ : SortedFormula L E (RVBlock V n)) (charts : Fin k → RVProjectionChart L E V n) :
    (coverFormula φ charts).realize M v ↔
      ∀ x : Fin n → X .rv, φ.realize M (appendSortedBlock v x) ↔ ∃ i, x ∈ (charts i).piece M v := by
  simp only [coverFormula, SortedFormula.realize_allBlock, SortedFormula.realize_conjunction,
    SortedFormula.realize]
  refine forall_congr' fun x => ?_
  have union : (SortedFormula.anyOf (List.ofFn fun i => (charts i).formula)).realize M
      (appendSortedBlock v x) ↔ ∃ i, x ∈ (charts i).piece M v := by
    rw [SortedFormula.realize_anyOf]
    constructor
    · rintro ⟨χ, hχ, h⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hχ
      exact ⟨i, h⟩
    · rintro ⟨i, hi⟩
      exact ⟨(charts i).formula, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [union]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private def decompositionFormula (φ : SortedFormula L E (RVBlock V n))
    (charts : Fin k → RVProjectionChart L E V n) : SortedFormula L E V :=
  (coverFormula φ charts).conjunction (each fun i =>
    (injectiveFormula (charts i).formula (charts i).projection).conjunction
      (boxFormula (charts i).formula (charts i).projection))

private theorem realize_decompositionFormula [LinearOrder (X .rv)] [TopologicalSpace (X .rv)]
    [OrderTopology (X .rv)] [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]
    {M : SortedStructure L E X} (h : InterpretsRVOrder M) (v : ∀ s, V s → X s)
    (φ : SortedFormula L E (RVBlock V n)) (charts : Fin k → RVProjectionChart L E V n) :
    (decompositionFormula φ charts).realize M v ↔
      (∀ x : Fin n → X .rv, φ.realize M (appendSortedBlock v x) ↔ ∃ i, x ∈ (charts i).piece M v) ∧
      ∀ i, Set.InjOn (coordinateProjection (charts i).projection) ((charts i).piece M v) ∧
        (interior (coordinateProjection (charts i).projection '' (charts i).piece M v)).Nonempty := by
  simp only [decompositionFormula, SortedFormula.realize_conjunction, realize_coverFormula,
    realize_each, realize_injectiveFormula, realize_boxFormula h]

private def labelToBlock (names : ∀ s, V s → W s) (s : TCsort) :
    V s ⊕ RVVariables (Fin n) s → RVBlock W n s
  | .inl i => .inl (names s i)
  | .inr i => match s with
    | .vf => i.elim
    | .rv => rvVar i

private theorem realize_labelToBlock (M : SortedStructure L E X) (v : ∀ s, W s → X s)
    (φ : SortedFormula L E (fun s => V s ⊕ RVVariables (Fin n) s))
    (names : ∀ s, V s → W s) (x : Fin n → X .rv) :
    (φ.relabel (labelToBlock names)).realize M (appendSortedBlock v x) ↔
      φ.realize M (fun s => Sum.elim (v s ∘ names s) (rvTupleAssignment x s)) := by
  rw [SortedFormula.realize_relabel]
  apply Eq.to_iff
  congr 1
  funext s i
  cases s <;> cases i
  · rfl
  · exact PEmpty.elim ‹PEmpty›
  · rfl
  · rfl

private theorem tuple_eta (x : labelAssignment n X) : rvTupleAssignment (x .rv) = x := by
  funext s i
  cases s with
  | rv => rfl
  | vf => exact i.elim

private theorem piece_definable {M : SortedStructure L E X} (S : SortedSubstructure M)
    (C : RVProjectionChart L E V n) (v : ∀ s, V s → S.carrier s) :
    SortedDefinableOver M S.carrier
      {x : labelAssignment n X | x .rv ∈ C.piece M (fun s i => (v s i).val)} := by
  let names (s : TCsort) : RVBlock V n s → S.carrier s ⊕ RVVariables (Fin n) s
    | .inl i => .inl (v s i)
    | .inr ⟨i, ⟨h⟩⟩ => .inr (h ▸ i)
  refine ⟨C.formula.relabel names, fun x => ?_⟩
  rw [SortedFormula.realize_relabel]
  change C.formula.realize M (appendSortedBlock (fun s i => (v s i).val) (x .rv)) ↔ _
  apply Eq.to_iff
  congr 1
  funext s i
  rcases i with i | ⟨i, ⟨h⟩⟩
  · rfl
  · cases h
    rfl

/-- An ambient RV cell decomposition gives charts over every elementary
base. Elementarity moves the entire finite cover at once, before any
point of the covered set is selected. -/
theorem rv_projection_charts_of_ambient_cells [LinearOrder (X .rv)] [TopologicalSpace (X .rv)]
    [OrderTopology (X .rv)] [DenselyOrdered (X .rv)] [NoMinOrder (X .rv)] [NoMaxOrder (X .rv)]
    {M : SortedStructure L E X} (h : InterpretsRVOrder M) (ambient : HasAmbientRVCellDecomposition M)
    (qe : ∀ {U : TCsort → Type z} (φ : SortedFormula L E U),
      ∃ ψ : SortedFormula L E U, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v)
    (S : SortedSubstructure M)
    (elem : ∀ {U : TCsort → Type z} (φ : SortedFormula L E U) (v : ∀ s, U s → S.carrier s),
      φ.realize S.structureOn v ↔ φ.realize M (fun s i => (v s i).val))
    {n : ℕ} (A : Set (labelAssignment n X)) (hA : SortedDefinableOver M S.carrier A) :
    ∀ a ∈ A, ∃ (k : ℕ) (p : Fin k ↪ Fin n) (C : Set (labelAssignment n X)),
      SortedDefinableOver M S.carrier C ∧ C ⊆ A ∧ a ∈ C ∧ Set.InjOn (projectLabels p) C ∧
        (interior (coordinateProjection p '' (rvTupleAssignment ⁻¹' C))).Nonempty := by
  obtain ⟨χ, rvOnly, hχ⟩ := exists_rv_formula_of_definable S hA qe
  obtain ⟨N, r, old, params, cover, chartsOK⟩ := ambient A
    (Subtype.val : S.carrier .rv → X .rv) χ rvOnly (fun x => hχ (rvTupleAssignment x))
  obtain ⟨φ, hφ⟩ := hA
  let Params := RVBlock (fun s => S.carrier s) r
  let name (s : TCsort) (c : S.carrier s) : Params s := .inl c
  let ψ := φ.relabel (labelToBlock name)
  let charts (i : Fin N) : RVProjectionChart L E Params n :=
    ⟨(old i).arity, (old i).projection,
      atTuple (old i).formula (fun s j => .inl (chartNames s j)) rvVar⟩
  let cert := decompositionFormula ψ charts
  let v : ∀ s, Params s → X s :=
    appendSortedBlock (fun _ c => Subtype.val c) params
  have target (x : Fin n → X .rv) :
      ψ.realize M (appendSortedBlock v x) ↔ rvTupleAssignment x ∈ A :=
    (realize_labelToBlock M v φ name x).trans (hφ _).symm
  have same (i : Fin N) : (charts i).piece M v = (old i).piece M
      (appendSortedBlock (fun _ => PEmpty.elim) params) := by
    ext x
    change (atTuple (old i).formula (fun s j => .inl (chartNames s j)) rvVar).realize M (appendSortedBlock v x) ↔ _
    rw [realize_atTuple]
    apply Eq.to_iff
    congr 1
    funext s j
    rcases j with (j | ⟨i, ⟨h⟩⟩) | ⟨i, ⟨h⟩⟩
    · exact j.elim
    · cases h
      rfl
    · cases h
      rfl
  have certM : cert.realize M v := by
    apply (realize_decompositionFormula h v ψ charts).2
    refine ⟨fun x => (target x).trans ((cover x).trans ?_), fun i => ?_⟩
    · simp only [same]
    · simpa only [same] using chartsOK i
  have exM : (cert.exBlock .rv r).realize M (fun _ c => Subtype.val c) :=
    (SortedFormula.realize_exBlock M .rv _ _).2 ⟨params, certM⟩
  have exS := (elem (cert.exBlock .rv r) (fun _ c => c)).2 exM
  obtain ⟨params', hparams'⟩ := (SortedFormula.realize_exBlock S.structureOn .rv _ _).1 exS
  let chosen : ∀ s, Params s → S.carrier s := appendSortedBlock (fun _ c => c) params'
  let chosenM (s : TCsort) (i : Params s) := (chosen s i).val
  obtain ⟨cover', chartsOK'⟩ := (realize_decompositionFormula h chosenM ψ charts).1
    ((elem cert chosen).1 hparams')
  have target' (x : Fin n → X .rv) :
      ψ.realize M (appendSortedBlock chosenM x) ↔ rvTupleAssignment x ∈ A :=
    (realize_labelToBlock M chosenM φ name x).trans (hφ _).symm
  intro a ha
  have hax : rvTupleAssignment (a .rv) ∈ A := by rwa [tuple_eta]
  obtain ⟨i, hi⟩ := (cover' (a .rv)).mp ((target' _).mpr hax)
  let C : Set (labelAssignment n X) := {x | x .rv ∈ (charts i).piece M chosenM}
  refine ⟨(charts i).arity, (charts i).projection, C, piece_definable S (charts i) chosen,
    ?_, hi, ?_, ?_⟩
  · intro x hx
    rw [← tuple_eta x]
    exact (target' _).mp ((cover' _).mpr ⟨i, hx⟩)
  · intro x hx y hy eq
    have xy := (chartsOK' i).1 hx hy (congrFun eq .rv)
    rw [← tuple_eta x, ← tuple_eta y, xy]
  · exact (chartsOK' i).2

end GeneralizedEuler.Section5
