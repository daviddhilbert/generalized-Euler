module

public import Section2.CommonValuedAdjunction
public import Section2.FieldCellTransfer
public import Section2.TrivialAdjunctionRank
public import Mathlib.Topology.Order.Basic

/-! The prescribed-representative theorem on actual generated fields.
The literature inputs concern the two T-convex restrictions and
their relative ranks. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language

universe u v w z

set_option linter.style.haveILetI false in
/-- The canonical residue expansion given by maximal elementary sections. -/
structure SectionedResidueModel {L : Language.{u,v}} (T : L.Theory)
    {K : Type z} [Field K] [L.Structure K] (O : ValuationSubring K) where
  structureOn : L.Structure (Residue O)
  models : letI := structureOn; Residue O ⊨ T
  sections : letI := structureOn; HasResidueSections (L := L) O

set_option linter.style.haveILetI false in
/-- The residue-model theorem on restrictions of a T-convex ring to
elementary submodels, including restrictions with trivial valuation
(van den Dries–Lewenberg, §2). The field operations and order of `K` are
those named by ordered-field terms of `L`; those of `J` then are as well, through
the embedding. Without this premise the order would be unrelated to `L`. -/
@[expose] def ResidueSectionsOnElementaryPullbacks {L : Language.{u,v}} (T : L.Theory) : Prop :=
  ∀ (J K : Type z) [Field J] [LinearOrder J] [IsStrictOrderedRing J] [L.Structure J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K],
    K ⊨ T → ∀ F : OrderedFieldTerms L, InterpretsOrderedFieldTerms (A := K) F →
    ∀ (i : J ↪ₑ[L] K) (f : J →+* K), (∀ x, i x = f x) → StrictMono f →
    ∀ (O : ValuationSubring K), (letI := Preorder.topology K; IsTConvex L O) →
    Nonempty (SectionedResidueModel T (O.comap f))

set_option linter.style.haveILetI false in
/-- The one-generator Wilkie inequality for the ordinary relative
residue pregeometry, including the trivial old valuation
(van den Dries, Corollary 5.6 and Remark 5.7). -/
@[expose] def OneGeneratorWilkieBounds {L : Language.{u,v}} {E : Type w} [Field E]
    {T : L.Theory} [T.IsUniversal] (hQE : EliminatesQuantifiers T)
    (terms : OrderedFieldTerms L) (graph : E → L.Formula (Fin 2)) : Prop :=
  ∀ (J : Type z) [Field J] [LinearOrder J] [IsStrictOrderedRing J] [L.Structure J] [J ⊨ T],
    ∀ (ordered : InterpretsOrderedFieldTerms (A := J) terms) (O : ValuationSubring J)
      [L.Structure (Residue O)] [Residue O ⊨ T], IsOrderConvex O → HasResidueSections (L := L) O →
    ∀ (B : L.Substructure J) (a : PositiveField J),
      Substructure.closure L (insert a.val (B : Set J)) = ⊤ →
    letI := fieldOnFieldSubstructure terms ordered B
    let f := ringInclusionOfFieldSubstructure terms ordered B
    let V := O.comap f
    let D := subfieldOfFieldSubstructure terms ordered B
    let hf : RespectsValuationRing V O f := fun _ => Iff.rfl
    let hD : Set.range f = (D : Set J) := by
      ext x
      exact ⟨fun ⟨b, hb⟩ => (mem_subfieldOfFieldSubstructure terms ordered B x).2
        ((ringInclusionOfFieldSubstructure_apply terms ordered B b).symm.trans hb ▸ b.property),
        fun hx => ⟨⟨x, (mem_subfieldOfFieldSubstructure terms ordered B x).1 hx⟩,
          ringInclusionOfFieldSubstructure_apply terms ordered B _⟩⟩
    ∀ (R : SectionedResidueModel T V),
    letI := R.structureOn
    ∀ (j : Residue V ↪[L] Residue O) (hj : ∀ x, j x = mapResidue V O f hf x)
      (exchange : HasDefinableClosureExchange L (Residue O))
      (g : NamedFieldPowers J graph) (p : NamedRVPowers O g.pow)
      (stable : ∀ e (x : PositiveField J), (x : J) ∈ D → (g.pow e x : J) ∈ D),
      OneGeneratorWilkieInequality g O p D stable
        (ResiduePregeometryData.of_residueEmbedding O D V hQE f hf hD j hj exchange).matroid

variable {L : Language.{u, v}} {E : Type w} [Field E]
  {K F : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F]
  {T : L.Theory} [T.IsUniversal] [K ⊨ T] [F ⊨ T]
  (terms : OrderedFieldTerms L)
  (hK : InterpretsOrderedFieldTerms (A := K) terms)
  (hF : InterpretsOrderedFieldTerms (A := F) terms)
  (O : ValuationSubring K) (Q : ValuationSubring F)
  [L.Structure (Residue O)] [L.Structure (Residue Q)]

/-- The residue structures, natural maps, and rank conclusions for
the common adjunction. The target only needs its value inputs for the
comparison of the two pulled-back rings. -/
structure OneGeneratorTConvexInputs
    {J : Type z} [Field J] [LinearOrder J] [IsStrictOrderedRing J] [L.Structure J]
    (T : L.Theory) (I I' : ValuationSubring J) (p : J →+* K) (q : J →+* F)
    (hp : RespectsValuationRing I O p)
    {graph : E → L.Formula (Fin 2)} (g : NamedFieldPowers J graph)
    (pow : NamedRVPowers I g.pow) (pow' : NamedRVPowers I' g.pow) (D : Subfield J)
    (stable : ∀ e (x : PositiveField J), (x : J) ∈ D → (g.pow e x : J) ∈ D)
    (gen : PositiveField J) where
  residueStructure : L.Structure (Residue I)
  residueModel : letI := residueStructure; Residue I ⊨ T
  sourceRank : letI := residueStructure; AdjunctionRankData g I pow D stable gen
  targetRank : RelativeValueRankLEOne I' g.pow g.zero g.one g.add g.mul D stable
    pow'.pow pow'.agrees pow'.units
  targetOldValues : I'.valuation gen.val ∈ I'.valuation '' (D : Set J) →
    ∀ x : J, I'.valuation x ∈ I'.valuation '' (D : Set J)
  sourceResidueEmbedding : letI := residueStructure
    ∃ e : Residue I ↪[L] Residue O, ∀ x, e x = mapResidue I O p hp x
  targetResidueEmbedding : letI := residueStructure
    ∀ hq : RespectsValuationRing I Q q,
      ∃ e : Residue I ↪[L] Residue Q, ∀ x, e x = mapResidue I Q q hq x

omit [LinearOrder K] [IsStrictOrderedRing K] [L.Structure K]
  [LinearOrder F] [IsStrictOrderedRing F] [L.Structure F] [T.IsUniversal] [K ⊨ T] [F ⊨ T] in
/-- Assemble the common-adjunction inputs from the natural residue
maps and the cited left and right rank statements. -/
theorem nonempty_oneGeneratorTConvexInputs_of_cited_results
    {J : Type z} [Field J] [LinearOrder J] [IsStrictOrderedRing J] [L.Structure J]
    (I I' : ValuationSubring J) [L.Structure (Residue I)] [L.Structure (Residue I')]
    [Residue I ⊨ T] (hI : IsOrderConvex I) (hI' : IsOrderConvex I')
    (p : J →+* K) (q : J →+* F) (hp : RespectsValuationRing I O p)
    {graph : E → L.Formula (Fin 2)} (g : NamedFieldPowers J graph)
    (pow : NamedRVPowers I g.pow) (pow' : NamedRVPowers I' g.pow) (D : Subfield J)
    (stable : ∀ e (x : PositiveField J), (x : J) ∈ D → (g.pow e x : J) ∈ D)
    (a : PositiveField J) (hFresh : rv I a.val ∉ rv I '' (D : Set J))
    (hFresh' : rv I' a.val ∉ rv I' '' (D : Set J))
    (left : AdjunctionRankCitations g I pow D stable a)
    (right : AdjunctionRankCitations g I' pow' D stable a)
    (hRes : ∃ e : Residue I ↪[L] Residue O, ∀ x, e x = mapResidue I O p hp x)
    (hRes' : ∀ hq : RespectsValuationRing I Q q, ∃ e : Residue I ↪[L] Residue Q,
      ∀ x, e x = mapResidue I Q q hq x) :
    Nonempty (OneGeneratorTConvexInputs O Q T I I' p q hp g pow pow' D stable a) := by
  obtain ⟨rank⟩ := left.nonempty_rankData g I pow D stable hI a hFresh
  obtain ⟨rank'⟩ := right.nonempty_rankData g I' pow' D stable hI' a hFresh'
  exact ⟨⟨inferInstance, inferInstance, rank, rank'.valueRank, rank'.oldValues, hRes, hRes'⟩⟩

/-- The substructure generated by the old field and one representative. -/
@[expose]
def adjoinFieldRepresentative (A : L.Substructure K) (a : K) : L.Substructure K :=
  Substructure.closure L (Set.range (Sum.elim (Subtype.val : A → K) (fun _ : Unit => a)))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem le_adjoinFieldRepresentative (A : L.Substructure K) (a : K) :
    A ≤ adjoinFieldRepresentative A a :=
  fun _ hx => Substructure.subset_closure ⟨.inl ⟨_, hx⟩, rfl⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_adjoinFieldRepresentative (A : L.Substructure K) (a : K) :
    a ∈ adjoinFieldRepresentative A a :=
  Substructure.subset_closure ⟨.inr (), rfl⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
/-- The image of a generated adjunction is the adjunction generated
by the images of the old field and the specified point. -/
theorem adjoinFieldRepresentative_range_eq (D : L.Substructure K) (k : D ↪[L] F)
    (a : K) (b : F) (f : adjoinFieldRepresentative D a ↪[L] F)
    (ha : f ⟨a, mem_adjoinFieldRepresentative D a⟩ = b)
    (hD : ∀ c : D, f ⟨c.val, le_adjoinFieldRepresentative D a c.property⟩ = k c) :
    f.toHom.range = adjoinFieldRepresentative k.toHom.range b := by
  let B := adjoinFieldRepresentative D a
  let t : D ⊕ Unit → B := Sum.elim
    (fun c => ⟨c.val, le_adjoinFieldRepresentative D a c.property⟩)
    (fun _ => ⟨a, mem_adjoinFieldRepresentative D a⟩)
  have hSource : Substructure.closure L (Set.range t) = ⊤ := by
    apply Substructure.map_injective_of_injective (f := B.subtype.toHom) B.subtype.injective
    rw [Substructure.map_closure, ← Hom.range_eq_map, ← Set.range_comp]
    have he : (B.subtype.toHom : B → K) ∘ t = Sum.elim (Subtype.val : D → K) (fun _ : Unit => a) := by
      funext i
      cases i <;> rfl
    rw [he]
    change B = B.subtype.toHom.range
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.property⟩
  rw [Hom.range_eq_map f.toHom, ← hSource, Substructure.map_closure, ← Set.range_comp]
  unfold adjoinFieldRepresentative
  congr 1
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    cases c with
    | inl c => exact ⟨.inl ⟨k c, ⟨c, rfl⟩⟩, (hD c).symm⟩
    | inr c => exact ⟨.inr (), ha.symm⟩
  · rintro ⟨c, rfl⟩
    cases c with
    | inl c =>
      obtain ⟨d, hd⟩ := c.property
      exact ⟨.inl d, (hD d).trans hd⟩
    | inr c => exact ⟨.inr (), ha⟩

variable {graph : E → L.Formula (Fin 2)}
  (gO : NamedFieldPowers K graph) (gQ : NamedFieldPowers F graph)
  (PO : NamedRVPowers O gO.pow) (PQ : NamedRVPowers Q gQ.pow)
  (hO : IsOrderConvex O) (hQ : IsOrderConvex Q)
  {W : Set (RV0 O)}
  (A : FixedRVLift (canonicalStructure (L := L) O hO PO.pow)
    (canonicalStructure Q hQ PQ.pow) W)

set_option linter.style.haveILetI false in
/-- The external data required on the generated field of the two
prescribed representatives. -/
@[expose]
def HasOneGeneratorTConvexInputs (a : PositiveField K) (b : F) : Prop :=
  let A₀ := vfReductOfSortedSubstructure O hO PO.pow A.source
  let B := adjoinFieldRepresentative A₀ a.val
  letI := fieldOnFieldSubstructure terms hK B
  letI := strictOrderedRingOnFieldSubstructure terms hK B
  let p := ringInclusionOfFieldSubstructure terms hK B
  let hB := interpretsOrderedFieldTerms_fieldSubstructure terms hK B
  let D := (subfieldOfFieldSubstructure terms hK A₀).comap p
  let I := O.comap p
  let gen : B := ⟨a.val, mem_adjoinFieldRepresentative A₀ a.val⟩
  ∀ (f : B ↪[L] F), f gen = b →
    (∀ c : A₀, f ⟨c.val, le_adjoinFieldRepresentative A₀ a.val c.property⟩ =
      A.embedding.toEmbedding .vf c) →
    let q := ringHomOfFieldEmbedding terms hB hF f
    let I' := Q.comap q
    ∀ (aB : PositiveField B), aB.val = gen →
    ∀ (g : NamedFieldPowers B graph)
      (pow : NamedRVPowers I g.pow) (pow' : NamedRVPowers I' g.pow)
      (stable : ∀ e (x : PositiveField B), (x : B) ∈ D → (g.pow e x : B) ∈ D),
      Nonempty (OneGeneratorTConvexInputs O Q T I I' p q
        (fun _ => ValuationSubring.mem_comap.symm) g pow pow' D stable aB)

set_option linter.style.haveILetI false in
omit [L.Structure (Residue O)] in
private theorem rankData_of_sectioned_adjoining_field
    (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE terms graph)
    (exchange : ∀ (J : Type z) [L.Structure J] [J ⊨ T], HasDefinableClosureExchange L J)
    {J : Type z} [Field J] [LinearOrder J] [IsStrictOrderedRing J] [L.Structure J] [J ⊨ T]
    (ord : InterpretsOrderedFieldTerms (A := J) terms)
    (ordK : InterpretsOrderedFieldTerms (A := K) terms)
    (i : J ↪ₑ[L] K) (f : J →+* K) (hi : ∀ x, i x = f x) (mono : StrictMono f)
    (convex : letI := Preorder.topology K; IsTConvex L O)
    (R : SectionedResidueModel T (O.comap f))
    (B : L.Substructure J) (a : PositiveField J)
    (gen : Substructure.closure L (insert a.val (B : Set J)) = ⊤)
    (g : NamedFieldPowers J graph) (p : NamedRVPowers (O.comap f) g.pow)
    (D : Subfield J) (base : D = subfieldOfFieldSubstructure terms ord B)
    (stable : ∀ e (x : PositiveField J), (x : J) ∈ D → (g.pow e x : J) ∈ D)
    (fresh : rv (O.comap f) a.val ∉ rv (O.comap f) '' (D : Set J)) :
    letI := R.structureOn
    Nonempty (AdjunctionRankData g (O.comap f) p D stable a) := by
  subst D
  letI := Preorder.topology K
  let V := O.comap f
  letI := R.structureOn
  letI := R.models
  letI := fieldOnFieldSubstructure terms ord B
  letI := strictOrderedRingOnFieldSubstructure terms ord B
  let j : B ↪ₑ[L] J := elementaryEmbeddingOfQE hQE B.subtype
  let k := ringInclusionOfFieldSubstructure terms ord B
  let U := V.comap k
  have hk (x : B) : j x = k x := (ringInclusionOfFieldSubstructure_apply terms ord B x).symm
  have hkMono : StrictMono k := fun _ _ h => by
    rwa [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply]
  obtain ⟨R₀⟩ := pullback B K (inferInstance : K ⊨ T) terms ordK (i.comp j) (f.comp k)
    (fun x => by rw [ElementaryEmbedding.comp_apply, RingHom.comp_apply, ← hk, hi])
    (mono.comp hkMono) O convex
  let R' : SectionedResidueModel T U := R₀
  letI := R'.structureOn
  have hRing : RespectsValuationRing U V k := fun _ => Iff.rfl
  obtain ⟨res, hRes⟩ := exists_residueEmbedding_of_sections U V k hRing
    B.subtype hk R'.sections R.sections
  have hRange : Set.range k = (subfieldOfFieldSubstructure terms ord B : Set J) := by
    ext x
    exact ⟨fun ⟨b, hb⟩ => (mem_subfieldOfFieldSubstructure terms ord B x).2
      ((ringInclusionOfFieldSubstructure_apply terms ord B b).symm.trans hb ▸ b.property),
      fun hx => ⟨⟨x, (mem_subfieldOfFieldSubstructure terms ord B x).1 hx⟩,
        ringInclusionOfFieldSubstructure_apply terms ord B _⟩⟩
  let X := exchange (Residue V)
  let data := ResiduePregeometryData.of_residueEmbedding V (subfieldOfFieldSubstructure terms ord B)
    U hQE k hRing hRange res hRes X
  have hBound := wilkie J ord V (convex_comap_valuationRing O f convex.isOrderConvex mono.monotone)
    R.sections B a gen R' res hRes X g p stable
  exact nonempty_adjunctionRankData_of_wilkie g V p _ stable a fresh data hBound

set_option linter.style.haveILetI false in
/-- Construct all adjunction data from the canonical residue-section
theorem, ordinary exchange, and the one-generator Wilkie inequality. -/
theorem hasOneGeneratorTConvexInputs_of_residue_sections
    (hQE : EliminatesQuantifiers T)
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,v,z} T)
    (wilkie : OneGeneratorWilkieBounds.{u,v,w,z} hQE terms graph)
    (exchange : ∀ (J : Type z) [L.Structure J] [J ⊨ T], HasDefinableClosureExchange L J)
    (convexO : letI := Preorder.topology K; IsTConvex L O)
    (convexQ : letI := Preorder.topology F; IsTConvex L Q)
    (sectionsO : HasResidueSections (L := L) O) (sectionsQ : HasResidueSections (L := L) Q)
    (a : PositiveField K) (b : F) (t : A.source.carrier .rv)
    (fresh : t.val ∉ rv O '' A.source.carrier .vf) (ha : rv O a.val = t.val)
    (hb : rv Q b = A.embedding.toEmbedding .rv t) :
    HasOneGeneratorTConvexInputs (T := T) terms hK hF O Q gO gQ PO PQ hO hQ A a b := by
  let A₀ := vfReductOfSortedSubstructure O hO PO.pow A.source
  let B := adjoinFieldRepresentative A₀ a.val
  letI := fieldOnFieldSubstructure terms hK B
  letI := strictOrderedRingOnFieldSubstructure terms hK B
  let p := ringInclusionOfFieldSubstructure terms hK B
  let ord := interpretsOrderedFieldTerms_fieldSubstructure terms hK B
  let D := (subfieldOfFieldSubstructure terms hK A₀).comap p
  let I := O.comap p
  let gen : B := ⟨a.val, mem_adjoinFieldRepresentative A₀ a.val⟩
  dsimp only [HasOneGeneratorTConvexInputs]
  intro f hf hOld aB hGen g pow pow' stable
  let q := ringHomOfFieldEmbedding terms ord hF f
  let I' := Q.comap q
  let D₀ := A₀.comap B.subtype.toHom
  let lp : B ↪ₑ[L] K := elementaryEmbeddingOfQE hQE B.subtype
  let lq : B ↪ₑ[L] F := elementaryEmbeddingOfQE hQE f
  have hp (x : B) : lp x = p x := (ringInclusionOfFieldSubstructure_apply terms hK B x).symm
  have hq (x : B) : lq x = q x := (ringHomOfFieldEmbedding_apply terms ord hF f x).symm
  have pm : StrictMono p := fun _ _ h => by
    rwa [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply]
  have qm := strictMono_ringHomOfFieldEmbedding terms ord hF f
  obtain ⟨left⟩ := pullback B K (inferInstance : K ⊨ T) terms hK lp p hp pm O convexO
  obtain ⟨right⟩ := pullback B F (inferInstance : F ⊨ T) terms hF lq q hq qm Q convexQ
  let rep (x : A₀) : B := ⟨x.val, le_adjoinFieldRepresentative A₀ a.val x.property⟩
  have hD (x : B) : x ∈ D ↔ x ∈ A₀.comap B.subtype.toHom := by
    change p x ∈ subfieldOfFieldSubstructure terms hK A₀ ↔ x.val ∈ A₀
    rw [ringInclusionOfFieldSubstructure_apply, mem_subfieldOfFieldSubstructure]
  have base : D = subfieldOfFieldSubstructure terms ord D₀ := by
    ext x
    exact (hD x).trans (mem_subfieldOfFieldSubstructure terms ord D₀ x).symm
  have hRep : Set.range rep = (D : Set B) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact (hD _).mpr c.property
    · intro hx
      exact ⟨⟨x.val, (hD x).mp hx⟩, Subtype.ext rfl⟩
  have span : Substructure.closure L (insert aB.val (D₀ : Set B)) = ⊤ := by
    apply Substructure.map_injective_of_injective (f := B.subtype.toHom) B.subtype.injective
    rw [Substructure.map_closure, Set.image_insert_eq, ← Hom.range_eq_map]
    have image : B.subtype.toHom '' (D₀ : Set B) = (A₀ : Set K) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨rep ⟨x, hx⟩, hx, rfl⟩
    rw [image, show B.subtype.toHom aB.val = a.val from congrArg Subtype.val hGen]
    have hB : Substructure.closure L (insert a.val (A₀ : Set K)) = B := by
      unfold B adjoinFieldRepresentative
      congr 1
      ext x
      constructor
      · rintro (rfl | hx)
        · exact ⟨.inr (), rfl⟩
        · exact ⟨.inl ⟨x,hx⟩, rfl⟩
      · rintro ⟨x | _, rfl⟩
        · exact Set.mem_insert_of_mem _ x.property
        · exact Set.mem_insert _ _
    rw [hB]
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.property⟩
  have hpVal : RespectsValuationRing I O p := fun _ => Iff.rfl
  have hqVal : RespectsValuationRing I' Q q := fun _ => Iff.rfl
  have ha' : rv O (p gen) = t.val := by
    rw [ringInclusionOfFieldSubstructure_apply]
    exact ha
  have ⟨freshI, freshI'⟩ := pulledLeadingTerms_are_new O Q hO hQ PO.pow PQ.pow A.source A.embedding
    p q I I' hpVal hqVal D rep hRep (fun x => (hp _).symm) (fun x => (hq _).symm.trans (hOld x)) aB.val t fresh
    ((congrArg (fun x : B => rv O (p x)) hGen).trans ha')
    ((congrArg (fun x : B => rv Q (q x)) hGen).trans ((congrArg (rv Q) ((hq _).symm.trans hf)).trans hb))
  letI := (lp.theory_model_iff T).2 (inferInstance : K ⊨ T)
  obtain ⟨lr⟩ := rankData_of_sectioned_adjoining_field terms O hQE pullback wilkie exchange
    ord hK lp p hp pm convexO left D₀ aB span g pow D base stable freshI
  obtain ⟨rr⟩ := rankData_of_sectioned_adjoining_field terms Q hQE pullback wilkie exchange
    ord hF lq q hq qm convexQ right D₀ aB span g pow' D base stable freshI'
  letI := left.structureOn
  letI := right.structureOn
  refine ⟨⟨left.structureOn, left.models, lr, rr.valueRank, rr.oldValues, ?_, ?_⟩⟩
  · exact exists_residueEmbedding_of_sections I O p hpVal B.subtype hp left.sections sectionsO
  · intro h
    exact exists_residueEmbedding_of_sections I Q q h f hq left.sections sectionsQ

set_option linter.style.haveILetI false in
/-- From field QE and o-minimality, the prescribed representatives
produce the actual generated field. The restricted powers and the
cited residue/rank inputs then give the fixed-RV extension. -/
theorem exists_fixedRVExtension_of_generated_adjunction
    (hOM : IsOMinimalFieldTheory.{u, v, z} T) (hQE : EliminatesQuantifiers T)
    (t : A.source.carrier .rv) (ht : t.val ∉ rv O '' A.source.carrier .vf)
    (a : PositiveField K) (b : F) (ha : rv O a.val = t.val)
    (hb : rv Q b = A.embedding.toEmbedding .rv t)
    (hInput : HasOneGeneratorTConvexInputs (T := T) terms hK hF O Q gO gQ PO PQ hO hQ A a b) :
    ∃ C : FixedRVLift (canonicalStructure (L := L) O hO PO.pow)
      (canonicalStructure Q hQ PQ.pow) W, A ≤ C ∧
      C.source.carrier .vf = (adjoinFieldRepresentative
        (vfReductOfSortedSubstructure O hO PO.pow A.source) a.val : Set K) ∧
      ∃ haC : a.val ∈ C.source.carrier .vf, C.embedding.toEmbedding .vf ⟨a.val, haC⟩ = b := by
  let A₀ := vfReductOfSortedSubstructure O hO PO.pow A.source
  let B := adjoinFieldRepresentative A₀ a.val
  let gen : B := ⟨a.val, mem_adjoinFieldRepresentative A₀ a.val⟩
  have htB : ∃ f : B ↪[L] F, f gen = b ∧
      ∀ c : A₀, f ⟨c.val, le_adjoinFieldRepresentative A₀ a.val c.property⟩ =
        A.embedding.toEmbedding .vf c :=
    exists_fieldEmbedding_of_prescribed_representatives terms hK hF hOM hQE
      O Q hO hQ PO.pow PQ.pow A.source A.embedding t ht a.val b ha hb
  obtain ⟨f, hf, hOld⟩ := htB
  letI := fieldOnFieldSubstructure terms hK B
  letI := strictOrderedRingOnFieldSubstructure terms hK B
  let hB := interpretsOrderedFieldTerms_fieldSubstructure terms hK B
  let p := ringInclusionOfFieldSubstructure terms hK B
  let q := ringHomOfFieldEmbedding terms hB hF f
  let I := O.comap p
  let I' := Q.comap q
  let D₀ := A₀.comap B.subtype.toHom
  let D := (subfieldOfFieldSubstructure terms hK A₀).comap p
  let lp : B ↪ₑ[L] K := elementaryEmbeddingOfQE hQE B.subtype
  let lq : B ↪ₑ[L] F := elementaryEmbeddingOfQE hQE f
  have hp (x : B) : lp x = p x := (ringInclusionOfFieldSubstructure_apply terms hK B x).symm
  have hq (x : B) : lq x = q x := (ringHomOfFieldEmbedding_apply terms hB hF f x).symm
  have hpMono : StrictMono p := by
    intro x y h
    rw [ringInclusionOfFieldSubstructure_apply, ringInclusionOfFieldSubstructure_apply]
    exact h
  have hqMono : StrictMono q := strictMono_ringHomOfFieldEmbedding terms hB hF f
  have hpVal : RespectsValuationRing I O p := fun _ => ValuationSubring.mem_comap.symm
  have hqVal : RespectsValuationRing I' Q q := fun _ => ValuationSubring.mem_comap.symm
  have hGen : p 0 < p gen := by
    rw [map_zero, ringInclusionOfFieldSubstructure_apply]
    exact a.property
  let aB : PositiveField B := ⟨gen, hpMono.lt_iff_lt.mp hGen⟩
  obtain ⟨g⟩ := exists_namedFieldPowers_of_elementary lp p hp hpMono gO
  obtain ⟨pow⟩ := exists_namedRVPowers_of_valued_embedding lp p hp hpMono g gO I O hpVal PO
  obtain ⟨pow'⟩ := exists_namedRVPowers_of_valued_embedding lq q hq hqMono g gQ I' Q hqVal PQ
  have hD₀ (x : B) : x ∈ D₀ ↔ x ∈ D := by
    change x.val ∈ A₀ ↔ p x ∈ subfieldOfFieldSubstructure terms hK A₀
    rw [ringInclusionOfFieldSubstructure_apply, mem_subfieldOfFieldSubstructure]
  have hStable (e : E) (x : PositiveField B) (hx : (x : B) ∈ D) : (g.pow e x : B) ∈ D :=
    (hD₀ _).mp (namedFieldPowers_mem_substructure terms hB hQE g D₀ e x ((hD₀ _).mpr hx))
  obtain ⟨inputs⟩ := hInput f hf hOld aB rfl g pow pow' hStable
  letI := inputs.residueStructure
  letI := inputs.residueModel
  obtain ⟨res, hres⟩ := inputs.sourceResidueEmbedding
  let m : B := -1
  have hm : m.val = -1 := by
    rw [← ringInclusionOfFieldSubstructure_apply terms hK B m, map_neg, map_one]
  have hmD : p m ∈ subfieldOfFieldSubstructure terms hK A₀ := by
    rw [map_neg, map_one]
    exact Subfield.neg_mem _ (Subfield.one_mem _)
  have hmA : m.val ∈ A₀ :=
    (hD₀ m).mpr hmD
  let minusOne : A.source.carrier .vf := ⟨m.val, hmA⟩
  have hminus' : A.embedding.toEmbedding .vf minusOne = -1 := by
    rw [← hOld minusOne]
    change f m = -1
    rw [← ringHomOfFieldEmbedding_apply terms hB hF f m, map_neg, map_one]
  let base : A.source.carrier .vf ⊆ B := le_adjoinFieldRepresentative A₀ a.val
  have hRep : Set.range (fun c : A.source.carrier .vf => (⟨c.val, base c.property⟩ : B)) = (D : Set B) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact (hD₀ _).mp c.property
    · intro hx
      have hm : x.val ∈ A₀ := (hD₀ x).mpr hx
      exact ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
  let R := inputs.sourceRank
  let pre := R.residue
  let old : Set (Residue I) := {s | residueRV I s ∈ rv I '' (D : Set B)}
  have hb' : rv Q (lq aB.val) = A.embedding.toEmbedding .rv t := (congrArg (rv Q) hf).trans hb
  obtain ⟨C, hAC, hC, hMap⟩ :=
    exists_fixedRVExtension_of_common_valued_adjunction I I' O Q hO hQ pow.pow pow'.pow PO.pow PQ.pow
      A B f base hOld id lp lq (fun _ => rfl) (fun _ => rfl) p q hp hq hpMono hqMono hpVal hqVal
      D hRep g.pow gO.pow gQ.pow pow.agrees pow'.agrees PO.agrees PQ.agrees
      g.zero g.one g.add g.mul pow.units pow'.units hStable hQE minusOne hm hminus'
      aB t ht ha hb' R.valueRank inputs.targetRank R.oldValues inputs.targetOldValues R.oldResidues
      old (fun _ => Iff.rfl) pre.matroid pre.ground R.residueRank
      pre.nonloop pre.closure res hres inputs.targetResidueEmbedding graph g.defines gO.defines gQ.defines
      pow.offPositive PO.offPositive PQ.offPositive
  have haC : a.val ∈ C.source.carrier .vf := hC.symm ▸ gen.property
  exact ⟨C, hAC, hC, haC, (hMap gen haC).trans hf⟩

/-- The generated-field argument gives the representative step
used by the Shoenfield iteration for every fresh named RV element. -/
theorem exists_fixedRVExtension_of_tconvex_inputs
    (hOM : IsOMinimalFieldTheory.{u, v, z} T) (hQE : EliminatesQuantifiers T)
    (hInput : ∀ (a : PositiveField K) (b : F) (s : A.source.carrier .rv),
      s.val ∉ rv O '' A.source.carrier .vf →
      rv O a.val = s.val → rv Q b = A.embedding.toEmbedding .rv s →
      HasOneGeneratorTConvexInputs (T := T) terms hK hF O Q gO gQ PO PQ hO hQ A a b)
    (t : RV0 O) (ht : t ∈ W) (hFresh : t ∉ rv O '' A.source.carrier .vf) :
    ∃ C : FixedRVLift (canonicalStructure (L := L) O hO PO.pow) (canonicalStructure Q hQ PQ.pow) W,
      A ≤ C ∧ t ∈ rv O '' C.source.carrier .vf := by
  apply exists_fixedRVExtension_of_positive_representative_step O Q hO hQ PO.pow PQ.pow terms hK A _ t ht hFresh
  intro x hx hw hNew
  let a : PositiveField K := ⟨x, hx⟩
  let s : A.source.carrier .rv := ⟨rv O x, A.rv_eq.symm ▸ hw⟩
  obtain ⟨b, hb⟩ := rv_surjective Q (A.embedding.toEmbedding .rv s)
  obtain ⟨C, hAC, _, hxC, _⟩ :=
    exists_fixedRVExtension_of_generated_adjunction terms hK hF O Q gO gQ PO PQ hO hQ A
      hOM hQE s hNew a b rfl hb (hInput a b s hNew rfl hb)
  exact ⟨C, hAC, hxC⟩

end GeneralizedEuler.Section2
