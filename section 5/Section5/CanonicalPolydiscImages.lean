module

public import Section5.NamedDiscSlices
public import Section5.CanonicalNamedDiscComparison
public import Section3.DiscPartitionFormula
public import Section3.CanonicalImmediatePolydiscs
import all Section5.CanonicalPreparation
import all Section3.CanonicalBoundary
import all Section5.CanonicalSaturatedIntegration
import all Section3.DiscGraphImages
import all Section3.PolydiscImages
import all Section3.DiscParameters
import all Section2.GeneratedSubstructure
import all Section2.CanonicalRecovery
import all Section2.DiscCodes

set_option linter.style.haveILetI false

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Cardinal Set

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {G : ℕ → Type u}

/-- Lemma 3.13 for arbitrary small two-sorted bases and proper named
disc codes. Each coordinate slice uses the unary term from Lemma 3.8
over the base enlarged by the other coordinates. -/
theorem canonical_atomic_polydisc_image [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G) (hQE : EliminatesQuantifiers T)
    (residue : d.HasResidueRestrictions)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ)
    (hL : #(Σ i, L.Functions i) ≤ μ) (closure : HasDiscParameterFieldClosure d μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ U, (univ : Set K).Definable₁ (convexLanguage L) U → UnaryValuativeSet d.ring U) →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    (∀ S : SortedSubstructure d.structureOn, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      PositioningChartHypotheses S) →
    ∀ (S : SortedSubstructure d.structureOn), #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
    (∃ b : S.carrier .rv, b.val ≠ 0 ∧ unsignedValue d.ring b.val ≠ 1) →
    ∀ {m n : ℕ} (closed : Fin m → Bool) (C : Fin m → DiscCode d.ring)
    (c : Fin m → K) (t : Fin m → RV0 d.ring), (∀ i, unsignedValue d.ring (t i) ≠ 0) →
    representsDiscTuple d.ring closed C c t →
    ∀ (a : Fin n → K) (r : Fin n → d.ring.ValueGroup), (∀ j, r j ≠ 0) →
    ∀ f : (Fin n → K) → K,
    let A := {x | ∀ j, x j ∈ openDisc d.ring (a j) (r j)}
    GeneratesType {U : Set (Fin n → K) | definableWithDiscParameters (L := L) d.ring d.convex
      d.rvPowers.pow S.carrier closed C {v : fieldAssignment n (CanonicalSort d.ring) | v .vf ∈ U}} A →
    definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier closed C
      {v : fieldAssignment (n+1) (CanonicalSort d.ring) | (v .vf ∘ Fin.castSucc) ∈ A ∧
        f (v .vf ∘ Fin.castSucc) = v .vf (Fin.last n)} →
    IsPointOrOpen d.ring (f '' A) ∧ ∃ t, ∀ y ∈ f '' A, rv d.ring y = t := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density noMax sat hom holly cells charts S hS step m n closed C c t proper rep a r hr f A atom dg
  letI := density
  let O := d.ring
  let M := d.structureOn
  let J := convexLanguage L
  obtain ⟨b,hb,hv⟩ := step
  let graph := {v : Fin (n+1) → K | v ∘ Fin.castSucc ∈ A ∧ f (v ∘ Fin.castSucc) = v (Fin.last n)}
  obtain ⟨Q,_,name,j,hj,defGraph⟩ :=
    named_disc_definition_with_RV_representatives d hd presentation S b closed C graph dg
  let Rep := DiscRVRepresentativeClass O closed C (Subtype.val ∘ name)
  let rename : Fin (n+1) → Fin n ⊕ Unit := Fin.lastCases (.inr ()) Sum.inl
  have df : OverRepresentativeClass (L := J) (S.carrier .vf) Rep (FieldGraphOn A f) := by
    convert OverRepresentativeClass.pullback defGraph rename using 1
    ext x
    change (x ∘ Sum.inl ∈ A ∧ x (.inr ()) = f (x ∘ Sum.inl)) ↔
      ((x ∘ rename) ∘ Fin.castSucc ∈ A ∧ f ((x ∘ rename) ∘ Fin.castSucc) = (x ∘ rename) (Fin.last n))
    have eq : (x ∘ rename) ∘ Fin.castSucc = x ∘ Sum.inl := by funext i; simp [rename]
    rw [eq]
    simp only [Function.comp_apply,rename,Fin.lastCases_last]
    exact and_congr_right (fun _ => eq_comm)
  have dA : OverRepresentativeClass (L := J) (S.carrier .vf) Rep A := by
    convert df.project using 1
    ext x
    change x ∈ A ↔ ∃ y : Unit → K, (Sum.elim x y) ∘ Sum.inl ∈ A ∧
      (Sum.elim x y) (.inr ()) = f ((Sum.elim x y) ∘ Sum.inl)
    exact ⟨fun hx => ⟨fun _ => f x,hx,rfl⟩,fun ⟨_,hx,_⟩ => hx⟩
  have repAtom : AtomicOver (OverRepresentativeClass (L := J) (S.carrier .vf) Rep) A := by
    exact ⟨dA,atom.nonempty,fun U hU => atom.uniform U
      (named_disc_definition_of_RV_representatives d S name closed C U hU)⟩
  have im := atomic_image_with_representatives repAtom f df
  have fieldCard (B : SortedSubstructure M) (small : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ) :
      #(B.carrier .vf) ≤ μ :=
    (Cardinal.mk_le_of_injective (f := fun x : B.carrier .vf => (⟨TCsort.vf,x⟩ : TaggedVar
      (fun s => (B.carrier s : Type u)))) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)).trans small
  have taxonomy : IsAtomicShape O (f '' A) :=
    atomic_shape_of_named_RV_and_discs d hd hμ hκ density noMax sat hom holly cells closed C
      (Subtype.val ∘ name) j (by simpa only [Function.comp_apply,hj] using hb)
      (by simpa only [Function.comp_apply,hj] using hv)
      (discRVRepresentativeClass_nonempty O rep _) (S.carrier .vf) (fieldCard S hS) _ im
  have shape : IsPointOrOpen O (f '' A) := by
    apply polydisc_image_of_unary_slices O d.convex f (fun j => openDisc O (a j) (r j)) _ taxonomy
    intro i x hx
    cases n with
    | zero => exact i.elim0
    | succ n =>
      let D := fun j => openDisc O (a j) (r j)
      let p := fieldTupleAssignment (X := CanonicalSort O) (x ∘ i.succAbove)
      let B := (M).termGenerated (namedFieldAssignment S p)
      have hB : #(TaggedVar (fun s => (B.carrier s : Type u))) ≤ μ :=
        small_sorted_base_of_field_generators d hQE residue hμ hL
          (card_named_tuple_le S (MixedVariables n Empty) hμ hS) (namedTuple S p)
      have onSlice := coordinate_atom_over_disc_codes S F d.orderedTerms closed C ⟨c,t,rep⟩ D x hx i atom
      have sliceGraph := coordinate_graph_over_disc_codes S closed C D x hx i f dg
      obtain ⟨τ,same⟩ := field_term_on_atom_of_canonical_disc_parameter_closure d hμ closure B
        (fieldCard B hB) closed C c t proper rep (D i) (fun y => f (Function.update x i y)) onSlice sliceGraph
      exact unary_image_on_atom_over_disc_codes_of_term B (charts B hB) closed C onSlice τ same
        (a i) (r i) (hr i) Subset.rfl
  exact ⟨shape,rv_constant_of_atomic_point_or_open O im.2
    (unary_zero_over_class F.valued.toFieldTerms (d.orderedTerms.valued O).toInterpretsFieldTerms) shape⟩

/-- Membership in the named polydisc is definable from its codes, at
any chosen coordinates of the tuple. -/
theorem named_open_polydisc_definition
    (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ (S : SortedSubstructure d.structureOn) {n k : ℕ} (C : Fin n → DiscCode d.ring)
      (coord : Fin n → Fin k),
      definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier (fun _ => false) C
        {w : fieldAssignment k (CanonicalSort d.ring) | ∀ i, w .vf (coord i) ∈ (C i).points d.ring} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro S n k C coord
  let O := d.ring
  let J := convexLanguage L
  let name : Empty → S.carrier .rv := Empty.elim
  let W := (S.carrier .vf : Type u) ⊕ (Fin k ⊕ (Fin n ⊕ (Fin n ⊕ Empty)))
  let θ (i : Fin n) : J.Formula W := discMemberFormula F.valued.toFieldTerms false
    (.var (.inr (.inl (coord i)))) (.var (.inr (.inr (.inl i)))) (.var (.inr (.inr (.inr (.inl i)))))
  apply named_disc_definition_of_RV_representatives d S name (fun _ => false) C
    {w : Fin k → K | ∀ i, w (coord i) ∈ (C i).points O}
  refine ⟨Formula.iInf θ,fun x b hb => ?_⟩
  rw [Formula.realize_iInf]
  apply forall_congr'
  intro i
  rw [hb.1 i]
  exact (realize_discMemberFormula O (d.orderedTerms.valued O).toInterpretsFieldTerms false
    (.var (.inr (.inl (coord i))) : J.Term W) (.var (.inr (.inr (.inl i)))) (.var (.inr (.inr (.inr (.inl i)))))
    (Sum.elim Subtype.val (Sum.elim x b))).symm

/-- On the named product, a sorted graph over the old names uses only
those names and the disc codes. -/
theorem graph_restricted_to_named_open_polydisc
    (d : CanonicalQEModel T Tv F graph K) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    ∀ {V : TCsort → Type u} (v : ∀ s, V s → CanonicalSort d.ring s)
      {n : ℕ} (C : Fin n → DiscCode d.ring) (G : SortedFormula L E (DiscPartition.FBlock V (n+1))),
      let S := d.structureOn.termGenerated v
      definableWithDiscParameters (L := L) d.ring d.convex d.rvPowers.pow S.carrier (fun _ => false) C
        {w : fieldAssignment (n+1) (CanonicalSort d.ring) |
          (∀ i, w .vf i.castSucc ∈ (C i).points d.ring) ∧
          G.realize d.structureOn (appendSortedBlock v (w .vf))} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  intro V v n C G S
  let O := d.ring
  let M := d.structureOn
  let W (s : TCsort) := (S.carrier s : Type u) ⊕ (Fin n ⊕ MixedVariables (n+1) Empty s)
  let name (s : TCsort) (a : V s) : S.carrier s := M.termGeneratedAssignment v s a
  let relabel (s : TCsort) : DiscPartition.FBlock V (n+1) s → W s
    | .inl a => .inl (name s a)
    | .inr ⟨j,⟨rfl⟩⟩ => .inr (.inr j)
  obtain ⟨φ,truth⟩ := named_open_polydisc_definition d S C Fin.castSucc
  refine ⟨φ.conjunction (G.relabel relabel),fun a t ht w => ?_⟩
  rw [SortedFormula.realize_conjunction,SortedFormula.realize_relabel,←truth a t ht w]
  have eq : (fun s => Sum.elim Subtype.val (Sum.elim (discAssignment O a t s) (w s)) ∘ relabel s) =
      appendSortedBlock v (w .vf) := by
    funext s j
    rcases j with j | ⟨j,⟨rfl⟩⟩ <;> rfl
  rw [eq]
  rfl

open DiscPartition in
/-- On an open polydisc contained in one old pure field type, the image
condition follows by naming only that polydisc's codes. -/
theorem canonical_good_polydisc_image_of_uniform_pure_tests [T.IsUniversal]
    (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G) (hQE : EliminatesQuantifiers T)
    (residue : d.HasResidueRestrictions)
    {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) (hL : #(Σ i, L.Functions i) ≤ μ)
    (closure : HasDiscParameterFieldClosure d μ) (moves : HasImmediatePolydiscTransitivity d μ) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := convexStructure d.ring L
    DenselyOrdered d.ring.ValueGroup → NoMaxOrder d.ring.ValueGroup →
    SaturatedExtension.IsSat (L := convexLanguage L) K κ → SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    (∀ U, (univ : Set K).Definable₁ (convexLanguage L) U → UnaryValuativeSet d.ring U) →
    (∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
      (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) →
    (∀ S : SortedSubstructure d.structureOn, #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ →
      PositioningChartHypotheses S) →
    ∀ {V : TCsort → Type u}, #(TaggedVar V) ≤ μ →
    ∀ (v : ∀ s, V s → CanonicalSort d.ring s) (j : V .rv) {n : ℕ}
      (A : SortedFormula L E (FBlock V n)) (G : SortedFormula L E (FBlock V (n+1)))
      (b : Fin (n+n) → K),
    let ball := sortedOpenDisc (E := E) F.minusOne F.valued.toFieldTerms
    let D := productAt ball d.structureOn b
    (stepGuard j).realize d.structureOn v →
    (graphFunctionGuard A G).realize d.structureOn v →
    D.Nonempty → (∀ x ∈ D, A.realize d.structureOn (appendSortedBlock v x)) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ φ : L.Formula (V .vf ⊕ Fin n),
      φ.Realize (Sum.elim (v .vf) x) ↔ φ.Realize (Sum.elim (v .vf) y)) →
    GoodDiscImage d.structureOn ball (imageAt d.structureOn ball G v b) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro density noMax sat hom holly cells charts V hV v j n A G b ball D step fn ne inside uniform
  classical
  let O := d.ring
  let M := d.structureOn
  let Z := CanonicalSort O
  let S := M.termGenerated v
  let a : Fin n → K := b ∘ Fin.castAdd n
  let r : Fin n → O.ValueGroup := O.valuation ∘ b ∘ Fin.natAdd n
  have points : D = {x | ∀ i, x i ∈ openDisc O (a i) (r i)} := by
    ext x
    change (∀ i, x i ∈ ballAt (sortedOpenDisc F.minusOne F.valued.toFieldTerms)
      (canonicalStructure O d.convex d.rvPowers.pow) (a i) (b (Fin.natAdd n i))) ↔ _
    simp_rw [sortedOpenDisc_canonical O d.convex d.rvPowers.pow F.minusOne
      d.orderedTerms.realize_minusOne F.valued.toFieldTerms (d.orderedTerms.valued O).toInterpretsFieldTerms]
    rfl
  have hr (i : Fin n) : r i ≠ 0 := by
    obtain ⟨x,hx⟩ := ne
    have h : O.valuation (x i-a i) < r i := (points ▸ hx) i
    exact (zero_le.trans_lt h).ne'
  let C (i : Fin n) : DiscCode O := openDiscCode O (a i) (r i) (hr i)
  let t (i : Fin n) : RV0 O := rv O (b (Fin.natAdd n i))
  have rep : representsDiscTuple O (fun _ => false) C a t := by
    intro i
    change (C i).points O = openDisc O (a i) (unsignedValue O (t i))
    rw [show unsignedValue O (t i) = r i from unsignedValue_rv O (b (Fin.natAdd n i))]
    exact openDiscCode_points O (a i) (r i) (hr i)
  have hC (i : Fin n) : (C i).points O = openDisc O (a i) (r i) :=
    openDiscCode_points O (a i) (r i) (hr i)
  have smallF : #(V .vf) ≤ μ :=
    (Cardinal.mk_le_of_injective (f := fun i : V .vf => (⟨.vf,i⟩ : TaggedVar V))
      (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)).trans hV
  have smallS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ :=
    small_sorted_base_of_field_generators d hQE residue hμ hL hV v
  have value := (stepGuard_canonical O d.convex d.rvPowers.pow j v).mp step
  have stepS : ∃ z : S.carrier .rv, z.val ≠ 0 ∧ unsignedValue O z.val ≠ 1 :=
    ⟨M.termGeneratedAssignment v .rv j,value⟩
  have moves' (x y : Fin n → K) (hx : ∀ i, x i ∈ (C i).points O) (hy : ∀ i, y i ∈ (C i).points O) :
      ∃ e : SortedIsomorphism M M, (∀ i, e.toEmbedding .vf (x i) = y i) ∧
        (∀ a ∈ S.carrier .vf, e.toEmbedding .vf a = a) ∧ ∀ t, e.toEmbedding .rv t = t := by
    obtain ⟨e,hit,fix,fixRV⟩ := moves (v .vf) smallF a r (fun i => openDisc_nontrivial O _ (hr i))
      (fun x hx y hy => uniform x (points.symm ▸ hx) y (points.symm ▸ hy)) x y
      (fun i => hC i ▸ hx i) (fun i => hC i ▸ hy i)
    refine ⟨e,hit,?_,fixRV⟩
    intro x hx
    have eq : e.mapAssignment v = v := by
      funext s i
      rw [SortedEmbedding.mapAssignment_apply]
      cases s
      · exact fix i
      · exact fixRV _
    obtain ⟨τ,rfl⟩ := hx
    have term := e.toSortedEmbedding.realize_term v τ
    rw [show e.toSortedEmbedding.mapAssignment v = v from eq] at term
    exact term
  have atom : GeneratesType {U : Set (Fin n → K) |
      definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier (fun _ => false) C
        {v : fieldAssignment n Z | v .vf ∈ U}} D := by
    refine ⟨ne,fun U du x hx y hy => ?_⟩
    exact polydisc_uniform_over_its_codes O d.convex d.rvPowers.pow S.carrier C a t rep (Equiv.refl _)
      du moves' (fieldTupleAssignment x) (fieldTupleAssignment y)
      (fun i => (hC i).symm ▸ (points ▸ hx) i) (fun i => (hC i).symm ▸ (points ▸ hy) i)
  have funDecl := (graphFunctionGuard_realize M v A G).mp fn
  let f (x : Fin n → K) := if h : x ∈ D then (funDecl x (inside x h)).exists.choose else 0
  have graphAt (x : Fin n → K) (hx : x ∈ D) (z : K) :
      G.realize M (appendSortedBlock v (Fin.snoc x z)) ↔ z = f x := by
    rw [show f x = (funDecl x (inside x hx)).exists.choose from dite_eq_left hx]
    obtain ⟨w,hw,uniq⟩ := funDecl x (inside x hx)
    have e := uniq _ ((funDecl x (inside x hx)).exists.choose_spec)
    rw [e]
    exact ⟨uniq z,fun h => h.symm ▸ hw⟩
  have dg : definableWithDiscParameters (L := L) O d.convex d.rvPowers.pow S.carrier (fun _ => false) C
      {w : fieldAssignment (n+1) Z | (w .vf ∘ Fin.castSucc) ∈ D ∧
        f (w .vf ∘ Fin.castSucc) = w .vf (Fin.last n)} := by
    convert graph_restricted_to_named_open_polydisc d v C G using 1
    ext w
    let x := w .vf ∘ Fin.castSucc
    let z := w .vf (Fin.last n)
    have inCode : x ∈ D ↔ ∀ i, w .vf i.castSucc ∈ (C i).points O := by
      rw [points]; simp only [hC]; rfl
    have eq : Fin.snoc x z = w .vf := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [x,z]
    change (x ∈ D ∧ f x = z) ↔ (_ ∧ G.realize M (appendSortedBlock v (w .vf)))
    rw [← inCode, ← eq]
    exact and_congr_right (fun h => eq_comm.trans (graphAt x h z).symm)
  have image := canonical_atomic_polydisc_image d hd presentation hQE residue hμ hκ hL closure
    density noMax sat hom holly cells charts S smallS stepS (fun _ => false) C a t (fun i => by
      change unsignedValue O (rv O (b (Fin.natAdd n i))) ≠ 0
      rw [unsignedValue_rv]
      exact hr i) rep a r hr f (points ▸ atom) (points ▸ dg)
  have eqImage : imageAt M ball G v b = f '' D := by
    ext y
    change (∃ x ∈ D, G.realize M (appendSortedBlock v (Fin.snoc x y))) ↔ _
    exact ⟨fun ⟨x,hx,hy⟩ => ⟨x,hx,((graphAt x hx y).mp hy).symm⟩,
      fun ⟨x,hx,hy⟩ => ⟨x,hx,(graphAt x hx y).mpr hy.symm⟩⟩
  have imageNonempty := ne.image f
  rw [show imageAt d.structureOn ball G v b = f '' D from eqImage]
  apply (goodDiscImage_canonical O d.convex d.rvPowers.pow F.minusOne d.orderedTerms.realize_minusOne
    F.valued.toFieldTerms (d.orderedTerms.valued O).toInterpretsFieldTerms (f '' D) imageNonempty).mpr
  rw [points]
  exact ⟨image.2,image.1⟩

open DiscPartition in
/-- The fixed-base partition of 3.16 and 3.17. Taking the image of the
pure field syntax as the allowed tests gives the pure partition. Taking
all sorted formulas gives the partition for mixed definability. -/
theorem canonical_fixed_base_polydisc_partition [T.IsUniversal]
    (hQE : EliminatesQuantifiers T) (hQEv : EliminatesQuantifiers Tv)
    (hOM : IsOMinimalFieldTheory.{u,u,u} T)
    {G : ℕ → Type u} (presentation : ContinuousFieldPresentation.{u,u,u,u} T F G)
    (pair : ∀ (N : Type u) (V : (convexLanguage L).Structure N),
      letI := V; N ⊨ Tv → Nonempty (ProperTConvexPair T F N V))
    (residueModel : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N]
      [L.Structure N] (O : ValuationSubring N),
      letI := Preorder.topology N
      ∀ ho : IsTConvex L O, InterpretsOrderedFieldTerms (A := N) F → N ⊨ T →
        O.valuation.IsNontrivial → Nonempty (TConvexResidueModel T F O ho.isOrderConvex))
    (powers : ∀ (N : Type u) [Field N] [LinearOrder N] [IsStrictOrderedRing N] [L.Structure N],
      letI := Preorder.topology N
      InterpretsOrderedFieldTerms (A := N) F → N ⊨ T → ∃ pow : NamedFieldPowers N graph,
        ∀ e, Continuous (fun x : PositiveField N => (pow.pow e x : N)))
    (pullback : ResidueSectionsOnElementaryPullbacks.{u,u,u} T)
    (wilkie : OneGeneratorWilkieBounds.{u,u,u,u} hQE F graph)
    (exchange : ∀ (N : Type u) [L.Structure N] [N ⊨ T], HasDefinableClosureExchange L N)
    (tyne : ∀ {N : Type u} (c : CanonicalQEModel T Tv F graph N), c.satisfiesTCVF →
      letI := c.field; letI := c.order; letI := c.languageStructure
      HasTyneAdjunctionProperties F c.orderedTerms c.ring)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (geometry : ∀ {N : Type u} (d : CanonicalQEModel T Tv F graph N), d.satisfiesTCVF →
      CanonicalIntegrationGeometry d)
    (cells : ∀ {N : Type u} (d : CanonicalQEModel T Tv F graph N), d.satisfiesTCVF →
      letI := d.field
      letI := d.order
      letI := d.orderedRing
      letI := d.languageStructure
      ∀ U, ValueDefinable (L := L) d.ring univ U → ∃ Q : Finset (Set d.ring.ValueGroup),
        (∀ V ∈ Q, IsUnaryCell V) ∧ U = ⋃ V ∈ Q, V) :
    let Tc := interpretedValuedTheory (presentation.interpretation graph) F.minusOne Tv
    ∀ {V X : TCsort → Type u} {n : ℕ}
      (A : SortedFormula L E (FBlock V n)) (G : SortedFormula L E (FBlock V (n+1)))
      (step : V .rv) (tests : Set (SortedFormula L E (FBlock V n))),
      (∀ φ : L.Formula (V .vf ⊕ Fin n), pureFieldBlockFormula (E := E) F.minusOne φ ∈ tests) →
    let ball := sortedOpenDisc (E := E) F.minusOne F.valued.toFieldTerms
    ∃ C : Finset (SortedFormula L E (FBlock V n)), (↑C : Set _) ⊆ tests ∧
      ∀ (M : SortedStructure L E X) (v : ∀ s, V s → X s), (∀ s, Nonempty (X s)) →
        (∀ φ ∈ Tc, φ.realize M) →
        ((stepGuard step).conjunction (graphFunctionGuard A G)).realize M v →
      let dom := {a | A.realize M (appendSortedBlock v a)}
      let piece := truthCell dom (fun φ => {a | φ.realize M (appendSortedBlock v a)}) C
      (∀ x ∈ dom, ∃! j, x ∈ piece j) ∧ (∀ j, BlockDefinable M v .vf (piece j)) ∧
      ∀ j b, (productAt ball M b).Nonempty → productAt ball M b ⊆ piece j →
        GoodDiscImage M ball (imageAt M ball G v b) := by
  let I := presentation.interpretation graph
  let Tc := interpretedValuedTheory I F.minusOne Tv
  intro Tc' V X n A G step tests pureTests
  let ball := sortedOpenDisc (E := E) F.minusOne F.valued.toFieldTerms
  let guard := (stepGuard step).conjunction (graphFunctionGuard A G)
  let μ := max (max ℵ₀ (#(Σ i, L.Functions i))) (#(TaggedVar V))
  have hμ : ℵ₀ ≤ μ := (le_max_left _ _).trans (le_max_left _ _)
  have hL : #(Σ i, L.Functions i) ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  have hV : #(TaggedVar V) ≤ μ := le_max_right _ _
  apply partition_polydisc_images_with_guard (X := X) Tc A G ball guard tests
  intro P oldNames bounds product base ne inside uniform
  obtain ⟨d₀,hd₀,⟨i⟩⟩ := exists_canonical_model_of_interpretedValuedTheory
    presentation pair residueModel powers P.model P.models
  obtain ⟨N,d,e,hd,immediate,⟨sat,hom⟩,el⟩ := canonical_extension_with_valued_homogeneity
    d₀ hd₀ (Order.succ μ) (Cardinal.isRegular_succ hμ) hQE hQEv hOM
    presentation pair residueModel powers pullback wilkie exchange
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := d.models
  letI := convexStructure d.ring L
  letI := Preorder.topology N
  letI : OrderTopology N := ⟨rfl⟩
  letI := rvLinearOrder d.ring d.convex
  letI := rvOrderTopology d.ring d.convex
  letI := residueOrderTopology d.ring d.convex
  let O := d.ring
  let M := d.structureOn
  let embed := e.comp i.toSortedEmbedding
  have elem {W : TCsort → Type u} (φ : SortedFormula L E W) (v : ∀ s, W s → P.carrier s) :
      φ.realize M (embed.mapAssignment v) ↔ φ.realize P.model v := by
    exact (el φ (i.mapAssignment v)).trans (i.realize_iff φ v)
  let v := embed.mapAssignment (objectBaseAssignment P.point)
  let b := embed.toEmbedding .vf ∘ P.point .vf ∘ fresh
  have goodGuard : guard.realize M v := (elem guard _).mpr base
  obtain ⟨stepM,fnM⟩ := (SortedFormula.realize_conjunction _ _ _ _).mp goodGuard
  obtain ⟨neM,insideM,testsM,transfer⟩ := polydisc_tests_transfer embed (fun φ v => elem φ v)
    (objectBaseAssignment P.point) (P.point .vf ∘ fresh) A G ball tests ne inside uniform
  have pure (x : Fin n → N) (hx : x ∈ productAt ball M b)
      (y : Fin n → N) (hy : y ∈ productAt ball M b) (φ : L.Formula (V .vf ⊕ Fin n)) :
      φ.Realize (Sum.elim (v .vf) x) ↔ φ.Realize (Sum.elim (v .vf) y) := by
    rw [← realize_pureFieldBlockFormula d φ v x, ← realize_pureFieldBlockFormula d φ v y]
    exact testsM _ (pureTests φ) x hx y hy
  obtain ⟨induced,_,_,holly,calculus⟩ := geometry d hd
  have nd : O.valuation.IsNontrivial := by
    letI := residueLinearOrder O d.convex
    letI := Preorder.topology (Residue O)
    exact hd.1.nontrivial
  letI := d.powers.value_denselyOrdered O nd
  obtain ⟨x,hx,less⟩ := (Valuation.isNontrivial_iff_exists_lt_one O.valuation).mp nd
  have noMax : NoMaxOrder O.ValueGroup := by
    have large := (one_lt_inv₀ (pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hx))).mpr less
    refine ⟨fun γ => ?_⟩
    by_cases h : γ = 0
    · exact ⟨1,h ▸ zero_lt_one⟩
    · exact ⟨γ * (O.valuation x)⁻¹,by
        simpa only [mul_one] using mul_lt_mul_of_pos_left large (pos_iff_ne_zero.mpr h)⟩
  have eps : ∃ x : N, 0 < x ∧ O.valuation x < 1 := ⟨|x|,abs_pos.mpr hx,by simpa only [valuation_abs] using less⟩
  obtain ⟨R,_,_,models⟩ := d.realizes_interpretedTheory hd presentation
  have eqv {W : TCsort → Type u} (φ : SortedFormula L E W) :
      ∃ ψ : SortedFormula L E W, ψ.IsQF ∧ ∀ v, ψ.realize M v ↔ φ.realize M v := by
    obtain ⟨ψ,hψ,h⟩ := exists_qf_equivalent_of_proper_tconvex_inputs hQE hQEv hOM presentation
      pair residueModel powers pullback wilkie exchange φ
    exact ⟨ψ,hψ,fun v => (h (⟨_,M,v,(fun s => by cases s <;> exact ⟨0⟩),models⟩ :
      Tc.PointedModel W)).symm⟩
  have realizes (P : Type u) (h : #P ≤ μ) : RealizesFinitelySatisfiableFieldTypes (convexLanguage L) N P :=
    sat.realizesFieldTypes (h.trans_lt (Order.lt_succ μ))
  have adjunction : d.hasAdjunctionInputs d :=
    d.adjunctionInputs_of_residue_sections d hQE hd hd pullback wilkie exchange
  have residue := d.residueRestrictions_of_sections hQE hd pullback
  let S := M.termGenerated v
  have hS : #(TaggedVar (fun s => (S.carrier s : Type u))) ≤ μ :=
    small_sorted_base_of_field_generators d hQE residue hμ hL hV v
  have critical {P : Type u} (s : Finset (L.Term (Option P))) :=
    critical_family_of_ominimality F d.orderedTerms s (hOM N _ d.orderedTerms)
      (canonical_continuity_cells d hOM calculus)
      (canonical_uniform_finiteness d hμ realizes R S hS)
  have detect := detects_new_RV_of_tyne F d.orderedTerms O (tyne d hd)
  have charts := canonical_positioning_charts d adjunction hOM hQE only eqv
    hμ realizes detect R eps critical holly calculus
  have closure := disc_parameter_field_closure_of_homogeneity d hd hQE hOM pullback wilkie exchange
    hμ (Order.lt_succ μ) hL immediate sat (tyne d hd)
  have move : HasImmediatePolydiscTransitivity d μ := by
    intro P p
    exact immediate_automorphism_on_polydisc_of_homogeneity d adjunction hOM hQE hμ (Order.lt_succ μ)
      immediate hL detect p
  exact transfer.mp (canonical_good_polydisc_image_of_uniform_pure_tests d hd presentation hQE residue
    hμ (Order.lt_succ μ) hL closure move inferInstance noMax sat hom
    (canonical_holly_of_field_definition d holly) (cells d hd) charts hV v step A G b
    stepM fnM neM insideM pure)

/-- A lifted pure formula over the indexed field names defines a set
over the range of those same names in the pure field language. -/
theorem lifted_pure_test_definable_over_field_names
    (d : CanonicalQEModel T Tv F graph K) {V : TCsort → Type u} {n : ℕ} :
    letI := d.field
    letI := d.languageStructure
    ∀ (v : ∀ s, V s → CanonicalSort d.ring s) (φ : L.Formula (V .vf ⊕ Fin n)),
      (range (v .vf)).Definable L {x | (pureFieldBlockFormula (E := E) F.minusOne φ).realize
        d.structureOn (appendSortedBlock v x)} := by
  letI := d.field
  letI := d.languageStructure
  intro v φ
  let P := range (v .vf)
  let name (i : V .vf) : P := ⟨v .vf i,mem_range_self i⟩
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel (Sum.map name id),Set.ext (fun x => ?_)⟩
  rw [mem_ofPred_eq,mem_ofPred_eq,realize_pureFieldBlockFormula d φ v x,Formula.realize_relabel]
  have eq : Sum.elim (v .vf) x = Sum.elim Subtype.val x ∘ Sum.map name id := by
    funext i
    cases i <;> rfl
  rw [eq]

/-- The pure partition in Corollary 3.16 uses only the original VF
names even when the surrounding two-sorted structure has RV names. -/
theorem pure_polydisc_partition_pieces
    (d : CanonicalQEModel T Tv F graph K) {V : TCsort → Type u} {n : ℕ} :
    letI := d.field
    letI := d.languageStructure
    ∀ (v : ∀ s, V s → CanonicalSort d.ring s) (A : L.Formula (V .vf ⊕ Fin n))
      (B : Finset (SortedFormula L E (DiscPartition.FBlock V n))),
      (↑B : Set _) ⊆ range (fun φ : L.Formula (V .vf ⊕ Fin n) => pureFieldBlockFormula (E := E) F.minusOne φ) →
      ∀ pat : B → Bool, (range (v .vf)).Definable L
        (truthCell {a | (pureFieldBlockFormula (E := E) F.minusOne A).realize d.structureOn (appendSortedBlock v a)}
          (fun φ => {a | φ.realize d.structureOn (appendSortedBlock v a)}) B pat) := by
  letI := d.field
  letI := d.languageStructure
  intro v A B hB pat
  apply DiscPartition.pure_definable_partition_pieces (lifted_pure_test_definable_over_field_names d v A)
  intro φ hφ
  obtain ⟨ψ,rfl⟩ := hB hφ
  exact lifted_pure_test_definable_over_field_names d v ψ

end GeneralizedEuler.Section5
