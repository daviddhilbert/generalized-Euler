module

public import Section5.CanonicalTensorPresentation
public import Section4.FixedBaseFiberPartition
public import Section4.FixedBaseTupleReduction
import all Section5.CanonicalTensorPresentation
import all Section2.RVSplitCoordinates
import all Section2.RVCoordinatePrimitives
import all Section4.SignedShears

/-! Lemmas 4.17 and 4.18 in a canonical ambient, over every fixed base
supplied by the integration theorem. The residue--value separation, the
fixed-base points of Remark 4.1, RV quantifier elimination and the signed
shears are those of the canonical model. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} {L : Language.{z,z}} {E : Type z} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- The residue--value separation of fixed-base RV sets for a value
section of the canonical base. -/
private theorem canonical_separation (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (continuousPowers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (base : SortedSubstructure d.structureOn) (neg : rv d.ring (-1) ∈ base.carrier .rv),
      FixedBaseProjectionIntegration base neg →
      ∃ V : RVValueSection d.ring, ∀ {I : Type} [Finite I] (D : Set (I → RV0 d.ring)),
        isRVSet d.structureOn base D →
        SeparatedSets (fun _ => True) (fun _ => True)
          {w : (I → d.ring.ValueGroupˣ) × (I → Residue d.ring) | (fun i => V.join (w.1 i) (w.2 i)) ∈ D} := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  letI : OrderTopology K := ⟨rfl⟩
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  letI := residueLinearOrder O d.convex
  letI := residue_isOrderedRing O d.convex
  letI := Preorder.topology (Residue O)
  letI : Residue O ⊨ T := hd.1.residueModel
  intro base neg H
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  have terms := d.residueOrderedTerms hd
  obtain ⟨q,_⟩ := continuousPowers (Residue O) terms hd.1.residueModel
  have p := fixedBaseNativeCoordinateDefinability (S := base) v powers d.orderedTerms g P rfl
    (canonical_powers_continuous d continuousPowers) hd.1.matching q terms
  obtain ⟨s,split,-,old⟩ := exists_fixedBase_linearValueSection O base v hv powers neg
  let V := linearValueSection v hv s split
  have commuting (e : E) (a : O.ValueGroupˣ) :
      P.pow e (V.representative a) = V.representative (e • Additive.ofMul a).toMul := by
    change P.pow e (positiveRVToRV0 O (s (Additive.ofMul a)).toMul) =
      positiveRVToRV0 O (s (Additive.ofMul (e • Additive.ofMul a).toMul)).toMul
    rw [← powers,← s.map_smul]
    rfl
  refine ⟨V,fun {I} _ D dD => ?_⟩
  let Q := V.canonicalCoordinatePresentation p g.pow P.agrees P.offPositive P.units commuting
  have hSep := Q.separated_rv_pullback base dD (fun φ => H.rvQE φ) old (V.separated_decoded_coordinate_graph p)
  exact SeparatedSets.preimage id id (fun _ => trivial) (fun _ => trivial) hSep

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- Lemma 4.17 in a canonical ambient over a fixed base: a set in
`RV₀ᵏ × Γˡ` with fixed-base definable pullback and finitely many values on
its projection has a fixed-base definable finite partition of the projection
on whose pieces the `Γ`-fibers are constant. -/
theorem canonical_fiber_partition (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (continuousPowers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (base : SortedSubstructure d.structureOn) (neg : rv d.ring (-1) ∈ base.carrier .rv),
      FixedBaseProjectionIntegration base neg →
      ∀ {k l : ℕ} (A : Set ((Fin k → RV0 d.ring) × (Fin l → SignedValueGroup d.ring))),
        isRVSet d.structureOn base (mixedValuePullback d.ring d.convex A) →
        (Set.range fun x : {x // ∃ γ, (x,γ) ∈ A} => signedLabel d.ring d.convex ∘ x.val).Finite →
        ∃ (n : ℕ) (U : Fin n → Set (Fin k → RV0 d.ring)), (∀ i, isRVSet d.structureOn base (U i)) ∧
          Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (⋃ i, U i) = {x | ∃ γ, (x,γ) ∈ A} ∧
          ∀ i, ∀ x ∈ U i, ∀ x' ∈ U i, ∀ γ, (x,γ) ∈ A ↔ (x',γ) ∈ A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  intro base neg H k l A hA values
  obtain ⟨V,separate⟩ := canonical_separation d hd continuousPowers base neg H
  exact fixed_base_fiber_partition d.ring d.convex d.rvPowers.pow base V @separate @H.rvPoint A hA values

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- Lemma 4.18 in a canonical ambient over a fixed base. Let `U ⊆ γ♯` be
nonempty and definable over the tuple `β` of signed values. If `U` is
proper, some coordinate fiber `γᵢ♯` receives a fixed-base definable map from
the full fiber of the other coordinates. In any case `U` contains a tuple
of base points, or it projects onto `γ_*♯` for a nonempty subtuple `γ_*`
and a fixed-base definable map sends `γ_*♯` into `(γ ∖ γ_*)♯`. -/
theorem canonical_tuple_reduction (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
    (continuousPowers : ∀ (A : Type z) [Field A] [LinearOrder A] [IsStrictOrderedRing A] [L.Structure A],
      letI := Preorder.topology A
      InterpretsOrderedFieldTerms (A := A) F → A ⊨ T →
        ∃ g : NamedFieldPowers A graph, ∀ e, Continuous (fun x : PositiveField A => (g.pow e x : A))) :
    letI := d.field
    letI := d.order
    letI := d.orderedRing
    letI := d.languageStructure
    letI := d.residueStructure
    letI := Preorder.topology K
    ∀ (base : SortedSubstructure d.structureOn) (neg : rv d.ring (-1) ∈ base.carrier .rv),
      FixedBaseProjectionIntegration base neg →
      ∀ {p m : ℕ} (β : Fin p → SignedValueGroup d.ring) (γ : Fin m → SignedValueGroup d.ring)
        (Ũ : Set (Fin p ⊕ Fin m → RV0 d.ring)), isRVSet d.structureOn base Ũ →
        ∀ U : Set (Fin m → RV0 d.ring),
          (∀ w ∈ labelFiber d.ring d.convex β, {t | Sum.elim w t ∈ Ũ} = U) →
          U ⊆ labelFiber d.ring d.convex γ → U.Nonempty →
          (U ≠ labelFiber d.ring d.convex γ →
            ∃ (i : Fin m) (h : ({j // j ≠ i} → RV0 d.ring) → RV0 d.ring),
              isRVSet d.structureOn base {w : {j // j ≠ i} ⊕ Unit → RV0 d.ring | w (.inr ()) = h (w ∘ Sum.inl)} ∧
              ∀ t ∈ labelFiber d.ring d.convex (fun j : {j // j ≠ i} => γ j),
                h t ≠ 0 ∧ signedLabel d.ring d.convex (h t) = γ i) ∧
          ((∃ x ∈ U, ∀ i, x i ∈ base.carrier .rv) ∨
            ∃ I : Set (Fin m), I.Nonempty ∧
              (fun x : Fin m → RV0 d.ring => fun j : I => x j) '' U =
                labelFiber d.ring d.convex (fun j : I => γ j) ∧
              ∃ f : (I → RV0 d.ring) → ({j // j ∉ I} → RV0 d.ring),
                isRVSet d.structureOn base {w : I ⊕ {j // j ∉ I} → RV0 d.ring | w ∘ Sum.inr = f (w ∘ Sum.inl)} ∧
                Set.MapsTo f (labelFiber d.ring d.convex (fun j : I => γ j))
                  (labelFiber d.ring d.convex (fun j : {j // j ∉ I} => γ j))) := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  let O := d.ring
  let g := d.powers
  let P := d.rvPowers
  letI := positiveRVModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  letI := unsignedValueModule O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  intro base neg H p m β γ Ũ hŨ U family sub ne
  let v := positiveValueLinearMap O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
  let powers := positiveRVToRV0_smul O g.pow P.pow P.agrees g.zero g.one g.add g.mul
  obtain ⟨s,split,-,-⟩ := exists_fixedBase_linearValueSection O base v hv powers neg
  obtain ⟨V,separate⟩ := canonical_separation d hd continuousPowers base neg H
  refine ⟨fun proper => fixed_base_dependent_coordinate v hv s split d.convex P.pow g.pow P.agrees P.units
      P.offPositive powers base neg (fun φ => H.rvQE φ) β γ Ũ hŨ U family sub ne proper,?_⟩
  exact fixed_base_tuple_reduction v hv s split d.convex P.pow g.pow P.agrees P.units P.offPositive powers
    base neg (fun φ => H.rvQE φ) V @separate @H.rvPoint β γ Ũ hŨ U family sub ne

end GeneralizedEuler.Section5
