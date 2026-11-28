module

public import Section5.CanonicalTensorPresentation
public import Section4.ValueParameterFiberPartition
public import Section2.ValueFormulaPullback
import all Section5.CanonicalTensorPresentation
import all Section2.RVSplitCoordinates
import all Section2.RVCoordinatePrimitives

/-! Lemma 4.17 in a canonical ambient over every fixed base supplied by the
integration theorem, with the parameter `α` an arbitrary tuple of signed
values. The value factors of the residue--value separation are definable in
the ordered value module over the base values, so their pullbacks are
definable over the base. -/

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {K : Type z} {L : Language.{z,z}} {E : Type z} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {F : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)}

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- Residue--value separation of fixed-base RV sets for a value section of
the canonical base, with value factors whose pullbacks are definable over
the base. -/
private theorem canonical_value_separation (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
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
        SeparatedSets (fun G : Set (I → d.ring.ValueGroupˣ) =>
            isRVSet d.structureOn base (nonzeroValuePullback d.ring G)) (fun _ => True)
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
  have hv := positiveValueLinearMap_apply O g.pow P.pow P.agrees g.zero g.one g.add g.mul P.units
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
  -- the converse transfer of value sets
  have powerPos (e : E) (t : RV0 O) (ht : IsPositiveRV O t) : IsPositiveRV O (P.pow e t) :=
    leadingTermPower_pos O (P.agrees e) ht
  have powerValue (e : E) (t : RV0 O) (ht : IsPositiveRV O t) :
      rvValue O (P.pow e t) = e • rvValue O t := by
    obtain ⟨x,rfl⟩ := exists_positiveRV_of_positive O ht
    have hp : positiveRVToRV0 O (e • Additive.ofMul x).toMul = P.pow e (positiveRVToRV0 O x) :=
      powers e (Additive.ofMul x)
    rw [← hp]
    change Additive.ofMul (RVValueSection.valueCoordinate _) =
      e • Additive.ofMul (RVValueSection.valueCoordinate _)
    rw [valueCoordinate_positiveRV,valueCoordinate_positiveRV,← hv (e • Additive.ofMul x),v.map_smul,
      hv (Additive.ofMul x)]
    rfl
  have reps : ∀ a ∈ (fixedBaseValueSubmodule O base v powers : Set (Additive O.ValueGroupˣ)),
      ∃ t ∈ base.carrier .rv, IsPositiveRV O t ∧ rvValue O t = a := by
    intro a ha
    obtain ⟨x,hx,he⟩ := ha
    refine ⟨positiveRVToRV0 O x.toMul,hx,positiveRVToRV0_pos O x.toMul,?_⟩
    change Additive.ofMul (RVValueSection.valueCoordinate (positiveRVToRV0 O x.toMul)) = a
    simpa only [valueCoordinate_positiveRV,← hv] using he
  refine ⟨V,fun {I} _ D dD => ?_⟩
  let Q := V.canonicalCoordinatePresentation p g.pow P.agrees P.offPositive P.units commuting
  have hSep := Q.separated_rv_pullback base dD (fun φ => H.rvQE φ) old (V.separated_decoded_coordinate_graph p)
  refine SeparatedSets.preimage id id (fun {U} hU => ?_) (fun _ => trivial) hSep
  have h := definable_nonzero_value_pullback powerPos powerValue reps U hU
  exact h

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
/-- Lemma 4.17 in a canonical ambient over a fixed base, with an arbitrary
tuple `α` of signed values as parameter. Let `A ⊆ RV₀ᵏ × Γˡ` be
`α`-definable, that is, its RV pullback is the slice at every `w ∈ α♯` of
one family `Ã` definable over the base, and let its projection have finitely
many signed value tuples. Then the projection has a finite partition into
pieces `U i`, each the slice at every `w ∈ α♯` of a family `Ũ i` definable
over the base, on which the fibers `A_x` are constant. -/
theorem canonical_value_parameter_fiber_partition (d : CanonicalQEModel T Tv F graph K) (hd : d.satisfiesTCVF)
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
      ∀ {p k l : ℕ} (α : Fin p → SignedValueGroup d.ring)
        (A : Set ((Fin k → RV0 d.ring) × (Fin l → SignedValueGroup d.ring)))
        (Ã : Set (Fin p ⊕ (Fin k ⊕ Fin l) → RV0 d.ring)), isRVSet d.structureOn base Ã →
        (∀ w ∈ labelFiber d.ring d.convex α, {t | Sum.elim w t ∈ Ã} = mixedValuePullback d.ring d.convex A) →
        (Set.range fun x : {x // ∃ γ, (x,γ) ∈ A} => signedLabel d.ring d.convex ∘ x.val).Finite →
        ∃ (n : ℕ) (U : Fin n → Set (Fin k → RV0 d.ring)) (Ũ : Fin n → Set (Fin p ⊕ Fin k → RV0 d.ring)),
          (∀ i, isRVSet d.structureOn base (Ũ i)) ∧
          (∀ i, ∀ w ∈ labelFiber d.ring d.convex α, {x | Sum.elim w x ∈ Ũ i} = U i) ∧
          Pairwise (fun i j => Disjoint (U i) (U j)) ∧ (⋃ i, U i) = {x | ∃ γ, (x,γ) ∈ A} ∧
          ∀ i, ∀ x ∈ U i, ∀ x' ∈ U i, ∀ γ, (x,γ) ∈ A ↔ (x',γ) ∈ A := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := Preorder.topology K
  intro base neg H p k l α A Ã hÃ family values
  obtain ⟨V,separate⟩ := canonical_value_separation d hd continuousPowers base neg H
  exact value_parameter_fiber_partition d.ring d.convex d.rvPowers.pow base V @separate α A Ã hÃ family values

end GeneralizedEuler.Section5
