module

public import Section2.CanonicalRecovery
public import Section2.SaturatedElementaryExtension
public import Section2.UnaryType

/-! Transfer homogeneous valued-field automorphisms to the canonical
sorts over a small field-generated substructure. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language Cardinal

universe u

variable {L : Language.{u,u}} {E : Type u} [Field E]
  {T : L.Theory} {Tv : (convexLanguage L).Theory} {terms : OrderedFieldTerms L}
  {graph : E → L.Formula (Fin 2)} {K : Type u} {G : ℕ → Type u}

set_option linter.style.haveILetI false in
/-- Two points of the same unary type are conjugate over the small
field-generated base in the canonical expansion of a strongly
homogeneous valued field. -/
theorem CanonicalQEModel.exists_automorphism_of_sameUnaryType
    (d : CanonicalQEModel T Tv terms graph K) (hd : d.satisfiesTCVF)
    (presentation : ContinuousFieldPresentation.{u,u,u,u} T terms G)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    letI := d.field
    letI := d.languageStructure
    letI := convexStructure d.ring L
    SaturatedExtension.IsSH (L := convexLanguage L) K κ →
    ∀ (S : SortedSubstructure d.structureOn), #(S.carrier .vf) < κ →
      S.structureOn.IsVFGenerated →
      ∀ {a b : K}, SameUnaryType d.structureOn (S.carrier .vf) a b →
        ∃ e : SortedIsomorphism d.structureOn d.structureOn,
          e.toEmbedding .vf a = b ∧ ∀ s (x : S.carrier s), e.toEmbedding s x.val = x.val := by
  letI := d.field
  letI := d.order
  letI := d.orderedRing
  letI := d.languageStructure
  letI := d.residueStructure
  letI := convexStructure d.ring L
  intro hom S small gen a b same
  let Names := S.carrier .vf ⊕ Unit
  let p : Names → K := Sum.elim Subtype.val (fun _ => a)
  let q : Names → K := Sum.elim Subtype.val (fun _ => b)
  have namesSmall : #Names < κ := by
    rw [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
    exact Cardinal.add_lt_of_lt hκ small (one_lt_aleph0.trans_le hκ)
  have agreement : SaturatedExtension.PartElem (L := convexLanguage L) p q := by
    intro n φ x
    let W : TCsort → Type u := fun | .vf => Names | .rv => PEmpty
    let vars : Names ⊕ Fin n → SortedTerm L E W .vf :=
      fun i => .var (Sum.elim id x i)
    let values (y : Names → K) (s : TCsort) : W s → CanonicalSort d.ring s :=
      match s with | .vf => y | .rv => PEmpty.elim
    let χ := liftValuedFormula terms.minusOne φ vars
    have realize (y : Names → K) : χ.realize d.structureOn (values y) ↔ φ.Realize y (y ∘ x) := by
      have eq := realize_liftValuedFormula d.structureOn terms.minusOne φ vars (values y)
      change @Iff (χ.realize d.structureOn (values y))
        (@BoundedFormula.Realize _ K (valuedStructureOfSorted d.structureOn
          (recoveredRing d.structureOn terms.minusOne)) _ n φ y (y ∘ x)) at eq
      have hStruct : valuedStructureOfSorted d.structureOn (recoveredRing d.structureOn terms.minusOne) =
          convexStructure d.ring L :=
        recoveredValuedStructure_canonical_eq d.ring d.convex d.rvPowers.pow terms.minusOne
          d.orderedTerms.realize_minusOne
      rwa [hStruct] at eq
    have h := same χ (values p) (values q) (fun i => by
      rcases i with i | i
      · exact Or.inr ⟨rfl,i.property⟩
      · exact Or.inl ⟨rfl,rfl⟩) rfl
    exact (realize p).symm.trans (h.trans (realize q))
  obtain ⟨f, hf⟩ := hom Names p q namesSmall agreement
  obtain ⟨R, field, rvRep, _⟩ := d.realizes_interpretedTheory hd presentation
  obtain ⟨e, he⟩ := exists_sortedIsomorphism_of_interpreted_automorphism _ R f
  have fieldMap (x : K) : e.toEmbedding .vf x = f x := by
    simpa only [field] using he .vf x
  refine ⟨e, (fieldMap a).trans (hf (.inr ())), ?_⟩
  intro s x
  cases s with
  | vf => exact (fieldMap x.val).trans (hf (.inl x))
  | rv =>
    obtain ⟨y, hy⟩ := gen x
    have labels : rv d.ring y.val = x.val :=
      (canonicalSubstructure_rvMap d.ring d.convex d.rvPowers.pow S y).symm.trans (congrArg Subtype.val hy)
    have fix : f y.val = y.val := hf (.inl y)
    calc
      e.toEmbedding .rv x.val = e.toEmbedding .rv (R.rep .rv y.val) := by rw [rvRep, labels]
      _ = R.rep .rv (f y.val) := he .rv y.val
      _ = x.val := by rw [fix, rvRep, labels]

end GeneralizedEuler.Section2
