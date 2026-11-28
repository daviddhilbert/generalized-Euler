module

public import Section4.SignedValueGeneration
import all Section4.SignedValueGeneration

/-! An explicit induced language on finitely many signed copies of an
ordered value sort. -/

public section

namespace GeneralizedEuler.Section4.ValueObject

open FirstOrder FirstOrder.Language Set

variable {Z : Type} {V : Type*} {J : Language} [J.Structure V]

inductive SignedRelation (Z : Type) (G : Set V) (J : Language) [J.Structure V] : ℕ → Type _
  | sign : Z → SignedRelation Z G J 1
  | value {n : ℕ} (D : Set (Fin n → V)) : G.Definable J D → SignedRelation Z G J n

/-- Name the sign predicates and the pullbacks of the fixed-base value
predicates. -/
@[expose] def signedDisjointLanguage (Z : Type) (G : Set V) (J : Language) [J.Structure V] : Language where
  Functions _ := PEmpty
  Relations := SignedRelation Z G J

instance signedDisjointStructure (G : Set V) : (signedDisjointLanguage Z G J).Structure (Z × V) where
  funMap f := f.elim
  RelMap
    | .sign s, x => (x 0).1 = s
    | .value D _, x => Prod.snd ∘ x ∈ D

variable (G : Set V)

local notation "Jˢ" => signedDisjointLanguage Z G J

private def signedTermIndex {I : Type*} (t : Language.Term Jˢ I) : I :=
  match t with
  | .var i => i
  | .func f _ => f.elim

private theorem signedTerm_realize {I : Type*} (t : Language.Term Jˢ I) (v : I → Z × V) :
    t.realize v = v (signedTermIndex G t) := by
  cases t with
  | var => rfl
  | func f _ => exact f.elim

private def attachSigns {I : Type*} (b : I → Z) (v : I → V) : I → Z × V := fun i => (b i,v i)

private theorem fixedSignBoundedFormula [Fintype Z] {I : Type*} {n : ℕ}
    (φ : Language.BoundedFormula Jˢ I n) (b : I ⊕ Fin n → Z) :
    G.Definable J {v : I ⊕ Fin n → V |
      φ.Realize (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr)} := by
  classical
  induction φ with
  | falsum =>
    convert (Set.definable_empty (A := G) (L := J)) using 1
    ext v
    exact ⟨False.elim, False.elim⟩
  | equal t u =>
    let i := signedTermIndex G t
    let j := signedTermIndex G u
    have eval (v : I ⊕ Fin _ → V) :
        Sum.elim (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr) = attachSigns b v := by
      funext t
      cases t <;> rfl
    have test (v : I ⊕ Fin _ → V) :
        (BoundedFormula.equal t u).Realize (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr) ↔
          (b i = b j ∧ v i = v j) := by
      change t.realize _ = u.realize _ ↔ _
      rw [eval, signedTerm_realize, signedTerm_realize]
      exact (Prod.mk.injEq ..).to_iff
    by_cases same : b i = b j
    · convert (Set.Definable.diagonal J G).preimage_comp (![i,j] : Fin 2 → _) using 1
      ext v
      change (BoundedFormula.equal t u).Realize _ _ ↔ v i = v j
      rw [test, and_iff_right same]
    · convert (Set.definable_empty (A := G) (L := J)) using 1
      ext v
      exact ⟨fun h => same ((test v).mp h).1, False.elim⟩
  | rel R t =>
    let indices j := signedTermIndex G (t j)
    have eval (v : I ⊕ Fin _ → V) :
        Sum.elim (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr) = attachSigns b v := by
      funext t
      cases t <;> rfl
    cases R with
    | sign s =>
      have law (v : I ⊕ Fin _ → V) :
          (BoundedFormula.rel (.sign s : Jˢ.Relations 1) t).Realize
            (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr) ↔
            b (indices 0) = s := by
        change ((t 0).realize (Sum.elim (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr))).1 = s ↔ _
        rw [eval, signedTerm_realize]
        rfl
      by_cases hs : b (indices 0) = s
      · convert (Set.definable_univ (A := G) (L := J)) using 1
        ext v
        exact ⟨fun _ => Set.mem_univ _, fun _ => (law v).mpr hs⟩
      · convert (Set.definable_empty (A := G) (L := J)) using 1
        ext v
        exact ⟨fun h => hs ((law v).mp h), False.elim⟩
    | value D hd =>
      convert hd.preimage_comp indices using 1
      ext v
      change (fun i => ((t i).realize (Sum.elim (attachSigns b v ∘ Sum.inl) (attachSigns b v ∘ Sum.inr))).2)
        ∈ D ↔ v ∘ indices ∈ D
      rw [eval]
      have args : (fun i => ((t i).realize (attachSigns b v)).2) = v ∘ indices := by
        funext i
        rw [signedTerm_realize]
        rfl
      rw [args]
  | imp φ ψ dφ dψ => exact (dφ b).himp (dψ b)
  | @all n φ dφ =>
    let r : I ⊕ Fin (n+1) → (I ⊕ Fin n) ⊕ Unit :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.lastCases (.inr ()) (Sum.inl ∘ Sum.inr))
    let last (z : Z) : (I ⊕ Fin n) ⊕ Unit → Z := Sum.elim b (fun _ => z)
    let D (z : Z) := {v : (I ⊕ Fin n) ⊕ Unit → V |
      φ.Realize (attachSigns (last z ∘ r) (v ∘ r) ∘ Sum.inl)
        (attachSigns (last z ∘ r) (v ∘ r) ∘ Sum.inr)}
    have defD (z : Z) : G.Definable J (D z) := (dφ (last z ∘ r)).preimage_comp r
    let E (z : Z) := {v : I ⊕ Fin n → V | ∀ u : Unit → V, Sum.elim v u ∈ D z}
    have defE (z : Z) : G.Definable J (E z) := (defD z).forall_of_finite
    convert Set.definable_iInter_of_finite defE using 1
    ext v
    have eval (z : Z) (u : Unit → V) : Sum.elim v u ∈ D z ↔
        φ.Realize (attachSigns b v ∘ Sum.inl) (Fin.snoc (attachSigns b v ∘ Sum.inr) (z,u ())) := by
      have free : attachSigns (last z ∘ r) (Sum.elim v u ∘ r) ∘ Sum.inl = attachSigns b v ∘ Sum.inl := rfl
      have bound : attachSigns (last z ∘ r) (Sum.elim v u ∘ r) ∘ Sum.inr =
          Fin.snoc (attachSigns b v ∘ Sum.inr) (z,u ()) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [r, last, attachSigns, Function.comp_def]
        · simp [r, last, attachSigns, Function.comp_def]
      change φ.Realize _ _ ↔ _
      rw [free, bound]
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, BoundedFormula.realize_all, E]
    exact ⟨fun h z u => (eval z u).mpr (h (z,u ())), fun h p =>
      (eval p.1 (fun _ => p.2)).mp (h p.1 (fun _ => p.2))⟩

/-- The signed structure induced by the named predicates has exactly
the definable sets whose sign strata are definable on the value sort. -/
theorem signedDisjoint_interpretation [Fintype Z] (A : Set (Z × V))
    (old : ∀ z ∈ A, z.2 ∈ G) : SignedInterpretation (J := J) (H := Jˢ) G A := by
  classical
  intro I finiteI D
  constructor
  · intro hd b
    obtain ⟨B, included, hB⟩ := Set.definable_iff_finitely_definable.mp hd
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hB
    let signs : B ⊕ I → Z := Sum.elim (Prod.fst ∘ Subtype.val) b
    let e : (B ⊕ I) ⊕ Fin 0 → B ⊕ I := Sum.elim id Fin.elim0
    have slices := (fixedSignBoundedFormula G φ (signs ∘ e)).preimage_comp e
    have df : G.Definable J {v : B ⊕ I → V | φ.Realize (attachSigns signs v)} := by
      convert slices using 1
      ext v
      change BoundedFormula.Realize φ (attachSigns signs v) default ↔
        BoundedFormula.Realize φ (attachSigns signs v) (attachSigns (signs ∘ e) (v ∘ e) ∘ Sum.inr)
      rw [show attachSigns (signs ∘ e) (v ∘ e) ∘ Sum.inr = default from Subsingleton.elim _ _]
    let named (x : I → V) : B ⊕ I → V := Sum.elim (Prod.snd ∘ Subtype.val) x
    have namesDef : G.DefinableMap J named := by
      rintro (a | i)
      · exact J.definableFun_const I (old a.val (included a.property))
      · exact Set.DefinableFun.proj J
    convert df.preimage_map namesDef using 1
    ext x
    change signInsert b x ∈ D ↔ φ.Realize (attachSigns signs (named x))
    rw [show attachSigns signs (named x) = Sum.elim Subtype.val (signInsert b x) by
      funext i; cases i <;> rfl]
    exact Set.ext_iff.mp hφ (signInsert b x)
  · intro hD
    let e := Fintype.equivFin I
    let slice (b : I → Z) : Language.Formula Jˢ I :=
      Relations.formula (.value _ ((hD b).preimage_comp e)) (fun i => .var (e.symm i))
    let signs (b : I → Z) : Language.Formula Jˢ I := Formula.iInf fun i : I =>
      Relations.formula (.sign (b i)) (fun _ => .var i)
    let rebuild : Language.Formula Jˢ I := Formula.iSup fun b : I → Z => signs b ⊓ slice b
    apply (Set.definable_iff_exists_formula_sum.mpr ⟨rebuild.relabel Sum.inr, ?_⟩)
    ext x
    change x ∈ D ↔ (rebuild.relabel Sum.inr).Realize (Sum.elim Subtype.val x)
    rw [Formula.realize_relabel]
    have hs (b : I → Z) : (signs b).Realize x ↔ ∀ i, (x i).1 = b i := by
      change (Formula.iInf _).Realize x ↔ _
      rw [Formula.realize_iInf]
      exact forall_congr' fun i => Iff.rfl
    have hv (b : I → Z) : (slice b).Realize x ↔ signInsert b (Prod.snd ∘ x) ∈ D := by
      change signInsert b (fun i => (x (e.symm (e i))).2) ∈ D ↔ _
      simp only [Equiv.symm_apply_apply]
      rfl
    change x ∈ D ↔ rebuild.Realize x
    simp only [rebuild, Formula.realize_iSup, Formula.realize_inf, hs, hv]
    exact ⟨fun hx => ⟨Prod.fst ∘ x, fun _ => rfl, hx⟩, fun ⟨b, hb, hx⟩ =>
      (show signInsert b (Prod.snd ∘ x) = x from funext fun i => Prod.ext (hb i).symm rfl) ▸ hx⟩

end GeneralizedEuler.Section4.ValueObject
