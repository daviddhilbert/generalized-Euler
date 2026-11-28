module

public import Section4.ValueGraphAffinePartition
public import Section4.PiecewiseValueLift
import all Section4.SignedValueGeneration
import all Section4.ValueGraphAffinePartition
import all Section4.PiecewiseValueLift

/-! The partition required for Lemma 4.12 follows by taking the finitely
many source and target sign strata of each graph. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder Set Polyhedral ValueObject

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [NoMaxOrder V] {J H : Language} [J.Structure V] [H.Structure (SignTypeˣ × V)]
  {G : Submodule F V} {A : Set (SignTypeˣ × V)}

theorem signedAffinePartitions_of_semilinearity (interpret : SignedInterpretation (J := J) (H := H) (G : Set V) A)
    (lang : ValueLanguage (J := J) G)
    (semi : ∀ {k} (D : Set (Fin k → V)), (G : Set V).Definable J D → SemilinearOver G D)
    (sat : RealizesAffineAvoidance G (fun _ D => (G : Set V).Definable J D)) :
    HasSignedAffinePartitions (JG := J) (JS := H) G A := by
  classical
  intro k D C dD dC e graph
  let I := (Fin k → SignTypeˣ) × (Fin k → SignTypeˣ)
  let T (i : I) : Set (Fin k ⊕ Fin k → V) :=
    signInsert (Sum.elim i.1 i.2) ⁻¹' {w | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr}
  have dT (i : I) : (G : Set V).Definable J (T i) := (interpret _).mp graph _
  have law (i : I) (w : Fin k ⊕ Fin k → V) : w ∈ T i ↔
      ∃ p : D, p.val = signInsert i.1 (w ∘ Sum.inl) ∧ (e p).val = signInsert i.2 (w ∘ Sum.inr) := Iff.rfl
  have left (i : I) : InjOn (fun w => w ∘ Sum.inl) (T i) := by
    intro x hx y hy eq
    obtain ⟨p,hp,hq⟩ := (law i x).mp hx
    obtain ⟨p',hp',hq'⟩ := (law i y).mp hy
    have pEq : p = p' := Subtype.ext (hp.trans ((congrArg (signInsert i.1) eq).trans hp'.symm))
    subst p'
    have right := signInsert_inj i.2 (hq.symm.trans hq')
    funext j
    cases j with
    | inl j => exact congrFun eq j
    | inr j => exact congrFun right j
  have right (i : I) : InjOn (fun w => w ∘ Sum.inr) (T i) := by
    intro x hx y hy eq
    obtain ⟨p,hp,hq⟩ := (law i x).mp hx
    obtain ⟨p',hp',hq'⟩ := (law i y).mp hy
    have pEq : p = p' := e.injective (Subtype.ext (hq.trans ((congrArg (signInsert i.2) eq).trans hq'.symm)))
    subst p'
    have left := signInsert_inj i.1 (hp.symm.trans hp')
    funext j
    cases j with
    | inl j => exact congrFun left j
    | inr j => exact congrFun eq j
  let p (i : I) := (valueGraph_affinePartition lang @semi sat (T i) (dT i) (left i) (right i)).some
  let Jidx := Σ i : I, Fin (p i).count
  let index := (Fintype.equivFin Jidx).symm
  have fromPiece (i : I) (j : Fin (p i).count) (x : Fin k → V) (hx : x ∈ (p i).domain j) :
      ∃ a : D, a.val = signInsert i.1 x ∧ (e a).val = signInsert i.2
        (affineLift ((p i).matrix j) (Subtype.val ∘ (p i).intercept j) x) :=
    (law i _).mp (((p i).graph x _).mpr ⟨j,hx,rfl⟩)
  refine ⟨⟨_,fun l => (index l).1.1,fun l => (index l).1.2,fun l => (p (index l).1).domain (index l).2,
    fun l => (p (index l).1).definable (index l).2,fun l => (p (index l).1).matrix (index l).2,
    fun l => (p (index l).1).intercept (index l).2, ?_, ?_, ?_⟩⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,y,hy,rfl⟩
      obtain ⟨a,ha,_⟩ := fromPiece _ _ y hy
      exact ha ▸ a.property
    · intro hx
      let a : D := ⟨x,hx⟩
      let i : I := (Prod.fst ∘ a.val, Prod.fst ∘ (e a).val)
      let y := Prod.snd ∘ a.val
      let z := Prod.snd ∘ (e a).val
      have mem : Sum.elim y z ∈ T i := (law i _).mpr ⟨a,rfl,rfl⟩
      obtain ⟨j,hj,_⟩ := ((p i).graph y z).mp mem
      refine ⟨index.symm ⟨i,j⟩,?_⟩
      rw [index.apply_symm_apply]
      exact ⟨y,hj,rfl⟩
  · intro j l distinct
    apply disjoint_left.mpr
    rintro w ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    obtain ⟨a,ea,fa⟩ := fromPiece _ _ x hx
    obtain ⟨b,eb,fb⟩ := fromPiece _ _ y hy
    have known : a = b := Subtype.ext ((ea.trans ex).trans (eb.trans ey).symm)
    subst b
    have first : (index j).1.1 = (index l).1.1 := funext fun q =>
      congrArg Prod.fst (congrFun (ea.symm.trans eb) q)
    have second : (index j).1.2 = (index l).1.2 := funext fun q =>
      congrArg Prod.fst (congrFun (fa.symm.trans fb) q)
    have inputs : x = y := funext fun q => congrArg Prod.snd (congrFun (ea.symm.trans eb) q)
    have indices : (index j).1 = (index l).1 := Prod.ext first second
    generalize eqj : index j = aidx at indices hx ⊢
    generalize eql : index l = bidx at indices hy ⊢
    rcases aidx with ⟨i,s⟩
    rcases bidx with ⟨i',t⟩
    change i = i' at indices
    subst i'
    have st : s = t := by
      by_contra ne
      exact disjoint_left.mp ((p i).disjoint ne) hx (inputs.symm ▸ hy)
    subst t
    exact distinct (index.injective (eqj.trans eql.symm))
  · intro j x hx a eq
    obtain ⟨b,hb,fb⟩ := fromPiece _ _ x hx
    have same : b = a := Subtype.ext (hb.trans eq)
    exact same ▸ fb

end GeneralizedEuler.Section4
