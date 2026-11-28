module

public import Section2.FieldTypeLift
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Finite-tuple saturation over small parameter sets from one-point saturation. -/

public section

namespace GeneralizedEuler.Section2

open FirstOrder FirstOrder.Language Cardinal

universe u v w

variable {L : Language.{u,v}} {K : Type w} [L.Structure K]

/-- An infinite structure that realizes the finitely satisfiable types
over its own cardinal bound cannot have cardinality within that bound. -/
theorem cardinal_lt_of_realizesFieldTypes [Infinite K] {μ : Cardinal.{w}}
    (sat : ∀ (A : Type w), #A ≤ μ → RealizesFinitelySatisfiableFieldTypes L K A) : μ < #K := by
  classical
  by_contra! small
  let avoid (x : K) : L.Formula (K ⊕ Unit) := ((Term.var (.inr ())).equal (Term.var (.inl x))).not
  have test (x y : K) : (avoid x).Realize (Sum.elim id (fun _ => y)) ↔ y ≠ x := by
    simp only [avoid,Formula.realize_not,Formula.realize_equal,Term.realize_var,Sum.elim_inl,Sum.elim_inr,id_eq]
  obtain ⟨x,hx⟩ := sat K small id (Set.range avoid) (by
    intro U hU
    obtain ⟨A,_,hA⟩ := Finset.subset_set_image_iff.mp (show (U : Set _) ⊆ avoid '' Set.univ by
      rwa [Set.image_univ])
    obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset A
    refine ⟨y,fun ψ hψ => ?_⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hA ▸ hψ)
    exact (test a y).mpr (fun e => hy (e ▸ ha)))
  exact (test x x).mp (hx _ ⟨x,rfl⟩) rfl

theorem realize_finitely_satisfiable_field_tuple {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ)
    (sat : ∀ (A : Type w), #A ≤ μ → RealizesFinitelySatisfiableFieldTypes L K A)
    (n : ℕ) {A : Type w} (hA : #A ≤ μ) (p : A → K)
    (Δ : Set (L.Formula (A ⊕ Fin n)))
    (finSat : ∀ U : Finset (L.Formula (A ⊕ Fin n)), (U : Set _) ⊆ Δ →
      ∃ b : Fin n → K, ∀ φ ∈ U, φ.Realize (Sum.elim p b)) :
    ∃ b : Fin n → K, ∀ φ ∈ Δ, φ.Realize (Sum.elim p b) := by
  classical
  induction n generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun φ hφ => ?_⟩
    obtain ⟨b, hb⟩ := finSat {φ} (by simpa using hφ)
    have he : b = Fin.elim0 := Subsingleton.elim ..
    exact he ▸ hb φ (Finset.mem_singleton_self φ)
  | succ n ih =>
    let peel : A ⊕ Fin (n+1) → (A ⊕ Unit) ⊕ Fin n :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.cases (Sum.inl (Sum.inr ())) Sum.inr)
    let cut (U : Finset (L.Formula (A ⊕ Fin (n+1)))) : L.Formula (A ⊕ Unit) :=
      (Formula.iInf fun φ : U => φ.val.relabel peel).iExs (Fin n)
    have eval (b : K) (y : Fin n → K) :
        Sum.elim (Sum.elim p (fun _ : Unit => b)) y ∘ peel = Sum.elim p (Fin.cons b y) := by
      funext i
      rcases i with i | j
      · rfl
      · exact Fin.cases rfl (fun _ => rfl) j
    have cut_iff (U : Finset _) (b : K) :
        (cut U).Realize (Sum.elim p (fun _ => b)) ↔
          ∃ y : Fin n → K, ∀ φ ∈ U, φ.Realize (Sum.elim p (Fin.cons b y)) := by
      simp only [cut, Formula.realize_iExs, Formula.realize_iInf, Formula.realize_relabel, eval]
      exact exists_congr fun _ => Subtype.forall
    let Δ₀ := cut '' {U | (U : Set (L.Formula (A ⊕ Fin (n+1)))) ⊆ Δ}
    obtain ⟨b, hb⟩ := sat A hA p Δ₀ (by
      intro U hU
      obtain ⟨C, hC, hUC⟩ := Finset.subset_set_image_iff.mp hU
      obtain ⟨a, ha⟩ := finSat (C.biUnion id) (by
        intro φ hφ
        obtain ⟨W, hW, hφW⟩ := Finset.mem_biUnion.mp hφ
        exact hC hW hφW)
      refine ⟨a 0, fun ψ hψ => ?_⟩
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp (hUC.symm ▸ hψ)
      apply (cut_iff W (a 0)).mpr
      refine ⟨fun i => a i.succ, fun φ hφ => ?_⟩
      have he : Fin.cons (a 0) (fun i => a i.succ) = a := Fin.cons_self_tail a
      exact he.symm ▸ ha φ (Finset.mem_biUnion.mpr ⟨W, hW, hφ⟩))
    let Δ₁ := (fun φ => Formula.relabel peel φ) '' Δ
    have hA' : #(A ⊕ Unit) ≤ μ := by
      simp only [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_uzero, Cardinal.lift_one]
      exact Cardinal.add_le_of_le hμ hA (one_le_aleph0.trans hμ)
    obtain ⟨y, hy⟩ := ih hA' (Sum.elim p (fun _ => b)) Δ₁ (by
      intro U hU
      obtain ⟨C, hC, hUC⟩ := Finset.subset_set_image_iff.mp hU
      obtain ⟨y, hy⟩ := (cut_iff C b).mp (hb _ ⟨C, hC, rfl⟩)
      refine ⟨y, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp (hUC.symm ▸ hψ)
      rw [Formula.realize_relabel, eval]
      exact hy φ hφ)
    refine ⟨Fin.cons b y, fun φ hφ => ?_⟩
    have h := hy (φ.relabel peel) ⟨φ, hφ, rfl⟩
    rwa [Formula.realize_relabel, eval] at h

end GeneralizedEuler.Section2
