module

public import Section5.PositioningChartHypotheses
public import Section3.CanonicalDerivativeFormulas

public section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{z,z}} [L.Structure K] {E : Type z} {O : ValuationSubring K} [L.Structure (Residue O)]
  {hO : IsOrderConvex O} {power : E → RV0 O → RV0 O}
  (S : SortedSubstructure (canonicalStructure (L := L) O hO power))

local notation "𝓜" => canonicalStructure (L := L) O hO power
local notation "Z" => CanonicalSort O

/-- The field preparation of Remark 3.30 over a fixed two-sorted
base. Actual differentiation supplies the second graph. -/
theorem fixed_base_unary_calculus_partition [TopologicalSpace K] [OrderTopology K]
    (F : OrderedFieldTerms L) (hF : InterpretsOrderedFieldTerms (A := K) F)
    (only : ∀ {n} (r : L.Relations n), ∃ e : n = 2, e ▸ r = F.le)
    (qe : ∀ {W : TCsort → Type z} (φ : SortedFormula L E W), ∃ ψ : SortedFormula L E W, ψ.IsQF ∧
      ∀ v, ψ.realize 𝓜 v ↔ φ.realize 𝓜 v)
    {eps : K} (he : 0 < eps) (small : O.valuation eps < 1)
    (critical : let I := (S.carrier .vf : Type z) ⊕ Unit
      ∀ T : Finset (L.Term (Option I)), ∃ (N : ℕ) (C : (I → K) → Finset K),
        (∅ : Set K).Definable L {v : Option I → K | v none ∈ C (v ∘ some)} ∧
        (∀ a, (C a).card ≤ N) ∧
        ∀ a (j : T), criticalSet (fun y => j.val.realize (fun i => i.elim y a)) ⊆ C a)
    (normal : ∀ U : Set K, (SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ U}) →
      UnaryValuativeSet O U)
    (calculus : ∀ g : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => g (v ())) → PureSmoothPartition S g)
    (pureCalculus : HasPureUnaryCalculus (K := K) L)
    (A : Set K) (f : K → K)
    (defA : SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ A})
    (G : ScalarFunctionGraphFormula L E (fun s => S.carrier s) .vf 1)
    (defG : ∀ b : Option (Fin 1) → K,
      G.realize 𝓜 (namedScalarAssignment (fun _ => Subtype.val) (Function.Embedding.refl K) b) ↔
        b none = f (b (some 0))) :
    let d : K → K := fun x => orderPartial 0 (fun z : Fin 1 → K => f (z 0)) (fun _ => x)
    ∃ (B : Set K) (m : ℕ) (D : Fin m → Set K),
      B ⊆ A ∧ B.Finite ∧ SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ B} ∧
      (∀ x ∈ A \ B, ∃! i, x ∈ D i) ∧ ∀ i,
        D i ⊆ A \ B ∧ (D i).Infinite ∧ IsValuativeInterval O (D i) ∧
        SortedDefinableOver 𝓜 S.carrier {v : fieldAssignment 1 Z | v .vf 0 ∈ D i} ∧
        (∀ x ∈ D i, HasOrderDerivativeAt f x (d x)) ∧
        ∀ fun₀ ∈ ({f,d} : Set (K → K)), ContinuousOn fun₀ (D i) ∧ MonotonePiece fun₀ (D i) ∧
          ∃ b : K → K, (S.carrier .vf).DefinableFun L (fun v : Unit → K => b (v ())) ∧ EqOn b fun₀ (D i) := by
  dsimp only
  classical
  let f₁ (a : Fin 1 → K) := f (a 0)
  let d (x : K) := orderPartial 0 f₁ (fun _ => x)
  let val (s : TCsort) : S.carrier s → Z s := Subtype.val
  obtain ⟨⟨H,defH⟩,⟨P,defP⟩⟩ :=
    canonical_vf_orderPartial_formula O hO power val F hF f₁ G defG 0
  let A₀ := {x ∈ A | ∃ y, HasOrderDerivativeAt f x y}
  let X := fieldAssignment 1 Z
  let V := MixedVariables 1 Empty
  let Q := SumVariables V V
  let exp (g : K → K) (H : ScalarFunctionGraphFormula L E (fun s => S.carrier s) .vf 1)
      (h : ∀ b : Option (Fin 1) → K, H.realize 𝓜 (namedScalarAssignment val (Function.Embedding.refl K) b) ↔
        b none = g (b (some 0))) :=
    (show DefinableRelation 𝓜 S.carrier (fun x y : X => g (x .vf 0) = y .vf 0) from by
      let r (s) : S.carrier s ⊕ ScalarVariables .vf (Option (Fin 1)) s → WithBase S.carrier Q s
        | .inl a => .inl a
        | .inr ⟨none,⟨h⟩⟩ => h ▸ Sum.inr (.inr 0)
        | .inr ⟨some i,⟨h⟩⟩ => h ▸ Sum.inr (.inl i)
      refine ⟨H.relabel r,fun a => ?_⟩
      let v (s) : WithBase S.carrier Q s → Z s := Sum.elim Subtype.val (a s)
      have eq : (fun s => v s ∘ r s) =
          namedScalarAssignment val (Function.Embedding.refl K)
            (fun i => i.elim (a .vf (.inr 0)) (fun j => a .vf (.inl j))) := by
        funext s i
        rcases i with p | ⟨(_ | i),⟨rfl⟩⟩ <;> rfl
      change g (a .vf (.inl 0)) = a .vf (.inr 0) ↔ (H.relabel r).realize 𝓜 v
      rw [SortedFormula.realize_relabel,eq,h]
      exact eq_comm)
  have qd : ∀ b : Option (Fin 1) → K, H.realize 𝓜 (namedScalarAssignment val (Function.Embedding.refl K) b) ↔
      b none = d (b (some 0)) := by
    intro b
    rw [defH]
    have eq : b ∘ some = fun _ : Fin 1 => b (some 0) := funext fun i => Fin.eq_zero i ▸ rfl
    rw [eq]
  have dDomain : SortedDefinableOver 𝓜 S.carrier {v : X | ∃ y, HasOrderDerivativeAt f (v .vf 0) y} := by
    let r (s) : S.carrier s ⊕ ScalarVariables .vf (Fin 1) s → WithBase S.carrier V s
      | .inl a => .inl a
      | .inr ⟨i,⟨h⟩⟩ => h ▸ Sum.inr i
    refine ⟨P.relabel r,fun a => ?_⟩
    let w (s) : WithBase S.carrier V s → Z s := Sum.elim Subtype.val (a s)
    have eq : (fun s => w s ∘ r s) =
        namedScalarAssignment val (Function.Embedding.refl K) (a .vf) := by
      funext s i
      rcases i with p | ⟨i,⟨rfl⟩⟩ <;> rfl
    change (∃ y, HasOrderDerivativeAt f (a .vf 0) y) ↔ (P.relabel r).realize 𝓜 w
    rw [SortedFormula.realize_relabel,eq,defP]
    simp [f₁]
  have dA₀ : SortedDefinableOver 𝓜 S.carrier {v : X | v .vf 0 ∈ A₀} := defA.inter dDomain
  have graph : DefinableRelation 𝓜 S.carrier (fun a b : X => a .vf 0 ∈ A ∧ f (a .vf 0) = b .vf 0) :=
    (defA.pullback_relabel (fun _ => Sum.inl)).inter (exp f G defG)
  obtain ⟨k,b,db,covers⟩ := fixed_base_pure_unary_branches S F hF only qe he small critical A f graph
  obtain ⟨n,C,b',_,one,data⟩ := fixed_base_pure_unary_partition S F hF A f graph normal b db covers
    (fun i => calculus _ (db i))
  have singular : (A \ A₀).Finite := by
    apply (finite_nondifferentiable_of_convex_branches C b' (D := A) (f := f)
      (fun x hx => mem_iUnion_of_mem (one x hx).choose (one x hx).choose_spec.1)
      (fun i => by
        obtain ⟨l,u,_,_,e⟩ := (data i).2.1.2
        exact e ▸ valuativeInterval_ordConnected l u)
      (fun i => (data i).2.2.2.2.2.1.symm) ?_).subset
    · intro x hx
      exact ⟨hx.1,fun h => hx.2 ⟨hx.1,h⟩⟩
    · intro i
      have db' := (data i).2.2.2.2.1.mono (subset_univ _)
      have fconv : (univ : Set K).DefinableFun L (fun v : Fin 1 → K => b' i (v 0)) :=
        db'.comp (g := fun v : Fin 1 → K => fun _ : Unit => v 0) (fun _ => DefinableFun.proj L)
      exact (pureCalculus _ fconv).1
  let pair : Bool → K → K
    | false => f
    | true => d
  have prep (b : Bool) : DefinableRelation 𝓜 S.carrier (fun x y : X =>
      x .vf 0 ∈ A₀ ∧ pair b (x .vf 0) = y .vf 0) := by
    apply (dA₀.pullback_relabel (fun _ => Sum.inl)).inter
    cases b
    · exact exp f G defG
    · exact exp d H qd
  obtain ⟨B,m,D,cB,fB,dB,cover,parts⟩ :=
    fixed_base_common_holly_partition_of_qe S F hF only qe he small critical normal calculus A₀ pair prep
  let E := (A \ A₀) ∪ B
  have eq : A \ E = A₀ \ B := by aesop
  refine ⟨E,m,D,union_subset sdiff_subset (fun x hx => (cB hx).1),singular.union fB,
    (defA.inter dA₀.compl).union dB,?_,?_⟩
  · rw [eq]
    exact cover
  · intro i
    obtain ⟨sub,inf,int,defI,mon⟩ := parts i
    have sd : D i ⊆ A \ E := eq.symm ▸ sub
    refine ⟨sd,inf,int,defI,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ := (sub hx).1.2
      have e : HasOrderDerivativeAt (fun y => f₁ (Function.update (fun _ => x) 0 y)) x y := by
        simpa [f₁] using hy
      have val := orderPartial_eq_of_derivative (f := f₁) e
      exact val.symm ▸ hy
    · rintro g (h | h)
      · obtain rfl : g = f := h
        exact mon false
      · obtain rfl : g = d := h
        exact mon true

end GeneralizedEuler.Section5
