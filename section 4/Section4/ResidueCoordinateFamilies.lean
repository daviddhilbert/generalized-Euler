module

public import Section4.ResidueEulerMeasure
public import Section4.ResidueBaseValues
import all Section4.ResidueEulerMeasure
import all Section2.RVSplitCoordinates

/-! A finite-value RV set is a finite disjoint union of sets in residue
coordinates. The correspondence also identifies the slice of any RV
graph on a specified pair of labels. -/

public section

noncomputable section

namespace GeneralizedEuler.Section4

open FirstOrder GeneralizedEuler.Section2 Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (O : ValuationSubring K) (T : RVValueSection O) {I H : Type}

def residueCoordinateLabels (D : Set (I → RV0 O)) :=
  (fun x => RVValueSection.valueCoordinate ∘ x) '' D

theorem residueCoordinateLabels_finite {n} (hO : IsOrderConvex O) (D : Set (Fin n → RV0 O))
    (fin : (range (fun x : D => signedLabel O hO ∘ x.val)).Finite) :
    (residueCoordinateLabels O D).Finite := by
  have h := residue_unsigned_finite O hO D fin
  classical
  let convert (x : O.ValueGroup) : O.ValueGroupˣ := if h : x = 0 then 1 else Units.mk0 x h
  refine (h.image (fun x => convert ∘ x)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨unsignedValue O ∘ x,⟨x,hx,rfl⟩,funext fun i => ?_⟩
  change convert (unsignedValue O (x i)) = RVValueSection.valueCoordinate (x i)
  by_cases hz : x i = 0
  · simp [hz,convert]
  · have nv : unsignedValue O (x i) ≠ 0 := (map_ne_zero (G₀ := RV0 O) (M₀' := O.ValueGroup) (unsignedValue O)).mpr hz
    apply Units.ext
    simp only [convert, dite_eq_right nv, Units.val_mk0, RVValueSection.coe_valueCoordinate hz]

namespace ResidueCoordinateFamily

variable (D : Set (I → RV0 O))

abbrev Labels := residueCoordinateLabels O D
abbrev Piece (γ : Labels O D) := residueCoordinateSlice O T γ.val D

def tupleEquiv : D ≃ Σ γ : Labels O D, Piece O T D γ where
  toFun x := ⟨⟨RVValueSection.valueCoordinate ∘ x.val,x.val,x.property,rfl⟩,
    ⟨T.residueCoordinate ∘ x.val,
      fun i h => by
        change T.residueCoordinate (x.val i) = 0 at h
        rw [T.residueCoordinate_eq_zero] at h
        change RVValueSection.valueCoordinate (x.val i) = 1
        simp [h],
      (funext fun i => T.join_coordinates (x.val i)).symm ▸ x.property⟩⟩
  invFun x := ⟨fun i => T.join (x.1.val i) (x.2.val i),x.2.property.2⟩
  left_inv x := Subtype.ext (funext fun i => T.join_coordinates (x.val i))
  right_inv := by
    rintro ⟨γ,r⟩
    have value : (fun i => RVValueSection.valueCoordinate (T.join (γ.val i) (r.val i))) = γ.val :=
      funext fun i => T.valueCoordinate_join_of_valid _ _ (r.property.1 i)
    apply Sigma.ext (Subtype.ext value)
    apply (Subtype.heq_iff_coe_eq (fun y => by
      change y ∈ residueCoordinateSlice O T (fun i => RVValueSection.valueCoordinate (T.join (γ.val i) (r.val i))) D ↔
        y ∈ residueCoordinateSlice O T γ.val D
      rw [value])).mpr
    exact funext fun i => T.residueCoordinate_join _ _

variable (C : Set (H → RV0 O))

/-- The graph of the transported bijection on two ordinary residue
pieces is the normalized slice of its original RV graph. -/
theorem slice_graph (e : D ≃ C) (γ : Labels O D) (δ : Labels O C) :
    let F := (tupleEquiv O T D).symm.trans (e.trans (tupleEquiv O T C))
    {w : I ⊕ H → Residue O | ∃ x : Piece O T D γ, ∃ y : Piece O T C δ,
      x.val = w ∘ Sum.inl ∧ y.val = w ∘ Sum.inr ∧ F ⟨γ,x⟩ = ⟨δ,y⟩} =
      residueCoordinateSlice O T (Sum.elim γ.val δ.val)
        {w : I ⊕ H → RV0 O | ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} := by
  dsimp only
  let f := (tupleEquiv O T D).symm.trans (e.trans (tupleEquiv O T C))
  ext w
  constructor
  · rintro ⟨x,y,hx,hy,eq⟩
    refine ⟨?_, (tupleEquiv O T D).symm ⟨γ,x⟩, ?_, ?_⟩
    · rintro (i|j)
      · exact fun h => x.property.1 i ((congrFun hx i).trans h)
      · exact fun h => y.property.1 j ((congrFun hy j).trans h)
    · funext i
      exact congrArg (T.join (γ.val i)) (congrFun hx i)
    · have eq' := congrArg (fun a => ((tupleEquiv O T C).symm a).val) eq
      change ((tupleEquiv O T C).symm (tupleEquiv O T C (e ((tupleEquiv O T D).symm ⟨γ,x⟩)))).val = _ at eq'
      rw [Equiv.symm_apply_apply] at eq'
      exact eq'.trans (funext fun i => congrArg (T.join (δ.val i)) (congrFun hy i))
  · rintro ⟨valid,x,hx,hy⟩
    have ls : x.val = fun i => T.join (γ.val i) ((w ∘ Sum.inl) i) := hx
    have rs : (e x).val = fun i => T.join (δ.val i) ((w ∘ Sum.inr) i) := hy
    let u : Piece O T D γ := ⟨w ∘ Sum.inl,fun i => valid (.inl i), ls ▸ x.property⟩
    let v : Piece O T C δ := ⟨w ∘ Sum.inr,fun i => valid (.inr i), rs ▸ (e x).property⟩
    refine ⟨u,v,rfl,rfl,?_⟩
    have left : (tupleEquiv O T D).symm ⟨γ,u⟩ = x := Subtype.ext hx.symm
    have right : (tupleEquiv O T C).symm ⟨δ,v⟩ = e x := Subtype.ext hy.symm
    change tupleEquiv O T C (e ((tupleEquiv O T D).symm ⟨γ,u⟩)) = ⟨δ,v⟩
    rw [left,← right, Equiv.apply_symm_apply]

end ResidueCoordinateFamily

end GeneralizedEuler.Section4
