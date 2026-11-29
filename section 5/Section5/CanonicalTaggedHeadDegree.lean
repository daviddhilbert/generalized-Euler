module

public import Section5.CanonicalUnconditionalIntegration
public import Section5.TaggedStandardHeadDegree

/-! The degree bound of Definition 5.22 for standard contractions whose foci
may depend on the RV tags, over the bases supplied by the main theorem
(`FixedBaseUnconditionalIntegration`), with no remaining conditions. -/

public section

noncomputable section

namespace GeneralizedEuler.Section5

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder

universe z

variable {F : Type z} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F]
  [OrderTopology F] {J : Language.{z,z}} [J.Structure F] {E : Type z} {O : ValuationSubring F}
  [J.Structure (Residue O)] {convex : IsOrderConvex O} {power : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O convex power

/-- **The degree bound of Definition 5.22** for standard contractions with
tag-dependent foci, over any base of the main theorem. -/
theorem FixedBaseUnconditionalIntegration.taggedStandardHeadDegree
    {S : SortedSubstructure M₀} {neg : rv O (-1) ∈ S.carrier .rv}
    (H : FixedBaseUnconditionalIntegration S neg)
    {n k : ℕ} {A : RetainedFieldFamily M₀ S n k} {order : Equiv.Perm (Fin n)}
    (B : TaggedStandardHeadOutput A order) (P : Finset (Fin (k+n)))
    (nonempty : (B.pieces P).2.carrier.Nonempty) :
    (B.pieces P).1 ≤ vfDimension A.carrier + k := by
  have pos : 0 < |H.integration.original.infinitesimal| :=
    abs_pos.mpr H.integration.original.infinitesimal_ne
  have small : O.valuation |H.integration.original.infinitesimal| < 1 :=
    (valuation_abs O _).trans_lt H.integration.original.infinitesimal_small
  exact B.piece_degree_le H.dimensionInvariant H.rvFiberDimension H.integration.weakRV pos small P nonempty

/-- The terminal class of a standard contraction with tag-dependent foci lies
in `RV[≤ dim_VF(A) + k]`, over any base of the main theorem. -/
theorem FixedBaseUnconditionalIntegration.taggedClass_mem_degree_filtration
    {S : SortedSubstructure M₀} {neg : rv O (-1) ∈ S.carrier .rv}
    (H : FixedBaseUnconditionalIntegration S neg)
    {n k : ℕ} {A : RetainedFieldFamily M₀ S n k} {order : Equiv.Perm (Fin n)}
    (B : TaggedStandardHeadOutput A order) :
    (∑ P : Finset (Fin (k+n)), objectClass M₀ S (B.pieces P)) ∈
      rvDegreeAtMost S (vfDimension A.carrier + k) := by
  have pos : 0 < |H.integration.original.infinitesimal| :=
    abs_pos.mpr H.integration.original.infinitesimal_ne
  have small : O.valuation |H.integration.original.infinitesimal| < 1 :=
    (valuation_abs O _).trans_lt H.integration.original.infinitesimal_small
  exact B.class_mem_degree_filtration H.dimensionInvariant H.rvFiberDimension H.integration.weakRV pos small

end GeneralizedEuler.Section5
