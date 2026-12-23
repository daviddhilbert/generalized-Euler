# Section 2 · Basic results in T-convex valued fields

Lean 4 formalization of the reviewed manuscript. Run the following commands from this directory.

```sh
lake exe cache get
lake build
```

The package uses the Lean and Mathlib revisions pinned by the related ACVF
projects. Import `Section2` for the public declarations. The modules `PowerBounded`,
`OminimalCuts`, `SeparatedSets`, `SplitDefinability`, `Dimension`, `DimensionWithBot` and
`ProjectionTopology` only import their implementations, which are owned by hilbert-mathlib.

| Manuscript | Lean modules | Checked content |
| --- | --- | --- |
| Convention 2.1 and Definition 2.2 | `PowerBounded`, `SortedModelTheory` | Definability over a specified set of parameters, o-minimality, and power boundedness. Full parameter sets give the convention of §2.1. |
| Remark 2.3 | `ContinuousDefinitions` | Definable completeness gives a continuous distance to each nonempty definable set in finite field coordinates. Its zero set is the closure. Given a cell decomposition over the original base, each locally closed piece is a difference of two such zero sets. This gives a quantifier-free description over the empty base in the language of parameter-free continuous functions. Continuity rules out a universal QE presentation in this language when inverse is definable. Compactness would force finitely many unary terms to give inverse, and all those terms stay bounded near zero. |
| §2.2 | `Language`, `LeadingTerm`, `LeadingTermOrder`, `Residue`, `ResidueOrder`, `SortedStructure` | The two sorts and typed symbols, the canonical RV quotient and signed order, the unsigned valuation, and the residue field with its operations extended by zero. |
| §2.2, signed value group | `SignedValue`, `RVMonomials` | Signed values form the product of the sign group and the unsigned value group, with zero adjoined. The signed valuation has the quotient order induced by convex field fibers. The kernel on RV is the positive residue group. Quotienting by the unit signs recovers the unsigned value group. Quantifier-free RV formulas define equality and strict order of the represented signed values. |
| §2.2, Ax. 8–10 | `LeadingTermPower`, `PowerOrder`, `RVVectorSpace` | The clamping proof of descent and uniqueness for the whole power family. Algebraic and ordered power laws on the positive branch. The exponent-field action, linear unsigned value map, and identification of its kernel with positive residues. |
| Example 2.10 | `HahnExample` | The RV class of a Hahn series is determined by its leading exponent and coefficient. Every coordinate pair has a monomial representative. Constant coefficient identifies the residue field with the reals, and the valuation ring is the convex hull of the constant real series. The quotient order has the stated sign-dependent lexicographic formula. Rational field powers give the named RV powers on positive monomials. The signed valuation is multiplicative, with kernel the positive constant classes and range the signed rational exponentials on nonzero inputs. The analytic elementary embedding and residue compatibility give the canonical T-convex expansion. |
| Theorem 2.11 and Proposition 2.13 | `ConvexLanguage`, `LeadingTermMap`, `LeadingTermPresentation`, `ResidueMap`, `ResidueInterpretation`, `CanonicalEmbedding`, `CanonicalModel`, `PresentedExpansion` | The residue compatibility and unit test give the kernel of the presented RV quotient. Reduction fixes the continuous residue primitives and their definitions fix the remaining operations. The quotient identification, residue compatibility, and power axioms give an isomorphism of the full sorted signatures over the field. Elementary field embeddings preserve powers given by uniform field formulas. The induced ordered residue map and the reflected equality of values are checked. Compatible residue sections make the induced residue map an embedding in the full language. |
| Theorem 2.14 and the VF definability corollary | `QuotientInterpretation`, `ValuedFieldFormulas`, `ResidueInterpretation`, `RecoveredValuedField`, `InterpretedValuedTheory` | Uniform interpretation of the canonical signature from the defining graphs in the continuous residue language and the field graphs of the named powers. Ax. 8 gives reduction of the continuous primitives. The translation restricts residue quantifiers to the valuation ring, interprets the order and operations, and transfers completeness to isomorphic presentations and definability over parameter representatives. The signed ring test recovers the valued-field reduct. A first-order axiom scheme characterizes the uniform quotient interpretation, with completeness transferred from the recovered theory. Two realizations of the same interpreting formulas on the same field are canonically isomorphic. |
| §2.3, Theorem 2.16 and Lemmas 2.20–2.22 | `SortedQE`, `InterpretedValuedQE`, `CanonicalQuantifierElimination`, `TransportLift`, `PrescribedLift`, `TrivialBaseLift`, `ImmediateExtension`, `ConvexRingComparison`, `DirectedSubstructure`, `ImmediateAdjunction`, `ImmediateIdentity`, `ImmediateBackAndForth`, `SmallBackAndForth`, `SmallImmediateAdjunction`, `ImmediateTranslate`, `ImmediateFieldLift`, `ImmediateTranslateLift` | A common-lift step over the fixed RV sort gives a VF-generated enlargement for the Shoenfield criterion. On the interpreted theory, the quantifier-free ring test recovers a valued-field embedding and the common representatives give full partial elementarity. The representative step transports across sorted isomorphisms. The compactness proof gives QE from canonical model presentations and the residue and rank inputs on the generated field. For Lemma 2.20, `CanonicalImmediateExtension` constructs a saturated canonical elementary extension. Sorted QE gives elementarity over the whole RV sort with every RV element fixed. The elementary chain lets the small VF domain move by a total automorphism while keeping those RV elements fixed. Matching translates determine the field cut. The valuation and residue properties detect a new translate whenever the leading-term image changes. The fixed-RV lift at that translate sends the original point to the prescribed image. In the unchanged case, the two pullbacks have the same old value group and valuation ring. Restricting the lift to the two generated structures gives the immediate isomorphism. |
| Corollary 2.17 | `ElementaryGenerated` | The RV formula for a nonzero element of value different from one witnesses the forward implication by elementarity. From the natural residue embedding, the sorted substructure generated by field points has precisely the field-language closure and its leading terms. The reverse implication applies valued-field QE to the proper recovered pair to inherit the quotient interpretation, then uses sorted QE. |
| §2.3, one-generator extensions | `FieldReduct`, `FieldGeneratedEmbedding`, `FieldCellTransfer`, `FieldOperations`, `FieldTypeLift`, `TrivialBaseLift`, `ConvexRingComparison`, `RVVectorSpace`, `RVAgreement`, `ValueMonomials`, `RelativeValueSubspace`, `PrescribedValueComparison`, `FieldDefinableClosure`, `PrescribedRVStep`, `WilkieRVStep`, `AdjunctionPowers`, `WilkieInequality`, `TrivialAdjunctionRank`, `CommonValuedAdjunction`, `GeneratedRVAdjunction` | The old RV embedding supplies a representative with the same cut. Universality and field QE make the old field an elementary submodel. Its unary cells describe the same unary formula in both fields and give the specified field embedding. Named ordered-field terms give an ordered ring map. Their interpretation is inherited by field-language substructures through an ordered ring embedding. The target ring pulls back to the source ring in the cut-comparison cases. Valued-field QE and saturation give field lifts preserving equality with named leading terms. The old values form an exponent subspace. With relative value rank at most one, coarsening is injective if the chosen generator remains new. With unchanged residues, every nonzero leading term is a named power of the generator times an old field factor. The two pullbacks preserve the old-value decision and agree on the old ring. The normalized residue is new when the prescribed leading term is new and its value is old. In a universal field theory with QE, unique definability gives term generation. In a generated sorted substructure the VF carrier is exactly the field-language closure of the VF generators. The common field adjunction has the same pulled-back valuation ring by the value-rank comparison. The natural residue embeddings and uniform power graphs give the two canonical embeddings. Both Wilkie cases then give a fixed-RV extension that preserves the chosen field embedding. The named powers restrict to the generated field and its leading terms. A single bound on the sum of the relative ranks gives the two Wilkie alternatives. Negation reduces the representative step to positive representatives. |
| §2.4, Definition 2.25, Lemma 2.26, Remark 2.27 and Lemma 2.28 | `WeakOminimal`, `Dimension`, `DimensionWithBot`, `DefinableCharts`, `UniformCharts`, `DimensionFormulas`, `DimensionLower`, `FieldClosureUnderRV`, `ValueFiberTopology` | Projection and VF dimensions are minus infinity on the empty set and give the existing natural-number arity on nonempty sets. The maximal fiber-rank calculation, and preservation of dimension on a signed value fiber. Nonempty interior of a projection is expressed by an open-box formula, so a fiber-dimension bound is first order. The cited pointwise charts yield a finite definable chart cover by compactness and a fixed-base definable injection with distinct RV numeral tags. An injective definable graph isolates each input over its image. For the lower bound, a finitely satisfiable type yields a distinct field point with the same translated leading terms. The immediate-isomorphism and automorphism arguments then show that a uniquely definable tuple over arbitrary RV parameters has its field coordinates in the small field-language closure. Applying exchange rank gives the least-arity characterization. |
| §2.4, Remark 2.27 | `SortedDefinability`, `RVReduct`, `RVClosure` | Fixed-base Boolean operations and projection. After QE, formulas on RV tuples reduce to RV formulas using only parameters already in the base RV sort. The representative adjunction constructs the VF-generated enlargement with exactly the old RV sort. For the trivial case, Lean constructs the monomial extension of a trivial-value RV base, identifies the intersection of extensions by two independent values, and recovers a generator from a monomial with nonzero exponent. |
| Remark 2.27, exchange | `RVClosure`, `RVExchange`, `RVResidueClosure`, `RVGeneratedClosure`, `RVPregeometry`, `Pregeometry` | At a new value, division and an inverse exponent recover the positive monomial generator. At an old value, normalization by an old representative reduces exchange to residue-field exchange. Over a nontrivially valued base, the representative adjunction gives RV definable closure after naming any auxiliary parameters. Finite character gives the corresponding matroid. |
| §2.4, Lemmas 2.23 and 2.29 | `RVSplitCoordinates`, `RVCoordinatePrimitives`, `RVFormulaSeparation`, `ValueResidueOrthogonality`, `AffineValueSelection`, `DefinableAffinePartitions`, `RVSignCharts` | Every canonical RV primitive separates over the two coordinate languages. Slicing gives value-language definitions and finite cross-sort images in both directions. A section taking old values to old leading terms keeps the normalized residues in the base. Lower-dimensional projection charts pad to the required arity. The cited affine graph decomposition refines those charts into definable pieces over the value base. Pulling the pieces back and dividing by their monomial lifts gives the positive-case trivialization. Quantifier-free sign tests define the sign pieces from the full pullback over the original base. Sign changes and tagged unions also preserve that base. |
| §2.4, Remark 2.30 and Theorem 2.31 | `ResidueFiber`, `DefinableResidueCharts`, `RVDefinableEquivalence`, `ResidueClassification`, `ResidueTopology`, `RVInvariants` | A finite set of value fibers gives a definable bijection onto labeled residue tuples, including zero coordinates. The positive and negative residue branches embed openly into RV. Every nonempty open projection meets the tuples with no zero coordinate, so the embedding preserves projection dimension. The o-minimal Euler characteristic of a residue normal form is independent of the choice of normalization, and the cited classification transfers to the original RV sets. |
| §2.4, Definitions 2.32 and 2.36 and Notation 2.34 | `ValuativeDisc`, `DiscCodes`, `HigherLeadingTerm`, `TorsorDerivative`, `ValuedFieldFormulas` | First-order valued-field formulas compare represented values and define disc membership and equality of codes. Disc codes identify descriptions with equal point sets, including the closed radius-zero points. A disc has constant valuation exactly when it avoids zero or is the singleton at zero. Coordinate products give polydiscs and polyradii. The RV hull is the least union of RV fibers containing the given set. The higher leading-term maps identify the maximal open children. Their quotient has a residue chart, with the inherited order, affine chart changes, and the entire central class. Uniqueness of derivatives and invariance of the normalized derivative under affine changes of charts. |
| §2.4, valuative intervals and Holly normal form | `ValuativeInterval`, `EndDiscs`, `DefinableEndDiscs`, `HollyNormalForm`, `DefinableHolly` | Boolean closure of finite unions of valuative intervals. A nonempty interval is definable over a parameter set precisely when its end-discs are. Upward and downward closures give the endpoint rays, and their translation periods recover the end-discs. The representative interpretation gives definability of unary VF sets in the valued-field language. A unary Boolean description gives the unique interval decomposition, and naming a point in each component makes it definable. |

The unsigned value uses Mathlib's multiplicative valuation convention, with
values below one on the maximal ideal. Its order is dual to the manuscript's
additive convention.

## Cited hypotheses

The Lean declarations take cited mathematical inputs as explicit hypotheses.
`exists_formula_continuousFunctionalLanguage` takes the cell
decomposition over the empty base from van den Dries (1998), Chapter 3,
as an input. The continuous descriptions themselves follow from
definable infima and the order topology.
[Cell decomposition](https://www.cambridge.org/core/books/tame-topology-and-ominimal-structures/cell-decomposition/04F570063CE5D7F34AE6152836529552)

`RestrictedAnalyticHahnFacts` records DMM (1994), Corollary 2.11 and
Theorem 2.14 (a universal axiomatization of the complete theory of ℝ), and
the polynomial growth and rational exponent inputs of Example 2.10. The canonical expansion uses the T-convex hull and residue
matching from van den Dries–Lewenberg (1995).
[Restricted analytic fields](https://annals.math.princeton.edu/1994/140-1/p05)

`ConvexTheoryFacts` records van den Dries–Lewenberg (1995), Theorem 3.10 and
Corollary 3.13. `detects_new_RV_of_tyne` derives the translate detector
from Tyne's Valuation and Residue Properties (Theorems 12.10 and 13.4).
`LeadingTermMonomialTransfer` records Freni's Corollary 3.3.13 for the
explicit leading-term formula in a one-generator extension.
`vfDimension_eq_max_fiber_rank` uses Macpherson, Marker, and Steinhorn
(2000), Theorem 4.12. `signedValue_fiber_dimension` and
`exists_definable_embedding_of_vfDimension_le` use the coordinate
projection charts of Theorem 4.11. For the latter, the input is a chart
formula in each pointed fiber and its open projection, with the
parameters already named by the base and the fiber tuple.
The relative finrank hypothesis in
`span_base_and_new_value_of_relative_finrank_le_one` is the value-space
part of van den Dries (1997), Corollary 5.6.
`RelativeValueRankLEOne` states the same bound for the old-value subspace
constructed from a field closed under the named powers.
`HasInducedResidueDefinability` records van den Dries (1997), Theorem A.
`RVCoordinateDefinability` specifies the value- and residue-language
definability inputs used with Theorems A and B, including the graphs of the
restricted exponent operations.
`HasFixedBaseAffineGraphDecomposition` states the piecewise-affine
part of Theorem B for a definable graph over a value subspace.
`rvDefinablyEquivalent_iff_projectionDimension_euler` uses the classification
of residue normal forms from van den Dries (1998), §8.2.11, and
definable-bijection invariance of RV dimension from Macpherson, Marker,
and Steinhorn (2000), Theorem 4.7. Independence of the choice of residue
normal form uses definable-bijection invariance of the o-minimal Euler
characteristic from van den Dries (1998), §4.2.

`CanonicalRecovery` verifies Proposition 2.13 using the cited canonical residue
model and continuous-function matching. It constructs the RV powers, checks the
interpreting formulas, and verifies the axioms of the interpreted theory on the
canonical expansion. For the continuous language of Remark 2.3, definitions
given in one model transfer to every model of the complete field theory.
`exists_canonical_model_of_interpretedValuedTheory` recovers the canonical
presentation and the sorted isomorphism. Theorem 2.16 uses that result in
`exists_qf_equivalent_of_proper_tconvex_inputs`. Its inputs include the
proper-pair semantics of the chosen valued theory, the cited residue-model
theorem, the continuous language and exponent presentations, ordinary
o-minimal exchange, and the one-generator Wilkie inequality. Theorem 2.16
constructs the map and rank data for each adjunction using
`CanonicalQEModel.adjunctionInputs_of_residue_sections`.

The natural maps use the maximal sections of
[van den Dries–Lewenberg (1995), Theorem 2.12 and Remark 2.16](https://doi.org/10.2307/2275510).
Lean extends a maximal source section to a maximal target section and
identifies the embedding with the map on residue classes. The source
section is the whole field when the source valuation is trivial.
`ResiduePregeometryData.of_residueEmbedding` constructs the relative
pregeometry from the natural map for the old field and ordinary
definable-closure exchange in the residue model. The rank alternatives
follow from [van den Dries (1997), Corollary 5.6 and Remark 5.7](https://doi.org/10.2307/2275729),
which cover both nontrivial and trivial old valuations.
`SaturatedElementaryExtension` constructs a saturated, strongly
homogeneous elementary extension for any prescribed infinite regular
cardinal. For Lemma 2.20, `CanonicalImmediateExtension` applies sorted QE
at each stage of the elementary chain to compare the two copies over the
entire RV sort. It then recovers the canonical model of the interpreted
theory. Every immediate embedding whose VF domain has size below the
chosen bound extends to an automorphism fixing all ambient RV elements.
The same extension realizes valued-field types over parameter sets below
that bound. Field-sort guards ensure its tagged type realizations lie in VF.
The translate detector for Lemma 2.22 follows from Tyne's valuation and
residue properties on proper pairs. The trivially valued base is handled
separately. The RV closure theorem constructs the VF-generated enlargement
from the representative step of Theorem 2.16. The proper-base exchange
argument uses ordinary definable-closure exchange in the residue model
([van den Dries–Lewenberg (1995), §3.2](https://doi.org/10.2307/2275510)).
`FieldDefinableClosure` derives the required term-closure exchange from
that statement using universality and field QE. `CanonicalPowerMatching`
proves that the named powers preserve residue substructures using the
reduction of clamped powers and field quantifier elimination.
`IndependentValues` names one positive element of nonunit value and
realizes the type excluding every scalar multiple of its value.
`CanonicalQEModel.rvClosure_pregeometry_of_saturation` uses the resulting
independent values for closure and exchange at a trivially valued base.
`RelativeTermMatroid` constructs the relative field pregeometry from
term closure and exchange. The fixed-base proof of Lemma 2.26 is
`leastVFArity_of_vfProjectionRank` in Section 5, where the earlier local
comparison of unary types supplies field closure. The proof constructs
the charts from terms in coordinate bases and takes a finite definable
cover over the original base.
The one-point saturation assumption supplies saturation for finite field
tuples in `FiniteFieldSaturation`. In `ResidueTopology`, a product of
nonzero RV value fibers is rescaled to residue-field coordinates. Induced
residue definability and the o-minimal closure theorem then imply that an
RV-definable set with empty interior is nowhere dense.
The relative closure and rank are those of the field pregeometry,
using van den Dries–Lewenberg (1995), §3.2, and the cited weakly
o-minimal dimension results.
For Lemma 2.29 the checked selection uses the cited coordinate charts
and piecewise-affine graph theorem.
The unary Boolean description used to obtain Holly normal form is a premise.

Modules added for the remaining paper statements, including the headline theorem `generalized_euler_main`, are listed in [SECTIONS-2-5-LEAN-HANDOFF.md](../SECTIONS-2-5-LEAN-HANDOFF.md).
