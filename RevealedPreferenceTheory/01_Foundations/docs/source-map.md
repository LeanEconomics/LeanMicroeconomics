# Source map: Mathematical preliminaries (Chapter 1)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 1 (pp. 1-14). Lean names are relative to `CE.Foundations`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 1.1 Basic definitions and notational conventions (pp. 1-3)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1 | strict part, indifference part, unordered pairs | `StrictPart`, `IndiffPart`, `Unordered` |
| p. 1 | extension, strict extension | `IsExtension`, `IsStrictExtension`, `isExtension_of_antisymm`, `isStrictExtension_of_complete` |
| p. 1 | complete: no pair is left unordered | `CompleteRel`, `claim_1_1_complete_iff_not_unordered` |
| p. 1 | transitive, quasitransitive, reflexive, irreflexive, symmetric, antisymmetric | `TransitiveRel`, `Quasitransitive`, `ReflexiveRel`, `IrreflexiveRel`, `SymmetricRel`, `AntisymmetricRel` |
| p. 1 | a complete relation is reflexive | `claim_1_1_complete_reflexive` |
| p. 1 | n-ary relations | not formalised: notation only, a predicate on `Fin n → X` |
| p. 2 | weak order, linear order, equivalence relation, partial order | `IsPreference`, `IsStrictPreference`, `IsEquivalenceRel`, `IsPartialOrderRel` |
| p. 2 | bounds, join, meet, lattice | Mathlib: `upperBounds`, `IsLUB`, `IsGLB`, `Lattice` |
| p. 2 | supermodular and submodular functions | not redefined: `SupermodularOn` of the Topkis project `02_SupermodularFunctions` |
| p. 2 | Zorn's Lemma | `zorn_lemma` |
| p. 2 | on the line, `x > y` iff `x = y + z²` for some `z ≠ 0` | `claim_1_1_real_gt_iff` |
| p. 3 | the orders `≥`, `>`, `≫` on Euclidean space | `claim_1_1_gt_iff`, `gt_of_strongLT`, `claim_1_1_gt_not_strongLT` |
| p. 3 | `≥` is a partial order on `ℝⁿ` and a linear order on `ℝ` | `claim_1_1_euclidean_partialOrder`, `claim_1_1_ge_linear`, `claim_1_1_euclidean_not_complete` |
| p. 3 | `ℝⁿ` is a lattice with coordinatewise maximum and minimum | `claim_1_1_euclidean_lattice` |
| p. 3 | norm, interior, correspondences, gradient, indicator functions, unit vectors | not formalised: notation, Mathlib's `interior`, `fderiv`, `Set.indicator`, `Pi.single` |

## 1.2 Preference and utility (pp. 3-5)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 3 | preference relation, strict preference relation | `IsPreference`, `IsStrictPreference`, `claim_1_2_strictPreference_iff`, `claim_1_2_preference_not_strict` |
| p. 3 | the strict part of a preference is asymmetric and transitive | `claim_1_2_strictPart` |
| p. 3 | the indifference part of a preference is an equivalence relation | `claim_1_2_indiffPart` |
| p. 3 | locally nonsatiated, monotonic, strictly monotonic, continuous | `LocallyNonsatiated`, `claim_1_2_locallyNonsatiated_euclidean`, `MonotonicPref`, `StrictlyMonotonicPref`, `ContinuousPref`, `StrictlyMonotonicPref.monotonicPref`, `MonotonicPref.locallyNonsatiated` |
| p. 4 | upper, strict upper and lower contour sets | `UpperContour`, `StrictUpperContour`, `LowerContour` |
| p. 4 | convex, strictly convex | `ConvexPref`, `StrictlyConvexPref`, `StrictlyConvexPref.convexPref` |
| p. 4 | convex iff the upper contour sets are convex | `claim_1_2_convex_iff_upperContour` |
| pp. 3-4 | an example with all these properties | `claim_1_2_properties_instance` |
| p. 4 | `u` represents a preference | `Represents`, `represents_self`, `Represents.isPreference`, `Represents.strict_iff`, `Represents.indiff_iff`, `represents_iff_of_complete` |
| p. 4 | locally nonsatiated, monotonic, strictly monotonic utilities | `claim_1_2_utility_locallyNonsatiated`, `claim_1_2_utility_monotonic`, `claim_1_2_utility_strictlyMonotonic` |
| p. 4 | quasiconcave and strictly quasiconcave utilities | `claim_1_2_utility_quasiconcave`, `StrictQuasiconcaveOn`, `claim_1_2_utility_strictQuasiconcave`, `convexPref_of_concaveOn`, `strictlyConvexPref_of_strictConcaveOn` |
| p. 4 | continuous and concave utility (ordinary definitions) | `claim_1_2_utility_continuous`; Mathlib's `Continuous`, `ConcaveOn` |
| p. 4 | smooth utility | not formalised: definition only, Mathlib's `ContDiff` |
| Theorem 1.1, p. 4 | a preference has a utility iff there is a countable order-dense set | `OrderDense`, `theorem_1_1`, `theorem_1_1_countable` |

## 1.3 Order pairs, acyclicity, and extension theorems (pp. 5-9)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 5 | order pair, order pair extension | `IsOrderPair`, `OrderPairExtends`, `claim_1_3_strictPart_isOrderPair` |
| p. 5 | relation with the earlier notion of extension (misprinted) | `claim_1_3_extension_iff`, `claim_1_3_extension_printed_false` |
| p. 5 | cycles, acyclic pairs and relations | `IsCycle`, `AcyclicPair`, `AcyclicRel`, `claim_1_3_acyclic_iff_no_cycle`, `claim_1_3_acyclic_instance` |
| Observation 1.2, p. 5 | adding `(x, x)` keeps acyclicity; an acyclic reflexive extension exists | `observation_1_2`, `observation_1_2_reflexive` |
| pp. 5-6 | transitive closure through sequences and as an intersection | `claim_1_3_transGen_iff_seq`, `claim_1_3_transGen_eq_inter`, `claim_1_3_transGen_transitive`, `claim_1_3_transClosure_printed_false` |
| p. 6 | acyclic iff no `x R^T y`, `y P x`; iff `⟨R^T, P⟩` is acyclic | `claim_1_3_acyclic_iff_transGen`, `claim_1_3_acyclic_transGen_iff` |
| p. 6 | a complete relation is transitive iff it is acyclic with its strict part | `claim_1_3_complete_transitive_iff`, `claim_1_3_complete_preference_iff` |
| Lemma 1.3, p. 6 | extension lemma | `AddPair`, `lemma_1_3`, `AcyclicPair.addPair` |
| p. 7, proof of 1.4 | for antisymmetric relations case (I) or (II) holds | `claim_1_3_antisymmetric_cases` |
| Theorem 1.4, p. 7 | Szpilrajn's theorem, arbitrary sets | `theorem_1_4`, `exists_strictPreference_of_acyclicRel` |
| Theorem 1.5, p. 7 | an order pair is acyclic iff a preference relation extends it | `theorem_1_5`, `theorem_1_5_needs_order_pair`, `exists_preference_extension`, `acyclicPair_iff_exists_utility` |
| Corollary 1.6, p. 8 | families of order pairs | `corollary_1_6` |
| p. 8 | quasi-acyclic pairs | `QuasiAcyclicPair`, `claim_1_3_quasiAcyclic_iff_no_seq`, `AcyclicPair.quasiAcyclicPair`, `claim_1_3_quasiAcyclic_not_acyclic` |
| Lemma 1.7, p. 8 | quasi-acyclic iff a complete quasitransitive relation extends the pair | `lemma_1_7`, `lemma_1_7_printed_false` |
| p. 9 | asymmetric pairs may have cycles, but none of length two | `AsymmetricPair`, `claim_1_3_asymmetric_with_cycle`, `claim_1_3_asymmetric_no_short_cycle`, `QuasiAcyclicPair.asymmetricPair` |
| Lemma 1.8, p. 9 | asymmetric iff a complete relation extends the pair | `lemma_1_8` |

## 1.4 Cyclic monotonicity (pp. 9-12)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 9 | cyclically monotone correspondence | `CyclicallyMonotone`, `cyclicallyMonotone_domain_iff`, `cyclicallyMonotone_iff_perm` |
| p. 9 | monotone decreasing functions of one variable | `claim_1_4_monotone_decreasing` |
| p. 9 | monotone correspondences; cyclic monotonicity generalises monotonicity | `MonotoneCorrespondence`, `claim_1_4_cyclicallyMonotone_monotone` |
| Theorem 1.9, pp. 9-10 | equivalence of (I), (II), (III) under either hypothesis | `theorem_1_9`, `theorem_1_9_finite_values`, `theorem_1_9_instance` |
| p. 10, proof of 1.9 | the potential as an infimum over paths | `pathValues`, `CyclicallyMonotone.path_lower`, `exists_potential_of_bddBelow` |
| Corollary 1.10, p. 11 | concave potentials on convex sets | `corollary_1_10`, `concaveOn_of_isGLB` |
| p. 11 | without the hypotheses `u` need not be real-valued | `claim_1_4_hypotheses_needed`, `claim_1_4_extended_real` |
| Proposition 1.11, p. 11 | a concave function has a supergradient at interior points | `proposition_1_11`, `superdifferential_nonempty`, `concaveOn_iff_supergradients` |
| pp. 11-12 | supergradient, superdifferential | `IsSupergradient`, `superdifferential`, `supergradient_nonneg`, `supergradient_pos` |
| p. 12 | at a point of differentiability the superdifferential is the gradient | `claim_1_4_superdifferential_differentiable`, `claim_1_4_superdifferential_boundary` |

## 1.5 Theorem of the alternative (pp. 12-13)

| Source | Claim | Lean |
| --- | --- | --- |
| Lemma 1.12, p. 12 | theorem of the alternative, any ordered field | `lemma_1_12`, `motzkin_marked`, `motzkin_instance` |
| Supplement to 1.12 | strict, weak and equality constraints, linear functionals, nonnegative unknowns | `motzkin_functional`, `motzkin_alternative`, `motzkin_strict_weak`, `motzkin_nonneg` |
| Supplement to 1.12 | Farkas, Gordan, Stiemke over any ordered field | `farkas_functional`, `farkas_rows`, `farkas_equations`, `gordan_alternative`, `stiemke_alternative` |
| Lemma 1.13, p. 12 | Integer-Real Farkas | `lemma_1_13`, `integer_marked`, `integer_marked_instance` |
| pp. 12-13, proof of 1.13 | rational and integer certificates are equivalent | `claim_1_5_rational_iff_integer` |
| Supplement to 1.13 | integer certificates with equations and constants; real iff rational solvability | `integer_alternative`, `integer_affine`, `rational_solution_iff`, `rational_solution_affine_iff`, `integer_solution_iff` |
| Lemma 1.14, p. 13 | nonhomogeneous version | `lemma_1_14`, `lemma_1_14_field`, `motzkin_affine`, `motzkin_functional_affine` |

## 1.6 Chapter references (pp. 13-14)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 13 | cyclic monotonicity characterises subsets of superdifferentials (Rockafellar) | `claim_1_4_superdifferential_cyclicallyMonotone`, `claim_1_4_rockafellar` |
| p. 13 | in one dimension monotonicity is equivalent to cyclic monotonicity | `claim_1_4_one_dimension` |
| p. 13 | Asplund: rotation by `π/n` is cyclically monotone of order `n`, not `n + 1` | `CyclicallyMonotoneOfOrder`, `claim_1_6_asplund`, `claim_1_6_asplund_printed_false` |
| p. 13 | cycles of a fixed length do not suffice in higher dimensions | `claim_1_6_no_fixed_order` |
| p. 13 | Cantor: countable dense linear orders without end points are isomorphic | not formalised: background, Mathlib's `Order.iso_of_countable_dense` |
| pp. 13-14 | other references | not formalised: bibliographical |
