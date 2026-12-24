# Source map: Increasing optimal solutions and complementarity (Sections 2.1, 2.8 and 2.9)

Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998), Sections 2.1, 2.8 and 2.9 (pp. 7-11 and 74-93). Lean names are relative to `Topkis.ComparativeStatics`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 2.1: introduction (pp. 7-11)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 7, definition | `argmax` and `argmin`; the latter is the `argmax` of `-f` | `argminOn`, `claim_2_1_argmin`; `argmaxOn` is in project 02 |
| (2.1.1), p. 7 | the parameterized problems and their sets of optimal solutions | `optimalSolutions`, `minimalSolutions`, `solvableSet`, `problems_minimal_eq`, `problems_increasing_solvable_iff` |
| pp. 7-8 | increasing optimal selections | `claim_2_1_increasing_selection` |
| p. 8, notation | `x_I`, the vector `(x_I, x_{N \ I})` | `joinCoords`, `joinCoords_mem`, `joinCoords_notMem`, `joinCoords_coordProj`, `coordProj_joinCoords`, `coordProj_compl_joinCoords`, `joinCoords_sup`, `joinCoords_inf`; the projection `coordProj` is in project 02 |
| p. 8, notation | set differences, numbers of elements, inner products, the vector `0` | Mathlib; `t · x` is written as a sum |
| Example 2.1.1, p. 8 | the levels of some products are given | `partialChoices`, `example_2_1_1`, `partialChoices_nonempty_iff`, `partialChoices_eq_sectionAt` |
| Example 2.1.2, pp. 8-9 | prices are given | `netUtility`, `example_2_1_2` |
| Example 2.1.3, p. 9 | the set of available products is given | `availableChoices`, `example_2_1_3`, `availableChoices_nonempty`, `availableChoices_eq_sectionAt` |
| pp. 8-9 | the comparative statics questions of the three examples | answered in Section 2.8.1: `corollary_2_8_1`, `corollary_2_8_2`, `corollary_2_8_3` |
| pp. 9-11 | overview of the chapter; analogy with convex sets and concave functions | not formalised: verbal; the results are in their sections |

## Section 2.8.1: sufficient conditions for increasing optimal solutions (pp. 74-83)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 74-75 | increasing optimal solutions give increasing optimal selections | `extremes_of_finite`, `extremes_of_compact`, `extremes_selection_sup`, `extremes_selection_inf`; decreasing: `extremes_of_finite_decreasing`, `extremes_of_compact_decreasing` |
| p. 75 | an increasing `S t` has nonempty sublattices as values | `IncreasingCorrOn.isSublattice` in project 01; nonemptiness is a hypothesis where it is needed |
| p. 75 | the sublattice assumption is needed only for equal parameters | `claim_2_8_lemma_pairwise` |
| Lemma 2.8.1, p. 75 | increasing optimal solutions from inequality (2.8.1) | `lemma_2_8_1`, `lemma_2_8_1_decreasing`, `problems_inducedLE` |
| (2.8.2), pp. 75-76 | the chain of inequalities in the proof | inside `problems_inducedLE` |
| Theorem 2.8.1, p. 76 | supermodularity and increasing differences give increasing optimal solutions | `theorem_2_8_1`, `theorem_2_8_1_univ`, `claim_2_8_inequality`; dual versions `theorem_2_8_1_decreasing`, `theorem_2_8_1_min`, `theorem_2_8_1_min_decreasing` |
| p. 76 | on product sets the conditions hold exactly when the components are complements; nothing is needed of pairs of components of `t` | `claim_2_8_product_conditions_iff`, `conditions_increasingDiff_box_iff`, `conditions_monotoneOn_box` |
| p. 76 | the conditions survive when a decision variable becomes a parameter | `claim_2_8_decision_to_parameter` |
| p. 76 | the sections of a sublattice are increasing; equivalence for a chain of parameters | `theorem_2_4_5_a` and `claim_2_4_increasing_iff_sections` in project 01 |
| pp. 76-77 | (2.8.1) holds if `f` is supermodular on a sublattice `S` | `claim_2_8_inequality_of_supermodular` |
| p. 77 | Theorem 2.8.2 and Lemma 2.8.1 are equivalent when `T` is a chain | `claim_2_8_lemma_iff_theorem_2_8_2` |
| p. 77 | Theorem 2.8.2 has superfluous conditions on the parameter | `claim_2_8_superfluous_conditions`, `claim_2_8_lemma_without_theorem_2_8_2` |
| p. 77 | Theorem 2.8.1 needs properties of `f` on a larger set | `claim_2_8_lemma_without_theorem_2_8_1` |
| Theorem 2.8.2, p. 77 | increasing optimal solutions for a supermodular function on a sublattice of `X × T` | `theorem_2_8_2`, `theorem_2_8_2_min` |
| p. 77 | sufficient second-derivative conditions for Theorem 2.8.1 | `claim_2_8_derivatives_theorem_2_8_1`, `conditions_supermodular_of_deriv2`, `conditions_increasingDiff_of_deriv2` |
| p. 77 | sufficient second-derivative conditions for Theorem 2.8.2 | `claim_2_8_derivatives_theorem_2_8_2` |
| Theorem 2.8.3(a), p. 77 | greatest and least optimal solutions exist and are increasing | `IncreasingExtremes`, `theorem_2_8_3_a_finite`, `theorem_2_8_3_a_compact`, `theorem_2_8_3_a_finite_sublattice`, `theorem_2_8_3_a_compact_sublattice`; instance `extremes_increasing_instance` |
| Theorem 2.8.3(a), dual versions | decreasing optimal solutions; minimization | `DecreasingExtremes`, `theorem_2_8_3_a_finite_decreasing`, `theorem_2_8_3_a_compact_decreasing`, `theorem_2_8_3_a_finite_min`, `theorem_2_8_3_a_compact_min`; instance `extremes_decreasing_instance` |
| Theorem 2.8.3(b), p. 77 | suprema and infima of any selection give increasing selections | `theorem_2_8_3_b`, `theorem_2_8_3_b_sublattice` |
| Example 2.8.1, p. 78 | the LeChatelier principle | `example_2_8_1`, `example_2_8_1_exists`, `lechatelier_greatest_section`, `lechatelier_least_section` |
| p. 78 | a more general statement under ordinal conditions (Milgrom and Roberts 1996) | `example_2_8_1_ordinal`, `lechatelier_inducedLE`, `lechatelier_ordinal_of_supermodular` |
| p. 78 | the order by which all of one set is below all of another: antisymmetric, transitive, reflexive only on sets with at most one element | `claim_2_8_all_le_order`; stronger than the induced set order: `claim_2_4_all_selections_ordered` in project 01 |
| Theorem 2.8.4, p. 79 | with strictly increasing differences every selection is increasing | `theorem_2_8_4`, `theorem_2_8_4_selection`, `problems_le`; dual versions `theorem_2_8_4_decreasing`, `theorem_2_8_4_selection_decreasing`, `theorem_2_8_4_min`, `theorem_2_8_4_selection_min` |
| p. 79 | ordinal conditions for strictly increasing selections (Edlin and Shannon 1996) | not formalised: no statement is given |
| Theorem 2.8.5, p. 79 | strictly increasing optimal solutions (Amir 1996), both cases | `theorem_2_8_5`, `theorem_2_8_5_within`, `theorem_2_8_5_selection` |
| Theorem 2.8.5, proof, p. 79 | strictly increasing partial derivatives give strictly increasing differences | `claim_2_8_strictIncreasingDiff_of_derivative` |
| p. 80 | increasing differences imply increasing optimal solutions | `example_2_8_2`; the interpretation in words is not formalised |
| Example 2.8.2, pp. 80-81 | optimal levels increase with the given levels of the other products | `example_2_8_2` |
| Corollary 2.8.1, p. 81 | the same on a sublattice of `ℝⁿ`, with greatest and least optimal levels | `corollary_2_8_1`, `corollary_2_8_1_selections` |
| Example 2.8.3, p. 81 | optimal levels fall when a price rises | `example_2_8_3` |
| Corollary 2.8.2, p. 81 | optimal solutions are decreasing in prices, with greatest and least solutions | `corollary_2_8_2`, `corollary_2_8_2_selections` |
| Example 2.8.4, p. 82 | optimal levels rise when a product is introduced | `example_2_8_4` |
| Corollary 2.8.3, p. 82 | optimal solutions are increasing in the set of available products | `corollary_2_8_3`, `corollary_2_8_3_selections` |
| p. 82 | a strictly increasing transformation keeps the optimal solutions | `claim_2_8_transformation` |
| p. 82 | it does not keep the cardinal conditions, which are therefore not necessary | `claim_2_8_conditions_not_necessary` |
| p. 82 | increasing selections under ordinal conditions | `claim_2_8_ordinal_selections_finite`, `claim_2_8_ordinal_selections_compact`, `claim_2_8_ordinal_selections_b` |
| Theorem 2.8.6, pp. 82-83 | quasisupermodularity and single crossing give increasing optimal solutions (Milgrom and Shannon 1994) | `theorem_2_8_6`, `theorem_2_8_6_min` |
| Theorem 2.8.7, p. 83 | with strict single crossing every selection is increasing | `theorem_2_8_7`, `theorem_2_8_7_selection`, `theorem_2_8_7_min` |

There are no computational-complexity or algorithm-correctness claims on pp. 7-11 and 74-83.

## Section 2.8.2 Necessary Conditions (pp. 83-92)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 83-84, text | Overview of the four types of necessary conditions | Announcement of Theorems 2.8.8-2.8.14; not formalised separately |
| p. 84, text | The cardinal conditions are not necessary in a particular problem: a strictly increasing transformation keeps the optimal solutions but not the conditions | `claim_2_8_transformation`, `claim_2_8_conditions_not_necessary` |
| p. 84, text | Theorem 2.8.8 with Corollary 2.8.2 characterizes supermodularity by optimal consumption levels that decrease with prices | `theorem_2_8_8_iff`, `theorem_2_8_8_solutions` |
| p. 84, text | An increasing optimal selection is a weaker requirement than increasing (decreasing) sets of maximizers | `HasIncreasingSelectionOn`, `claim_2_8_selection_of_solutions`, `necessary_selection_pair_iff`; strictly weaker by `example_2_8_7_sets` |
| Theorem 2.8.8, p. 84 | Increasing selections from the maximizers of `f x + t · x` on each sublattice, for any two vectors `t`, imply that `f` is supermodular | `theorem_2_8_8` (with `T = ℝⁿ`) |
| Theorem 2.8.9, p. 85 | Increasing nonempty compact sets `S t`, with `t` in a chain, are the sets of maximizers of a supermodular function on `ℝⁿ × T` | `theorem_2_8_9`; for closed sets `theorem_2_8_9_closed` |
| Corollary 2.8.4, p. 86 | Increasing sets of optimal solutions are those of a supermodular objective function | `corollary_2_8_4`, `representation_argmax_subset`, `representation_argmax_compact` |
| p. 86, text | Corollary 2.8.5 limits the added generality of quasisupermodular functions, which form a strictly richer class than the strictly increasing transformations of supermodular functions | `corollary_2_8_5`, `claim_2_9_G_strictly_weaker`; Example 2.6.6 is in `Topkis.SupermodularFunctions` |
| Corollary 2.8.5, p. 86 | The same under the ordinal conditions of Theorem 2.8.6 | `corollary_2_8_5` |
| p. 86, text | Theorems 2.8.10 and 2.8.11 are a converse of Theorem 2.8.1 | `theorem_2_8_10_iff`, `claim_2_8_converse_theorem_2_8_1` |
| p. 86, text | The version of Theorem 2.8.10 for increasing optimal solutions follows from Theorems 2.6.5 and 2.8.13 | `theorem_2_8_10_solutions` |
| p. 86, text | The version of Theorem 2.8.11 for increasing optimal solutions follows from Theorems 2.6.6 and 2.8.14 | `theorem_2_8_11_solutions` |
| Theorem 2.8.10, p. 87 | Increasing selections for all linear perturbations and all `S₁ ⊑ S₂` imply that `f` is supermodular | `theorem_2_8_10` |
| Theorem 2.8.11, p. 87 | Increasing selections for all linear perturbations and all sublattices of `X` imply increasing differences | `theorem_2_8_11` |
| pp. 87-88, text | Theorem 2.8.12 holds for increasing selections if the sets of maximizers are sublattices | `claim_2_8_12_selections`, `separable_necessity` |
| Theorem 2.8.12, p. 88 | Increasing optimal solutions for all separable perturbations on the whole domain imply supermodularity in `(x, t)` | `theorem_2_8_12` (parameters at which the perturbed problem has a solution), `theorem_2_8_12_iff`; false with the printed set of parameters: `theorem_2_8_12_printed_false` |
| pp. 88-89, proof of Theorem 2.8.12 | The four points (2.8.3) and the perturbation with single maximizers `x'` and `x''` | `separable_exists_pair_prod`, `separable_two_points` |
| Example 2.8.5, p. 90 | Linear perturbations on the whole domain are not enough in Theorems 2.8.11 and 2.8.12 | `hiddenPointFunction`, `example_2_8_5_argmax`, `example_2_8_5` |
| Example 2.8.6, p. 90 | Increasing selections alone are not enough in Theorem 2.8.12 | `example_2_8_6`, `example_2_8_6_instance` |
| p. 90, text | The ordinal conditions of Theorem 2.8.6 characterize the functions with increasing optimal solutions | `theorem_2_8_13_iff`, `claim_2_8_ordinal_characterization` |
| Theorem 2.8.13, p. 90 | Increasing optimal solutions for all increasing collections of feasible sets imply that `f` is quasisupermodular | `theorem_2_8_13` (a chain of two parameters is enough), `theorem_2_8_13_univ` (as printed) |
| Example 2.8.7, p. 91 | Quasisupermodularity is not necessary for increasing selections | `anyActivityFunction`, `example_2_8_7_not_quasisupermodular`, `example_2_8_7`, `example_2_8_7_sets` |
| Theorem 2.8.14, p. 91 | Increasing optimal solutions on each sublattice imply the single crossing property | `theorem_2_8_14` |
| Example 2.8.8, p. 92 | The single crossing property is not necessary for increasing selections | `anyActivityFunctionTwo`, `example_2_8_8`, `example_2_8_8_sets` |

## Section 2.9 Complementarity Equivalences (pp. 92-93)

The book states this section informally. `X` is the set of feasible consumption vectors.

| Source | Claim | Lean |
| --- | --- | --- |
| p. 93 | The properties (A)-(J) | `PropertyA`, `PropertyB`, `PropertyC`, `PropertyD`, `PropertyE`, `PropertyF`, `PropertyG`, `PropertyH`, `PropertyI`, `PropertyJ`; `fixedChoices`, `SolutionsIncreaseInFixedLevels`, `SolutionsIncreaseInFeasibleSet` |
| p. 92 | (A)-(F) are equivalent | `claim_2_9_tfae` (`X` a product of sets of numbers), `claim_2_9_tfae_sublattice` ((B)-(F), any sublattice), `claim_2_9_instance` |
| p. 93 | (A) implies (B), (B) implies (A) | `claim_2_9_A_iff_B`, `claim_2_9_B_imp_A`; (A) does not imply (B) on a sublattice that is not a box: `claim_2_9_A_not_imp_B` |
| p. 93 | (B) implies (C), (C) implies (B) | `claim_2_9_B_iff_C`; false if (C) is read for the whole set `X` only: `claim_2_9_whole_set_not_enough` |
| p. 93 | (B) and (D) are equivalent | `claim_2_9_B_iff_D` |
| p. 93 | (B) implies (E); (E) implies (B) by Theorem 2.8.10 | `claim_2_9_B_iff_E` |
| p. 93 | (E) implies (B) by Theorem 2.8.12 | `claim_2_9_E_fixed_levels` (separable perturbations, bounded differences, one product as the parameter); false for linear perturbations: `claim_2_9_whole_set_not_enough` |
| p. 93 | (B) implies (F); (F) implies (B) by Theorem 2.7.3 | `claim_2_9_B_iff_F` |
| p. 93 | (F) implies (B) by Theorem 2.7.4 | `claim_2_9_F_whole_set` (separable perturbations, bounded differences); false for linear perturbations: `claim_2_9_whole_set_not_enough` |
| p. 92 | (D), (E) and (F) are perturbed versions of (G), (H) and (J) | `claim_2_9_perturbed` |
| p. 93 | (B) implies (G) | `claim_2_9_B_imp_G` |
| pp. 92-93 | (G) is strictly weaker than (B) and than any strictly increasing transformation of (B) | `claim_2_9_G_strictly_weaker` |
| pp. 92-93 | (G) and (H) are equivalent | `claim_2_9_G_iff_H`, `claim_2_9_G_imp_H`, `claim_2_9_H_sets_imp_G` |
| pp. 92-93 | (H) implies (I) | `claim_2_9_H_imp_I` (`X` compact, `f` upper semicontinuous), `claim_2_9_I_iff` |
| pp. 92-93 | (G) implies (J) | `claim_2_9_G_imp_J`, `claim_2_9_implications` |
| pp. 92-93 | (I) and (J) are weaker than (G) and (H) | `claim_2_9_IJ_not_imp_G` (they do not imply (G), even together) |
| p. 92 | Which properties are the most natural reading of complementarity | Verbal remark; not formalised |

There are no computational-complexity or algorithm-correctness claims on pp. 83-93.
