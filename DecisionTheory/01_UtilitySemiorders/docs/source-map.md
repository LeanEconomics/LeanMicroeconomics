# Source map: Utility and semi-orders (Chapter 7)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapter 7 (pp. 74-103). Lean names are relative to `Gilboa.UtilitySemiorders`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 7.1 A characterization theorem for maximization of utility (pp. 74-77)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 74, (10) | a utility function represents a relation | `Kreps.ChoicePreferenceUtility.Represents` |
| p. 74, C1, C2 | completeness and transitivity | `Kreps.ChoicePreferenceUtility.Complete`, `Kreps.ChoicePreferenceUtility.TransitivePref` |
| p. 74, C3 | separability by a countable set | `SeparatesC3`, `SeparableC3`; implied by the condition of Kreps: `separatesC3_of_orderSeparating` |
| p. 75 | justification of completeness and transitivity | not formalised: interpretation |
| pp. 75-76 | C3 holds vacuously on countable sets, with `Z = X` | `claim_7_1_countable_separable` |
| p. 76 | no finite set of observations refutes C3 | `claim_7_1_separability_not_refutable` |
| pp. 76-77 | Debreu's lexicographic example violates C3, by projection on the first coordinate | `claim_7_1_debreu_not_separable` |
| p. 76 | the example has no numerical representation | `claim_7_1_debreu_not_representable`; also `Kreps.ChoicePreferenceUtility.lexicographic_not_representable` |
| p. 76 | its strict preference sets are not open | `claim_7_1_debreu_not_open` |
| p. 77, Theorem 1 | representation by a real function if and only if C1-C3 | `theorem_1`; Kreps's form is `Kreps.ChoicePreferenceUtility.proposition_1_12` |
| p. 77, Theorem 1 | uniqueness up to increasing transformations | `theorem_1_unique`, `theorem_1_unique_range_needed` |
| p. 77 | the theorem does not guarantee a continuous utility | `claim_7_1_no_continuity` |

## 7.2 Proof (pp. 77-80)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 77 | reduction to classes of equivalent alternatives | `claim_7_2_quotient` |
| pp. 77-78 | finite sets: a utility extends to one more alternative without changing assigned values | `claim_7_2_extension` |
| p. 77 | on finite sets completeness and transitivity suffice | `claim_7_2_finite` |
| p. 78, (11a) | the number of alternatives no better than `x` is a utility on a finite set | `claim_7_2_formula_11a` |
| p. 78 | (11a) is the position in the increasing list | `claim_7_2_ranks` |
| p. 78 | on infinite sets (11a) can be infinite, and inequivalent elements share the value infinity | `claim_7_2_count_infinite` |
| p. 78 | the first proof works on countable sets | `claim_7_2_countable`; the recursion with permanent values is `Kreps.PreferenceProperties.problem_2_14d_exists` |
| p. 78 | the obstacle to transfinite induction | `claim_7_2_transfinite_obstacle` |
| p. 79, (12) | the weighted sums are real numbers and represent the relation | `cantorUtility`, `claim_7_2_formula_12_bounded`, `claim_7_2_formula_12`, `represents_of_axioms` |
| p. 79 | when the range contains all rationals, one alternative for each rational separates | `claim_7_2_full_range` |
| p. 79 | the range can miss all rationals | `claim_7_2_range_misses_rationals` |
| p. 80 | the sequences approaching the infimum and the supremum | `BookSequences`, `claim_7_2_sequences_exist` |
| p. 80 | the union of the sequences separates | false as printed: `claim_7_2_sequences_printed_false`; corrected: `claim_7_2_sequences_corrected`, `separable_of_represents` |

## 7.3 Interpretations (pp. 80-93)

| Source | Claim | Lean |
| --- | --- | --- |
| 7.3.1, pp. 80-85 | what is meant by normative and descriptive; definitions; philosophy | not formalised: verbal definitions without a mathematical statement |
| 7.3.2, pp. 86-88 | meta-scientific interpretation, observability, falsifiability | not formalised: interpretation; for the remark on finite data see `claim_7_1_separability_not_refutable` |
| 7.3.2, p. 88 | any monotone transformation is a utility as well | `theorem_1_unique` |
| 7.3.2, p. 88 | the same preferences have a concave and a convex utility | `claim_7_3_concave_or_convex` |
| 7.3.3, p. 90 | deciding and avoiding cycles means maximising a utility | without equivalences `claim_7_3_no_cycles`; not in general: `claim_7_3_no_cycles_printed_false` |
| 7.3.3, p. 90 | choosing a function may be the only known algorithm that avoids indecision or incoherent decisions | not formalised: algorithmic remark without a precise statement |
| 7.3.4, pp. 91-93 | descriptive interpretation, rhetoric | not formalised: interpretation |

## 7.4.1 Semi-orders: psychophysics and intransitive indifference (pp. 93-96)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 94 | Weber's law | `WeberLaw` |
| p. 94 | example of the rods | `claim_7_4_rods` |
| pp. 94-96, note 52 | constant steps on a logarithmic scale, in the spirit of Weber's law | `claim_7_4_weber_semiorder` |
| p. 95 | discerning a difference is a matter of probability | `claim_7_4_fechner_family` |
| p. 95 | cutting the grain of sugar in half | `claim_7_4_halving` |
| p. 95 | indifference between very different alternatives | not formalised: verbal remark |
| pp. 95-96 | with transitive preference all cups of coffee are equivalent | `claim_7_4_coffee`; the observed pattern is a semi-order: `claim_7_4_coffee_semiorder` |
| p. 96 | proximity is not transitive | `claim_7_4_proximity`, `claim_7_4_I_not_transitive` |

## 7.4.1 Semi-orders: refining preference theory (pp. 96-99)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 96, note 53 | the relation `I` | `Indiff` |
| p. 96, (13) | L-representation | `LRepresents`, `JndRepresents`, `lRepresents_iff_threshold` |
| p. 96 | concatenation of relations | Mathlib's `Relation.Comp` |
| pp. 96-97, L1-L3 | semi-order and the meaning of L2 and L3 | `AxiomL1`, `AxiomL2`, `AxiomL3`, `IsSemiorder`, `claim_7_4_L2_meaning`, `claim_7_4_L3_meaning` |
| p. 97 | `I` is reflexive; L2 and L3 each imply transitivity of `P`, not of `I` | `claim_7_4_I_refl`, `claim_7_4_trans_of_L2`, `claim_7_4_trans_of_L3`, `claim_7_4_I_not_transitive` |
| p. 97 | Pareto domination is transitive and satisfies neither L2 nor L3 | `claim_7_4_pareto`, `claim_7_4_pareto_strict` |
| pp. 96-97 | the axioms are necessary for an L-representation | `claim_7_4_axioms_necessary`, `semiorder_of_jnd` |
| p. 97, Theorem 2 | on a finite set, semi-order if and only if L-representable | `theorem_2` |
| pp. 97-98, comment 1 | L4 follows from L2 and L3, and L3 from L2 and L4 | `claim_7_4_L4_redundant`; without L2: `claim_7_4_L3_iff_L4`; meaning of L4: `claim_7_4_L4_meaning` |
| p. 98, comment 2 | dropping L3 gives a larger family; L2 is not redundant either | `IsIntervalOrder`, `claim_7_4_L3_independent`, `claim_7_4_L2_independent` |
| p. 98, comment 2 | Fishburn: interval representation on finite sets | `claim_7_4_fishburn`, `claim_7_4_interval_meaning` |
| p. 98, (14) | variable just noticeable difference | `claim_7_4_formula_14`, `claim_7_4_variable_and_constant` |
| p. 98 | normalization of the constant difference to one | `claim_7_4_jnd_normalized` |
| p. 98, comment 3 | the indirect preference `Q` | `IndirectPref`, `claim_7_4_Q_meaning`, `claim_7_4_Q_example` |
| p. 98, comment 3 | `Q` is the strict part of a weak order | `claim_7_4_Q_weak_order`; L3 is needed: `claim_7_4_Q_needs_L3` |
| pp. 98-99, comment 3 | one utility L-represents `P` and represents `Q` | `theorem_2_indirect`; a property of a suitable utility: `claim_7_4_Q_sound`, `claim_7_4_Q_not_automatic` |
| p. 99, comment 4 | first difficulty on infinite sets: separability | `claim_7_4_first_difficulty` |
| p. 99, comment 4 | second difficulty: an infinite bounded sequence of strict preferences | `claim_7_4_second_difficulty`, `claim_7_4_second_difficulty_example` |
| p. 99, comment 4 | necessary and sufficient conditions on infinite sets (Beja and Gilboa 1992) | not formalised: cited without a statement |

## 7.4.1 Uniqueness of the utility function (pp. 99-102)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 99 | the two displayed hypotheses | `LRepresents` for `P`; the one for `Q` follows: `claim_7_4_Q_of_full_range` |
| p. 99 | normalization at one alternative | `claim_7_4_normalization` |
| p. 99 | the utilities can be quite different between zero and one | `claim_7_4_free_on_unit`, `claim_7_4_one_jnd_not_unique` |
| p. 99 | differences of exactly one coincide | `claim_7_4_unique_one` |
| p. 100 | differences of exactly `k` coincide for every integer `k` | `claim_7_4_unique_int` |
| p. 100 | normalized utilities differ by less than one | `claim_7_4_unique_bound` |
| p. 100 | a difference between three and four is the same for every utility | `claim_7_4_three_four`, `claim_7_4_unique_between`; full range is needed: `claim_7_4_three_four_needs_range` |
| pp. 99-100 | exact degree of uniqueness with one just noticeable difference | `claim_7_4_uniqueness_exact` |
| pp. 100-101 | counting just noticeable differences between alternatives | `PrefSteps`, `claim_7_4_count_steps` |
| p. 100 | a family of semi-orders represented by one utility, under certain assumptions | `claim_7_4_fechner_family`, `claim_7_4_fechner_logistic` |
| p. 100 | the utility is unique to a larger degree | `claim_7_4_family_bound` |
| p. 100 | with differences tending to zero any two utilities are identical | false as printed: `claim_7_4_family_printed_false`; corrected: `claim_7_4_family_unique`, `family_unique_of_dense`, `claim_7_4_family_affine`; with common thresholds: `claim_7_4_family_identical` |
| p. 101 | the supremum of the differences is at most `δ` | `claim_7_4_sup_bound` |
| p. 101 | with `δ = 0` the utility is only ordinal | `claim_7_4_zero_jnd` |
| p. 101 | fewer just noticeable differences between 100 and 200 dollars than between 0 and 100 | `claim_7_4_fewer_jnds` |
| p. 101, note 56 | cardinal utility from comparisons of differences (Alt 1936) | not formalised: cited without a statement |
| p. 102, note 57 | marginal utility proportional to `1 / x` gives the logarithm | `claim_7_4_bernoulli`, `claim_7_4_bernoulli_converse` |
| p. 102, note 58 | interpersonal comparisons (Gilboa and Lapson 1995) | not formalised: cited without a statement |

## 7.4.2 Other ways to measure utility (pp. 102-103)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 102 | choice probabilities leave the utility much less freedom than a weak order | `claim_7_4_fechner_family` with `claim_7_4_family_unique` |
| pp. 102-103 | response times, neurological data, ordinal utility as a modelling choice | not formalised: no mathematical statement |
