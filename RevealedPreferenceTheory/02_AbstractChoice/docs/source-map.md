# Source map: Classical abstract choice theory (Chapter 2)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 2 (pp. 15-33). Lean names are relative to `CE.AbstractChoice`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 2, introduction (pp. 15-16)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 15 | Choice function on a family of nonempty budgets, with nonempty choices | `ChoiceFunction` |
| p. 15 | Strong rationalization; strongly rationalizable | `ChoiceFunction.StronglyRationalizes`, `ChoiceFunction.StronglyRationalizable` |
| p. 16 | Weak rationalization; it is implied by the strong one | `ChoiceFunction.WeaklyRationalizes`, `ChoiceFunction.StronglyRationalizes.weakly` |
| p. 16 | A utility function weakly rationalizes `c` | `ChoiceFunction.UtilityWeaklyRationalizes` |
| p. 16 | Every choice function is weakly rationalized by total indifference (by a constant utility) | `claim_2_0_indifference_weakly`, `claim_2_0_constant_utility` |
| p. 16 | Some choice functions are not strongly rationalizable | `claim_2_0_not_strongly_rationalizable` |
| pp. 15-16 | Data, theory, discipline, testability | not formalised: discussion |

## 2.1 Strong rationalization (pp. 16-19)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 16 | Revealed preference pair; it is an order pair | `ChoiceFunction.Revealed`, `ChoiceFunction.StrictlyRevealed`, `ChoiceFunction.revealed_isOrderPair` |
| p. 16 | A strongly rationalizing relation contains the revealed preference relation | `ChoiceFunction.StronglyRationalizes.of_revealed` |
| p. 16 | The strict revealed relation need not be asymmetric nor the strict part of the weak one | `claim_2_1_strict_not_asymmetric` |
| p. 16, addition | It always contains that strict part, and equals it iff the weak axiom holds | `claim_2_1_strictPart_subset`, `claim_2_1_strictPart_iff_weakAxiom` |
| p. 16 | Order pairs are meant to capture revealed pairs: the revealed pairs satisfy two more restrictions | `claim_2_1_revealed_pair_restrictions`, `claim_2_1_orderPair_not_revealed` |
| pp. 16-17 | The pair may omit relevant information: no property of the pair characterizes strong rationalizability | `claim_2_1_pair_not_sufficient` |
| Example 2.1, p. 17 | The relation, its ranking and quasitransitivity | `example_2_1_relation` |
| Example 2.1, p. 17 | It strongly rationalizes the first choice function | `example_2_1_first` |
| Example 2.1, p. 17 | Both choice functions have the same revealed preference pair | `example_2_1_same_pair` |
| Example 2.1, p. 17 | No relation strongly rationalizes the second | `example_2_1_second` |
| Proposition 2.2, p. 17 | Strongly rationalizable iff by the revealed preference relation | `proposition_2_2` |
| p. 17 | V-axiom | `ChoiceFunction.VAxiom` |
| Theorem 2.3, p. 17 | Strongly rationalizable iff the V-axiom holds | `theorem_2_3` |
| Theorem 2.4, p. 17 | An order pair extension of the revealed pair strongly rationalizes `c` | `theorem_2_4` |
| p. 18 | No converse for general relations | `claim_2_1_theorem_2_4_converse_false` |
| Theorem 2.5, p. 18 | A preference strongly rationalizes `c` iff it is an order pair extension | `theorem_2_5` |
| p. 18 | Congruence | `ChoiceFunction.Congruent` |
| Theorem 2.6, p. 18 | Strongly rationalizable by a preference iff congruent | `theorem_2_6` |
| p. 18 | Single-valued choice functions | `ChoiceFunction.SingleValued` |
| Proposition 2.7, p. 18 | Finite budgets, single-valued choice: (I)-(IV) equivalent | `proposition_2_7`, `proposition_2_7_instance` |
| Proposition 2.7, proof | (IV) implies (III) for budgets of any size | `exists_strictPreference_of_acyclic` |
| Proposition 2.7, addition | (I) does not imply (II) or (IV) for infinite budgets | `proposition_2_7_finite_needed` |
| Proposition 2.7, proof, pp. 18-19 | The weak revealed relation is the strict one or equality | `claim_2_1_singleValued_revealed`, `claim_2_1_singleValued_revealed_printed_false` |
| p. 19, proof | The strict part of a quasitransitive relation is acyclic; undominated elements of finite sets | `quasitransitive_acyclicRel`, `quasitransitive_exists_undominated` |

## 2.1.1 Weak axiom of revealed preference (pp. 19-21)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 19 | Weak axiom | `ChoiceFunction.WeakAxiom` |
| p. 19 | It rules out only cycles of length two (or one) | `claim_2_1_weakAxiom_iff_no_short_cycle` |
| p. 19 | It is implied by congruence and is strictly weaker | `claim_2_1_congruent_weakAxiom`, `claim_2_1_weakAxiom_not_congruent` |
| p. 19 | The larger the family of budgets, the more restrictive the weak axiom | `claim_2_1_weakAxiom_mono` |
| Footnote 1, p. 19 | The weak axiom is asymmetry of the revealed pair | `claim_2_1_footnote_1_asymmetric` |
| Footnote 1, p. 19 | It is the weakest hypothesis giving a complete order pair extension | `claim_2_1_footnote_1` |
| Theorem 2.8, p. 19 | Weak axiom iff a complete relation extending the strict revealed relation strongly rationalizes `c` | `theorem_2_8` |
| Theorem 2.8, addition | The extension condition cannot be dropped | `theorem_2_8_extension_needed` |
| pp. 19-20 | Domain condition: all nonempty sets with at most three elements | `ChoiceFunction.ContainsSmallSets`, `claim_2_1_small_sets_nonempty` |
| Theorem 2.9, p. 20 | On such a domain: rationalizable by a preference iff the weak axiom holds | `theorem_2_9`, `theorem_2_9_instance` |
| Theorem 2.9, addition | Budgets with at most two elements are not enough | `claim_2_1_weakAxiom_not_congruent` |
| Theorem 2.9, proof | The revealed preference relation is complete and transitive | `claim_2_1_revealed_complete`, `claim_2_1_revealed_transitive` |
| p. 20 | The revealed preference relation itself strongly rationalizes `c` | `claim_2_1_revealed_rationalizes` |
| p. 20 | Choices from sets of two elements identify the rationalizing relation uniquely | `claim_2_1_unique_rationalization` |
| p. 20 | Conditions alpha and beta | `ChoiceFunction.ConditionAlpha`, `ChoiceFunction.ConditionBeta` |
| p. 20 | They decompose the weak axiom: neither implies the other | `claim_2_1_alpha_beta_independent` |
| Theorem 2.10, p. 21 | The weak axiom implies alpha and beta | `theorem_2_10_necessity` |
| Theorem 2.10 (I), (II), p. 21 | Domain conditions | `ChoiceFunction.IntersectionClosed`, `ChoiceFunction.ContainsPairs` |
| Theorem 2.10, p. 21 | Under (I) or (II), alpha and beta imply the weak axiom | `theorem_2_10_sufficiency`, `theorem_2_10` |
| Theorem 2.10, addition | Without (I) and (II) the converse part fails, also for single-valued choice | `theorem_2_10_domain_needed` |
| Corollary 2.11, p. 21 | Rationalizable by a preference iff alpha and beta | `corollary_2_11` |
| p. 21 | Condition beta is vacuous for single-valued choice | `claim_2_1_singleValued_beta` |
| Theorem 2.12, p. 21 | Intersection-closed budgets, single-valued choice: weak axiom iff alpha | `theorem_2_12`, `theorem_2_12_instance` |

## 2.1.2 Maximal rationalizability (p. 22)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 22 | Maximal rationalization | `ChoiceFunction.MaximallyRationalizes` |
| p. 22 and footnote 2 | Canonical conjugate; it strongly rationalizes what the relation maximally rationalizes | `canonicalConjugate`, `claim_2_1_maximal_iff_conjugate` |
| p. 22 | The conjugate of a complete relation is the relation itself | `claim_2_1_conjugate_of_complete` |
| p. 22 | For complete relations the two notions are equivalent | `claim_2_1_maximal_iff_strong` |
| p. 22, addition | Maximally rationalizable iff strongly rationalizable by a complete relation | `canonicalConjugate_complete`, `claim_2_1_maximal_iff_complete` |
| Example 2.13, p. 22 | Strongly but not maximally rationalizable; the relation is not complete | `example_2_13` |

## 2.1.3 Quasitransitivity (pp. 22-23)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 22 | No version of Theorem 2.6 for quasitransitive relations: no property of the revealed pair characterizes them | `claim_2_1_pair_not_sufficient` |
| Proposition 2.14, p. 22 | Quasi-acyclic revealed pair: a complete quasitransitive relation strongly rationalizes `c` | `proposition_2_14` |
| Example 2.15, p. 23 | Quasi-acyclicity is not necessary | `example_2_15` |
| p. 23 | Under a preference, chosen elements are strictly better than rejected ones | `claim_2_1_preference_strict` |
| p. 23 | Not so under a quasitransitive relation | `claim_2_1_quasitransitive_not_strict` |
| p. 23 | The choice generated by a complete relation exists on finite sets iff the strict part is acyclic | `bestElements`, `claim_2_1_choice_exists_iff_acyclic` |
| p. 23 | Such a relation is a preference iff every rejected element is strictly worse than all chosen ones | `claim_2_1_transitive_iff` |
| p. 23, addition | Acyclicity is needed there | `claim_2_1_transitive_iff_acyclic_needed` |
| p. 23 | It is quasitransitive iff every rejected element is strictly worse than some chosen one | `claim_2_1_quasitransitive_iff` |
| p. 23 | A simple characterization of quasitransitive rationalizability is difficult to find | not formalised: no precise statement |

## 2.2 Satisficing (pp. 23-24)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 23 | Satisficing rationalization | `ChoiceFunction.SatisficingRationalizes`, `satisficing_iff_not_reversed` |
| p. 23 | It is the extension problem that requires only the strict inclusion (complete relations) | `claim_2_2_satisficing_iff_extends` |
| p. 23 | "Good enough" need not be optimal; Simon's theory | not formalised: discussion |
| Theorem 2.16, p. 23 | (I) strict preference, (II) preference, (III) acyclic strict revealed relation: equivalent | `theorem_2_16`, `theorem_2_16_preference_iff` |
| p. 24 | Weakened weak axiom | `ChoiceFunction.WeakenedWeakAxiom` |
| Theorem 2.17, p. 24 | Satisficing by a complete relation iff the weakened weak axiom holds | `theorem_2_17` |
| p. 24 | Parallel with Theorems 2.6 and 2.8: the satisficing axioms are implied, strictly | `claim_2_2_axioms_weaker`, `claim_2_2_axioms_strictly_weaker`, `claim_2_2_strong_satisficing` |
| p. 24 | No counterpart of Theorem 2.9: the example, for preference relations | `claim_2_2_no_counterpart` |
| p. 24 | The same for all transitive relations, as printed: false | `claim_2_2_no_counterpart_printed_false`, `claim_2_2_equality_satisficing` |

## §2.3 Weak rationalization (pp. 24-28)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 24-25 | Motivation for weak rationalization | not formalised: verbal |
| Theorem 2.18, p. 25 | A relation weakly rationalizes `c` iff it contains the revealed preference relation | `theorem_2_18` |
| p. 25 | Complete indifference weakly rationalizes every choice function | `claim_2_3_indifference_rationalizes` |
| p. 25 | Monotonic relation; comprehensive budget | `MonotonicWrt`, `Comprehensive` |
| p. 25 | The pair `⟨≽ᴿ, ≻ᴿ⟩` relative to `⟨≥, >⟩` is an order pair | `ChoiceFunction.StrictlyRevealedWrt`, `claim_2_3_revealed_isOrderPair` |
| p. 25 | Generalized axiom of revealed preference | `ChoiceFunction.GeneralizedAxiom` |
| Theorem 2.19, p. 26 | Monotonic weak rationalization by a preference relation iff the generalized axiom holds | `theorem_2_19`, `theorem_2_19_necessity` |
| Theorem 2.19, p. 26 | Utility representation under a countable order-dense set | `theorem_2_19_utility`, `weak_exists_utility` |
| p. 26 | The three observations in the proof | `claim_2_3_observation_a`, `claim_2_3_observation_b`, `claim_2_3_observation_c` |
| (2.1), p. 26 | Normal form of a cycle | `claim_2_3_normal_form` |
| pp. 26-27 | `⟨≽ᴿ ∪ ≥, >⟩` is an acyclic order pair | `claim_2_3_union_acyclic` |
| Footnote 3, p. 26 | `⟨≽ᴿ ∪ ≥, ≻ᴿ ∪ >⟩` is an acyclic order pair | `claim_2_3_footnote_3` |
| p. 27 | The relation `U` is transitive; the utility `u(x) = ∑ 2⁻ᵏ` | `ChainThrough`, `claim_2_3_chainThrough_transitive`, `seriesUtility` |
| Theorem 2.19 (supplement) | Comprehensive budgets and `x > y ≥ z → x > z` cannot be dropped | `theorem_2_19_needs_comprehensive`, `theorem_2_19_needs_strictWeakTrans` |
| Theorem 2.19 (supplement) | Form for families of observations with any index set (construction of p. 36) | `ChoiceFunction.ofObservations`, `theorem_2_19_observations`, `theorem_2_19_observations_utility` |
| Theorem 2.19 (supplement) | `⟨≥, >⟩` and `⟨≥, ≫⟩` satisfy the hypotheses; the countable set exists for `≫`, not for `>` | `claim_2_3_ge_gt`, `claim_2_3_ge_strong`, `claim_2_3_countable_dense_strong`, `claim_2_3_no_countable_dense_gt` |
| Theorem 2.19 (supplement) | Utility version for bundles in an upward closed subset of Euclidean space | `theorem_2_19_euclidean` |
| Theorem 2.19 (instances) | An instance with uncountably many budgets; the axiom can fail | `claim_2_3_instance_real`, `claim_2_3_axiom_testable` |
| p. 27 | The relation `>⁻¹` | `NotBelow` |
| Proposition 2.20, p. 27 | `>⁻¹` is complete, quasitransitive and monotonic | `proposition_2_20`, `proposition_2_20_complete`, `proposition_2_20_monotonic` |
| Theorem 2.21, p. 27 | Complete monotonic weak rationalization, irreflexivity of `≻ᴿ`, and rationalization by `>⁻¹` are equivalent | `theorem_2_21` |
| p. 28 | The content of (II): chosen elements lie on the boundary of the budget | `claim_2_3_boundary` |
| p. 28 | Quasitransitivity adds no empirical content | `claim_2_3_quasitransitivity_no_content` |
| p. 28 | In contrast, being a preference relation does | `claim_2_3_preference_has_content`, `claim_2_3_axiom_implies_boundary` |

## §2.4 Subrationalizability (pp. 28-31)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 28 | Subrationalizability; it is dual to weak rationalization | `ChoiceFunction.Subrationalizes`, `claim_2_4_dual` |
| p. 28 | `𝒞(Σ')` and partial congruence | `ChoiceFunction.alwaysChosen`, `ChoiceFunction.PartiallyCongruent` |
| Proposition 2.22, p. 28 | Congruence implies partial congruence | `proposition_2_22` |
| p. 28 | Partial congruence is weaker than congruence | `claim_2_4_partial_not_congruent` |
| Theorem 2.23, p. 29 | Subrationalizability by a preference, by a strict preference, and partial congruence are equivalent when every `c(B)` is finite | `theorem_2_23` |
| Theorem 2.23, (I) ⇒ (II) | Ties are broken by a well-ordering | `theorem_2_23_break_ties` |
| Footnote 4, p. 29 | Existence of well-orderings | `claim_2_4_exists_wellOrdering` |
| Theorem 2.23, (II) ⇒ (III) | Necessity, without finiteness | `theorem_2_23_necessity` |
| Theorem 2.23, (III) ⇒ (I) | Extension of `c` to all sets `{x, y}` | `ChoiceFunction.addPairs`, `claim_2_4_addPairs_partiallyCongruent` |
| Theorem 2.23, (III) ⇒ (I) | `ℛ` contains equality and the union of each nonempty chain | `ChoiceFunction.Admissible`, `claim_2_4_eq_admissible`, `claim_2_4_chain_admissible` |
| p. 30 | `𝒞({B}) = c(B)`; `𝒞(Σ')` is finite | `claim_2_4_alwaysChosen_singleton`, `claim_2_4_alwaysChosen_finite` |
| p. 30 | Formula for `≽¹`, which is a partial order | `claim_2_4_rankAbove_eq_transGen`, `claim_2_4_rankAbove_partialOrder` |
| (2.2), (2.3), p. 30 | Consequences of maximality | `claim_2_4_display_2_2` |
| pp. 30-31 | A maximal member of `ℛ` is complete; conclusion | `claim_2_4_maximal_complete`, `theorem_2_23_of_pairs`, `theorem_2_23_sufficiency` |
| p. 29 | The finiteness of `c(B)` cannot be dropped from the theorem | `theorem_2_23_needs_finite_choice` |
| p. 29 | The general characterization of subrationalizability is open | not formalised: statement about the literature |
| p. 29 | Finite data cannot falsify that `𝒞(Σ')` is nonempty when `Σ'` offers infinitely many alternatives | `claim_2_4_not_falsifiable`, `claim_2_4_falsifiable_finite` |
| Theorem 2.23 (instance) | Infinitely many infinite budgets, partially congruent and not congruent | `claim_2_4_instance` |

## §2.5 Experimental elicitation of choice (pp. 31-32)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 31 | Hat, jacket and shoes: complementarities distort choice | `claim_2_5_complementarity` |
| p. 31 | The random decision selection mechanism: the act paid to a subject who announces `c` | `ChoiceFunction.PaysAct`, `claim_2_5_act_exists_unique`, `claim_2_5_acts_iff` |
| p. 32 | Monotonicity of a preference over `X^Ω` | `MonotonicOverActs` |
| p. 32 | `c` dominates all elements of `X^Ω` iff it announces best elements | false as printed: `claim_2_5_dominance_printed_false`; true half: `claim_2_5_dominance_printed_only_if`; corrected: `claim_2_5_dominance`, `claim_2_5_dominance_all_states` |
| p. 32 (supplement) | What domination of all of `X^Ω` means; the general principle | `claim_2_5_dominates_everything`, `elicitation_best_iff` |
| p. 32 (supplement) | States without a budget, and budgets that share a state | `claim_2_5_unassociated_state`, `claim_2_5_shared_state` |
| p. 32 (instance) | Two overlapping budgets | `claim_2_5_dominance_instance` |
| p. 32 | Monotonicity requires neither separability (P2) nor expected utility | `claim_2_5_no_separability` |
| Footnotes 5-6, p. 32 | Null states; ex-ante and ex-post preference | not formalised: verbal |

## §2.6 Chapter references (pp. 32-33)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 32-33 | Attributions and survey of the literature | not formalised: historical, no precise statement |
