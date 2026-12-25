# Source map: Dynamic random utility (Chapter 7)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 7 (pp. 99-111) except Theorems 7.13 and 7.14, and Appendix A.7 (p. 173). Lean names are relative to `Strzalecki.DynamicChoice`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 7.1 Dynamic random utility (pp. 99-102)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 99 | history dependence, habit and self-selection | verbal; made exact in the two rows on Example 7.1 |
| p. 99 | Example 7.1 with (7.1), habit formation | `example_7_1_habit` (our model: state-dependent utility, first choice independent of it) |
| pp. 99-100 | Example 7.1 with (7.1), self-selection | `example_7_1_persistent` (our model: two types, choices independent given the type; strict if the types differ) |
| p. 100 | persistent preferences make the same choice more likely in the next period | `claim_7_1_random_effects` (`ρ₁(x, A)² ≤ ρ(x, x; A, A)`), `sq_integral_le` |
| p. 100 | randomized first choice: history dependence disappears without state dependence | `example_7_17_assignment`, `example_7_17` |
| p. 100 | randomized first choice: it does not disappear in the drug example | `example_7_17_instance` |
| p. 100 | Assumption 7.2, simple domain | built into `JointSCF` and `DRURep`: the menus are arguments and `P` does not depend on them |
| p. 101 | joint choice probabilities `ρ(x₁, x₂; A₁, A₂)` | `JointSCF`, `JointSCF.fst`, `JointSCF.snd`, `JointSCF.swap` |
| p. 101 | dynamic stochastic choice function, equivalence with the joint form | `DynamicSCF`, `DynamicSCF.joint`, `claim_7_1_dynamic_scf`, `claim_7_1_dynamic_scf_unique` (equivalent iff the first half of Marginality holds) |
| p. 101 | the event `N(x_t, A_t)` | `Strzalecki.RandomUtility.argmaxEvent` (used by import) |
| p. 101 | Definition 7.3 | `DRURep`, `HasDRU`, `exists_druRep`, `DRURep.unique` |
| p. 101 | Definition 7.3 with conditional probabilities | `claim_7_1_conditional` |
| p. 101 | each period has a random utility representation | `DRURep.fst`, `DRURep.snd`, `DRURep.first` |
| p. 101 | random effects model is a DRU | `claim_7_1_random_effects_dru` |
| p. 101 | with a deterministic `v` the shocks are serially correlated | `claim_7_1_serial_correlation` (covariance = variance of `ṽ`) |
| p. 101 | brand choice, Markov utilities; attributes | not formalised: mentioned without a statement |
| p. 102 | `U_t` independent over time: the joint is the product of the marginals | `claim_7_1_independent`, `claim_7_1_product_representation`, `claim_7_1_independent_iff` |
| p. 102 | "equivalently" for a given representation (false) | `claim_7_1_independence_converse_false` |

## 7.2 Axioms for DRU (pp. 102-104) and Appendix A.7 (p. 173)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 102 | Axiom 7.4, Marginal Consistency; necessity | `MarginalConsistency`, `claim_7_2_marginal_consistency_necessary` |
| p. 102 | Axiom 7.4 is equivalent to Axiom 7.5 for `ρ₁(x₁, A₁)` without `A₂` | `claim_7_2_marginal_consistency` |
| p. 102 | Axiom 7.5, Marginality; necessity | `Marginality`, `claim_7_2_marginality` |
| p. 102 | Axiom 7.6, Joint Supermodularity; necessity | `JointSupermodularity`, `claim_7_2_joint_supermodularity` |
| p. 102 | Axiom 7.6 implies Supermodularity after each history (false as printed) | `claim_7_2_conditional_supermodularity_printed_false` |
| p. 102 | what Axioms 7.5 and 7.6 imply: Regularity after each history and in each period | `RegularAfter`, `regularAfter_iff`, `claim_7_2_conditional_regularity`, `claim_7_2_marginal_regularity` |
| p. 102 | Proposition 7.7 (corrected) | `proposition_7_7`, `proposition_7_7_instance` |
| p. 102 | Proposition 7.7 (false as printed for one and three alternatives) | `proposition_7_7_printed_false` |
| p. 102 | Proposition 7.7 for all sets with at most three alternatives, with Regularity | `proposition_7_7_regular` |
| p. 102 | dynamic Block-Marschak axiom; necessity; it implies Axiom 7.6 | `jointBM`, `jointBM_eq`, `JointBlockMarschak`, `claim_7_2_joint_blockMarschak`, `claim_7_2_blockMarschak_supermodular` |
| p. 102 | one set with at most three alternatives: characterization (cited; own proof) | `claim_7_2_three_or_three` |
| p. 102 | larger sets: state-dependent, Marginality and dynamic Block-Marschak, but no DRU (cited; own example) | `claim_7_2_four_by_four` |
| p. 103 | unique RU representation in one period: characterization (cited; own proof) | `claim_7_2_unique_marginal`, `claim_7_2_unique_marginal_second` |
| p. 103 | joint ARSP and joint Coherency characterize DRU for every collection of menus (cited; own proof) | `JointARSP`, `JointCoherency`, `claim_7_2_joint_arsp`, `claim_7_2_joint_arsp_full` |
| p. 103 | Example 7.8, Figure 7.2 | `example_7_8` |
| p. 103 | Example 7.8: who chose `y` or `z` from the larger menu | `example_7_8_mixture` |
| p. 104 | Axiom 7.9, α-History Independence; necessity | `AlphaHistoryIndependence`, `proposition_A_7_1_alpha` |
| p. 104 | conditions (i) and (ii) of Axiom 7.9 are both needed | `claim_7_2_condition_i`, `claim_7_2_condition_ii` |
| p. 104 | a choice from a larger menu gives more information | `claim_7_2_information` |
| p. 104 | Axiom 7.10, Bounded History Dependence; it implies Axiom 7.9 | `BoundedHistoryDependence`, `claim_A_7_bounded_alpha` |
| p. 104, p. 173 | Proposition A.7.1: DRU implies Axiom 7.10 | `proposition_A_7_1`, `conditional_difference_bound` |
| pp. 102-104 | an instance of all the axioms | `claim_7_2_axioms_instance` |

## 7.3 Axioms with lotteries (pp. 104-105)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 104 | Dynamic Random Expected Utility | `expectedUtility`, `DREURep`, `claim_7_3_instance` |
| p. 104 | the REU axioms hold after each observable history | `claim_7_3_conditional` |
| p. 104 | mixing a menu does not change the choice event | `claim_7_3_same_event` |
| p. 104 | Axiom 7.11, Linear History Independence; necessity | `LinearHistoryIndependence`, `claim_7_3_linear_history_independence` |
| p. 104 | Axiom 7.12, Strong Linear History Independence (dagger; our reading); necessity | `StrongLinearHistoryIndependence`, `claim_7_3_strong_linear_history_independence` |
| p. 104 | Axiom 7.12 implies Axiom 7.11 | `claim_7_3_strong_implies_linear` |
| p. 104 | Axiom 7.12 implies Axiom 7.4 (with Linearity of `ρ₁`) | `claim_7_3_strong_implies_marginal` |
| p. 104 | the same without Linearity (false for our reading) | `claim_7_3_strong_not_marginal` |
| pp. 104-105 | discrete utilities with tiebreakers | not formalised: only described; `DREURep` excludes ties |
| p. 105 | Theorem 7.13 (Frick, Iijima and Strzalecki 2019) | OPEN: cited, dagger |
| p. 105 | Theorem 7.14 (Chambers, Masatlioglu and Turansick 2021) | OPEN: cited, dagger |
| p. 105 | the axioms can be expressed with the joint distribution: Linearity and Axiom 7.11 | `claim_7_3_joint_form` |
| p. 105 | the same for Joint Regularity and Joint Mixture Continuity | not formalised: the book does not define them |

## 7.4 State dependence (pp. 105-108)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 105 | state-dependent utility `U₂(x₂; x₁)` | `SDRURep`, `HasSDRU`, `DRURep.sdruRep`, `HasDRU.hasSDRU`, `exists_sdruRep` |
| p. 105 | formula for `ρ₂` | `claim_7_4_conditional` |
| p. 105 | the first half of Marginality still holds | `HasSDRU.firstMarginality` |
| p. 106 | Example 7.15, cognitive dissonance: `2/3` and `1/2` | `example_7_15` |
| p. 106, footnote 4 | version with strict rankings and small mistakes | not formalised: verbal |
| pp. 106-107 | Example 7.16, optimal strategy | `strategyValue`, `strategyValue_eq`, `example_7_16_optimal` |
| p. 107 | Example 7.16, choice probabilities (7.2) | `example_7_16` (for `1/3 < α ≤ 1`) |
| p. 107 | structural and spurious state dependence in econometrics | not formalised: verbal |
| p. 107 | Example 7.17: one tree does not identify habit | `example_7_17_not_identified` |
| p. 107 | Example 7.17: random assignment identifies it | `example_7_17_assignment`, `example_7_17`, `example_7_17_instance` |

## 7.5 Decision trees (pp. 108-111)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 108-109 | Example 7.18, Figure 7.4 | `example_7_18` |
| pp. 108-109 | simple lotteries, outcome spaces `X_t`, menus `𝒜_t` | `SimpleLottery`, `TreeOutcome`, `TreeMenu` |
| p. 109, footnote 7 | infinite horizon | not formalised: cited |
| p. 109 | the simple domain is a subset of decision trees | `simpleTree`, `claim_7_5_simple_domain` |
| p. 109 | choice histories and consumption histories | `TreeRep`, `TreeRep.sum_eq_one`, `claim_7_5_consumption_history` |
| p. 110 | Axiom 7.19, State Independence; necessity | `StateIndependence`, `axiom_7_19_necessary` |
| p. 110 | Axiom 7.19 rules out state dependence: habit violates it | `axiom_7_19_habit` |
| p. 110 | with Axiom 7.19, Theorem 7.13 characterizes DRU on decision trees | OPEN: cited, rests on Theorem 7.13 |
| p. 110 | without lotteries only one menu is observable after each history | `claim_7_5_one_menu` |
| pp. 110-111 | Example 7.20, left panel of Figure 7.5: limited observability | `example_7_20_limited` |
| p. 111 | Example 7.20: the lottery selects the same people | `example_7_20_same_event` |
| p. 111 | Example 7.20, right panel: the lottery shows the missing choices | `example_7_20`, `example_7_20_instance` |
