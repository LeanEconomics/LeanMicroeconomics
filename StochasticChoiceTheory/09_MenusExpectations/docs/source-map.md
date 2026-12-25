# Source map: Preferences over menus and rational expectations (Chapter 8)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 8 (pp. 112-119). Lean names are relative to `Strzalecki.MenusExpectations`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 8.1 The Bellman equation (pp. 112-114)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 8.1, p. 112 | Bellman equation for a random utility process on decision trees | `BellmanRep` |
| p. 112, footnote 1 | What the analyst observes | Not formalised: verbal remark |
| p. 112, footnote 2 | The discount factor is not identified in general | `claim_8_1_discount_not_identified` |
| p. 112, footnote 2 | It is identified under stationarity | `claim_8_1_stationary` (deterministic two-period case with lotteries); false for two prizes without lotteries: `claim_8_1_stationary_printed_false` |
| p. 113 | On the simple domain the equation holds vacuously | `claim_8_1_simple_domain` |
| p. 113 | Preference for flexibility: a larger continuation menu is weakly better | `claim_8_1_flexibility` |
| Example 8.2, p. 113 | Sun glasses and rain coat: the two single items and the bag with both | `example_8_2_bellman`, `example_8_2`, `example_8_2_strict` |
| p. 114 | The same inequality by the conditional Jensen inequality | `example_8_2_jensen` |
| p. 114 | Rational expectations as the second assumption; dynamic logit violates preference for flexibility | Not formalised here: verbal discussion that points to Chapter 12 |

## 8.2 Preference for flexibility (pp. 114-117)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 114 | A superset is better unless the added items are dominated in each state | `KoopmansRep.flexibility`, `claim_8_2_dominated` |
| Definition 8.3, p. 115 | Koopmans representation | `KoopmansRep`, `HasKoopmans` |
| Axiom 8.4, p. 115 | Preference for Flexibility | `PreferenceForFlexibility` |
| Axiom 8.5, p. 115 | Modularity | `Modularity` |
| Theorem 8.6, p. 115 | Kreps (1979) | `theorem_8_6`, `theorem_8_6_preference` (sufficiency from `Kreps.DynamicChoice.problem_7_4_additive_iff`) |
| p. 115 | Temptation: sophisticated agents and agents with costly self-control can violate the axiom | `claim_8_2_temptation` (agents of `DynamicChoice.MenuExamples`) |
| p. 115 | Naive agents satisfy the axiom | `KoopmansRep.flexibility`, read with the belief of the agent as the probability |
| p. 115 | Neither the distribution of the utility nor the set of preferences is identified | `claim_8_2_not_identified` |
| p. 116 | Nonempty compact menus of lotteries and their mixtures | `LotteryMenu`, `mixLM`, `mem_mixLM` |
| Definition 8.7, p. 116 | DLR representation | `DLRRep`, `HasDLR` |
| Axiom 8.8, p. 116 | Menu Independence | `MenuIndependence` |
| Axiom 8.9, p. 116 | Archimedean Continuity | `MenuArchimedean` |
| Theorem 8.10, p. 116 | Dekel, Lipman and Rustichini | `theorem_8_10`, `theorem_8_10_preference` |
| Theorem 8.11, p. 116 | Uniqueness of the set of preferences | `theorem_8_11`, `theorem_8_11_finite`; false without relevance: `theorem_8_11_printed_false` |
| p. 116, proof of 8.11 | In the infinite case the closures coincide | `theorem_8_11_support`, `theorem_8_11_measure` |
| p. 116 | Only the support is identified, not the probabilities | `claim_8_2_probability_not_identified` |
| p. 117, footnote 5 | Alternative with an objective state space | Not formalised: reference to the literature |

## 8.3 Rational expectations (pp. 117-119)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 8.12, p. 117 | Ahn-Sarver pair | `AhnSarverRep`, `IsAhnSarverPair`; with Definition 4.12 there is no such pair for three or more prizes: `definition_8_12_printed_vacuous` |
| p. 117, footnote 6 | A common state space and utility are no restriction | `claim_8_3_common_space` |
| Definition 8.13, p. 117 | Rational Expectations | `HasRationalExpectations` |
| p. 117, footnote 7 | The probabilities agree up to payoff-irrelevant events | Not formalised: verbal remark |
| Axiom 8.14, p. 117 | Sophistication | `Sophistication`, `WithoutTies`, `withoutTies_iff` |
| Theorem 8.15, p. 118 | Ahn and Sarver (2013) | `theorem_8_15`, `theorem_8_15_necessity`; false for a given representation: `theorem_8_15_printed_false` |
| p. 118 | First direction only: unforeseen contingencies | `claim_8_3_unforeseen`, `claim_8_3_one_direction` |
| p. 118 | Second direction only: unused options | `claim_8_3_unused`, `claim_8_3_one_direction` |
| p. 118, footnote 8 | Freedom of choice | Not formalised: verbal remark |
| p. 118 | `ρ` identifies the distribution over preferences | `REUTieRep.classProb_eq` |
| p. 118 | With `ρ` alone the scale of the utility can depend on the state | `claim_8_3_scale_state_dependent` |
| p. 118 | With both primitives the scale does not depend on the state | `claim_8_3_scale`, `claim_8_3_expected_scale` |
| Definition 8.16, p. 119 | Preference reversal | `PreferenceReversal`, `relevantPrefs` |
| Theorem 8.17, p. 119 | Strack and Taubinsky (2021) | `theorem_8_17`, `theorem_8_17_instances` |

## 8.4 Recent axiomatic work (p. 119)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 119 | Survey of Frick, Iijima and Strzalecki; Lu and Saito; Ahn, Iijima, Sarver and Le Yaouanq | Not formalised: the section describes results of other papers without stating them |
