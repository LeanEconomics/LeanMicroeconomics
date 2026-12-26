# Source map: Active learning and rational inattention (Chapter 6)

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), Chapter 6 (pp. 82-95) and Appendix A.6.1. Lean names are relative to `Strzalecki.RationalInattention`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 6.1: The model and motivating examples

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 83-84, Ex. 6.1, Table 6.1 | Active learning violates Regularity | corrected: `table61`, `example_6_1` (a fixed cost between 1 and 26), `example_6_1_partial_learning` |
| p. 83 | Passive learning satisfies Regularity | not formalised here: a claim of Chapter 5 |
| p. 84 | Interpretations: information acquisition, rational inattention | not formalised: verbal |
| p. 84 | Mutual information gives a step function in the weight perception task | `example_6_7` |
| p. 85 | The constraint form is a special case of the cost form | `constraintCost`, `claim_6_1_constraint_form` |
| p. 85 | For a fixed decision problem the two forms are equivalent | `claim_6_1_cost_as_constraint` |
| p. 85 | Scaling up payoffs has no effect in the constraint form, but can have one in the cost form | `claim_6_1_scale_invariance`, `claim_6_1_scale_matters` |
| p. 85 | Payoff monotonicity in the cost form | `claim_6_1_payoff_monotone` |
| p. 85, fn. 2 | Analogy with ambiguity aversion | not formalised: verbal |

## Section 6.2: Value of information

| Source | Claim | Lean |
| --- | --- | --- |
| p. 85 | The law `p ⊕ β` and its mean `p` | `experimentLaw`, `messageLaw`, `barycenter_experimentLaw`, `barycenter_messageLaw` |
| p. 85, (6.1), (6.2) | Two forms of the value of information | `informedValue`, `equation_6_1`, `claim_6_2_value_forms`, `informedValue_messageLaw` |
| p. 86, Ex. 6.2, Fig. 6.1 | The interim utility and the benefit of a small experiment | `example_6_2_interim_utility`, `example_6_2` |
| p. 86, fn. 3 | `v^A` is convex and continuous, so benefits are nonnegative | `claim_6_2_interim_utility`, `claim_6_2_benefit_nonneg` |
| p. 86, fn. 3 | No demand for information on linear regions | `claim_6_2_no_benefit` |
| p. 86, fn. 3 | Results of Radner and Stiglitz, Chade and Schlee | not formalised: only cited |
| p. 86, fn. 4 | Blackwell-monotone costs are without loss of generality | `BlackwellMonotone`, `monotoneHull`, `claim_6_2_monotone_wlog`, `claim_6_2_monotone_wlog_converse` |
| p. 86 | Normalized costs are without loss of generality | `Normalized`, `claim_6_2_normalized_wlog` (the cost of no information must be finite) |
| p. 87 | Every `μ` comes from its mean and an experiment | `claim_6_2_every_law` |
| p. 87, fn. 5 | The cost `c_h` made from `h`; the choice of `β_μ` does not matter | `costOfExperiments`, `claim_6_2_choice_of_experiment`, `claim_6_2_cost_of_experiments` |
| p. 87 | Not all cost functions have this form | `claim_6_2_not_from_experiments` |
| p. 87, Def. 6.3 | Prior-independent cost functions | `PriorIndependent` |
| p. 87 | When the distinction matters | not formalised: verbal |
| p. 87, (6.3) | Choosing an experiment or a distribution over posteriors | `IsOptimalLaw`, `equation_6_3` |
| p. 87 | The maximum exists if `c` is lower semicontinuous | `claim_6_2_maximum_exists` |
| p. 87, Def. 6.4 | Active learning representation | `ActiveMenuRep` (one menu), `IsActiveRep` (a collection of menus); ties: `theorem_6_14_printed_false_ties` |
| p. 88 | Passive learning is a special case | `passiveCost`, `claim_6_2_passive` |
| p. 88 | It is enough to consider action recommendations | `recommendation`, `claim_6_2_recommendations` |
| p. 88 | Gluing messages is less informative and keeps the expected utility | `claim_6_2_glued_less_informative`, `claim_6_2_glued_value` |
| p. 88 | The optimal experiment is the stochastic choice function | `claim_6_2_optimal_experiment_is_choice`, `activeMenuRep_of_recommendation` |
| p. 88 | No attention to payoff-irrelevant features of the state | `claim_6_3_payoff_irrelevant`, for mutual information only; not formalised for general costs, where the book gives no precise statement |

## Section 6.3: Mutual information

| Source | Claim | Lean |
| --- | --- | --- |
| p. 88, (6.4) | Mutual information of a joint distribution is the expected reduction of entropy | `mutualInformation`, `mutualInformation_eq`, `equation_6_4` |
| p. 88, Def. 6.5 | Mutual information cost, logarithm to the base 2 | `entropyTwo`, `definition_6_5`, `definition_6_5_eq`; with natural logarithms `miCost` |
| p. 89, Lemma 6.6 | (6.5), (6.6) and the posteriors | `lemma_6_6`, `lemma_6_6_recipe`, `lemma_6_6_exists`, `lemma_6_6_base_two` |
| p. 89, Lemma 6.6 | Uniqueness | false as printed: `lemma_6_6_printed_false`; corrected: `lemma_6_6_unique` (condition ours), `lemma_6_6_unique_denominator` |
| p. 89, Lemma 6.6 | The parameter `λ` in (6.5), (6.6) for the entropy to the base 2 | false as printed: `lemma_6_6_log_base_printed_false` |
| p. 89 | Lemma 6.6 for infinite state spaces | not formalised; only problem (6.5) of Example 6.7 is solved for general priors (`example_6_7_symmetric`) |
| p. 89 | Blahut-Arimoto algorithm: complexity and correctness | `claim_6_3_blahut_arimoto_step` (a step increases the objective, and only a fixed point does not increase it); convergence is not formalised: the book only cites the algorithm |
| p. 89 | Axioms of Matejka and McKay | not formalised: the axioms are not stated in the book |
| p. 89 | Analogy with perturbed utility | not formalised: verbal |
| p. 90, Ex. 6.7 | The step function for the weight perception task | `example_6_7`, `example_6_7_symmetric`, `example_6_7_equal_weights` |
| p. 90 | The objective of (6.5) is concave | `concaveOn_logObjective` |
| p. 90 | The same step function as in the constant-error model | not formalised as a separate statement: visible from `stepFunction` |

## Section 6.4: Other cost functions

| Source | Claim | Lean |
| --- | --- | --- |
| p. 90, Def. 6.8 | Uniformly posterior-separable costs | sign corrected: `IsUPS`, `upsCost`, `isUPS_upsCost`; `definition_6_8_printed_false` |
| p. 90 | Mutual information is UPS | `isUPS_miCost` |
| p. 91, Def. 6.9 | Posterior-separable costs | sign corrected: `IsPS`; `definition_6_9_printed_false` |
| p. 91 | UPS costs are PS | `IsUPS.isPS` |
| p. 91 | Sequential experiments, indifference to sequential learning | `sequentialExperiment`, `claim_6_4_sequential_law`, `IndifferentToSequentialLearning` |
| p. 91, Prop.† 6.10 | UPS iff indifferent to sequential learning | `proposition_6_10`, `proposition_6_10_characterization`; the conditions (finite values, Blackwell-monotone, lower semicontinuous for every prior) are ours |
| p. 91, Prop. 6.11 | UPS costs that are not zero are prior-dependent | `proposition_6_11`, `IsUPS.bounded` |
| p. 91, Prop. 6.11 | Mutual information is prior-dependent | `proposition_6_11_mutual_information` |
| p. 91 | Compound experiments, indifference to randomization | `randomizedExperiment`, `claim_6_4_randomized_law`, `IndifferentToRandomization` |
| p. 91, Prop. 6.12 | PS iff indifferent to randomization | corrected: `proposition_6_12`, `proposition_6_12_characterization`; `proposition_6_12_printed_false`, `proposition_6_12_lsc_needed` |
| p. 92, Fig. 6.2 | Relations between the classes of cost functions | the relations stated in the text are in this table; not formalised as a figure |
| p. 92 | Relative entropy | condition corrected: `klDivergence`, `relativeEntropy_printed_false` |
| p. 92 | Constant marginal cost (CMC): the two axioms hold for WRE | `weightedRelativeEntropy`, `claim_6_4_wre`, `claim_6_4_wre_twice`, `claim_6_4_wre_half` |
| p. 92 | The first axiom follows from indifference to sequential learning | false as printed: `claim_6_4_cmc_printed_false`; with prior independence: `claim_6_4_twice` |
| p. 92 | The second axiom follows from indifference to randomization | `claim_6_4_half` |
| p. 92 | CMC, prior independence and continuity give WRE | not formalised: theorem of Pomatto, Strack and Tamuz, cited without proof or exact conditions |
| p. 92 | WRE is PS with the printed `D` | `claim_6_4_wre_ps_form` on experiments with positive probabilities; false for Definition 6.9: `claim_6_4_wre_printed_false` |
| p. 93 | WRE gives reasonable psychometric functions | not formalised: no precise statement |
| p. 93 | Total information and its UPS form | `totalInformation`, `claim_6_4_total_information`, `claim_6_4_total_information_ups_form`; false for Definition 6.8: `claim_6_4_total_information_printed_false` |
| p. 93 | CMC and UPS give total information | not formalised: theorem of Pomatto, Strack and Tamuz and of Bloedel and Zhong, cited without proof or exact conditions |
| p. 93 | Channel capacity is prior-independent | `channelCapacity`, `claim_6_4_channel_capacity` |
| p. 93, fn. 6 | Shannon's coding theorem: correctness of codes | not formalised: a theorem of information theory, only cited |
| p. 93 | PS and prior-independent iff likelihood-separable | `claim_6_4_likelihood_separable`; the condition `φ(1) = 0` is missing: `claim_6_4_likelihood_separable_printed_false` |
| p. 93 | Neighborhood-based, Wald and Fisher information costs | not formalised: the book does not define them |

## Section 6.5: Behavioral characterizations

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 93-94 | Revealed posteriors and the revealed distribution over posteriors | `revealedLaw`, `claim_6_5_revealed_law`, `barycenter_revealedLaw` |
| p. 94, (6.7), (6.8) | The information revealed on another menu is not worth its cost | `equation_6_7` |
| p. 94 | The sum of (6.7) and (6.8) | `claim_6_5_two_menus` |
| p. 94, Cond. 6.13 | No improving action cycles | `NIAC` |
| p. 94, Thm. 6.14 | Obedience and NIAC iff an active learning representation | `theorem_6_14`, `theorem_6_14_necessity`, `exists_potential`; prior with full support: `theorem_6_14_printed_false_support`; ties: `theorem_6_14_printed_false_ties` |
| p. 94, Thm. 6.14 | The cost can be chosen to be convex | `theorem_6_14_convex` for a fixed mean; false across means: `theorem_6_14_convex_printed_false` |
| p. 95 | The theorem for finite collections of menus and for the full domain | `theorem_6_14` holds for every collection `D` of menus |
| p. 95 | Bounds on the cost function and its uniqueness | not formalised: the richness condition is not stated in the book |
| p. 95 | NIAC for each prior gives a cost function for each prior | `theorem_6_14` |
| p. 95 | NIAC across priors gives a prior-independent cost function | `NIACAcross`, `claim_6_5_prior_independent` (also the converse) |
| p. 95 | Characterizations of PS, UPS and mutual information by choices (Denti; Caplin, Dean and Leahy) | not formalised: the axioms are not stated in the book |
| p. 95 | Model without additive separability (Chambers, Liu and Rehbeck) | not formalised: only cited |
| p. 95, Sect. 6.5.1 | Lin, Ellis, Van Zandt | not formalised: only cited |

## Appendix A.6.1

| Source | Claim | Lean |
| --- | --- | --- |
| p. 171 | If the priors converge to certainty, then the laws and the UPS costs of an experiment converge | `claim_A_6_laws_converge`, `claim_A_6_cost_vanishes` |
| p. 171 | Proof of Proposition 6.11 | `IsUPS.eq_zero_of_priorIndependent`, `proposition_6_11` |
| p. 171 | Printed formula `c(μ_n) = ∫ [L(q) - L(p_n)] μ_n(dq)` | `upsCost`; this sign is correct, unlike in Definition 6.8 |
