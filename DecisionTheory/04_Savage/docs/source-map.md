# Source map: Savage's theorem (Chapter 11)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapter 11 (pp. 134-161) and Sections 13.1 and 13.2 (pp. 176-186). Lean names are relative to `Gilboa.Savage`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 11.1: Background

| Source | Claim | Lean |
| --- | --- | --- |
| p. 134 | De Finetti's and von Neumann-Morgenstern's theorems as separation arguments | Not formalised here; projects 02 and 03 |
| p. 135 | Bets with the same prizes against a roulette wheel calibrate the probability whatever the utility, unless the prizes are equivalent | `claim_11_1_calibration` |
| pp. 135-136 | Anscombe-Aumann, Savage's place in the literature | Not formalised: no mathematical claim |

## Section 11.2: States, outcomes, and acts

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 137-138 | States, all subsets as events, outcomes, acts `S → X`, constant acts, the relation on outcomes | Acts are functions `S → X`; `Gilboa.QualitativeProbability.constAct` (project 03), `OutPref` |

## Section 11.3: Axioms

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 139-150, 154-155 | P1-P7 | `Gilboa.QualitativeProbability.AxiomP1` to `AxiomP7` (project 03) |
| p. 140 | Under P2, preference given `A` is decided by any one common act off `A` | `condPref_iff_splice` |
| pp. 140-141 | Sure-thing principle: `f ≿_A g` and `f ≿_{Aᶜ} g` give `f ≿ g` | `claim_11_3_sure_thing` |
| p. 141, fn. 75 | The proof: apply P2 twice through a spliced act | `footnote_75` |
| p. 142 | `(g, A; f, Aᶜ) = (f, Aᶜ; g, A)` | `claim_11_3_splice_symm` |
| p. 142 | Null events | `Gilboa.QualitativeProbability.IsNullEvent` (project 03), `claim_11_3_null_subset` |
| pp. 142-143 | Lexicographic and non-standard probabilities (Blume, Brandenburger, Dekel) | Not formalised: cited only |
| pp. 143-144 | The restriction of P3 to events that are not null | `claim_11_3_P3_null` |
| p. 144 | The umbrella and the swimsuit violate P3 | `claim_13_2_swimsuit` |
| p. 145 | P3 is independence of the ranking of outcomes of the event | `claim_11_3_P3_measurement` |
| p. 146 | P4 is independence of the ranking of events of the prizes | `claim_13_2_P4_independence` |
| p. 146 | Without P5 the relation is `F × F` | `claim_11_3_not_P5` |
| pp. 146-147 | `F × F` is represented by any probability and any constant utility; the probability is not unique | `claim_11_3_trivial_relation`, `claim_11_3_trivial_not_unique` |
| p. 147 | Savage's theorem with six axioms, unique apart from the trivial case | `claim_11_3_without_P5` |
| p. 147 | P5 follows from the representation | `RepresentsEU.p5`, `theorem_6` |
| p. 147, fn. 78 | Archimedes' axiom | Not formalised: background, in Mathlib as `Archimedean` |
| p. 148 | Closeness of acts by partitions into events of small probability | `claim_11_3_closeness` |
| p. 148 | P6 makes every state null | `claim_11_3_state_null` |
| p. 149 | Unions of null events are null; P5 and P6 need infinitely many states | `claim_11_3_null_union`, `claim_11_3_null_biUnion`, `claim_11_3_infinite_states` |
| p. 149 | Adding coin tosses removes the atoms, with no assumption that the coin is fair or the tosses independent | `claim_11_3_coin_extension`, `coin_beliefs_exist` |
| p. 149, fn. 81 | (Head, Tail) and (Tail, Head) are equally likely to come first; the condition has probability one | `footnote_81`, `footnote_81_sure` |
| p. 150 | Preferences on acts on `S` extend to acts on `S × S₁` with all axioms | `claim_11_3_preference_extension` |
| p. 150 | P1-P6 can hold for infinite `X` without a representation (Savage, 1972 edition, p. 78, cited) | `claim_11_3_P7_needed` (own construction) |
| p. 150 | P7 for the event `S` | `claim_11_3_P7_all_states` |
| p. 150 | P7 is not needed for a finite `X` | `claim_11_3_P7_finite` |

## Section 11.4: The result for a finite outcome set

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 151-154 | 11.4.1 Finitely additive measures and 11.4.2 Non-atomic measures | Project 03 |
| p. 155 | Theorem 5 | `theorem_5`, `theorem_5_unique` |

## Section 11.5: The case of a general outcome set

| Source | Claim | Lean |
| --- | --- | --- |
| p. 156 | Theorem 6 | `theorem_6`, `theorem_6_unique` |
| p. 156 | The axioms of Theorem 6 are consistent | `savage_axioms_satisfiable` |
| p. 156 | For a finite `X` the utility is bounded | `claim_11_5_finite_bounded` |
| p. 156 | "The boundedness of `u` follows from P3" | False for P1-P6: `claim_11_5_bounded_printed_false`; true with P7: `claim_11_5_utility_bounded` |
| p. 156 | Acts as in the St. Petersburg paradox with infinite expected utility | `exists_petersburg_act`, `claim_11_5_petersburg` |
| p. 156 | Expected utility with infinite values violates P3 | `claim_11_5_extended_not_P3`, instance `petersburg_instance` |
| p. 156 | Unbounded utilities (Wakker 1993a) | Not formalised: cited only |
| p. 156 | An event is null iff its probability is zero | `claim_11_5_null_events`, `RepresentsEU.null_iff` |

## Section 11.6: Interpretations

| Source | Claim | Lean |
| --- | --- | --- |
| p. 157 | Probabilistic sophistication; expected utility maximisers have it | `IsSophisticated`, `claim_11_6_sophisticated` |
| p. 157 | A maximiser of the median has a subjective probability without expected utility | `claim_11_6_median` |
| p. 157 | Axiomatisations of Machina-Schmeidler (1992) and Rostek (2006) | Not formalised: cited only |

## Section 11.7: The proof

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 158-160 | Qualitative probability and the representation of the relation on events | Project 03 |
| p. 160 | Acts with the same distribution with finite support are equivalent | `claim_11_7_same_distribution` |
| p. 161 | The relation on distributions satisfies the axioms of von Neumann and Morgenstern | `claim_11_7_lottery_relation`, `exists_act_of_lottery` |
| p. 161 | Representation on acts with finitely many values, for any `X` | `simple_acts_utility`, `simpleRep_unique` |
| p. 161 | Extension to an infinite `X` | `SimpleModel.represents`, `theorem_6` |

## Section 13.1: Criticizing critiques

| Source | Claim | Lean |
| --- | --- | --- |
| p. 176 | Choice functions and IIA | `IsChoice`, `AxiomIIA` |
| p. 177 | Choosing the second best violates IIA | `claim_13_1_second_best`, `secondBest_isChoice` |
| pp. 177-178 | Utility maximisation on a richer set of alternatives retains IIA | `claim_13_1_utility_IIA`, `claim_13_1_richer` |
| pp. 178-179 | 13.1.2 The general lesson | Not formalised: no mathematical claim |

## Section 13.2: Critique of P3 and P4

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 179-180 | Swimsuit and umbrella violate P3 and P4 | `claim_13_2_swimsuit` |
| p. 180 | The order `≿_A` on outcomes: independent of the act, transitive, strict part | `claim_13_2_order_on_outcomes` |
| p. 180 | P3 requires that `≿_A` be independent of `A` | `claim_13_2_P3_independence` |
| p. 180 | P4 requires that `≿_{z,w}` be independent of `z ≻ w` | `claim_13_2_P4_independence` |
| p. 180 | The bets on rain contradict P4 | `claim_13_2_P4_violation`, `claim_13_2_matching_no_violation` |
| pp. 181-182 | 13.2.2 Defense: Savage's letter, stock options | Not formalised: no mathematical claim |
| p. 182 | State-dependent expected utility (22), finite sum | `sdEU`, `sdPref`, `sdPref_p1_p2` |
| p. 183 | Rescaling by `λᵢ > 0` gives the same preferences | `claim_13_2_rescaling` |
| p. 183 | The probability is unique only up to its zero events | `claim_13_2_any_prior`, `claim_13_2_zero_events`, `claim_13_2_zero_events_printed_false` |
| p. 183 | Karni-Schmeidler-Vind, Karni, Karni-Schmeidler | Not formalised: cited only |
| p. 184 | Mr. Jones: indifference, and the observer's probability one third | `claim_13_2_jones_indifference` |
| pp. 184-185 | His preferences satisfy all axioms and the unique probability is not his belief | `claim_13_2_jones`, instance `jones_instance` |
| p. 185 | Uniqueness is lost in the framework (22) even under Savage's axioms | `claim_13_2_uniqueness_lost` |
| p. 185 | With casualties in the outcomes the axioms fail | `claim_13_2_casualties`, instance `casualties_instance` |
| p. 185, fn. 96 | The choice of the probability is a convention (Karni) | Not formalised: interpretation |
| pp. 185-187 | 13.2.5 When is state dependence necessary? | Not formalised: no mathematical claim |
