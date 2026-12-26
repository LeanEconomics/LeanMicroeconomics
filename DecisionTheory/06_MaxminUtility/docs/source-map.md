# Source map: Maxmin expected utility (Chapter 18)

Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008), Chapter 18 (pp. 225-240) and Section 13.3. Lean names are relative to `Gilboa.MaxminUtility`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Section 13.3, Critique of P1 and P2 (pp. 187-196)

| Source | Claim | Lean |
| --- | --- | --- |
| 13.3.1, pp. 187-188 | Subjective probabilities do not solve the lack of information | Not formalised: discussion without a mathematical claim |
| 13.3.2, pp. 188-189 | Raw preferences and reasoned choice | Not formalised: discussion, except for the next row |
| p. 189 | Preference given `A` and given `Aᶜ` implies preference, by P2 and transitivity | `claim_13_3_reasoned_choice` |
| pp. 190-191 | Schmeidler's two coins | The two-urn problem below; the unease itself is not a mathematical claim |
| p. 191 | The pattern for black bets follows by transitivity | `claim_13_3_two_urn_black` |
| p. 191 | In each urn the probabilities of the two colours add up to one | `winProb_add` |
| pp. 191-192 | No subjective probabilities and no utility explain the pattern | `claim_13_3_no_expected_utility` |
| p. 192 | No reasonable rule that employs probabilities explains it (probabilistic sophistication) | `claim_13_3_no_probabilistic_rule`: every nondecreasing function of the probability of winning |
| p. 192 | The state space `{R, B}^{I, II}` with four states and the decision matrix | `UrnState`, `urnStates`, `urnBet`, `claim_13_3_two_urn_matrix` |
| pp. 192-193 | The bets agree on `A = {RR, BB}` and on `Aᶜ` | `claim_13_3_two_urn_agree` |
| p. 193 | P2 implies `IR ≽ IIB` iff `IIR ≽ IB` | `claim_13_3_two_urn_p2`; P2 is `SureThing` of the Kreps project |
| p. 193 | The modal preferences `IR ∼ IB ≻ IIR ∼ IIB` violate P2 | `claim_13_3_two_urn_paradox`, with the instance `claim_13_3_two_urn_instance` |
| pp. 193-194 | Single urn: known probabilities `1/3`, `2/3` and ranges `[0, 2/3]`, `[1/3, 1]` | `claim_13_3_single_urn_ranges` |
| p. 194 | Single urn: decision matrix, and P2 implies red `≽` blue iff not-blue `≽` not-red | `singleUrnBet`, `claim_13_3_single_urn_p2` |
| p. 194 | The observed preferences violate P2 | `claim_13_3_single_urn_paradox`, `claim_13_3_single_urn_no_rule` |
| pp. 191-194 with Chapter 18 | Maxmin preferences show both patterns | `claim_13_3_two_urn_maxmin`, `claim_13_3_single_urn_maxmin` (not printed) |
| pp. 194-195 | A symmetric prior over the composition of the urn gives probability 50% | `claim_13_3_symmetric_prior`, `claim_13_3_symmetric_prior_instance` |
| p. 195 | Most questions have no natural prior; Ellsberg as a metaphor | Not formalised: discussion |
| 13.3.4, pp. 195-196 | Choices that violate P2 in one model may satisfy it in a larger one | `claim_13_3_larger_model`: an example with the choices of the single urn |
| p. 196, footnote 102 | Subjective state spaces of Dekel, Lipman and Rustichini | Not formalised: cited without a statement |
| 13.3.5, p. 196 | `2 ^ n` states for `n` binary conditions, `2 ^ n` regression models | `claim_13_3_exponential` |
| p. 196, footnote 103 | Problems of complexity | Not formalised: the draft gives no statement about computation |

## Section 18.1, Convex games (pp. 225-226)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 225 | Convexity of `v`; also 2-monotonicity, supermodularity | `IsConvexGame` of the Topkis project, `isConvexGame_iff` |
| p. 225 | Uncertainty aversion of a Choquet preference is convexity of `v` | `claim_18_1_aversion_iff_convex` |
| p. 225 | Convexity is equivalent to increasing marginal contributions | `claim_18_1_marginal` |
| p. 225 | The core as a set of probability measures | `priorCore`, `priorCore_eq_core` |
| p. 225 | Shapley: a convex game has a nonempty core | `claim_18_1_shapley` |
| p. 226 | Schmeidler: `v` is convex iff the core is nonempty and the Choquet integral is the minimum over the core | `claim_18_1_schmeidler`, `claim_18_1_schmeidler_game` |

## Section 18.2, A cognitive interpretation of CEU (pp. 226-228)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 226 | For convex `v` Choquet expected utility is the worst case over the core | `claim_18_2_cognitive` |
| p. 227, (25) | `J(f)`, the minimal expected utility over `C`; it is attained | `maxminValue`, `minExp`, `claim_18_2_min_attained` |
| p. 227, footnote 123 | Infimum for a set that is not closed | `footnote_123` |
| p. 227 | `C` and its convex hull give the same values | `claim_18_2_convex_hull`, `claim_18_2_convex_hull_closed` |
| p. 227 | A game on three states has six free numbers | `claim_18_2_six_numbers` |
| p. 227 | A convex set of probabilities has infinitely many degrees of freedom | `disc_not_finitelyDescribed`, `priorCore_finitelyDescribed`: discs need infinitely many inequalities, cores finitely many |
| p. 227 | `C₁` is not a core | `claim_18_2_C1` |
| p. 227 | `p({1} given {1, 2}) ≥ 1/3` is `2 p₁ ≥ p₂` | `claim_18_2_conditional` |
| p. 228 | `C₂` is not described by finitely many inequalities and is not a core | `claim_18_2_C2`, `claim_18_2_C2_not_closed` |
| p. 228 | The same for `C₃` | False as printed, the set is empty: `claim_18_2_C3_printed_false`; corrected in `claim_18_2_C3` |
| pp. 227-228 | Maxmin preferences that are not Choquet preferences | `claim_18_2_maxmin_not_choquet` |
| p. 228 | For `v` that is not convex the Choquet integral is not `J` for any `C` | `claim_18_2_nonconvex`, `claim_18_2_both`, `claim_18_2_nonconvex_core` |
| p. 228 | `v` may have an empty core | `claim_18_2_empty_core` |
| p. 228 | Maxmin does not generalize Choquet expected utility | `claim_18_2_choquet_not_maxmin` |
| p. 228 | Concave `v` reflect uncertainty liking | `claim_18_2_concave`, `claim_18_2_uncertainty_liking` |

## Section 18.3, Axioms and result (pp. 228-229)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 229 | C-Independence, a weak version of Independence | `CIndependence`, `claim_18_3_independence_cIndependence` |
| p. 229 | Uncertainty Aversion, a weak version of Independence | `UncertaintyAversion`, `claim_18_3_independence_aversion`, `claim_18_3_anscombeAumann` |
| p. 228 | C-Independence is weaker than the independence axiom of Theorem 8 | `claim_18_3_schmeidler_cIndependence` |
| p. 229, footnote 124 | `α = 1/2` is enough | `footnote_124` |
| p. 229, Theorem 9 | Gilboa and Schmeidler: representation | `theorem_9`, `theorem_9_outcomes`, `theorem_9_instance` |
| p. 229, Theorem 9 | Uniqueness of `C` and `u` | `theorem_9_unique` |

## Section 18.4, Interpretation of MMEU (pp. 230-231)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 230, footnote 125 | Behavioural and cognitive reading of the set `C` | Not formalised: discussion |
| p. 231 | With all probabilities a bet on red is equivalent to nothing for sure | `claim_18_4_all_priors` |
| p. 231 | With `[.4, .6]` the axioms hold and the bets have a positive value | `claim_18_4_smaller_set`, `claim_18_4_core` |
| p. 231 | Every set is observationally equivalent to its convex hull | `claim_18_2_convex_hull`, `claim_18_4_same_hull` |
| p. 231, footnote 126 | CEU and MMEU as modelling tools | Not formalised: discussion |

## Section 18.5, Generalizations and variations (pp. 231-232)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 231-232 | Gajdos, Hayashi, Tallon and Vergnaud | Not formalised: cited without a statement |
| p. 232 | Without a non-linearity a prior over priors is a Bayesian model | `claim_18_5_second_order` |
| p. 232 | Klibanoff, Marinacci and Mukerji; Seo | Not formalised: cited without a statement of axioms |
| p. 232 | Epstein and Schneider; Ghirardato and Marinacci; Ghirardato, Maccheroni and Marinacci | Not formalised: cited without a statement |
| p. 232 | Maxmin is the case of a cost function with values `0` and `∞` | `claim_18_5_cost` |
| p. 232 | The cost function is concave | False as printed: `claim_18_5_concave_printed_false`; corrected in `claim_18_5_cost_convex` |
| p. 232 | The axioms of Maccheroni, Marinacci and Rustichini and the dynamic version | Not formalised: cited without a statement |

## Section 18.6, Bewley's alternative approach (pp. 232-233)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 232 | Bewley's rule for strict preference: the axioms characterize it | `IsBewleyRep`, `StrictObjectiveAxioms`, `claim_18_6_bewley_strict`, `claim_18_6_strict_instance` |
| p. 232 | Uniqueness of `C` and `u` (not printed) | `claim_18_6_strict_unique`, `claim_18_6_unique` |
| p. 232 | It is a partial order, incomplete if `C` is not a singleton | `IsBewleyRep.axioms`, `claim_18_6_complete_iff` |
| p. 233 | Choice by a status quo | Not formalised: footnote 128 says that there is no theory of the status quo |
| p. 233, footnotes 127-128 | History; Aumann and Kannai | Not formalised: cited without a statement |

## Section 18.7, Combining objective and subjective rationality (pp. 233-236)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 233 | Reading of `f ≽* g` | Not formalised: prose, with the acts in the wrong order (see the corrections) |
| p. 234 | Choices among unranked acts may be cyclic | `claim_18_7_cycle`, `claim_18_7_cycle_instance` |
| pp. 234-235 | `≽*` satisfies Independence, `≽` need not | `claim_18_7_independence` |
| p. 235, (26), footnote 130 | The unanimity representation of a weak preference | `IsUnanimityRep`, `ObjectiveAxioms`, `claim_18_6_bewley`, `claim_18_6_instance` |
| pp. 235-236 | The two representations | `claim_18_7_representation` |
| p. 236 | Consistency is equivalent to `C_sub ⊆ C_obj` | `claim_18_7_consistency`, `claim_18_7_consistency_general` |
| p. 236 | Caution is equivalent to `C_obj ⊆ C_sub` | `claim_18_7_caution`, `claim_18_7_caution_general` |
| p. 236 | Together they give a single set of probabilities | `claim_18_7_both`, `claim_18_7_single_set` |
| p. 236 | `C_sub` may be a proper subset of `C_obj` | `claim_18_7_proper_subset` |
| p. 236, footnote 131 | Nehring | Not formalised: cited without a statement |

## Section 18.8, Applications (pp. 236-238)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 236 | Dow and Werlang: a range of prices without trade | `claim_18_8_no_trade`, `claim_18_8_single_prior` |
| pp. 236-237 | The example with `p ∈ [.4, .6]`: `X` and `-X` are worth `-.2` | `claim_18_8_example` |
| p. 237 | More uncertainty, less trade | `claim_18_8_more_uncertainty` |
| p. 237, footnote 132 | An uncertain initial position | `footnote_132` |
| pp. 237-238 | Epstein and Miao; Nishimura and Ozaki; Hansen and Sargent; Hansen, Sargent and Tallarini; Epstein and Wang; Mukerji | Not formalised: described in words, without a model |
| p. 238 | Akerlof; Milgrom and Stokey; when to use the model | Not formalised: discussion |
| pp. 239-240 | Introduction of Part IV | Not formalised: discussion |
