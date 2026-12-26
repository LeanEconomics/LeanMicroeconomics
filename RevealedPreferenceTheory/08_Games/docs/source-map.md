# Source map: Games, bargaining and matching (Chapter 10 and Section 12.2)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Chapter 10 and Section 12.2 (pp. 143-157, 182-185). Lean names are relative to `CE.Games`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 10.1 Nash equilibrium (pp. 143-144)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 143 | Game forms: products of nonempty strategy sets; strategy profiles; unilateral deviations | `IsGameForm`, `isGameForm_pi`, `Deviates`, `isGameForm_of_deviates` |
| p. 143 | Joint choice functions are choice functions of Chapter 2 with nonempty values, on families of game forms | `IsJoint` (budgets of a `ChoiceFunction` of project 02) |
| p. 143 | `c(S)` need not have a product structure | `claim_10_1_choice_not_product` |
| p. 143 | Nash equilibrium | `IsNash`, `isNash_iff_update` |
| pp. 143-144 | Strong Nash rationalization | `StronglyNash` |
| p. 144 | Weak Nash rationalization; it is implied by the strong one | `WeaklyNash`, `StronglyNash.weakly` |
| p. 144 | Weak rationalizability by weak orders has no empirical content | `claim_10_1_weak_no_content` |

## 10.1.1 Choice from all game forms (pp. 144-146)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 144 | Choice is observed from all game forms | `ObservesAllForms` |
| p. 144 | The game forms are a lattice under inclusion, with the intersection as meet | false as printed: `claim_10_1_lattice_printed_false`; true for forms that intersect: `claim_10_1_meet` |
| p. 144 | The join is the product of the unions | `claim_10_1_join` |
| p. 144 | Persistence under expansion; it is necessary | `PersistentExpansion`, `claim_10_1_expansion_necessary` |
| p. 144 | Lines (misprint `S_i` for `S_j`); a line is a single-agent decision problem | `IsLine`, `claim_10_1_isLine_iff`, `claim_10_1_one_player` |
| p. 144 | Persistence under contraction; the first property is condition alpha | `PersistentContraction`, `LineContraction`, `ChoiceFunction.ConditionAlpha` of project 02 |
| Theorem 10.1, p. 145 | Strongly Nash rationalizable iff persistent under expansion and contraction | `theorem_10_1`, `claim_10_1_contraction_necessary`, `theorem_10_1_instance` |
| Theorem 10.1, proof | The revealed relation of pairs is transitive; inductive use of persistence under expansion | `pair_eq_pi`, `claim_10_1_pair_transitive`, `mem_choice_of_pairs`, `nCongruent_of_persistent` |
| Theorem 10.1, addition | None of the three properties follows from the other two | `claim_10_1_pareto_not_nash` (expansion), `claim_10_1_alpha_independent`, `claim_10_1_line_contraction_independent` |
| Theorem 10.2, p. 145 | Weakly Nash rationalizable by strict preferences iff each chosen profile is the only choice from pairs (no proof in the book) | `theorem_10_2`, `theorem_10_2_instance` |
| p. 145 | Pareto rationalizable, team rationalizable | `ParetoDominates`, `ParetoRationalizes`, `ParetoRationalizable`, `TeamRationalizable` |
| Theorem 10.3, p. 145 | Single-valued choice: Pareto rationalizable iff team rationalizable | `theorem_10_3` |
| Theorem 10.3, proof | Team implies Pareto, also for multi-valued choice; the relation `≽*` is complete and quasitransitive | `claim_10_1_team_pareto`, `claim_10_1_pareto_relation` |
| p. 146 | Theorem 10.3 does not rely on the product structure | `theorem_10_3_general` |
| Theorem 10.3, addition | Single-valued choice cannot be dropped | `theorem_10_3_single_valued_needed` |
| Theorem 10.4, p. 146 | Two players, single-valued choice: Nash rationalizable implies Pareto rationalizable (no proof in the book) | `theorem_10_4`, `theorem_10_4_team`; tools `grid_exists_preference`, `twoPlayer_preference`; instance `theorem_10_6_instance` |
| Theorem 10.4, addition | It fails for three players and for multi-valued choice | `theorem_10_4_three_players_false`, `theorem_10_4_single_valued_needed` |
| p. 146 | The implications of Nash rationalizability are stronger than those of Pareto rationalizability | `claim_10_1_pareto_not_nash` |
| Addition | Team rationalizable choice is persistent under contraction | `claim_10_1_team_contraction` |

## 10.1.2 Choice from a subset of game forms (pp. 146-147)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 146 | Line-closed domains; the set of all game forms is one | `LineClosed`, `lineThrough`, `lineThrough_eq_pi`, `ObservesAllForms.lineClosed` |
| p. 146 | Revealed relation of player `i`; N-congruence | `NashRevealed`, `NCongruent` |
| Theorem 10.5, p. 146 | Line-closed domain: strongly Nash rationalizable by preferences iff N-congruent | `theorem_10_5`, `theorem_10_1_instance` |
| Theorem 10.5, proof | The transitive closure is contained in every rationalizing preference | `StronglyNash.of_transGen` |
| Theorem 10.5, proof | The order pair with the strict relation of all game forms is acyclic | false as printed: `NashStrictlyRevealed`, `theorem_10_5_printed_pair_not_acyclic`; corrected with lines: `LineStrictlyRevealed`, `nCongruent_acyclic` |
| Theorem 10.5, addition | The domain condition cannot be dropped | `theorem_10_5_line_closed_needed` |

## 10.1.3 Zero-sum games (p. 147)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 147 | Zero-sum rationalization; interchangeable choice functions | `zeroSum`, `Interchangeable` |
| Footnote 3, p. 147 | Players who care about payoff differences play a zero-sum game | `claim_10_1_footnote_3` |
| Theorem 10.6, p. 147 | Rationalizable by a zero-sum game iff persistent under expansion and contraction and interchangeable (no proof in the book) | `theorem_10_6`, `theorem_10_6_instance`; tools `grid_exists_preference`, `twoPlayer_preference` |
| pp. 147, 156 | Equilibria of zero-sum games are interchangeable | `claim_10_1_zeroSum_interchangeable` |
| pp. 147, 156 | Interchangeability is an additional restriction | `theorem_10_6_interchangeable_needed` |

## 10.2 Bayesian Nash equilibrium (pp. 147-149)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 148 | Bayesian environments; strong rationalization (10.1) | `OtherTypes`, `joinType`, `BayesianEnv`, `interim`, `Matters`, `StronglyRationalizesMechanism` |
| pp. 147-148 | Strong rationalization makes truth-telling an equilibrium, and every other best report has the same outcomes | `IsBayesNash`, `claim_10_2_truthful` |
| p. 148 | Question: can the mechanism be the unique equilibrium? | not in general, for strategies: `claim_10_2_not_unique` |
| Theorem 10.7, p. 148 | Every direct mechanism is strongly rationalized by a Bayesian environment | `theorem_10_7`, `uniformEnv`, `uniformEnv_strong` |
| p. 148 | No common prior is assumed: one can nevertheless have it, with full support and identical utilities | `theorem_10_7_common_prior` |
| Theorem 10.7, addition | Type spaces must be nonempty | `theorem_10_7_empty_types` |
| (10.2), p. 148 | Equivalent form of (10.1) | `reportCoef`, `claim_10_2_display_10_2` |
| (10.3), p. 148 | For a given type, (10.2) is solvable iff (10.3) is | `claim_10_2_display_10_3` |
| (10.4), p. 149 | The certificate of the theorem of the alternative does not exist | `claim_10_2_display_10_4` |

## 10.5 Chapter references: Nash and Bayesian Nash equilibrium (pp. 156-157)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 156 | Persistence under expansion is related to condition gamma: with one player it is that condition | `claim_10_5_gamma` |
| p. 156 | Persistence under contraction is related to conditions alpha and beta | first part: condition alpha itself, see p. 144; second part not formalised: no precise statement |
| p. 156 | A choice function defined on one budget is always rationalizable | `claim_10_5_one_budget` |
| p. 156 | Extensive-form games, unobserved games (Ray-Zhou, Xu-Zhou, Bossert-Sprumont, Rehbeck, Xiong) | not formalised: survey, no precise statement |
| p. 156 | A version of Theorem 10.5 without line-closed domains (Galambos) | not formalised: no statement in the book |
| p. 156 | Ledyard's conditions when the ordinal structure of `u_i` is known | not formalised: no precise statement in the book |
| pp. 156-157 | Several observations of Bayesian games | not formalised: suggestion for research |

## 10.3 Bargaining theory (pp. 149-153)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 150 | the set `B(m, d)` of divisions of at most `m` | `divisionSet` |
| p. 150 | the disagreement outcome can be taken to be zero for all agents | `claim_10_3_normalization` |
| p. 150 | admissible utilities: strictly increasing, smooth, strictly concave, `u(0) = 0`, `u'(0) = ∞` | `IsBargainingUtility`, `isBargainingUtility_sqrt` |
| p. 150 | `g : [0, ∞) → ℝ ∪ {-∞}` strictly increasing, concave, smooth | `IsBargainingTransform`, `SmoothTransform`, `isBargainingTransform_coe`, `smoothTransform_coe`, `isBargainingTransform_log`, `smoothTransform_log` |
| p. 150 | `g`-rationalizable data | `GRationalizable` |
| p. 150 | utilitarian theory, the case `g(z) = z` | `UtilitarianRationalizable`, `claim_10_3_utilitarian_rationalizable_iff` |
| p. 150 | Nash bargaining, the case `g = log`, with `log 0 = -∞` | `NashRationalizable`, `logTransform`, `claim_10_3_nash_is_log`, `claim_10_3_nash_rationalizable_iff` |
| pp. 150-151 | maxmin (egalitarian) rationalizable data | `MaxminRationalizable` |
| p. 151 | comonotonic data | `Comonotonic`, `theorem_10_8_instance`, `claim_10_3_testable` |
| Theorem 10.8, p. 151 | comonotonic iff `g`-rationalizable iff maxmin rationalizable | `theorem_10_8` |
| Theorem 10.8, p. 151 | the theorem needs a smooth `g` | `theorem_10_8_smoothness_needed` |
| p. 151, proof | rationalizable data are comonotonic, "from the first-order conditions" | `GRationalizable.comonotonic`, `MaxminRationalizable.comonotonic`, `shares_pos`, `foc_eq` |
| p. 151, proof | maxmin divisions give all agents the same utility | `claim_10_3_maxmin_equal` |
| p. 151, proof | one profile of utilities maximizes every increasing, symmetric, quasiconcave aggregator `ϕ` | `theorem_10_8_common_utilities` |
| p. 151, proof | the special case `ϕ(z) = ∑ g(z i)`; the minimum | `IsBargainingTransform.sum_lt`, `IsBargainingTransform.sum_quasiconcave`, `min_aggregator` |
| pp. 151-152, proof | averaging over permutations of the agents | `claim_10_3_aggregator` |
| pp. 152-153, proof | construction of the marginal utilities, steps I-VI | `exists_marginal_step`, `exists_marginals`, `isBargainingUtility_constructed`, `exists_common_utilities` |
| p. 151 | the same utilities work for every `g` and for the maxmin model | `claim_10_3_same_utilities` |
| p. 149 | all the theories are observationally equivalent | `claim_10_3_observational_equivalence` |
| p. 149 | the unobservables can be chosen to work for all rationalizations at once | `claim_10_3_one_profile` |

## 10.4 Stable matching theory (pp. 153-156)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 154 | aggregate matchings, preference profiles | `IsAggregateMatching`, `isAggregateMatching_self`, `IsMatchingProfile` |
| p. 154 | blocking pairs, stability, stable-rationalizable matchings | `BlockingPair`, `IsStableMatching`, `StableRationalizable` |
| p. 154 | the graph associated with a matching | `MatchVertex`, `matchGraph`, `matchGraph_adj_iff` |
| p. 154 | paths, minimal paths, cycles, connected cycles | `IsGraphPath`, `MinimalPath`, `IsClosedPath`, `CyclesConnected`, `reachable_iff_path` |
| p. 154 | minimal cycle, as printed: only `⟨a, b, a⟩` qualifies, or no cycle at all | `PrintedMinimalCycle`, `PrintedMinimalCycleUnoriented`, `claim_10_4_printed_minimal_cycle`, `claim_10_4_printed_minimal_cycle_of_adj`, `claim_10_4_printed_minimal_cycle_unoriented` |
| p. 154 | minimal cycle, repaired; equivalently a chordless cycle of length at least four | `MinimalCycle`, `minimalCycle_iff_chordless` |
| p. 155 | distinct cycles: not equal up to rotation and reversal | `SameCycle`, `sameCycle_iff_range` |
| Theorem 10.9, p. 155 | stable-rationalizable iff no two connected distinct minimal cycles | `HasTwoConnectedCycles`, `theorem_10_9` |
| Theorem 10.9, p. 155 | false with the printed definition of a minimal cycle, in both readings | `theorem_10_9_printed_false`, `theorem_10_9_printed_false_unoriented` |
| Theorem 10.9, proof | rationalizable iff every nonzero entry can be assigned to its row or its column, none used twice | `IsOrientation`, `stableRationalizable_iff_orientation` |
| Theorem 10.9, proof | necessity; sufficiency by Hall's theorem | `IsOrientation.range_eq`, `hasTwoConnectedCycles_of_card`, `exists_minimalCycle_of_card`, `exists_minimalCycle_of_walk` |
| p. 155 | the example has more than one minimal cycle, and they are connected | `exampleMatching`, `claim_10_4_example_two_cycles`, `claim_10_4_example_not_rationalizable` |
| p. 155 | the cycle drawn for the example | `exampleCycle`, `claim_10_4_example_cycle` |
| p. 155 | first step of the example: the vertical edge must point down | `claim_10_4_example_step` |
| pp. 155-156 | the edge that leaves the cycle of the example cannot be oriented to the left | `claim_10_4_example_leaving` |
| p. 155 | of two edges at a right angle one points away from the other | `PointsTo`, `claim_10_4_right_angle` |
| p. 155 | a cycle must be oriented as a flow | `claim_10_4_flow`, `claim_10_4_flow_ends` |
| pp. 155-156 | an edge that leaves a cycle points away from it: false for some starting points, true for a suitable one | `claim_10_4_leaving_printed_false`, `claim_10_4_leaving_edge` |
| p. 156 | a path that leaves a cycle keeps pointing away | `claim_10_4_path_points_away`, `flowReached_closed` |
| p. 156 | two cycles cannot be connected | `IsOrientation.range_eq`, `theorem_10_9` |

## 10.5 Chapter references, Sections 10.3 and 10.4 (p. 157)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 157 | with unobservable disagreement points the bargaining theories are not testable | `claim_10_5_unobserved_disagreement`, `claim_10_5_unobserved_disagreement_nash` |
| p. 157 | results for observable, varying disagreement points | see Proposition 12.2 below |
| p. 157 | continuous version (Chiappori, Donni and Komunjer) | not formalised: no statement in the book |
| p. 157 | rationalizable with transfers iff rationalizable as stable and optimal for one side | `TransferRationalizable`, `MenOptimalRationalizable`, `WomenOptimalRationalizable`, `claim_10_5_transfers`, `claim_10_5_transfers_instance` |
| p. 157 | these notions are strictly stronger than stable-rationalizability | `claim_10_5_transfers_strict` |
| p. 157 | several observed matchings, without and with transfers (Echenique; Chambers and Echenique) | not formalised: no statement in the book |

## 12.2 Polynomial inequalities and Nash bargaining (pp. 180-183), with the references (pp. 184-185)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 180-181 | ideal, cone and multiplicative monoid generated by polynomials | not formalised: used only for the Positivstellensatz |
| Theorem 12.1, p. 181 | Positivstellensatz | not formalised: out of scope |
| p. 181 | algorithm claim: the search for certificates `f + g + h = 0` of bounded degree is a semidefinite program, "and thus there are efficient algorithms" | not formalised: algorithm and complexity claim |
| p. 182 | datasets with varying disagreement points; Nash bargaining rationalizable | `MaximizesNashProduct`, `NashBargainingRationalizable`, `kink_rationalizable` |
| p. 182 | "monotonic" utilities must be strictly increasing | `WeaklyNashBargainingRationalizable`, `claim_12_2_weakly_monotonic_trivial`, `claim_12_2_weakly_monotonic_printed_false`, `claim_12_2_not_rationalizable` |
| Proposition 12.2, p. 182 | rationalizable iff a polynomial system has a solution, corrected | `BargainingSystem`, `proposition_12_2` |
| Proposition 12.2, p. 182 | false as printed | `PrintedBargainingSystem`, `proposition_12_2_printed_false` |
| Proposition 12.2, p. 182 | false with only the misprinted inequality corrected | `ValueBargainingSystem`, `proposition_12_2_printed_false_values`, `ValueBargainingSystem.bargainingSystem` |
| p. 182, proof | a division maximizes the Nash product iff supergradients are proportional to the gains | `IsHalfLineSupergradient`, `claim_12_2_first_order` |
| p. 182, proof | "`f` is strictly convex": false, it is strictly quasiconcave | `claim_12_2_product_not_convex`, `claim_12_2_product_strictQuasiconcave` |
| p. 182, proof | the set of utility gains is convex: false with "sum equal to `M`", true with "at most `M`" | `claim_12_2_gains_not_convex`, `claim_12_2_gains_convex` |
| p. 183, proof | the maximizer is unique | `nashProduct_lt`, `claim_12_2_unique_maximizer` |
| p. 183, proof | the Nash product and the weighted sum of utilities have the same maximizers | `claim_12_2_weighted_sum` |
| p. 183, proof | the utilities constructed from a solution | `exists_envelope`, `BargainingSystem.exists_pos`, `claim_12_2_marginal_can_be_negative` |
| p. 183 | the system consists of polynomials in four times agents times observations variables | not formalised: a count of the printed variables; in the corrected system the numbers belong to observations as well |
| p. 183 | a test for Nash bargaining from the Positivstellensatz | not formalised: the Positivstellensatz is out of scope |
| p. 184 | algorithm claim: the approach of searching among polynomials of bounded degree reduces to semidefinite programming (Parrilo) | not formalised: algorithm claim |
| p. 185 | algorithm claim: integer programming gives a test for Nash bargaining (Cherchye, Demuynck and De Rock) | not formalised: algorithm claim, no statement in the book |
| p. 185 | similar results of Carvajal and González | not formalised: bibliographical |
