# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 11, "Noncooperative Game Theory: A
User's Manual", pp. 423-459, with the chapter's Answers and Hints (pp. 453-457) and Review
Exercise 39 (pp. 470-471), the only Review Exercise whose first tag is `[11]` (Exercise 38,
tagged `[9, 11]`, belongs to Chapter 9). Printed pages; Lean names relative to
`TIO.GameTheoryManual`. The general game theory the chapter restates is taken from the MWG
formalisation (Chapters 7-9, 12 and 13) through bridge theorems: Tirole's definitions of Nash,
subgame-perfect, Bayesian, perfect Bayesian, trembling-hand perfect and sequential equilibrium
and of equilibrium dominance are shown equivalent to MWG's, and the existence theorems he cites
(Nash, Debreu, Kuhn, Bayesian, perfect and sequential equilibrium, the folk theorem) are MWG's
theorems restated in his form. Tirole's own material is formalised in full: Games 1-6 and the
figures' payoff tables, differentiated Bertrand and Stackelberg prices, Rubinstein bargaining
with the Shaked-Sutton argument (11.24)-(11.29), the repeated prisoner's dilemma, Bayesian
Cournot, first-price auctions, purification, the reputation game (11.3)-(11.4), the chain store,
sequential bargaining (11.5)-(11.6), warranties (11.7)-(11.10), signal jamming (11.11)-(11.14),
trembles (11.15), the refinements (11.16)-(11.17) and the Spence and Gal-Or examples
(11.18)-(11.23), with every in-text exercise (11.1-11.14) and footnote 39's exercise. Page images
were read for every page of the chapter. Items marked verbal are listed only (verbal, graphical,
bibliographic or cited); OPEN items state what is missing; departures and book errors are in
[corrections](corrections.md).

## Chapter introduction (p. 423)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 423, intro | Game theory as an IO tool; four tools (Nash equilibrium and its extensions to dynamic / incomplete-information games); informal treatment borrowing from Fudenberg-Tirole 1986c and Tirole 1983 | verbal |
| p. 423, fn 1 | Formal treatments: Friedman, Luce-Raiffa, Moulin, Kohlberg-Mertens, Kreps-Wilson, Myerson | verbal (citation only) |

## §11.1 Games and Strategies (pp. 423-425)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 423-424, §11.1 | Extensive form: order of play, information, choices, payoffs, moves of nature; the tree | MWG `ExtensiveForm` (Section 7.C), used for `game1Tree`, `game2Tree`, `game3Tree` |
| p. 423, fn 2 | Kreps-Wilson 1982, Luce-Raiffa 1957 for formal definitions | verbal (citation only) |
| p. 424, Figure 11.1 | Game 1: player 1 chooses L/R, player 2 observes and chooses ℓ/r; payoffs (2,0), (2,−1), (1,0), (3,1) | `g1Out`, `game1Tree` |
| p. 424, Figure 11.2 | Game 2: same payoffs, player 2's two nodes in one information set | `game2Tree` |
| p. 424, §11.1 | Information sets: oval in Game 2; each node a separate information set in Game 1 (Game 1 perfect information, Game 2 not; both perfect recall) | `claim_11_1_information_sets` |
| p. 424, §11.1 | In an information set the player has the same actions at every node | `claim_11_1_same_actions` (MWG `avail_spec`) |
| p. 424, §11.1 | Static (Game 2) vs dynamic (Game 1) games; need not be separated formally | verbal |
| p. 424, fn 3 | Game 2 equally represented with player 2 first and player 1's information set containing two nodes (same normal form) | `footnote_11_3` |
| p. 424, §11.1 | Common knowledge of the tree | verbal |
| p. 424, fn 4 | Common knowledge: Aumann 1974, 1976, Milgrom 1981a | verbal (citation only) |
| p. 424, fn 5 | Moves of nature are incorporated in the tree (§§11.4-11.5) | verbal |
| p. 424, §11.1 | Pure strategies; mixed strategy of player 1: L with probability x ∈ [0,1]; pure = x ∈ {0,1} | `claim_11_1_mixed` (MWG Definition 7.E.1 `IsMixedStrategy`, `pureMixed`) |
| p. 424, fn 6 | Behavioural strategies; Kuhn (1953): equivalent to mixed strategies under perfect recall; Games 1-3 have perfect recall | `footnote_11_6` (MWG `kuhn_theorem`), `footnote_11_6_games`, `game3Tree_perfectRecall` |
| pp. 424-425, §11.1 | Normal form: pure strategies at each information set + payoffs; Game 1: player 1 has 2, player 2 has 4 (a₂¹…a₂⁴); Game 2: 2 and 2 | `claim_11_1_strategy_counts`, `g1React` (MWG `card_pureStrategy`) |
| p. 425, §11.1 | Game 2's strategies ℓ, r correspond to a₂¹, a₂² of Game 1 | `claim_11_1_game2_strategies` |
| p. 425, §11.1 | Π¹(a₁¹, a₂³) = 2 in Game 1 | `claim_11_1_a` |
| p. 425, Figure 11.3 | Normal forms of Games 1 and 2 (matrices) | `figure_11_3_game1`, `figure_11_3_game2`, `game1`, `game2` |
| p. 425, Figure 11.3 | The matrices are the normal forms (MWG Section 7.D) of the trees | `claim_11_1_b_game1`, `claim_11_1_b_game2` (via `game1Tree_payoff`, MWG `toNormalForm_payoff_of_reach`) |
| p. 425, §11.1 | Normal-form game: sets A_i, payoffs Π^i; mixed strategies = distributions over A_i, expected payoffs | MWG `NormalForm` (Definition 7.D.2), `NormalForm.mixedPayoff`; `IsTMixedNash` |
| p. 425, Figure 11.4 | Game 3: player 1 chooses L, M, R; player 2 sees L but not M vs R; payoffs (3,2), (2,1), (1,2), (1,4), (2,1), (2,4) | `g3Out`, `game3Tree` |
| p. 425, Exercise 11.1 (i) | Player 2's information sets ({after L}, {after M, after R}); player 1's ({root}) | `exercise_11_1_i` |
| p. 425, Exercise 11.1 (ii) | Game 3 in normal form (3×4 matrix) | `exercise_11_1_ii`, `exercise_11_1_ii_bridge`, `game3` |
| p. 453, Answer 11.1 | (i) three information sets; (ii) straightforward | `exercise_11_1_i` (1 + 2 information sets), `exercise_11_1_ii` |

## §11.2 Nash Equilibrium (pp. 425-428)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 425, §11.2 | Dominated action: always a lower payoff than another whatever the others do | `IsTDominated`, `isTDominated_iff` (MWG Definition 8.B.2) |
| p. 425, §11.2 | Game 1: a₂¹, a₂², a₂⁴ (weakly) dominated by a₂³ (a₂⁴ strictly, a₂¹ and a₂² only weakly) | `claim_11_2_a` (MWG Definitions 8.B.2-8.B.3) |
| pp. 425-426, §11.2 | Player 2 plays a₂³, player 1 plays Right: outcome {a₁², a₂³} | `claim_11_2_b` (MWG `WDStep2`, `WDTerminal2`) |
| p. 426, §11.2 | Left not a priori dominated, but dominated after eliminating player 2's dominated strategies | `claim_11_2_c` |
| p. 426, §11.2 | Successive elimination of dominated strategies (procedure) | MWG `WDStep2` / `SDStep` (definitions); instance `claim_11_2_b` |
| p. 426, Figure 11.5 | Prisoner's dilemma payoffs | `tpdU₁`, `tpdU₂` |
| p. 426, §11.2 | F dominant for both; {F,F} the only plausible outcome; Pareto-inefficient | `claim_11_2_d` |
| p. 426, §11.2 | Story of the prisoner's dilemma; questioning the description of the game | verbal |
| p. 426, fn 7 | IO reading: C = high price, F = low price | verbal |
| p. 426, Exercise 11.2 (i) | Bidding one's valuation is a dominant strategy in the second-bid auction | `exercise_11_2_i`, `exercise_11_2_i_weaklyDominant` (MWG Definition 8.B.3; any tie-breaking rule, `exists_highestBidderRule`) |
| p. 426, Exercise 11.2 (ii) | Bidder n wins, surplus v_n − v_{n−1} | `exercise_11_2_ii` |
| p. 426, Exercise 11.2 (iii) | Unaffected if each bidder knows only his own valuation | `exercise_11_2_iii` |
| p. 453, Answer 11.2 | Case analysis b_i vs b = max_{j≠i} b_j; reasoning independent of b | `spaPayoff_le`, `spaPayoff_truthful`, `exercise_11_2_i`, `exercise_11_2_iii` |
| pp. 426-427, Exercise 11.3 (i) | Socially optimal decision maximises ∑ g_i(a, θ_i) − C(a) (Samuelson rule) | `exercise_11_3_i` |
| p. 427, Exercise 11.3 (ii) | Groves transfers: truth-telling is a dominant strategy; the planner implements the first-best | `exercise_11_3_ii`, `exercise_11_3_ii_firstBest` (with `exists_isOptimalRule`) |
| pp. 453-454, Answer 11.3 | Welfare = −C(a) + ∑ g_i + constant; a*(θ_i, θ̃_{−i}) optimal for (θ_i, θ̃_{−i}) | `exercise_11_3_i`, `grovesUtility_eq`, `exercise_11_3_ii` |
| p. 454, Answer 11.3 | Budget ∑ t_i − C(a) not balanced in general | `exercise_11_3_budget_not_balanced` |
| p. 454, Answer 11.3 | Green-Laffont 1977: no dominant-strategy mechanism implements the first best with a balanced budget, in general | `answer_11_3_green_laffont` (MWG Proposition 23.C.6: at least two consumers and two decisions, every valuation function a ↦ g_i(a, θ_i) possible; fails for every such environment), `answer_11_3_green_laffont_groves` (Tirole's Groves transfers, any K_i), `answer_11_3_rich_instance`; differentiable case `answer_11_3_green_laffont_differentiable` (MWG p. 882, two consumers, `SmoothPublicGood`); encoding `tioValuation`, `tioNetTransfer`, `qlU_tio`, `efficientProject_tio_iff`, `budgetBalanced_tio_iff`, `strategyProof_tio_iff`, `tio_grovesTransfer_eq` |
| p. 454, Answer 11.3 | First best + balanced budget in Bayesian equilibrium (Arrow 1979, d'Aspremont-Gérard-Varet 1979) | `answer_11_3_agv` (MWG `agv_exPostEfficient_bic`: independent types, at least two consumers; first best ex post, ∑ t_i = T − C(a*) for every T, Bayesian IC; mechanism `tioAGVTransfer`), `answer_11_3_agv_finite` (finite types, no integrability hypotheses, MWG `agv_finite`), `answer_11_3_agv_instance` (two consumers, binary project) |
| p. 427, §11.2 | Game 2: none of the four strategies is dominated | `claim_11_2_e` |
| p. 427, §11.2 | Bertrand / Cournot: many undominated strategies | verbal |
| p. 427, Figure 11.6 | Matching pennies and battle of the sexes payoffs | `tmpU₁`, `tmpU₂`, `bosU₁`, `bosU₂` |
| p. 427, Definition | Pure-strategy Nash equilibrium; extension to mixed strategies | `IsTNash`, `isTNash_iff` (MWG Definition 8.D.1); `IsTMixedNash`, `isTMixedNash_iff` (MWG Definition 8.D.2) |
| p. 427, §11.2 | Matching pennies: no pure-strategy equilibrium | `claim_11_2_f_no_pure` |
| p. 427, §11.2 | Matching pennies: ½-½ is a mixed equilibrium (H and T both yield 0) | `claim_11_2_f`; uniqueness `claim_11_2_f_unique` |
| p. 427, §11.2 | Pure equilibria need not exist; mixed equilibria always do (supplementary section) | `claim_11_2_f_no_pure`, `claim_11_2_g` (MWG `proposition_8_D_2`, finite games) |
| p. 427, §11.2 | Battle of the sexes: {M,M}, {P,P} pure equilibria; mixed equilibrium M w.p. 2/3, P w.p. 2/3 | `claim_11_2_h`; all equilibria `claim_11_2_h_all` |
| p. 427, §11.2 | No equilibrium superior to the others for both players | `claim_11_2_h_no_superior` |
| pp. 427-428, §11.2 | Focal equilibria, history; personal judgment | verbal |
| p. 428, fn 8 | Schelling 1960 focal equilibria | verbal (citation only) |
| p. 428, §11.2 | Continuous actions: FOCs Π^i_i = 0 and SOC Π^i_ii ≤ 0 yield the pure-strategy equilibria | `claim_11_2_i` (precise: own-concave payoffs; MWG Definition 8.D.1); printed version false: `claim_11_2_i_counterexample` |
| p. 428, §11.2 | Differentiated Bertrand model q_i = 1 − b p_i + d p_j, 0 ≤ d ≤ b, Π^i = (p_i − c)(1 − b p_i + d p_j) | `dbProfit`, `dbGame` |
| p. 428, §11.2 | Π^i concave in p_i | `claim_11_2_j` |
| p. 428, §11.2 | FOCs 1 + d p_j + bc − 2b p_i = 0 | `claim_11_2_k` |
| p. 428, §11.2 | Unique symmetric equilibrium p₁* = p₂* = (1 + bc)/(2b − d) | `claim_11_2_l`; `b > 0` needed: `claim_11_2_l_b_zero` |
| p. 428, §11.2 | Game 2 has two pure equilibria {a₁¹,a₂¹}, {a₁²,a₂²}; Game 1 has these plus {a₁², a₂³} with the same actions and payoffs | `claim_11_2_m_game2`, `claim_11_2_m_game1` |
| p. 428, fn 9 | (R, r)'s payoffs (3,1) exceed (L, ℓ)'s (2,0) | `footnote_11_9` |
| p. 428, fn 9 | Players might coordinate on the second; the example can be changed so this does not occur | verbal |
| pp. 428-429, §11.2 | Nash equilibrium appropriate only for simultaneous decisions; too weak with sequential decisions | verbal |
| p. 428, Exercise 11.4 | Pure-strategy Nash equilibria of Game 3 | `exercise_11_4` |
| p. 454, Answer 11.4 | {L, a₂(L) = ℓ, a₂(M,R) = ℓ or r} and {R, a₂(L) = r, a₂(M,R) = r} | `exercise_11_4` |
| p. 428, Exercise 11.5 | Linear city, nearest firm, no prices; shares split equally at a common location | `hotShare`, `leftNb`, `rightNb`, `coLocated`, `hotShare_area`, `hotGame` |
| p. 428, Exercise 11.5 (i) | Two firms: unique pure-strategy equilibrium, both in the middle | `exercise_11_5_i` |
| p. 428, Exercise 11.5 (ii) | Three firms: no pure-strategy equilibrium | `exercise_11_5_ii` |
| p. 454, Answer 11.5 | Moving toward one's rival increases market share; with three firms a lone extreme firm moves inward; a firm leaving a common location gets about half the market | `hot_leftmost_deviation`, `hot_rightmost_deviation`, `hot_leave_cluster`, `hot_two_share` |
| p. 454, Answer 11.5 | Existence of a mixed-strategy equilibrium (Dasgupta-Maskin 1986) | OPEN: cited only; existence for discontinuous games is not in MWG Ch 8 (finite or continuous-payoff games only) |
| p. 428, Exercise 11.6 | Compute the Nash equilibrium of the public-good contribution game | `exercise_11_6` (equilibria ⇔ nonnegative profiles with total X*, g'(X*) = 1; `PGHyp.existsUnique_root`) |
| p. 428, Exercise 11.6 | Discuss the multiplicity | `exercise_11_6`, `exercise_11_6_multiplicity` |
| p. 428, Exercise 11.6 | Too little public expenditure | `exercise_11_6_too_little`, `answer_11_6_optimum` |
| p. 454, Answer 11.6 | Consumer i maximises g(P_{−i} + p_i) − p_i; FOC g'(P_{−i} + p_i) = 1 sufficient, unique optimum | `PGHyp.bestReply_iff` (best reply max(X* − P_{−i}, 0)) |
| p. 454, Answer 11.6 | Total determined by g'(P) = 1; optimum P* with g'(P*) = 1/n, P* > P; any {p_i} with ∑ p_i = P is an equilibrium | `exercise_11_6`, `answer_11_6_optimum`; P* need not exist: `answer_11_6_no_optimum` |
| p. 454, Answer 11.6 | Fixed-size public good (project iff P ≥ P̄): similar multiplicity | verbal |
| p. 454, fn 39 (i) | Convex contribution costs C_i: P computed as a fixed point | `footnote_11_39_i` (characterisation p_i = φ_i(g'(P))), `footnote_11_39_i_unique`, `IsSupply`, `isSupply_unique`, `fcGame` |
| p. 454, fn 39 (i) | Existence of the fixed point under C_i' > 0, C_i'' > 0, C_i'(0) ≤ 1, C_i'(+∞) ≥ 1 | `footnote_11_39_i_exists` (potential maximiser on a box `[0,R]^n`, with `fc_sum_update`); instance `footnote_11_39_i_exists_instance`; `C_i' > 0`, `C_i'(0) ≤ 1` not needed |
| p. 454, fn 39 (ii) | Different g_i instead of different C_i | `footnote_11_39_ii`, `footnote_11_39_ii_total`, `hvGame` |

## §11.3 Perfect Equilibrium (pp. 428-429)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 428-429, §11.3 | Nash equilibrium ignores the possibility of influencing opponents; naive in dynamic games; perfection as a refinement | verbal |
| p. 429, §11.3 | Game 1's NE {a₁¹, a₂¹} = (L, (ℓ, ℓ)) rests on a noncredible threat: after R player 2 gets 1 from r vs 0 from ℓ; it is a NE of the tree but not perfect | `claim_11_3_a_threat` |
| p. 429, §11.3 | Anticipating r after R, player 1 plays R (3 > 2): the unique perfect equilibrium of Game 1 (behaviour strategies) is (R, ℓ after L, r after R) = {a₁², a₂³} | `claim_11_3_a`, `game1_pureMoves_isSPNE_iff` (tree `game1Tree` = `peTree g1TermPay`, `game1Tree_eq_peTree`; MWG `isSPNE_iff_oneShotOptimal` via `peTree_isSPNE_iff`) |
| p. 429, §11.3 | Perfection requires optimal play also off the equilibrium path; for Game 1 it amounts to eliminating player 2's dominated strategies and gives the same answer as iterated elimination | `claim_11_3_d_game1` (with batch 1's `claim_11_2_b`) |
| p. 429, Figure 11.7 | Folded-back tree: valuations (2, 0) after L, (3, 1) after R; player 1 chooses R | `figure_11_7` |
| p. 429, §11.3 | Kuhn's algorithm (backward induction, Kuhn 1953) | `kuhn_algorithm` (MWG `proposition_9_B_1`, `proposition_9_B_2`, `isSPNE_of_oneShotOptimal`) |
| p. 429, Definition | (Proper) subgame: begins at a singleton information set, closed under succession, breaks no information set; the game is a subgame of itself | `definition_subgame` (= MWG Definition 9.B.1 `IsSubgameRoot`; MWG `isSubgameRoot_nil`) |
| p. 429, §11.3 | Game 1 has three subgames; Game 2 only itself (requirement 1) | `claim_11_3_b` |
| p. 429, Definition | (Subgame) perfect equilibrium (Selten 1965): a Nash equilibrium in every subgame | `definition_perfect_equilibrium` (= MWG Definition 9.B.2 `IsSPNE`, `InducesNashAt`) |
| p. 429, §11.3 | A perfect equilibrium is a Nash equilibrium (take the game itself as subgame) | `claim_11_3_c` (MWG `isNashB_of_isSPNE`, `IsNashB.isNashEquilibrium_pure`) |
| p. 429, §11.3 | In Game 1 the second-period subgames are single-decision problems: NE = player 2's best action | `claim_11_3_c_game1` |
| p. 429, §11.3 | Two classes of games where perfection is powerful: perfect and "almost perfect" information | verbal |

## §11.3.1 Games of Perfect Information (pp. 429-431)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 429, Definition | Perfect information: all information sets have one node; Game 1 is an example (Game 2 is not) | `definition_perfect_information` (= MWG Definition 7.C.1 `PerfectInformation`; batch 1 `claim_11_1_information_sets`) |
| p. 430, §11.3.1 | The Stackelberg game (Ch 8) and the short-run commitment price game (Ch 6) are games of perfect information | verbal (Stackelberg prices: `example_11_3_1`) |
| p. 430, §11.3.1 | In finite perfect-information games, iterated elimination of weakly dominated strategies (last movers first) yields perfect equilibria; "almost equivalent" (Kuhn 1953) | `claim_11_3_d` (precise form, MWG Exercise 9.D.1 `exercise_9_D_1`: generic payoffs, no nature, backward-induction order); Game 1: `claim_11_3_d_game1` (see corrections) |
| p. 430, §11.3.1 | Replace the payoff 3 in Game 1 by 2: {R, r} is a perfect equilibrium but is ruled out by the elimination of weakly dominated strategies | `claim_11_3_e` (`g1ModOut`, `g1ModTermPay`, `g1mU₁`, `g1mU₂`, `g1mU_table`) |
| p. 430, §11.3.1 | Iterated elimination of strongly dominated strategies on the agent normal form yields exactly the perfect equilibria | FALSE as printed: `claim_11_3_f` (counterexample, Game 1's agent normal form `g1AgentPay`, `g1AgentNF`) (see corrections) |
| p. 430, §11.3.1 | Moulin 1982 on weak dominance | verbal (citation only) |
| p. 430, Example 1 | Price leadership in the differentiated Bertrand model: firm 2 observes p₁ | `IsStackelbergPE`, `stR2`, `stProfit1`, `stP1` (model `dbProfit` from batch 1) |
| p. 430, Example 1 | Firm 2's reaction p₂ = R₂(p₁) = (1 + d p₁ + bc)/2b | `claim_11_3_g`, `stR2_gap` |
| p. 430, Example 1 | Firm 1 maximises (p₁ − c)[1 − b p₁ + d R₂(p₁)]; p₁* = [(2b + d)(1 + bc) − d²c]/(4b² − 2d²) | `claim_11_3_h`, `stP1_mul`, `stProfit1_gap_any`, `stP1_gap`, `st_den_pos` |
| p. 430, Example 1 | p₂* = R₂(p₁*): the perfect equilibrium | `example_11_3_1` (unique) |
| p. 430, Example 1 | Prices are higher in the sequential than in the simultaneous game (strategic complements, Ch 8) | `claim_11_3_i` (precise: d > 0 and (b − d)c < 1; equality at d = 0, lower if (b − d)c > 1), `st_price_gaps`, `stPN` (see corrections); Ch 8 explanation verbal |
| p. 430, Example 2 | Rubinstein (1982) alternating offers, pie 1, payoffs δ^t x_t, δ^t(1 − x_t), δ ∈ (0, 1), perfect information | `tirBargain` (instance of MWG `BargainingGame`), `tirBargain_share` (see corrections: discount normalisation) |
| p. 430, Example 2 | Impatience drives agreement | verbal |
| p. 430, Example 2 | Finite T: the last proposer demands the whole pie, x_T = 0 if T even, 1 if T odd; at T − 1 the proposer makes the other indifferent | `claim_11_3_j` (MWG `example_9_AA_1`) |
| p. 430, Exercise 11.7 | Solve for T = 2, 3, …; x₁ → 1/(1 + δ) | `exercise_11_7`, `finP_one_eq` (x₁(T) = (1 − (−δ)^T)/(1 + δ); MWG `finP`, `example_9_AA_1`, `example_9_AA_1_limit`) |
| pp. 430-431, Example 2 | Infinite horizon: valuation functions replace backward induction; stationary strategies | `rubStat` |
| p. 431, Example 2 | V₁ = x₁, W₂ = 1 − x₁, V₂ = 1 − x₂, W₁ = x₂; V₁ + W₂ = V₂ + W₁ = 1 | `claim_11_3_k` (MWG `value_threshold`) |
| p. 431, Example 2 | 1 − x₁ = δ(1 − x₂) (W₂ = δV₂) and x₂ = δx₁ (W₁ = δV₁) | `claim_11_3_l` |
| p. 431, Example 2 | By symmetry V = 1/(1 + δ), W = δ/(1 + δ); proposer offers δ/(1 + δ), responder accepts iff ≥ δ/(1 + δ) | `claim_11_3_m` (MWG `example_9_AA_2`, `rubinstein_isSPNE`) |
| p. 431, Example 2 | The infinite-horizon equilibrium is the limit of the finite-horizon one; Rubinstein: it is unique | `claim_11_3_n` (MWG `example_9_AA_1_limit`, `example_9_AA_2`) |
| p. 431, fn 10 | Infinite-horizon games may have equilibria other than limits of finite-horizon equilibria | `footnote_11_10` (repeated prisoner's dilemma instance, in `PerfectEquilibriumTwo`); Ch 6 examples and Fudenberg-Levine 1983 verbal (citation only) |
| p. 431, Exercise 11.8 | The infinite-horizon equilibrium is unique; V̄ᵢ = V̲ᵢ = 1/(1 + δ), W̄ᵢ = W̲ᵢ = δ/(1 + δ) | `exercise_11_8` (MWG `example_9_AA_2`), `answer_11_8`, `tirVbar`, `tirVlow`, `tirWset` |
| p. 431, Exercise 11.9 | Inspection game: payoffs g, p > g, c, s − c > 0 | `inspOut`, `inspTermPay`, `inspU₁`, `inspU₂`, `inspU_eq` |
| p. 431, Exercise 11.9 (i) | Predation observed: draw the tree; perfect equilibrium | `exercise_11_9_i` (tree `peTree (inspTermPay g p c s)`; unique perfect equilibrium in behaviour strategies) |
| p. 431, Exercise 11.9 (ii) | Predation not observed: draw the tree; no pure-strategy equilibrium; the mixed one; effect of the penalty | `inspTreeII`, `exercise_11_9_ii_tree`, `exercise_11_9_ii` (no pure NE; unique mixed NE `inspMix`: x = c/s, y = g/p), `exercise_11_9_ii_penalty` |

## §11.3.2 Games of "Almost Perfect" Information (pp. 431-432)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 431, Definition | Games of almost perfect information: periods t = 1, …, T, simultaneous moves knowing all past actions | MWG's multi-stage model with observed actions (`OSHist`, `OSProfile`, `osValue`, `IsRepeatedSPNE`; finite: `RHist`, `IsRSPNE`) |
| p. 431, §11.3.2 | Repeated game: a one-period game (Figures 11.2, 11.5, 11.6) repeated T times, no physical link | `tpdG`, `scaleNF`, `mixedPayoff_scaleNF`, `isMixedNash_scaleNF` |
| p. 431, fn 11 | The one-period game is the constituent game; each period starts a proper subgame for each history | verbal (built into `IsRepeatedSPNE` / `IsRSPNE`, which quantify over every history) |
| p. 432, §11.3.2 | Ch 5 quantity-price game, Ch 7-9 entry/exit games, learning by doing involve physical links; see Ch 6 for repeated games | verbal |
| p. 432, Example | Repeated prisoner's dilemma, present discounted payoff, δ ∈ (0, 1) | `tpdG`, `tpdG_bound`, `tpdU_bound`; finite repetition `scaleNF (δ ^ t) (bimatrix tpdU₁ tpdU₂)` |
| p. 432, §11.3.2 | Finite T: unique perfect equilibrium, both fink at every date for every history | `claim_11_3_o`, `tpd_unique_mixed_nash` |
| p. 432, §11.3.2 | If the one-period equilibrium is unique, the T-period equilibrium is its T-fold repetition | `claim_11_3_p` (MWG `proposition_9_B_4`) |
| p. 432, fn 12 | Combinations of one-period equilibria are only some of many equilibria with multiple one-period equilibria (Benoit-Krishna 1985; Fraysse-Moreaux 1985) | precise part (any date-indexed sequence of one-period equilibria is perfect): `footnote_11_12`, `seqU`, `seqProfile`, `osValue_seqProfile`; "only some of many": instance `footnote_11_12_many` (twice-repeated PD extended by a "punish" action, `tbkU`, `tbkStage`, `tbkW`, `tbkPlay`, `tbkProfile`; two stage equilibria `footnote_11_12_stage`; values `tbk_value_long`, `tbk_value_one`, `tbk_hu`, `tbkW_bound`); the general Benoit-Krishna theorem is cited only |
| p. 432, §11.3.2 | T = ∞, "discontinuity at infinity": both finking whatever the history is still perfect | `claim_11_3_q_a`, `tFink`, `tFinkForever` (MWG `stage_nash_spne`) |
| p. 432, §11.3.2 | Grim trigger is perfect if δ > 1/5: 2/(1 − δ) vs 3 − 2δ/(1 − δ) = (3 − 5δ)/(1 − δ) | `claim_11_3_q_b`, exact: `tGrim_spe_iff` (iff δ ≥ 1/5; MWG `oneShot_deviation_principle_discounted_iff`), `tGrim`, `tClean`, `tClean_cons`, `tGrim_play_clean`, `tGrim_play_dirty`, `tGrim_value_clean`, `tGrim_value_dirty` |
| p. 432, §11.3.2 | Many other equilibria for the infinite horizon; the folk theorem characterises them for δ near 1 | `claim_11_3_r`; characterisation `footnote_11_13` |
| p. 432, fn 13 | Folk theorem: feasible payoffs above the individually rational payoff min max Π^i are perfect-equilibrium average payoffs for δ close to 1 (Fudenberg-Maskin 1986) | `footnote_11_13` (MWG `folk_theorem`, two players, pure strategies) |
| p. 432, fn 13 | δ = 1 (Aumann-Shapley 1976; Rubinstein 1979) | OPEN: undiscounted (limit-of-means) repeated games are not formalised in MWG or here |
| p. 432, fn 13 | PD: individually rational payoffs coincide with the one-period equilibrium payoffs (−2, −2) | `footnote_11_13_minimax` (MWG `minimaxValue`, `bestReplyValue`) |
| p. 432, fn 13 | PD equilibrium payoffs = convex combinations of the four payoff couples of "figure 11.4" | corrected: `footnote_11_13_pd` (sufficiency for strictly individually rational combinations), `footnote_11_13_pd_ir` (necessity of individual rationality), `footnote_11_13_counterexample` ((3, −3) is not an equilibrium payoff); necessity of feasibility (averages in the convex hull) not formalised (see corrections) |
| p. 432, fn 13 | δ < 1: Abreu 1984; Ch 6 supplementary section | verbal (citation only) |

## Answers and Hints (pp. 454-455)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 454-455, Answer 11.7 | T = 2: x₂ = 0, x₁ = 1 − δ; T = 3: x₁ = 1 − δ + δ²; T = 4: 1 − δ + δ² − δ³; induction, limit (1 − δ)/(1 − δ²) = 1/(1 + δ) | `exercise_11_7` |
| p. 455, Answer 11.8 | (11.24) V̲₁ ≥ x₁ = 1 − δV̄₂ | `eq_11_24` (`tir_lo`, `tir_spnePayoffs_bdd`; MWG `value_ge_of_isSPNE`) |
| p. 455, Answer 11.8 | (11.25) V̄₁ ≤ 1 − W̲₂ and W̲₂ ≥ δV̲₂, so V̄₁ ≤ 1 − δV̲₂ | `eq_11_25` (`tir_hi`; MWG `value_le_of_isSPNE`) |
| p. 455, Answer 11.8 | (11.26) V̲₂ ≥ 1 − δV̄₁; (11.27) V̄₂ ≤ 1 − δV̲₁ | `eq_11_26`, `eq_11_27` |
| p. 455, Answer 11.8 | (11.28) V̲₁ ≥ 1 − δ + δ²V̲₁ ⇒ V̲₁ ≥ 1/(1 + δ); (11.29) V̄₁ ≤ 1 − δ + δ²V̄₁ ⇒ V̄₁ ≤ 1/(1 + δ) | `eq_11_28`, `eq_11_29` |
| p. 455, Answer 11.8 | V̲₁ = V̄₁ = 1/(1 + δ), W̲₁ = W̄₁ = δ/(1 + δ); same for player 2; strategies unique | `answer_11_8`; strategies: `exercise_11_8` |
| p. 455, Answer 11.9 | (i) three nodes, each an information set; Kuhn's algorithm: inspect iff predation observed, no predation | `exercise_11_9_i` |
| p. 455, Answer 11.9 | (ii) one information set after the firm's move; no pure equilibrium; x(s − c) − (1 − x)c = 0 ⇔ xs = c; −y(p − g) + (1 − y)g = 0 ⇔ yp = g | `exercise_11_9_ii_tree`, `exercise_11_9_ii` |

## §11.4.1 Games with Imperfect or Incomplete Information (pp. 432-433)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 432-433, §11.4.1 | Imperfect information (not knowing what others did) vs incomplete information (not knowing rivals' characteristics: preferences, strategy spaces); R&D example; the distinction is "somewhat semantic"; the §11.5 concept covers both | verbal |
| p. 433, fn 14 | A simultaneous game is a game of imperfect information in which one player moves first and the other does not observe it (game 2) | `footnote_11_3`, `claim_11_1_b_game2` (batch 1: Game 2's tree and its reversal have the simultaneous-move normal form) |
| p. 433, §11.4.1 + fn 15 | Harsanyi transformation: an (n+1)st player, nature, draws the types from a known distribution (indifferent, randomising by the prior); each player observes only his own type | verbal (the construction is MWG's `BayesianGame` with `prior`, whose ex ante game is `BayesianGame.toNormalForm` / `expectedPayoff`) |
| p. 433, fn 16 | Harsanyi 1967-68, Mertens-Zamir 1983, Brandenburger-Dekel 1985 | citation only |
| p. 433, Definition | Type `t_i`; common-knowledge prior `p(t_1, …, t_n)`; conditional `p_i(t_{−i} | t_i)` | `tCondProb` on MWG's `BayesianGame` (`prior`, `typeProb`) |

## §11.4.2 Static Games of Incomplete Information (pp. 433-436)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 433, §11.4.2 | Simultaneous moves; inferences are "consequenceless"; dynamic games in §11.5 | verbal |
| p. 433, Definition | Actions `a_i ∈ A_i`, ex post payoffs `Π^i(a, t)`, strategies `a_i(t_i)` | MWG `BayesianGame` (`payoff`), decision rules `s : (i : I) → Θ i → S i` |
| p. 433, Definition | Bayesian equilibrium: `a_i*(t_i)` maximises `∑_{t_{−i}} p_i(t_{−i} | t_i) Π^i(a_1*(t_1), …, a_i, …, a_n*(t_n), t)` | `IsTBayesEq`, `condPayoff_eq_tCondProb`; bridge `isTBayesEq_iff` (MWG `proposition_8_E_1`, Definition 8.E.1 `BayesianGame.IsBNE`); `isBNE_iff_typeGain` |
| p. 434, §11.4.2 | A Bayesian equilibrium is a Nash equilibrium with `∑_i |T_i|` players (incarnations) | `claim_11_4_a` (game `bayesAgentForm`) |
| pp. 433-434 | Existence (finite types and actions, mixed strategies) | `claim_11_4_exists` (MWG `BayesianGame.exists_mixed_BNE`) |
| p. 434, Example 1, Figure 11.8 | Game 4: payoffs (U,L)=(3,1),(U,R)=(2,0),(D,L)=(0,1),(D,R)=(4,0) for type t₂; (3,0),(2,1),(0,0),(4,1) for t₂'; types equally likely; player 1 has one type | `figure_11_8`, `g4Pay`, `game4`, `game4_isPrior` |
| p. 434, Example 1 | Player 1's payoff depends only on the actions | `figure_11_8_player1` |
| p. 434, Example 1 | Each type of player 2 has a dominant strategy (t₂: L, t₂': R); U gives ½(3+2), D gives ½(0+4); a₁* = U | `claim_11_4_b` |
| p. 434, Example 1 | The Bayesian equilibrium (U; L, R) is unique | `claim_11_4_b_unique` |
| p. 434, Example 2 | Cournot: `Π^i = q_i(t_i − q_i − q_j)`, `t_1 = 1` common knowledge, `t_2 ∈ {3/4, 5/4}` equally likely, private to firm 2 (nonnegative outputs) | `cournot2`, `c2t`, `c2par`, `cournot2_isPrior` |
| p. 434, Example 2 | `q_2(t_2) = (t_2 − q_1)/2`; `q_1 = (1 − Eq_2)/2`; `Eq_2 = ½q_2^H + ½q_2^L = (Et_2 − q_1)/2 = (1 − q_1)/2` | `claim_11_4_c` (exact best responses `max(0, ·)`; `be_quad_br`) |
| p. 434, Example 2 | `{q_1 = 1/3, q_2^L = 11/24, q_2^H = 5/24}` is the (provably unique) Bayesian equilibrium | `claim_11_4_d` |
| p. 434, Example 2 | Computed as a Nash equilibrium of a three-player game | `claim_11_4_d_threePlayer` |
| p. 434, fn 17 | Saloner 1987; §11.6 for the Stackelberg version | citation only (sequential version: Exercise 11.13, later batch) |
| pp. 434-435, Example 3 | First-price auction, two bidders, ties broken at random, valuations i.i.d. uniform on [0,1]; payoff `t − b` if he wins | `fbWin`, `fbPay`, `IsTSymBayesEq` |
| p. 435, Example 3 | `Π^i = (t − b)Prob{b_j < b}`; `Prob{b_j < b} = Prob{b_j ≤ b} = Prob{t_j < Φ(b)} = Φ(b)`; `Prob{θ ≤ k} = k` for uniform θ | `claim_11_4_e` |
| p. 435, Example 3 | FOC `−Φ(b) + (t − b)Φ'(b) = 0`; at `t = Φ(b)`: `Φ(b) = [Φ(b) − b]Φ'(b)` | `claim_11_4_f` |
| p. 435, Example 3 | `Φ(b) = 2b` solves the ODE; `b*(t) = t/2` is a Bayesian equilibrium | `claim_11_4_g` (global optimality against every real bid; `fbPay_half`), bridge `claim_11_4_g_mwg` (= MWG `fpExp`, `exercise_8_E_2a`); uniqueness among linear bid functions `claim_11_4_g_linear_unique` |
| p. 435, fn 18 | The second-order condition for each bidder is satisfied | `claim_11_4_g` (global optimality) |
| p. 435, fn 18 | Myerson 1979, Milgrom-Weber 1982; characterisation and uniqueness in the first-bid auction (Maskin-Riley 1983) | citation; uniqueness among strictly increasing bid functions differentiable on (0,1) with b(0) = 0: `footnote_11_18_unique` (core ODE lemma `fb_ode_unique`; class nonempty `footnote_11_18_unique_instance`), among linear bids `claim_11_4_g_linear_unique`; in full generality (module `AuctionUniqueness`): every symmetric pure-strategy equilibrium with a measurable bid function (no monotonicity, continuity, differentiability or b(0) = 0 assumed; ties broken by a fair coin as in `fbPay`) bids t/2 at every type t ∈ (0, 1] and b(0) ≤ 0, `footnote_11_18_unique_general`, and conversely, `footnote_11_18_unique_general_iff`; b(0) is not pinned down, `footnote_11_18_bottom_type` (correction 68); asymmetric pure equilibria (b₁, b₂ measurable, possibly different) are symmetric, b₁ = b₂ = t/2 on (0, 1], `footnote_11_18_asym`; mixed strategies (Markov kernels) are the Dirac mass at t/2 for every t ∈ (0, 1], symmetric `footnote_11_18_mixed` and asymmetric `footnote_11_18_mixed_asym` (modules `AuctionMixed`, `AuctionAsymmetric`; correction 69) |
| p. 435, §11.4.2 | Wars of attrition solved similarly (§9.9) | verbal |
| p. 435, Exercise 11.10 | n-bidder first-bid auction, `F(t) = t^α`: the equilibrium bid function is linear, `b(t) = (n−1)αt/((n−1)α+1)` | `exercise_11_10` (with `powDens`, `powDens_cdf`, `fbBelow`, `fbBelow_linear`, `fbPayN`, `fbBidN`, `fb_core`; ties `fbTie_eq_zero`); "every equilibrium is linear": `exercise_11_10_unique` among strictly increasing bid functions differentiable on (0,1) with b(0) = 0 (via `fb_ode_unique`; class nonempty `exercise_11_10_unique_instance`); without regularity assumptions (module `AuctionUniqueness`, ties broken uniformly at random, `fbPayNR`/`fbWinN`; linear bid an equilibrium, `exercise_11_10_random_ties`): every symmetric pure-strategy equilibrium with a measurable bid function is linear at every type in (0, 1] with b(0) ≤ 0, `exercise_11_10_unique_general` (core `fb_unique_core`, envelope lemma `fb_envelope`), and conversely, `exercise_11_10_unique_general_iff`, `exercise_11_10_bottom_type`; with `fbPayN`'s ties-lose rule uniqueness is false, `exercise_11_10_ties_lose_pooling` (correction 68); mixed strategies, any n: every symmetric mixed equilibrium is the linear pure one (Dirac mass at every t ∈ (0, 1]), `exercise_11_10_mixed` (core `fb_unique_core_rel`, `bidDist_kernel`; nonvacuous `exercise_11_10_mixed_instance`); two bidders, asymmetric equilibria (pure `exercise_11_10_asym_two`, mixed `exercise_11_10_mixed_asym_two`; core `fb_asym_core`, comparison `fb_asym_compare`) are symmetric and linear on (0, 1]; n ≥ 2 bidders, asymmetric equilibria (module `AuctionAsymmetricN`; win probability against heterogeneous rivals with random tie-breaking `fbWinAsym`, reducing to `fbWinN` for identical rivals, `fbWinAsym_const`): every pure (`exercise_11_10_asym`) or mixed (`exercise_11_10_mixed_asym`) equilibrium is symmetric and linear on (0, 1] with b(0) ≤ 0 (core `fb_asymN_core`; positivity `fb_asymN_pos`, no atoms `fb_asymN_noatom`, comparison `fb_asymN_cmp`/`fb_asymN_prop`, equal distributions `fb_asymN_equal`; nonvacuous `exercise_11_10_asym_instance`) (corrections 69-70) |
| p. 435, Exercise 11.10 | What happens as n → ∞: bids tend to valuations | `exercise_11_10_limit` |
| p. 435, Exercise 11.11 | Common-value first-bid auction, `θ = x_1 + x_2`, `x_i` i.i.d. uniform, bidder i knows `x_i` | `cvPay`, `cvCondMean` |
| p. 435, Exercise 11.11 (i) | The winner's payoff is necessarily smaller than `x_i + ½ − b_i` | `exercise_11_11_i` (≤; strict iff Φ(b_i) < 1), `exercise_11_11_i_not_strict` (equality at Φ(b_i) = 1) |
| p. 435, Exercise 11.11 (ii) | In a symmetric equilibrium, `b_i = Φ⁻¹(x_i)` maximises `{x_i + E[x_j | x_j ≤ Φ(b_i)] − b_i}Φ(b_i)` | `exercise_11_11_ii` (`cvPay_range`, `cvCondMean_eq`) |
| p. 435, Exercise 11.11 (iii) | The equilibrium bid function (linear) | `exercise_11_11_iii` (b(x) = x, global optimality; `cvPay_id`) |
| pp. 435-436, Example 4, Figure 11.9 | Grab the dollar: (I,I)=(−1,−1), (I,N)=(1,0), (N,I)=(0,1), (N,N)=(0,0) | `figure_11_9`, `gdU₁`, `gdU₂` |
| p. 436, Example 4 | Complete information: the only symmetric equilibrium is mixed (invest w.p. ½); payoffs 0 and ½(1) + ½(−1) = 0 | `claim_11_4_h` (pure equilibria are exactly (I,N), (N,I); symmetric mixed equilibrium unique) |
| p. 436, Example 4 | Incomplete information (gain 1 + t, t uniform on [−ε, ε]): "invest iff t ≥ 0" is a Bayesian equilibrium; the other invests w.p. ½; invest iff ½(1 + t) + ½(−1) ≥ 0; unique best action per type | `claim_11_4_i` (`gdInvProb`, `gdPay`, `gdStar`, `gdInvProb_star`) |
| p. 436, Example 4 | As ε → 0 the pure-strategy Bayesian equilibrium converges to the mixed NE | `claim_11_4_j` (induced investment probability = ½ for every ε, limit, equilibrium payoffs within ε/2 of 0) |
| pp. 435-436, Example 4 | Harsanyi (1973): mixed equilibria are limits of pure equilibria of perturbed games (general purification theorem) | OPEN: cited only; needs Harsanyi's regularity/perturbation framework (not in MWG) |
| p. 436, fn 19 | Milgrom-Weber 1986: conditions for limits of Bayesian equilibria to be Nash equilibria of the limit game | OPEN: cited only (continuity/equidistribution framework not formalised) |
| p. 436, §11.4.2 | Hard to make a strong case against mixed equilibria | verbal |

## Answers and Hints (pp. 455-456)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 455, Answer 11.10 | Maximise `(t − b)F^{n−1}(Φ(b))`; FOC `(t − b)Φ'(b) = F(Φ(b))/((n − 1)f(Φ(b)))` | `answer_11_10_foc` |
| p. 455, Answer 11.10 | For `F(x) = x^α`, `Φ(b) = kb`, `k = 1 + 1/(α(n − 1))`; k → 1 as n → ∞ | `answer_11_10` (with `exercise_11_10`, `exercise_11_10_limit`) |
| p. 456, Answer 11.11 (i),(ii) | Winner's payoff `x_i + E(x_j | x_j ≤ Φ(b_i))`; Φ nondecreasing ⇒ `E(x_j | x_j ≤ Φ(b_i)) ≤ E(x_j) = ½`; Milgrom 1981b (cited) | `exercise_11_11_i`, `exercise_11_11_ii`, `footnote_11_40_auction` |
| p. 456, Answer 11.11 (iii) | `Φ(b) = kb`; FOC with `Φ(b_i) = x_i` gives `k = 2 − 1/k`, i.e. `k = 1`: each bidder bids his private information | `answer_11_11_iii`, `exercise_11_11_iii` |
| p. 456, fn 40 | Φ nondecreasing via the incentive-compatibility equations (Ch 1 monopoly-price method) | `footnote_11_40` (general), `footnote_11_40_auction` (winning probability nondecreasing in the estimate, any nondecreasing rival strategy; `cvWinProb`, `fbWin_antitone`) |

## §11.5 Perfect Bayesian Equilibrium (pp. 436-438)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 436, §11.5 | Dynamic games of incomplete information: inference by Bayesian updating from the supposed equilibrium strategy and the observed action; PBE combines (subgame) perfection and Bayesian equilibrium | verbal (`IsTPBE`; strategies of a sequential equilibrium are subgame perfect: `remark_11_5_spne`, MWG `proposition_9_C_2`) |
| p. 436, fn 20 | Refinements of PBE discussed in §11.6 | verbal |
| p. 437, Figure 11.10 | Game 5: three players, information sets `{n₂, n₃}`, `{n₄, n₅}`, payoffs at the seven terminal nodes; `(M₁, L₂, R₃)` gives `3, 2, 0` | `game5Tree` (MWG `ExtensiveForm`), `figure_11_10`; `game5_cont`, `game5_reach`, `game5_infoSet` |
| p. 437, parable | Beliefs `μ = (μ₂, μ₃)`; `a*(μ)` = optimal (possibly mixed) strategies given `μ` by backward induction; `μ^Bay(a)` = beliefs compatible with `a` by Bayes' rule | `tStratOpt` (MWG `SeqRational`), `tBayesBeliefs` (MWG `IsBeliefSystem` + `BayesConsistent`) |
| p. 437, claim | Player 1 uniform ⇒ `μ₂ = 1/2`; and `a₂ = R₂` ⇒ `μ₃ = 1`; `a₁ = L₁` ⇒ player 2's information set has probability 0 and every `μ₂` is Bayes-compatible | `claim_11_5_a` |
| p. 437, fn 21 | Kreps-Wilson: `μ₃` consistent with `μ₂`; "if `μ₂ = 1/2` and player 2 plays `L₂` with probability 1/3, then `μ₃ = 1/3`" | `footnote_11_21` (formula `μ₃ = μ₂(1−β)/(μ₂(1−β) + (1−μ₂)β)`, value `2/3`); `footnote_11_21_printed_false` (printed `1/3` is not the Bayes value; `1/3` iff `Pr(L₂) = 2/3`) — correction 27 |
| p. 438, (11.1) | `a ∈ a*(μ^Bay(a))` | `eq_11_1` |
| p. 438, (11.2) | `μ ∈ μ^Bay(a*(μ))` | `eq_11_2` |
| p. 438, definition | PBE: (P) strategies optimal given beliefs, (B) beliefs from strategies by Bayes' rule; a fixed point | `IsTPBE`, `claim_11_5_fixedPoint`; bridge `isTPBE_iff_isWeakPBE` (MWG Definition 9.C.3 `IsWeakPBE`) |
| p. 438, history | Selten 1975 "perfect equilibrium", Kreps-Wilson 1982 "sequential equilibrium"; emphasis on beliefs, refinements | verbal (sequential equilibrium is MWG's `IsSequentialEq`; `remark_11_5_sequential`) |
| p. 438, fn 22 | Kreps-Wilson: perfect and sequential equilibria coincide for almost all games | OPEN: generic-games theorem (Kreps-Wilson 1982, semi-algebraic genericity) is only cited; neither MWG nor this library has it |
| p. 438, fn 23 | Selten's trembling-hand perfect equilibrium is defined on the normal form; beliefs implicit | verbal (MWG's trembling-hand perfection, Ch 8 `exercise_8_F_3`, Ch 9 `exists_isEFTHP`, `isSequentialEq_of_isEFTHP`) |
| p. 438, Remark | Beliefs Bayes-consistent at least on information sets reached with positive probability: a "very weak" PBE; coincides with sequential equilibrium only in simple games; Kreps-Wilson consistency adds restrictions off the path | `isTPBE_iff_isWeakPBE` (very weak PBE = MWG weak PBE), `remark_11_5_sequential` (every sequential equilibrium is a PBE, MWG `isWeakPBE_of_isSequentialEq`); "only in some simple games" verbal (the §11.6 signalling game is in a later batch) |
| p. 438, verbal | No general method to compute PBE; intuition and systematic tricks | verbal |
| p. 438, claim | Game 5: player 3 has the dominant strategy `L₃` (3 > 0 at `n₄`, 1 > 0 at `n₅`), so `a₃ = L₃` regardless of `μ₃`; the game reduces to Game 6 | `claim_11_5_b` |
| p. 438, Figure 11.11 | Game 6: `L₁ ↦ (2,0)`, `(M₁,L₂) ↦ (3,2)`, `(M₁,R₂) ↦ (0,1)`, `(R₁,L₂) ↦ (0,1)`, `(R₁,R₂) ↦ (1,0)` | `game6` (MWG `entryTwo` with Tirole's payoffs), `figure_11_11` |
| p. 438, claim | Player 2 has the dominant strategy `L₂`; player 1's optimal action is `M₁`; the unique PBE is `(M₁, L₂, L₃)` with `μ₂ = 1`, `μ₃ ∈ [0, 1]` | `claim_11_5_c_dominant`, `claim_11_5_c` (Game 6: existence and uniqueness, via MWG `entryTwo_weakPBE_of` / `entryTwo_weakPBE_facts`), `claim_11_5_c_game5` (Game 5: exactly these assessments, every `μ₃`) |
| p. 438, verbal | Four applications follow (reputation, bargaining, warranty, signal jamming) | verbal |

## §11.5.1 A Two-Period Reputation Game (pp. 439-440)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 439, model | Incumbent sane (prior `p₁`) or crazy (always preys); `D₂ > 0 > P₂`, `D₁ > P₁`, `M₁ > D₁`; period 2 stay/exit; discount `δ` | `RepParams` (instance `repExample`), `repPrey`, `repAcc`, `repStay`, `IsRepPBE` |
| p. 439, definition | Separating equilibrium: sane accommodates; `μ(sane | acc) = 1`, `μ(crazy | prey) = 1` | `repPBE_separating_beliefs` |
| p. 439, definition | Pooling equilibrium: sane preys; `μ(sane | prey) = p₁` | `repPBE_pooling_beliefs` |
| p. 439, definition | Hybrid equilibrium: sane randomises; `μ(sane | prey) ∈ (0, p₁)`, `μ(sane | acc) = 1` | `repPBE_hybrid_beliefs` |
| p. 439, (11.3) | A separating equilibrium requires `δ(M₁ − D₁) ≤ D₁ − P₁`; conversely under (11.3) the separating strategies and beliefs form a PBE | `eq_11_3` (iff) |
| p. 439, (11.4) | A pooling equilibrium requires `p₁D₂ + (1 − p₁)P₂ ≤ 0` | `eq_11_4`; full characterisation `eq_11_4_iff` |
| p. 440, claim | If (11.4) holds and (11.3) is violated, both types preying with `μ = p₁` after predation and `μ = 1` after accommodation is a pooling PBE | `claim_11_5_d` (with the weaker `δ(M₁ − D₁) ≥ D₁ − P₁`) |
| p. 440, claim | (11.4) with equality: a continuum of pooling equilibria | `claim_11_5_e` (every exit probability in `[(D₁−P₁)/(δ(M₁−D₁)), 1]`, a nondegenerate interval when (11.3) fails) |
| p. 440, claim | If (11.3) and (11.4) are violated, the unique equilibrium is a hybrid PBE with the entrant randomising after predation | `claim_11_5_f` (uniqueness, with the explicit `σ*`, exit probability, `μ*`), `claim_11_5_f_exists` |

## Exercise 11.12 (p. 440) and Answer 11.12 (p. 456)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 440, Exercise 11.12 stars | Printed "Exercise 11.12" with superscript star marks (likely `***`; uncertain on the scan) | verbal |
| p. 440, Figure 11.12 | Market `i`: `O ↦ (3/4, 0)`; `I` then `P ↦ (−1, −1)`, `A ↦ (0, 1)` (confirmed by the Answer's `−1 + 3/4`) | `figure_11_12`, `csGain`, `CSStage.value` |
| p. 440, model | `n` markets, entrants sequential, history observed; incumbent's payoff the sum; with probability `x` tough (gets `1/2` when preying) | `CSStage` (one-market equilibrium conditions, Bayes' rule), `csVals` (equilibrium payoff sets by backward induction) — departure, correction 29 |
| p. 440, Exercise 11.12 (i) | `n = 1`: the unique perfect equilibrium is entry and acquiescence; for every `n` all entrants enter and the incumbent never preys (chain-store paradox) | `exercise_11_12_i` (complete information `x = 0`, every `n`: `e = 1`, `y = 0`, payoff 0; existence) |
| p. 440, Exercise 11.12 (ii) | One entrant: solve | `exercise_11_12_ii_one` (soft acquiesces; enter if `x < 1/2`, out if `x > 1/2`, indifferent at `1/2`); tough preys `figure_11_12` |
| p. 440, Exercise 11.12 (ii) | Backward induction: the equilibrium for entrant `i` given posterior `x_i`; how big must `x` be to keep entrant 1 out | `exercise_11_12_ii` (with `n` markets left: enter if `x < 1/2^⌈n/2⌉`, out if `x > 1/2^⌈n/2⌉`), via `csBounds`, `csStage_gain_pos`, `csStage_gain_neg` |
| p. 456, Answer (i) | Backward induction: last entrant enters, outcome history-independent, all enter | `exercise_11_12_i` |
| p. 456, Answer (ii) | Single entrant: out if `x > 1/2`, in if `x < 1/2`, indifferent at `1/2` | `exercise_11_12_ii_one` |
| p. 456, Answer (ii) | Date `n − 1`: soft does not prey (`−1 + 3/4 < 0`); entrant enters iff `x_{n−1} < 1/2` | `answer_11_12_soft_acquiesce`, `exercise_11_12_ii` (`k = 1`) |
| p. 456, Answer (ii) | Date `n − 2`: if `x > 1/2` incumbent preys w.p. 1; if `x < 1/2` soft randomises so `x_{n−1} = 1/2`, Bayes `1/2 = (1−x)y/((1−x)y + x)`; entrant enters iff `x ≤ 1/4`, randomises at `1/4` | `answer_11_12_date_n_minus_2`, `answer_11_12_algebra`; general dates `answer_11_12_soft_prey`, `answer_11_12_soft_target` |
| p. 456, Answer (ii) | "More generally, entrant 1 stays out if `x > 1/2^(n−1)` and enters if `x < 1/2^(n−1)`" | FALSE for `n = 1` and `n ≥ 4`: `answer_11_12_false` (all `n ≥ 4`), `answer_11_12_counterexample` (`n = 4`, `x = 3/16`, equilibrium `csStage4`), `answer_11_12_false_one` (`n = 1`, `x = 3/4`, `csStage1`); true rule `exercise_11_12_ii`; agrees for `n = 2, 3` only `answer_11_12_correct_n23` — correction 28 |

## §11.5.2 Sequential Bargaining with Incomplete Information (pp. 440-441)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 440, verbal | Bargaining with asymmetric information; reinterpretation as intertemporal price discrimination (Ch 1) | verbal |
| p. 440, model | One unit; offers `p₁`, `p₂`; utilities `[p₁, b − p₁]`, `[δ_s p₂, δ_b(b − p₂)]`, `[δ_s s, 0]`; `b ∈ {b̲, b̄}` equally likely; `s < b̲ < b̄`; `b̲ > (b̄ + s)/2` | `BargParams` (instances `bargExample`, `bargTie`; adds `b̲ > 0`, `δ_s ≤ 1`, `δ_b < 1`), `secRev`, `bargU` |
| p. 441, strategies | `d₁(p₁, b)`, `μ(b̄ | p₁)`, `p₂(p₁)`, `d₂(p₁, p₂, b)` | `bAcc` (buyer's rule (11.5)), `BargBayes`, `IsBargPBE` |
| p. 441, step (1) | Second period: type `b` buys iff `p₂ ≤ b` | `claim_11_5_g` |
| p. 441, (11.5) | Type `b` accepts `p₁` iff `b − p₁ ≥ δ_b max[b − p₂(p₁), 0]` | `eq_11_5` |
| p. 441, claim | If type `b̲` accepts `p₁`, a fortiori type `b̄` does | `claim_11_5_h` |
| p. 441, step (2) | After a refusal the probability of `b̄` is at most `1/2` | `claim_11_5_i` (refusal with positive probability; off-path posterior free) |
| p. 441, step (3) | With posterior ≤ 1/2 the seller charges `b̲`; hence `p₂(p₁) = b̲` | `claim_11_5_j`, `secRev_bl`; in every PBE `bargPBE_p2_eq` (after `p₁ > b̲`), `bargPBE_p2_ge` |
| p. 441, step (4) | `b̲` accepts iff `p₁ ≤ b̲`; `b̄` accepts iff `p₁ ≤ b̃ = δ_b b̲ + (1 − δ_b) b̄` | `claim_11_5_k`, `BargParams.bt`, `bt_gt` |
| p. 441, (11.6) | The seller chooses `b̲` or `b̃` according as `b̲` is greater or less than `(b̃ + δ_s b̲)/2` | `eq_11_6`, `bargUstar`, `bargPBE_U` |
| p. 441, claim | "The game has a unique perfect Bayesian equilibrium" | `claim_11_5_l` (unique first offer, second offers after `p₁ > b̲`, payoffs, when `b̲ ≠ (b̃ + δ_s b̲)/2`), `claim_11_5_l_exists`, `bargExample_offer`; not unique off path `claim_11_5_l_not_unique`; tie `claim_11_5_l_tie`, `bargTie_tie` — correction 30 |
| p. 441, verbal | Two-sided incomplete information: Fudenberg-Tirole 1983 | citation only |

## §11.5.3 Warranty as a Signal of Quality (pp. 441-443)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 441-442, model | Buyer wants one unit; works with probability `Π` (seller's type), `Π ∈ [Π̲, Π̄]` with a prior; reservation utility `ū`; values `I₁ > I₂`; contract `(p, g)`; buyer utility `u(I₁ − p)` / `u(I₂ − p + g)`, `u` strictly concave; risk-neutral seller earns `p − (1 − Π)g` | `WarrParams` (also `u` strictly increasing, `0 < Π̲ ≤ Π̄ < 1`, prior mean `mean`; `warrExample` instance), `warrEU`, `warrProfit`, `warrPayoff`, `WarrParams.g0`, `WarrParams.c0` — correction 34 |
| p. 442, point (1) | Complete information: all Pareto optima fully insure, `g₀ = I₁ − I₂` | `claim_11_5_m` (Pareto optimal iff `g = g₀`, for `Π ∈ (0, 1)`), `WarrParetoOpt` |
| p. 442, point (2) | With `g₀` the buyer's utility does not depend on his beliefs; he accepts any `p ≤ p₀`, `u(I₁ − p₀) = u(I₂ − p₀ + g₀) = ū`; assumption `p₀ − (1 − Π̲)g₀ > 0`; under `c₀` zero surplus for any `Π` | `claim_11_5_n`, `footnote_11_24`; assumption `WarrParams.hprof` |
| p. 442, point (3) | `c₀` is Pareto optimal for any `Π`; a seller offers `c ≠ c₀` only if it expects more profit, and then the buyer gets negative surplus ("a rational buyer should be suspicious") | `claim_11_5_o`, `claim_11_5_o_negative` |
| p. 442, fn 24 | Under `c₀` the buyer is fully insured and does not care about the true `Π` | `footnote_11_24` |
| p. 442, model | Two-period game: seller proposes `c(Π)`, buyer buys `d(c) ∈ {0, 1}`; posterior expectation `μ(c)`; PBE: `c(Π)` maximises profit given `d`, `μ(c)` Bayes-consistent with `c(·)`, `d(c)` maximises the buyer's expected utility given `μ(c)`; the buyer's decision depends on beliefs only through `μ(c)` | `IsWarrPBE`, `WarrBayes`, `warrEU_mean` (expected utility depends only on the mean), `warrBayes_of_weights` (a Bayes posterior mean is a weighted average of the sending types) — correction 35 |
| p. 442, (11.7) | Type `Π` offering `c ≠ c₀` (with `d(c₀) = 1`): `p − (1 − Π)g ≥ p₀ − (1 − Π)g₀` | `eq_11_7`, `warrPBE_accept` (holds in every PBE without assuming `d(c₀) = 1`: equilibrium contracts are accepted) |
| p. 442, (11.8) | Averaging: `p − [1 − μ(c)]g ≥ p₀ − [1 − μ(c)]g₀` | `eq_11_8` |
| p. 442, (11.9) | Buyer surplus nonnegative: `μ(c)u(I₁ − p) + [1 − μ(c)]u(I₂ − p + g) ≥ ū = u(I₁ − p₀)` | `eq_11_9` |
| p. 442, (11.10) | Jensen: `μ(c)(I₁ − p) + [1 − μ(c)](I₂ − p + g) > I₁ − p₀` | `eq_11_10` (for `g ≠ g₀`, `μ ∈ (0, 1)`); helpers `warr_cert`, `warr_jensen`, `warr_jensen_strict`, `warr_accept_bound`, `warr_accept_bound_strict` — correction 36 |
| p. 442, claim | (11.8) and (11.10) are contradictory; for any `Π` the equilibrium offer is `c₀`, accepted | `claim_11_5_p` (no `c ≠ c₀` satisfies (11.8)-(11.9), including the case `g = g₀`), `claim_11_5_p_pbe` (every PBE: all types offer `c₀` and `d(c₀) = 1`) |
| pp. 442-443, claim | A PBE generating the path: off-path beliefs free; "worst" seller `Π̲` after every `c ≠ c₀`; buyer accepts iff `Π̲u(I₁ − p) + (1 − Π̲)u(I₂ − p + g) ≥ ū`; "the seller's expected profit is less than if he had proposed `c₀`" | printed beliefs FALSE: `claim_11_5_q_printed_false` (`warrExample`, over-insurance `g > g₀` profitable for type `Π̄`), `warrWorst`; true for `g ≤ g₀`: `footnote_11_25`; corrected PBE (`Π̲` for `g < g₀`, `Π̄` for `g > g₀`): `claim_11_5_q`, `warrBeliefs`, `warrDecide`, `warrDecide_opt` — correction 33 |
| p. 443, fn 25 | Concept from the discussion following Spence 1977 on perceptions of product quality; follows Grossman 1980; see Milgrom 1981b | verbal (citation); the footnoted inequality is `footnote_11_25` |
| (boundary) | Interior types needed: at `Π = 1` contracts `(p₀, g)` are as good as `c₀` | `warr_type_one` — correction 34 |

## §11.5.4 Signal Jamming (pp. 443-444)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 443, intro | Imperfect (not incomplete) information; a player garbles payoff-relevant information by an unobservable action | verbal |
| p. 443, model | Two firms, two periods; firm 1 chooses `S` or `T` (cost `c > 0`); firm 2's profit `H > 0 > L` with prior `α` on `H` if `S`, `L` for sure if `T`; firm 2 observes only its profit; period 2: stay (same profit) or exit (`0`); firm 1's gain from monopoly `g > c` | `SJParams`, `sjPayS`, `sjPayT`, `sjPost`, `sjStayL`, `sjNum`, `IsSJEq` (mixed strategies `y`, `z`), `sjEq_iff`, `sj_stays_after_H` (after `H` firm 2 stays); period-2 dominance of `S` built into the payoffs (verbal) |
| p. 443, fn 26 | Simplification of Fudenberg-Tirole 1986a; other signal-jamming games: Holmström 1983, Riordan 1985, Gibbons 1985 | verbal (citation) |
| p. 443, (11.11) | `S` is an equilibrium action ⇒ `c ≥ αg`; conversely `S` with "exit iff profit `L`" is a PBE | `eq_11_11` (iff, and the converse profile `(0, 1)`), `eq_11_11_exit` |
| p. 443, (11.12) | If `T` is the equilibrium action, firm 2 stays on `L` iff `αH + (1 − α)L ≥ 0`; if (11.12) holds `T` is not an equilibrium action; otherwise `T` is one iff `c < αg`; "`T` is an equilibrium action iff both 11.11 and 11.12 are violated" | `eq_11_12` (precise iff: `c ≤ αg` and `αH + (1 − α)L ≤ 0`), `eq_11_12_satisfied` (strict (11.12)), `eq_11_12_violated`; printed boundaries FALSE: `eq_11_12_printed_false` (`sjEx1`, `sjEx2`) — correction 37 |
| p. 443, claim | (11.11) violated and (11.12) satisfied ⇒ no pure-strategy equilibrium; existence (see §11.6) involves mixing | `claim_11_5_r` (with (11.12) strict; then both firms mix), `claim_11_5_r_boundary` (pure equilibrium at equality); existence `sj_exists` — correction 37 |
| p. 444, (11.13) | Firm 1 indifferent: `c = αzg`; unique `z ∈ (0, 1)` since (11.11) is violated | `eq_11_13`, `eq_11_13_unique` |
| p. 444, claim | Firm 2 indifferent on `L`: `ηH + (1 − η)L = 0`, `η = αy/(αy + (1 − α))` by Bayes (`Pr(L | H) = y`, `Pr(L | L) = 1`) | `claim_11_5_s` |
| p. 444, (11.14) | `αyH + (1 − α)L = 0`; unique `y ∈ (0, 1]` under (11.12) | `eq_11_14`, `eq_11_14_unique`, `sjYstar` |
| p. 444, claim | "There exists a unique equilibrium in this game" | `claim_11_5_t` (unique off the boundaries `c = αg`, `αH + (1 − α)L = 0`), regions `claim_11_5_t_S`, `claim_11_5_t_T`, `claim_11_5_t_mixed`, `claim_11_5_t_mixed_exists`, existence `sj_exists`; boundaries not unique: `claim_11_5_t_not_unique_c`, `claim_11_5_t_not_unique_num`, `sjEx1_boundary` — correction 38 |
| p. 444, claim | "Each of these four games has a unique equilibrium" | warranty: `claim_11_5_u` (unique outcome), beliefs not unique `claim_11_5_u_beliefs`, `warrExample_lt`; signal jamming: `claim_11_5_t`; reputation: `claim_11_5_d`, `claim_11_5_f` (continuum at equality `claim_11_5_e`); bargaining: `claim_11_5_l` (`claim_11_5_l_not_unique`, `claim_11_5_l_tie`) — correction 38 |
| p. 444, verbal | Dynamic games of incomplete/imperfect information plagued by multiplicity since Bayes' rule has no bite at zero-probability moves; refinements in §11.6 | verbal |
| p. 444, fn 27 | Leeway absent in the examples: predation (crazy always preys, so preying has positive probability; accommodating signals sane); bargaining ("refusing" positive probability for offers above `b̲`); warranty (Pareto-optimal action the same for all types); signal jamming (incumbent's move not observed) | `footnote_11_27_predation`, `footnote_11_27_predation_leeway` (pooling: belief after accommodation not pinned by Bayes, `repPool`), `footnote_11_27_warranty`, `footnote_11_27_sj`; bargaining: verbal (see `claim_11_5_k`, `claim_11_5_i`) — correction 39 |

## §11.6.1 Existence of Equilibrium (pp. 444-446)

All Lean names below are in `TIOGameTheoryManual/ExistenceRefinements.lean`.

| Source | Claim | Lean |
| --- | --- | --- |
| p. 444, verbal | Existence of Bayesian, perfect and perfect Bayesian equilibria by reinterpreting Nash existence | verbal (each reinterpretation is proved below) |
| p. 444, Theorem (Debreu 1952, special case) | `A_i` compact convex in a Euclidean space, `Π^i` continuous in `a`, quasi-concave in `a_i` ⇒ Nash equilibrium `a*` | `claim_11_6_a` (bridge to MWG `proposition_8_D_3`; needs `A_i` nonempty: `claim_11_6_a_needs_nonempty`) — correction 40 |
| p. 444, verbal | Debreu also allows feasible action sets depending on the others' actions | verbal (cited; not formalised) |
| p. 444, claim (Nash 1950) | Finite games: `Ã_i` homeomorphic to a simplex (compact, convex); `Π^i` linear in `a_i`, polynomial (continuous) in `a`; a mixed equilibrium exists | `claim_11_6_b` (compactness, convexity, continuity, linearity identity, existence via MWG `proposition_8_D_2`) |
| p. 444, claim | No pure equilibrium in matching pennies | `claim_11_2_f`, `claim_11_2_f_unique` (batch 1, `NashEquilibrium`) |
| pp. 444-445, verbal/cited | Continuum of actions; auctions, Cournot, location games may have discontinuous or non-quasi-concave payoffs; Dasgupta-Maskin 1986 sufficient conditions for pure (quasi-concave) and mixed equilibria | OPEN: Dasgupta-Maskin's existence theorems for discontinuous games are only cited; neither MWG nor this library has them |
| p. 445, verbal | Remaining existence results assume finitely many pure strategies and types | verbal (finiteness is a hypothesis of every theorem below) |
| p. 445, §11.6.1.1 claim | Transform into a game of `∑_i |T_i|` incarnations; finite ⇒ mixed equilibrium; its equilibria are equilibria of the original game | `claim_11_6_c` (mixed equilibrium of the incarnation game `bayesAgentForm` by MWG `proposition_8_D_2`; pure equilibria of it are exactly MWG's Bayesian Nash equilibria, via `claim_11_4_a`; MWG `BayesianGame.exists_mixed_BNE`) |
| p. 445, §11.6.1.2 claim | Perfect information: Kuhn's backward-induction algorithm constructs a perfect equilibrium | `claim_11_6_d` (bridge to MWG `proposition_9_B_2`); see also `kuhn_algorithm` (batch 3) |
| p. 445, §11.6.1.2 verbal | General existence of perfect equilibrium follows from the PBE proof; simpler proofs for almost perfect information | verbal (PBE/sequential existence: `claim_11_6_pbe_exists`) |
| p. 445, §11.6.1.3 claim | "Trembling hand" perfect (Selten 1975) ⊂ sequential (Kreps-Wilson 1982) ⊂ PBE; existence of PBE and sequential equilibrium as by-products | `claim_11_6_thp_sequential_pbe` (MWG `isSequentialEq_of_isEFTHP` + `remark_11_5_sequential`), `claim_11_6_pbe_exists` (MWG `exists_isEFTHP`); perfect recall and nature with full support assumed (MWG's hypotheses) |
| p. 445, definition | Totally mixed strategies `Ã_i⁰ = {σ_i ∈ ℝ^{|A_i|} : ∑ σ_i(a_i) = 1, σ_i(a_i) > 0}` (printed `σ_1` for `σ_i`) | `tTotallyMixed`, `mem_tTotallyMixed_iff` (bridge to MWG `IsTotallyMixed`) — correction 41 (misprint) |
| p. 445, (11.15) | `max_{σ_i} Π^i(σ_i, σ_{−i})` s.t. `σ_i(a_i) ≥ ε(a_i)`, `0 < ε(a_i) < ε` | `IsEq1115`, `eq_11_15` (all players solve (11.15) iff MWG `IsPerturbedNash`) — correction 42 |
| p. 445, definition | `ε`-perfect equilibrium: totally mixed profile solving (11.15) for some trembles `0 < ε(a_i) < ε`; a Nash equilibrium of a constrained game | `IsEpsPerfect`, `eq_11_15` |
| p. 445, claim | For given `{ε(a_i)}` an `ε`-perfect equilibrium exists by Debreu's theorem (strategy sets compact convex subsets of simplices) | `claim_11_6_e` (with `∑_{a_i} ε(a_i) < 1`), `claim_11_6_e_needs_sum` (no solution when the sum exceeds 1) — correction 42 |
| p. 445, definition | "Trembling hand" perfect equilibrium: a limit of `ε`-perfect equilibria as `ε → 0` | `IsTTHP`, `isTTHP_iff_isTHP` (bridge to MWG Definition 8.F.1 `IsTHP`) |
| p. 445, claim | Such a limit exists (compactness); any limit is a Nash equilibrium (continuity and (11.15)) | `claim_11_6_f` (existence via MWG `exercise_8_F_3`), `claim_11_6_f_nash` (own proof that every limit is a Nash equilibrium) |
| p. 445, Remark 1 | Agents' normal form: each information set a distinct player; independent trembles; "trembling hand" perfection refers to this refinement (Fudenberg-Tirole 1986c) | `remark_11_6_1` (MWG `exists_isEFTHP`, Definition 9.BB.1 `IsEFTHP` on MWG's `agentNF`); "fewer equilibria" verbal |
| pp. 445-446, Remark 2 | A "trembling hand" perfect equilibrium is a PBE; Bayes' rule bites everywhere in the perturbed game | `remark_11_6_2` (perfect recall, nature with full support) |
| p. 446, Remark 2, Game 1 | If player 1 plays `R` with probability `≥ ε(R) > 0`, player 2 puts maximal weight on `r` after `R`; `ℓ` is not a limit of optimal reactions | `claim_11_6_g_tremble` (in every perturbed equilibrium of Game 1's normal form, player 2's strategies other than `a₂³` get their minimum weight) |
| p. 446, Remark 2, Game 1 | On the normal form of Game 1 Selten's construction yields only the unique perfect equilibrium; noncredible threats are not part of a THP | `claim_11_6_g` (MWG `IsTHP game1 σ ↔ σ = (R, a₂³)`), `claim_11_6_g_tirole` (Tirole's `IsTTHP`); helper `mixedWeaklyDominated_pureMixed` |
| p. 446, Remark 3 | Kreps-Wilson consistency: PBE strategies and beliefs are the limit of totally mixed strategies with Bayes-consistent beliefs; optimality only in the limit | `IsSigConsistent` (the signalling-game form of MWG Definition 9.C.4(ii) `IsConsistent`); MWG `IsSequentialEq` in general |
| p. 446, Remark 3 | In the signalling game of §11.6.2.1 the consistency criterion has no bite | `remark_11_6_3` (every PBE assessment with a positive prior and finitely many messages is consistent), instance `exSig_isSigConsistent` |
| p. 446, Remark 3 | In general games consistency ties beliefs across players and information sets | verbal |
| p. 446, Remark 3 (cited) | Kreps-Wilson: sequential and "trembling hand" perfect equilibria coincide for almost all games | OPEN: generic coincidence (Kreps-Wilson 1982, a semi-algebraic genericity argument) is only cited; MWG proves only THP ⇒ sequential (`isSequentialEq_of_isEFTHP`) |

## §11.6.2 Refinements and §11.6.2.1 The Signaling Game (pp. 446-448)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 446, verbal | Multiplicity of equilibria in dynamic games with incomplete information; off-path beliefs; leeway gives a continuum of PBE; coordination doubts; "nearly a dozen refinements" | verbal |
| p. 446, fn 28 | Fudenberg-Tirole 1986c, Cho-Kreps 1987 | citation |
| p. 447, model | Signalling game: sender's type `t₁ ∈ T₁` (prior `p₁`), action `a₁ ∈ A₁`; receiver observes `a₁` and chooses `a₂ ∈ A₂`; payoffs `Π^i(a₁, a₂, t₁)`; posterior `p̃₁(t₁ | a₁)` | `TSigGame` (finite `T₁`, arbitrary `A₁`, `A₂`), `TSigGame.toMWG` (MWG Ch 13 App A `SignalingGame` with one responder), `TSigGame.expPay2` |
| p. 447, definition | PBE: (P₁) `a₂*(a₁) ∈ argmax ∑ p̃₁ Π²`, (P₂) `a₁*(t₁) ∈ argmax Π¹(a₁, a₂*(a₁), t₁)`, (B) Bayes' rule when applicable | `TSigGame.IsSigPBE`, `sigBayesAt`, `isSigPBE_iff_mwg` (bridge to MWG Ch 13 App A `SignalingGame.IsPBE`), `TSigGame.IsSigPBE.mem_BRon`; mixed sender strategies: `TSigGame.IsSigHybridPBE`, `isSigHybridPBE_of_pure`, instance `exSig_isSigHybridPBE` — correction 48 |
| p. 447, claim | (P₁), (P₂) perfectness; (B) Bayes; off path Bayes' rule has no bite and any posterior is admissible | `claim_11_6_offpath`; on the path the posterior is pinned down: `claim_11_6_onpath` |
| p. 447, Definition 1, (11.16) | `a₁` weakly dominated by `a₁'` for `t₁`: `Π¹(a₁, a₂, t₁) ≤ Π¹(a₁', a₂', t₁)` for all `a₂, a₂'`, one strict; weakly dominated if by some `a₁'` | `TSigGame.WeakDomBy`, `TSigGame.WeakDom`; `eq_11_16_strict` (MWG (13.AA.1) `DominatedFor` = all inequalities strict), `eq_11_16` (MWG strict ⇒ Tirole weak), `eq_11_16_not_strict` (converse fails) |
| p. 447, definition | `J = {t₁ : a₁ weakly dominated for t₁}`; reasonable restriction: support `T₁ − J`, i.e. `∑_{t₁ ∈ J} p̃₁(t₁ | a₁) = 0` | `TSigGame.domTypes`, `sig_reasonable_iff` |
| p. 447, verbal | Restricting beliefs reduces potential off-path payoffs, makes equilibria harder to sustain | verbal |
| p. 447, definition | `BR(p̃₁, a₁) = argmax_{a₂} ∑ p̃₁(t₁)Π²(a₁, a₂, t₁)` | `TSigGame.BR`, `toMWG_nash_iff` |
| p. 448, definition | `BR(I, a₁) = ⋃_{p̃₁(I) = 1} BR(p̃₁, a₁)`; `BR(T₁, a₁)` all potential best reactions | `TSigGame.BRon`, `isBeliefOn_iff_mass` (`p̃₁(I) = 1` iff concentrated on `I`), `mem_eqResponses_iff` (bridge to MWG `eqResponses`) |
| p. 448, definition | Stronger restriction: Definition 1 with `a₂ ∈ BR(T₁, a₁)`, `a₂' ∈ BR(T₁, a₁')`; "this increases the number of weakly dominated strategies" | `TSigGame.WeakDomByBR`, `claim_11_6_stronger` (weak inequalities carry over; all-strict dominance carries over), `claim_11_6_stronger_printed_false` — correction 43 |
| p. 448, verbal | Requiring best responses is in the spirit of iterated dominance | verbal |
| p. 448, Definition 2, (11.16') | `a₁` equilibrium weakly dominated for `t₁`: `Π¹(a₁, a₂, t₁) ≤ Π^{1*}(t₁)` for all `a₂ ∈ BR(T₁, a₁)`, one strict; intuitive criterion (Kreps 1984, Cho-Kreps 1987) | `TSigGame.EqWeakDom`, `TSigGame.eqPay` (`Π^{1*}`), `eq_11_16_prime` (bridge: MWG (13.AA.3) `EqDominated` = all strict), `eq_11_16_prime_of_mwg` |
| p. 448, fn 29 | Banks-Sobel 1987, Cho-Sobel 1987, McLennan 1985, Cho-Kreps on Kohlberg-Mertens stability, Cho 1986, Farrell 1985, Grossman-Perry 1986, Okuno-Postlewaite 1986 | citation |
| p. 448, definition | `J` = types for which `a₁` is equilibrium weakly dominated; restrict beliefs to `T₁ − J` (but fn 32); rationale: types in `J` have no incentive to play `a₁` | verbal (the set is `{t | G.EqWeakDom uS a t}`; fn 32 belongs to batch 7) |
| p. 448, claim | "A weakly dominated strategy is automatically an equilibrium weakly dominated strategy" | `claim_11_6_h` (the weak inequalities, in every PBE), `claim_11_6_h_strict` (all-strict dominance ⇒ Definition 2, through MWG `eqDominated_of_dominated`), `claim_11_6_h_printed_false` — correction 44 |
| p. 448, verbal | `T₁ − J` may be empty, so the criterion restricts beliefs only under a further condition | `claim_11_6_reasonable_empty` (no belief satisfies the Definition-1 restriction when `J = T₁`), `eq_11_17_vacuous` |
| p. 448, (11.17) | Cho-Kreps: restrict beliefs to `T₁ − J` when for all `a₂ ∈ BR(T₁ − J, a₁)` some `t₁ ∈ T₁ − J` has `Π¹(a₁, a₂, t₁) > Π^{1*}(t₁)` | `TSigGame.CKCond`, `eq_11_17` (a PBE violating MWG's (13.AA.4) at an off-path action with `Θ** ≠ ∅` fails Tirole's criterion), instance `eq_11_17_example` (pooling PBE of the two-type game `exCK`, with `exCK_isSigPBE`, `exCK_expPay2`) |
| p. 448, definition | Intuitive criterion: no off-path `a₁` and subset `J` with `a₁` (equilibrium) weakly dominated for all types in `J` and (11.17) | `TSigGame.FailsICPrinted` (as printed), `TSigGame.FailsIC` (with `T₁ − J ≠ ∅`), `claim_11_6_ic_printed_false` — corrections 45, 46 |
| p. 448, claim (cited) | For finite games a PBE failing the intuitive criterion is not in a Kohlberg-Mertens stable component; hence an equilibrium satisfying it exists | OPEN: Kohlberg-Mertens stability and its existence theorem are not formalised (MWG does not have them); `claim_11_6_ic_printed_false` shows the printed criterion would contradict this existence |
| p. 448, fn 30 | Kreps 1984, Cho-Kreps 1987; Cho-Sobel 1987: under single crossing and a common ordering of receiver responses the signalling game has a unique stable equilibrium (selected by eliminating equilibrium-dominated strategies) | OPEN: Cho-Sobel's uniqueness theorem (stability, D1) is only cited; instances in Examples 1-2 are batch 7 |

## §11.6.2.2 Examples: Example 1, Spence education signalling (pp. 448-450)

Lean names in `TIOGameTheoryManual/SignalingExamples.lean` unless stated.

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 448-449, Example 1 model | Worker chooses `a₁ = (e, w) ⊂ ℝ²`, `e ≥ 0`; firm accepts/refuses, `A₂ = {yes, no}`; types `0 < L < H`, prior `p₁(L) = α`; `M = αL + (1 − α)H`; posterior `η(a₁)`; cost `e/t₁`, `Π¹ = w − e/t₁` | `spence` (an instance of `TSigGame`; refused worker gets `−e/t₁`, correction 49), `spTy`, `spPrior`, `spBelief`, `spMean`, `spence_pay1_true`, `spence_pay1_false`, `spence_expPay2` |
| p. 449, verbal | The passive firm represents bidding by several firms | verbal (bridge to MWG's Bertrand-bidding model: `spenceMWG`, `spenceMWG_valid`) |
| p. 449, verbal | Education does not affect productivity; single crossing / sorting / Spence-Mirrlees condition | verbal (built into `spence`; single crossing is `spenceMWG_valid`'s `sc` field and `claim_11_6_j`) |
| p. 449, Figure 11.13 | Indifference curves of `L` steeper than those of `H` (slopes `1/L > 1/H`); points `A`, `B` | `claim_11_6_j`, `figure_11_13` |
| p. 449, claim | The firm accepts only if `w ≤ E(t₁ | a₁)`; any `w ≤ L` always accepted, any `w > H` always refused | `claim_11_6_k_BR`, `claim_11_6_k` (accepting is a best response for `w ≤ L`, the only one for `w < L`; refusing the only one for `w > H`), `spence_pbe_accept`, `spence_BRon_bounds` — correction 50 |
| p. 449, definition | Separating equilibrium: types choose different education; type `t₁` receives wage `t₁` | `spSep`, `spSepη`; in every separating PBE `w(L) = L` (`claim_11_6_l`) and `w(H) ≤ H` (`claim_11_6_m_IC`) |
| p. 449, fn 31 | Equilibria with `E(t₁ | a₁) > w(a₁)` exist but fail the refinement criteria | `footnote_11_31` (pooling at `(0, L)` is a PBE with `E = M > L`, it fails the intuitive criterion, and every PBE satisfying the criterion pays each type its productivity) |
| p. 449, claim | In a separating equilibrium `e(L) = 0` | `claim_11_6_l` (`a₁*(L) = (0, L)` in every separating PBE, `0 < α < 1`) |
| p. 449, definition | `0 < s < r` with `L = H − s/L`, `L = H − r/H` | `spS`, `spR`, `spS_spR` |
| p. 449, claim | A separating PBE has `e ∈ [s, r]` (incentive constraints `L ≥ H − e/L`, `H − e/H ≥ L`) | `claim_11_6_m` (when `w(H) = H`), `claim_11_6_m_IC` (in general `L(w(H) − L) ≤ e(H) ≤ H(w(H) − L)`) — correction 51; MWG bridge `claim_11_6_m_mwg` (MWG `separating_interval`) |
| pp. 449-450, claim | Conversely any `e ∈ [s, r]` is part of a PBE with `η(e') = 1` for `e' ∉ {0, e}`: a continuum of separating equilibria | `claim_11_6_m_converse`, `spSep_isSigPBE` (with `spence_isSigPBE_of`, `spence_bayes_sep`) |
| p. 450, claim | Only one separating equilibrium survives elimination of weakly dominated strategies (`e > s` dominated by `e = 0` for `L`; `η(e) = 0` on `(s, r]`); the least-cost level `s` | `claim_11_6_n` (Definition 1 with best responses: among `e ∈ [s, r]` exactly `e = s` survives), `claim_11_6_n_literal` (Definition 1 literally: `e` survives iff `e ≤ LH`), `claim_11_6_n_printed_false`; machinery `TSigGame.WeakDomBR`, `sigRespectsDom`, `TSigGame.SurvivesDom`, `spence_weakDom_iff`, `spence_weakDomBR_bound`, `spence_weakDomBR_of`, `spence_survives_of`, `spence_not_survives_of`; MWG bridge `claim_11_6_n_mwg` (MWG `refined_separating`) — correction 52 |
| p. 450, claim | The least-cost separating equilibrium also satisfies the intuitive criterion | `claim_11_6_s` (first conjunct) |
| p. 450, definition/claim | Pooling: both choose `e`, wage `M`; best supported by `η(e') = 1`; most profitable deviation `e' = 0`; pooling iff `M − e/L ≥ L` and `M − e/H ≥ L`; continuum `[0, v]`, `0 < v < s` | `spPool`, `spPoolη`, `spPool_isSigPBE`, `claim_11_6_o_iff` (any pooling demand `(e, w)`: iff `w ≤ M` and `w − e/L ≥ L`), `claim_11_6_o` (`w = M`: iff `e ≤ v`, `0 < v < s`), `spV`; MWG bridge `claim_11_6_o_mwg` (MWG `pooling_interval`) |
| p. 450, claim | Simple elimination of weakly dominated strategies does not reduce the set of pooling equilibria | `claim_11_6_p` (true for the literal Definition 1 when `H ≤ 2L`), `claim_11_6_p_literal` (literal: survives iff `H − L ≤ w − e/H`), `claim_11_6_p_literal_false` (literal, `L = 1`, `H = 10`, `α = 1/2`: reduced), `claim_11_6_p_BR` (best responses: survives iff `H − s/H ≤ w − e/H`), `claim_11_6_p_BR_M` (with `w = M`: iff `e ≤ (H − L)(L − αH)`), `claim_11_6_p_printed_false` (best responses: pooling at `(v, M)` eliminated for every `0 < α < 1`) — correction 53 |
| p. 450, claim | The intuitive criterion eliminates all pooling equilibria: at `A`, the deviation `B = (e + δe, w + δw)`, `δe/H < δw < δe/L`, is equilibrium dominated for `L`, not for `H`; `η(B) = 0`; accepted since `w ≤ M < H`; `H` prefers `B` | `claim_11_6_q` (every pooling PBE with `α > 0`, any pooled wage), `spence_failsIC_of_dev`, `figure_11_13` |
| p. 450, fn 32 | Stiglitz's critique: if the firm believes `H`'s speech, `A` signals `L` | verbal |
| p. 450, claim (cited) | The intuitive criterion does not always eliminate all pooling equilibria (limit pricing, Fudenberg-Tirole 1986c; bargaining) | OPEN: cited counterexamples (Fudenberg-Tirole 1986c's limit-pricing game, bargaining games) are not given in the text and not formalised |
| p. 450, claim | In this game the intuitive criterion selects a unique pure-strategy equilibrium | `claim_11_6_s` (the least-cost separating PBE satisfies the criterion; every PBE satisfying it, `0 < α < 1`, has `a₁*(L) = (0, L)`, `a₁*(H) = (s, H)`) |
| p. 450, fn 33 | Riley 1979: alternative selection | citation |
| p. 450, claim + fn 35 | The intuitive criterion also disposes of the mixed (hybrid, semi-separating) equilibria; "duplicate the reasoning for pooling" | `footnote_11_35` (every hybrid PBE with an action sent by both types fails the hybrid criterion `TSigGame.FailsICHybrid`; via `spence_failsICHybrid_of_dev`; pure case `failsICHybrid_pure_iff`; payoffs well defined `TSigGame.IsSigHybridPBE.exists_eqPay`); semi-separating instance `footnote_11_35_instance` (`spHybA`, `spHybB`, `spHybσ`, `spHybη`, `spHybA_ne_B`) |
| p. 450, fn 34 | The selected equilibrium is discontinuous in beliefs: `α = 0` gives no education and wage `H`; for `α > 0`, `H` invests `s`, constant in `α`, not converging to `0` | `footnote_11_34` (common knowledge of `H`: pooling at `(0, H)` is a PBE and `(0, H)` is `H`'s unique best action; for every `0 < α < 1` the criterion selects `e(H) = s = L(H − L) > 0`) — correction 55 |
| p. 450, fn 34 (cited) | Discontinuity is a general property of Spencian signalling (Fudenberg et al. 1986) | citation |
| p. 450, verbal | An IO example with a very similar structure follows | verbal |

## §11.6.2.2 Examples: Example 2, Gal-Or limit pricing (pp. 450-452)

Lean names in `TIOGameTheoryManual/SignalingExamplesTwo.lean`.

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 450-451, Example 2 model | Sequential Cournot: firm 1 chooses `q₁`, firm 2 observes it and chooses `q₂`; `Π^i = [t₁ − (q₁ + q₂)]q_i` | `galOr` (quantities in `ℝ`, correction 56), `galOr_expPay2`, `galOr_pay_E` |
| p. 451, claim | Full information: `R₂(q₁) = (t₁ − q₁)/2`; `q₁ = t₁/2`, `q₂ = t₁/4`; `Π¹ = t₁²/8`, `Π² = t₁²/16` | `claim_11_6_t` |
| p. 451, model | `t₁ ∈ {L, H}` known to firm 1, prior `α`, posterior `η(q₁)` | `galOr` with `spPrior`, `spBelief` |
| p. 451, claim | Firm 2's reaction `R₂(q₁) = {η L + (1 − η)H − q₁}/2` grows with the belief that demand is high; firm 1 wants to convince firm 2 that demand is low | `claim_11_6_u`, `claim_11_6_u_mono`, `galResp`, `galOr_isSigPBE_of`, `galOr_pbe_resp`; "wants to convince": verbal |
| p. 451, claim | Monotonicity: adding the two incentive constraints gives `(q₁' − q₁)(H − L) ≥ 0` | `claim_11_6_v`, `claim_11_6_v_pbe` (in every PBE `a₁*(L) ≤ a₁*(H)`) |
| p. 451, fn 36 | Spence-Mirrlees condition `∂/∂t₁(∂Π¹/∂q₁) > 0`; monotonicity holds in a much larger class of games | `footnote_11_36` (derivatives and increasing differences in this game); the general class is verbal |
| p. 451, numerical | Conditions hold for `H = 4`, `L = 3`, `α = 0.8` | `eq_11_19`, `claim_11_6_y` (`s = 1`), `claim_11_6_z` (`r = (3 − √5)/2`), `claim_11_6_cc_example` |
| p. 451, claim + fn 37 | In a separating equilibrium `H` plays its full-information quantity `H/2`: its profit at `q₁` is `≤ (H/2)(H − H/2 − (H − H/2)/2) ≤ (H/2)(H − H/2 − (t̃₁(H/2) − H/2)/2)` | `claim_11_6_w` (every separating PBE, `0 < α < 1`), `footnote_11_37` |
| p. 451, verbal | `L` does not want `H/2` (not profit maximising; conveys high demand) | verbal (`claim_11_6_w` gives `a₁*(L) ≠ H/2`) |
| p. 451, (11.18) | `H` does not mimic `L`: `H²/8 ≥ q₁(H − q₁ − (L − q₁)/2)` | `eq_11_18` (every separating PBE) |
| p. 451, (11.19) | Assume (11.18) violated at `L/2`: `H²/8 < (L/2)(H − 3L/4)` | `eq_11_19` (holds at `H = 4`, `L = 3`), `claim_11_6_x` |
| p. 452, claim | (11.19) holds if `L` is close to `H`; intuition | `claim_11_6_x` (precisely: iff `L > H/3`) — correction 57; intuition verbal |
| p. 452, claim | (11.19), monotonicity and concavity imply `q₁(L) ≤ s < L/2`, `s` the smallest root of (11.18); `s = 1` for `H = 4`, `L = 3` | `claim_11_6_y`, `galS`, `galS'`, `galS_factor`, `galS_props` |
| p. 452, (11.20) | Necessary: `q₁(L − q₁ − (L − q₁)/2) ≥ max_x x(L − x − (H − x)/2)` | `eq_11_20` (with `H ≤ 2L`), `eq_11_20_max` (`max = (2L − H)²/8`) — correction 56 |
| p. 452, claim | (11.20) and the previous analysis give `q₁ ∈ [r, s]`; `r ∈ (0, 1)` for `H = 4`, `L = 3` | `claim_11_6_z`, `galR`, `galR'`, `galR_factor` |
| p. 452, claim | Conversely any `q₁ ∈ [r, s]` is `L`'s output in a separating PBE (high demand believed after `q₁' ∉ {q₁, H/2}`); a continuum | `claim_11_6_aa`, `galSep`, `galSepη` |
| p. 452, claim | Elimination of weakly dominated strategies leaves the unique least-cost separating equilibrium at `s` (`q₁ < s` dominated by `H/2` for `H`) | `claim_11_6_bb` (Definition 1 with best responses), `galOr_domBR_H_of`, `galOr_not_domBR_L`, `galOr_domBR_H_bound`, `galOr_L_le_s`, `galSurvη`; literal reading: `galOr_not_weakDom`, `claim_11_6_bb_literal`, `claim_11_6_bb_printed_false` — correction 58 |
| p. 452, claim | Pooling: posterior mean `M`; profit `q₁(t₁ − q₁ − (M − q₁)/2) = q₁(t₁ − M/2 − q₁/2)`; best supported by "high demand" after `q₁' ≠ q₁` | `galOr_pool_payoff`, `galPool`, `galPoolη` |
| p. 452, (11.21)-(11.22) | `q₁` is a pooling output iff `q₁(L − M/2 − q₁/2) ≥ max_x x(L − x − (H − x)/2)` and `q₁(H − M/2 − q₁/2) ≥ H²/8` | `eq_11_21_22` (with `H ≤ 2L`) — correction 56 |
| p. 452, claim | (11.22) defines an interval containing `H/2`; (11.21) an interval to the right of `r`; for `H = 4`, `L = 3`, `α = 0.8` it contains `H/2`; pooling outputs form an interval containing `H/2` | `claim_11_6_cc`, `claim_11_6_cc_example` (exactly `[2.4 − √1.76, 1.4 + √0.96]`, containing `2`) |
| p. 452, (11.23) | Smallest root `q₁' < q₁` of `q₁'(H − q₁' − (L − q₁')/2) = q₁(H − q₁ − (M − q₁)/2)` | `eq_11_23`, `galQ'`, `galOr_pool_facts` |
| p. 452, claim | `q₁' − ε` is equilibrium dominated for `H` but not `L`; beliefs on `L`; `L` prefers it: no pooling output survives the intuitive criterion | `claim_11_6_dd` (every pooling PBE, `0 ≤ α < 1`), `galOr_failsIC_of_dev` |

## Exercises 11.13-11.14 and Answers (pp. 452-453, 456-457)

Lean names in `TIOGameTheoryManual/SignalingExamplesThree.lean`.

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 452-453, Exercise 11.13 model | Continuum of types on `[L, H]`; separating `q₁ = Q₁(t₁)`, `Q₁` strictly increasing and differentiable, inverse `T` | `ex13Pay` (profit of type `t₁` when firm 2 infers `T(q₁)`), `answer_11_13_i` |
| p. 452, Exercise 11.13 (i) | `q₁T'(q₁) = T(q₁) − 2q₁` | `exercise_11_13_i` (from local optimality and differentiability; `ex13Pay_hasDerivAt`), instance `exercise_11_13_i_example` |
| p. 453, Exercise 11.13 (ii) | Boundary condition; check `T(q₁) = [2 + 2 ln((H/2)/q₁)]q₁` | `exercise_11_13_ii` (`T(H/2) = H`, derivative `2 ln((H/2)/q₁)`, the ODE), `exT` |
| p. 453, Exercise 11.13 (iii) | `T(s) > L`, `s` the least-cost separating output of the discrete case | `exercise_11_13_iii` (all `0 < L < H`; hence the continuum `L`-output is `< s`), `log_ge_two_mul_div`, `galS_lt_half`, `exT_mono` |
| p. 456, Answer 11.13 (i) | `q₂ = (T(q₁) − q₁)/2`; FOC at `t₁ = T(q₁)` gives the ODE; SOC "easily checked" | `answer_11_13_i`, `exercise_11_13_i`, `answer_11_13_soc` (each type's output is optimal over `(0, H/2)` for the solution of (ii)) |
| p. 456, Answer 11.13 (ii) | `H` might as well choose `H/2`: `T(H/2) = H` | `exercise_11_13_ii` |
| pp. 456-457, Answer 11.13 (iii) | `H = 4`, `L = 3`: `s = 1`, `T(1) = 2 + 2 ln 2 > L`; more incentive constraints with many types, `L` needs even lower output | `answer_11_13_iii`; general statement `exercise_11_13_iii` (second conjunct); the chain-of-constraints intuition is verbal |
| p. 453, Exercise 11.14 intro | Chapter 4: under certainty the manufacturer charges marginal cost and captures profit by the franchise fee; with private information it may charge more for signalling | verbal (the claims are `exercise_11_14_i`, `exercise_11_14_ii`) |
| p. 453, Exercise 11.14 model | Two-part tariff `T(q) = A + p_w q`; demand `q = t₁ − p`; retailer accepts/refuses then sets `p`; accepts iff expected profit `≥ 0` | `exFr` (reduced form after the retail stage), `exercise_11_14_retail`, `exFrV`, `exFr_BR`, `exFrResp` |
| p. 453, Exercise 11.14 (i) | Full information: `p_w = c`, `A = (t₁ − c)²/4` | `exercise_11_14_i` |
| p. 453, Exercise 11.14 (ii) | `t₁ ∈ {L, H}` private; retailer learns `t₁` after signing; type `L` charges `p_w = c`, type `H` `p_w > c`; `p_w` nondecreasing in `t₁`; separating and pooling; dominance and intuitive criterion | `exercise_11_14_ii_mono`, `exercise_11_14_ii_sep`, `exercise_11_14_ii_pool`, `exLCS`, `exLCSη`, `exXs`, `exXs_props`, `exLCS_isSigPBE`, `exercise_11_14_ii` (the least-cost separating PBE satisfies the criterion; every PBE satisfying it has `p_w(L) = c < p_w(H)`), `exFr_pbe_facts`, `exFr_failsIC_of_dev` — correction 59 |
| p. 453, fn 38 | Exercise stems from discussions with Eric Maskin | citation |
| p. 457, Answer 11.14 (i) | Retailer maximises `(p − p_w)(t₁ − p) − A`: `A(p_w) = (t₁ − p_w)²/4`, `p(p_w) = (t₁ + p_w)/2`; manufacturer maximises `A(p_w) + (p_w − c)(t₁ − p_w)/2` | `exercise_11_14_retail`, `exercise_11_14_i` |
| p. 457, Answer 11.14 (ii) | Monotonicity from the two IC constraints; `L` revealed so `p_w = c`; `H` proves high demand by `p_w > c`; pooling eliminated by a contract with slightly higher `p_w` and lower `A` that `H` but not `L` prefers | `exercise_11_14_ii_mono`, `exercise_11_14_ii_sep`, `exercise_11_14_ii_pool` (exactly this deviation), `exercise_11_14_ii`; the economic explanation is verbal |
| p. 457, Answer 11.14 | No other Answer material for Exercise 11.14 is printed | verbal (confirmed on the page image) |

## References (pp. 457-459)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 457-459 | References | verbal (bibliographic) |

## Review Exercises

Lean names in `TIOGameTheoryManual/ReviewExercises.lean`. Only Review Exercise 39 is first-tagged [11]; 36 [9], 37 [9], 38 [9, 11] belong to Ch 9; 40-43 are untagged discussion exercises (not owned).

| Source | Claim | Lean |
| --- | --- | --- |
| p. 470, Exercise 39 intro | Increasing vs decreasing stakes in repeated relationships with asymmetric information (Sobel 1985; Fudenberg); "meditate on the difference" | verbal (the two models: `LendModel`/`LoanCont`/`LoanPBE` and `CSChain`; entrant values `review_exercise_39_iii_values`) |
| pp. 470-471, Increasing Stakes model | Lender pays `C(A)`, `C(0) = 0`, `C'(0) = 0`, `C'(A) > 0` for `A > 0`, `C'' > 0`; borrower defaults (keeps `A`) or reimburses; honest (prob `x₁`) always reimburses, dishonest maximises; `C'(A*) = 1`, `C'(A**) = x₁` | `LendModel` (instance `lendExample`, `C = A²/2`), `lend_C'_lt`, `lend_tangent`, `lend_argmax`; last period `LastLoan` (`lastLoan_σ`, `lastLoan_eq`, `lastLoanOf`) |
| p. 471, Exercise 39 (i) | Interpret `A*` and `A**` | `review_exercise_39_i` (`A*` uniquely maximises `A − C(A)`: efficient loan / honest borrower; `A**` uniquely maximises `x₁A − C(A)`; `0 < A** < A*`), `review_exercise_39_i_oneshot` (one-period equilibrium loan is `A**`, dishonest defaults); interpretation verbal |
| p. 471, Exercise 39 (ii) | Two periods, `A₁ ≥ 0` then `A₂ ≥ 0`, default observed, `δ < 1`: in equilibrium `A₂ = A₁/δ` after reimbursement and `A₂ = 0` otherwise | corrected: `review_exercise_39_ii` (`A₂ = 0` after default, `A₂ = min(max(A₁/δ, A**), A*)` after reimbursement, in every continuation PBE `LoanCont`), `review_exercise_39_ii_iff` (`A₂ = A₁/δ` iff `δA** ≤ A₁ ≤ δA*`), `review_exercise_39_ii_exists`; counterexamples `review_exercise_39_ii_false` (every PBE `LoanPBE` of `lendExample` has `A₁ = 1/2`, `A₂ = 1 ≠ A₁/δ = 5`; a PBE exists), `review_exercise_39_ii_false_subgame` — correction 61 |
| p. 471, Exercise 39 (ii) hint | For `A₁ ≤ δA**`, `A₁` is always reimbursed; for `A₁ ≥ δA*` it is not reimbursed by the dishonest type; what happens for `δA** < A₁ < δA*`? | `review_exercise_39_ii_low` (`ρ = 1`, `A₂ = A**`), `review_exercise_39_ii_high` (`ρ = 0`, `x₂ = 1`, `A₂ = A*`), `review_exercise_39_ii_mid` (`0 < ρ < 1`, `A₂ = A₁/δ`, `x₂ = C'(A₁/δ)`), `loanCont_spec` |
| p. 471, Exercise 39 (ii) | The lender's choice of `A₁` (not asked) | not asked; the whole game is `LoanPBE`, solved only for `lendExample` (`review_exercise_39_ii_false`) |
| p. 471, Decreasing Stakes model | Chain store of Exercise 11.12, two periods, two markets; sane incumbent (prob `1 − x₁`) with Figure 11.12 payoffs in the small market, doubled in the big one; tough incumbent always preys; `δ = 1`, `x₁ < 1/2`; one market per period, entrant chooses the order | `CSChain` (period-1 choice), `CSFirst` (first market entered), `CSLast` (last market; reuses `csGain`, `figure_11_12`), `csLast_bridge` (last-market payoffs are `m · csVals 1 p` of Exercise 11.12), `csLast_y`, `csLast_entVal` — correction 62 (modelling) |
| p. 471, Exercise 39 (iii) | The entrant enters the big market in the first period and (possibly) the small market in the second | `review_exercise_39_iii` (for `0 < x₁ < 1/2`, in every PBE `pB = 1`, sane incumbent acquiesces in the big market, small market entered iff the incumbent acquiesced), `review_exercise_39_iii_exists`, `review_exercise_39_iii_values` (`3 − 5x₁` big first, `3 − 8x₁` small first via `csFirst_small`, `2(1 − 2x₁)` waiting), `csFirst_big`; boundary `review_exercise_39_iii_zero` — correction 63 |
