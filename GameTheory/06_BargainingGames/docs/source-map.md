# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 7,
"Bargaining Games", pp. 117-131 (chapter body pp. 117-131, Notes p. 131; the chapter has no
footnotes and no numbered definitions, lemmas or corollaries). Printed pages; Lean names relative
to `OR.BargainingGames` (names from project 05, `OR.PerfectInformation`, and from MWG Chapters 9
and 22, `MWG.DynamicGames` and `MWG.WelfareBargaining`, are marked as such where they appear).
Covered: the bargaining game of alternating offers as an extensive game with perfect information
of project 05 (histories of types I-IV, preferences over `(X × T) ∪ {D}` satisfying the four
unnamed conditions of p. 119, here C1-C4, discounted representations, split-the-pie), its Nash
equilibria and the one deviation property for the infinite game (§7.2, Exercise 123.1);
assumptions A1-A4, the existence and the Shaked-Sutton characterisation of the subgame perfect
equilibrium (Proposition 122.1, with every step of the proof), sufficient conditions for A4,
Example 125.1 with bridges to MWG Chapter 9 (linear split-the-pie) and Chapter 22 (concave
utilities), and fixed per-period costs (Exercise 125.2) (§7.3.1); efficiency, stationarity, the
first mover advantage and the comparative statics of impatience (Proposition 126.1) (§7.3.2);
one proposer (Exercise 127.1), simultaneous proposals and a discrete pie (Exercise 128.1)
(§7.4.1-§7.4.2); opting out (Exercise 129.1) (§7.4.3); the risk of breakdown as an infinite
horizon chance game (Exercise 130.2) (§7.4.4); and three players (the four-state construction,
Exercise 131.1) (§7.4.5). Every numbered item (2 propositions, 2 examples, 7 exercises) and every
exercise part (10 units; Exercise 125.2 has parts (a), (b) and Exercise 128.1 parts [a]-[c]) is
formalised. Unnumbered definitions and claims are named `claim_<chapter>_<section>_<letter>` in
order of appearance (C1-C4 and A1-A4 have rows of their own; 110 rows in all, 5 of them verbal
only and 9 more with a verbal remainder or illustrated by a theorem). Items marked
**listed (verbal)** have no mathematical content. Claim 7.2.f (the Fishburn-Rubinstein
representation) is false as printed (C1-C4 do not suffice); it is proved with Fishburn and
Rubinstein's extra condition (an agreement indifferent to `D`, as under A2 and in Example 120.1) or
with full stationarity, and the representation hypotheses of the later sections are discharged
under A2. Departures from the
printed text are in [corrections](corrections.md).

## Chapter opener (p. 117)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.0.a, p. 117 | Groups choosing collectively without unanimity; model based on an extensive game with perfect information | listed (verbal) |

## §7.1 Bargaining and game theory (p. 117)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.1.a, p. 117 | Negotiation needed when several courses of action beat disagreement for all and interests conflict; bargaining at the heart of game theory; Nash's axiomatic approach (Ch 15) | listed (verbal) |

## §7.2 A bargaining game of alternating offers (pp. 118-121)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.2.a, p. 118 | The procedure: 1 proposes in even periods, 2 in odd; the other accepts or rejects; acceptance ends the game; no bound on rounds; rejection places no restriction on later offers; no acceptance gives D | `proposerAt`, `responderAt`, `claim_7_2_a`, `agreementOf_inr` |
| Claim 7.2.b, p. 118 | The game form: N = {1,2}, histories of types I-IV | `rounds`, `IsAltHist`, `altOffersForm`, `isAltHist_iff`, `claim_7_2_b`, `isInfiniteHistory_altOffersForm` |
| Claim 7.2.c, p. 119 | After type I the mover chooses a member of X, after type II a member of {A, R}; III and IV terminal, III finite, IV infinite | `claim_7_2_c`, `actionSet_rounds`, `actionSet_rounds_propose`, `isFiniteTerminal_accept`, `isFiniteTerminal_iff`, `isNonterminal_iff` |
| Claim 7.2.d, p. 119 | Player function: P(h) = 1 if h empty or of type I/II with t odd, P(h) = 2 if of type I/II with t even | `altPlayer`, `claim_7_2_d`, `altPlayer_rounds`, `altPlayer_rounds_propose` |
| Claim 7.2.e, p. 119 | Partition of terminal histories into cells (x, t) (type III with xᵗ = x) and D (type IV); preferences induced from ≿ᵢ on (X × T) ∪ {D} | `agreementOf`, `agreementOf_accept`, `claim_7_2_e`, `altOffersExtGame`, `altOffersExtGame_pref`, `claim_7_2_e_indifferent` |
| Conditions C1-C4, p. 119 | No agreement worse than D; time is valuable (strict if (x,0) ≻ᵢ D); stationarity; continuity | `IsBargainingPref` |
| Claim 7.2.f, p. 119 | C1-C4 imply, for every δ ∈ (0,1), a continuous uᵢ with (x,t) ≿ᵢ (y,s) iff δᵗuᵢ(x) ≥ δˢuᵢ(y) (Fishburn-Rubinstein) | FALSE as printed: `claim_7_2_f_printed_false` (`frCexPref` on `X = [1, 2]`: C1-C4 hold, no `δ ∈ (0,1)`, `u` represents). Corrected: `claim_7_2_f_corrected` (C1-C4 + some `(x₀, 0) ∼ᵢ D`, via `isFullyStationary_of_indifferent_disagreement`), `claim_7_2_f_of_isFullyStationary` (C1, C2, C4 + `IsFullyStationary`, via `exists_isDiscountedRepD_of_isFullyStationary`), Euclidean forms `claim_7_2_f_corrected_euclidean`, `claim_7_2_f_of_isFullyStationary_euclidean`; common `δ` under A2: `exists_commonRep_of_assumptionA2`, `exists_rubinsteinHyp_of_assumptions`, `proposition_122_1_of_topology`, `claim_7_3_s_of_topology`. Converse: `claim_7_2_f`; also `nonneg_of_isDiscountedRep`, `isDiscountedRepD_of_isDiscountedRep`, `IsDiscountedRepD.isDiscountedRep` |
| Claim 7.2.g, p. 119 | If δᵗuᵢ(x) represents ≿ᵢ then so does εᵗvᵢ(x), vᵢ = uᵢ^{ln ε / ln δ}, for every ε ∈ (0,1) | `claim_7_2_g`, `claim_7_2_g_disagreement`, `rescale_identity`, `rescale_exponent_pos` |
| Claim 7.2.h, p. 119 | Hence δ > ε in two representations does not mean the first relation is more patient unless vᵢ = uᵢ | `claim_7_2_h` (every discount factor represents the same relation); rest listed (verbal) |
| Claim 7.2.i, p. 120 | Figure 120.1: first two periods; x⁰, x¹ are one of many available proposals | `claim_7_2_i` |
| Claim 7.2.j, p. 120 | The bargaining game of alternating offers ⟨X, (≿ᵢ)⟩ | `AlternatingOffersGame`, `AlternatingOffersGame.toExtensiveGame`, `claim_7_2_j` |
| Example 120.1, p. 120 | Split-the-pie: X = {(x₁,x₂): xᵢ ≥ 0, x₁ + x₂ = 1}; (x,t) ≿ᵢ (y,t) iff xᵢ ≥ yᵢ; D ∼₁ ((0,1),0), D ∼₂ ((1,0),0) | `pieSet`, `Pie`, `pieOf`, `IsSplitThePiePref`, `isCompact_pieSet`, `isConnected_pieSet` |
| Example 120.1, p. 120 | δᵢᵗwᵢ(xᵢ) with 0 < δᵢ < 1, wᵢ increasing continuous, wᵢ(0) = 0 gives such preferences (C1-C4 + split-the-pie) | `splitPiePref`, `example_120_1`, `splitThePieGame`, instances `splitPiePref_half_id`, `splitThePieHalf` |
| Example 120.1, p. 120 | "Thus ≿ᵢ can be represented by δᵢᵗwᵢ(xᵢ)" | `example_120_1_rep` (every δᵗu representation is of this form); existence for every δ ∈ (0,1): `example_120_1_exists`, `example_120_1_eq` (`≿ᵢ = splitPiePref δ w i`), `example_120_1_game`; also `splitThePie_exists_rubinsteinHyp`, `splitThePie_spe_iff_of_isSplitThePiePref` |
| Claim 7.2.k, p. 121 | For every x* there is a NE with immediate agreement on x*: always propose x*, accept iff x = x* | `claim_7_2_k` (`acceptOnlyProfile`; outcome lemmas `exists_of_agreementOf_outcome`, `agreementOf_outcomeFrom_accept`, `outcomeFrom_rounds_propose`, `outcomeFrom_propose_reject`) |
| Claim 7.2.l, p. 121 | Alternatively each i accepts x in period t iff (x,t) ≿ᵢ (x*,t) | `claim_7_2_l` (corrected: needs `hx`), `claim_7_2_l_splitThePie`, `splitThePie_pref_of_pref_other`, `claim_7_2_l_instance`; printed claim false for inefficient x*: `claim_7_2_l_printed_false` (`player1ShareGame`) |
| Claim 7.2.m, p. 121 | Split-the-pie: for every x and t a NE with outcome (x,t) (demand whole pie and reject through t−1, then propose and accept only x) | `claim_7_2_m` (`delayProfile`, `delayProfile_outcome`), `claim_7_2_m_instance` |
| Claim 7.2.n, p. 121 | If (x*,0) ≻₂ (x*,1), some x with x₂ slightly below x*₂ has (x,0) ≻₁ (x*,0), (x,0) ≻₂ (x*,1); 2's threat to reject x is incredible (the NE is not an SPE) | `claim_7_2_n`, `claim_7_2_n_instance` |
| Claim 7.2.o, p. 121 | listed (verbal): SPE is designed to rule out such incredible threats; precise content: an SPE has no profitable one-shot deviation | `claim_7_2_o` |

## §7.3.1 Subgame perfect equilibrium: characterization (pp. 121-125)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.3.a, p. 121 | Under additional assumptions the game has an essentially unique SPE, which we characterize | listed (verbal); made precise by `proposition_122_1`, `claim_7_3_g` |
| Assumption A1, p. 122 | No two agreements x, y with (x,0) ∼ᵢ (y,0) for both i | `AssumptionA1` (not needed by the proofs; holds in `proposition_122_1_splitThePieHalf`) |
| Assumption A2, p. 122 | (bⁱ,1) ∼ⱼ (bⁱ,0) ∼ⱼ D, bⁱ the best agreement for i | `AssumptionA2`, `IsBestAgreement`, `IsBestAgreement.le`, `IsBestAgreement.isEfficient` |
| Definition, p. 122 | Pareto frontier: x with no y such that (y,0) ≻ᵢ (x,0) for both i; efficient agreements | `IsEfficient`, `paretoFrontier`, `isEfficient_iff` |
| Assumption A3, p. 122 | Strictly monotone frontier: x efficient ⇒ no other y with (y,0) ≿ᵢ (x,0) for both i | `AssumptionA3`, `AssumptionA3.false_of_le`, `eq_of_isEfficient_of_eq` |
| Assumption A4, p. 122 | Unique pair (x*,y*) of efficient agreements with (x*,1) ∼₁ (y*,0), (y*,1) ∼₂ (x*,0) | `AssumptionA4`, `IsRubinsteinPair`, `IsRubinsteinPair.period`, `IsRubinsteinPair.responder`, `indiff_one_zero` |
| Claim 7.3.c, p. 122 | Increasing loss to delay ⇒ A4 (split-the-pie) | `IncreasingLossToDelay`, `claim_7_3_c`, `isRubinsteinPair_unique_of_increasingLoss`, `exists_isRubinsteinPair`, `claim_7_3_c_instance`, `linPieGame_increasingLoss` |
| Claim 7.3.d, p. 122 | Pareto frontier = graph of a decreasing concave `g`, prefs `δᵢᵗxᵢ` ⇒ A4 (corrected: frontier the graph over `[0,c]`, `g` continuous, `g(c) = 0`) | `claim_7_3_d`, `concave_root_unique`, `coordGame`, `coordU`, `claim_7_3_d_instance` (`parabolaGame`); printed form false: `claim_7_3_d_printed_false` (`lineGame`) |
| Prop 122.1, p. 122 [existence] | A game satisfying A1-A4 has an SPE: the stationary pair (1 proposes x*, accepts y iff (y,0) ≿₁ (y*,0); 2 proposes y*, accepts x iff (x,0) ≿₂ (x*,0)) | `rubinsteinProfile`, `rubinsteinProfile_isSubgamePerfect` (needs only A3 and the pair), `proposition_122_1_existence`, `rubinsteinProfile_cell_rounds`, `rubinsteinProfile_cell_propose` |
| Prop 122.1, p. 122 [characterisation] | In every SPE 1 always proposes x*, accepts y* and every y with (y,0) ≻₁ (y*,0), rejects every y with (y,0) ≺₁ (y*,0); 2 symmetrically with y*, x* | `proposition_122_1` (alias `rubinstein_theorem`), `proposition_122_1_player1`, `claim_7_3_r`; corrected hypotheses (`Nontrivial X`, `FrontierAttains`, representation); `proposition_122_1_printed_false`; instance `proposition_122_1_splitThePieHalf` |
| Claim 7.3.e, pp. 122-123 | The game has the one deviation property | `claim_7_3_e` (alias of `exercise_123_1`) |
| Exercise 123.1, p. 123 | Every bargaining game of alternating offers has the one deviation property | `exercise_123_1`; general: `altOffersExtGame_oneDeviation` (C1 only), `isSubgamePerfect_iff_noProfitableOneDeviation_of_isContinuousAtInfinity` (truncation argument: `pref_outcomeFrom_of_agree_beyond`, `pref_outcomeFrom_of_isContinuousAtInfinity`), `isSubgamePerfect_iff_noProfitableOneDeviation_of_infiniteHistoriesWorst`, `altOffersExtGame_infiniteHistoriesWorst`, `AlternatingOffersGame.isContinuousAtInfinity`, instance `splitThePieHalf_infiniteHistoriesWorst` |
| Claim 7.3.f, p. 123 | Responder: rejecting xᵗ gives (y*,t+1); by C3 and (122.2), (xᵗ,t) ≿₂ (y*,t+1) iff (xᵗ,0) ≿₂ (x*,0) | `claim_7_3_f` (both responders) |
| Claim 7.3.f2, p. 123 (implicit) | Proposer optimality at type I histories (not written by the book) | `claim_7_3_f2` |
| Claim 7.3.g, p. 123 | Only indeterminacy: response to a proposal indifferent (for the responder) to the other's equilibrium proposal and worse for the proposer; no such proposal is efficient | `claim_7_3_g` |
| Claim 7.3.h, p. 123 | By stationarity all subgames beginning with a proposal of i are identical (Gᵢ; G₁ the game) | `claim_7_3_h`, `isAltHist_rounds_append_iff`, `altPlayer_rounds_append`, `agreementOf_embedSeq`, `agreementOf_rounds` |
| Definition, p. 123 | Mᵢ(Gᵢ) = sup of SPE payoffs δᵗuᵢ(x) of i in Gᵢ; mᵢ(Gᵢ) the inf | `speValues`, `speSup`, `speInf` (with `contPay`; D included with payoff 0), `speValues_nonempty`, `speValues_subset`, `speSup_mem_Icc`, `speInf_mem_Icc` |
| Step 1, p. 123 | M₁(G₁) = m₁(G₁) = u₁(x*), M₂(G₂) = m₂(G₂) = u₂(y*): in every SPE of Gᵢ the proposer's payoff is that of his equilibrium proposal | `step_1`, `step_1_value`, `shakedSutton_core`, `RubinsteinHyp`, `rubinsteinHyp_of_assumptions` |
| Claim 7.3.j, p. 123 | φ with u₂(x) = φ(u₁(x)) on the frontier; domain an interval and φ continuous (connectedness, continuity); by A3 one-to-one and decreasing | `frontierFn`, `frontierFn_eq`, `claim_7_3_j` (under the corrected hypothesis `FrontierAttains`), `claim_7_3_j_printed_false` (interval claim false: `polySet`, `polyGame`), `exists_isEfficient_eq`, `continuousOn_Icc_of_strictAntiOn`, `RubinsteinHyp.frontier_props`, `contPay_le_frontierFn` |
| (123.2), pp. 123-124 | m₂(G₂) ≥ φ(δ M₁(G₁)) | `eq_123_2`, `spe_accept_bound`, `spe_accept_of_lt`, `spe_le_propPay`, `spe_propPay_le` |
| (124.1), p. 124 | M₁(G₁) ≤ φ⁻¹(δ m₂(G₂)) | `eq_124_1` (as δ m₂(G₂) ≤ φ(M₁(G₁))), `spe_reject_bound` |
| Claim 7.3.k, p. 124 | M₁(G₁) ≥ u₁(x*) (SPE with immediate agreement on x*) | `claim_7_3_k` |
| Claim 7.3.l, p. 124 | By A2, δu₂(b¹) = u₂(b¹), so u₂(b¹) = 0 | `claim_7_3_l` |
| Claim 7.3.m, p. 124 | δφ(δu₁(b¹)) > 0 = u₂(b¹) = φ(u₁(b¹)), so u₁(b¹) > φ⁻¹(δφ(δu₁(b¹))) | `claim_7_3_m` |
| Claim 7.3.n, p. 124 | By (123.2) and (124.1), M₁(G₁) ≤ φ⁻¹(δφ(δM₁(G₁))) | `claim_7_3_n` |
| Claim 7.3.o, p. 124 | Some U₁ ∈ [M₁(G₁), u₁(b¹)) with U₁ = φ⁻¹(δφ(δU₁)) | `claim_7_3_o` |
| Claim 7.3.p, p. 124 | If M₁(G₁) > u₁(x*), efficient a*, b* with u₁(a*) = U₁, u₁(b*) = δu₁(a*) solve (122.2), contradicting A4; so M₁(G₁) ≤ u₁(x*) | `claim_7_3_p`, `frontierFn_fixed_unique` |
| Claim 7.3.q, p. 124 | Similarly m₁(G₁) = u₁(x*), M₂(G₂) = m₂(G₂) = u₂(y*) | `claim_7_3_q`, `eq_124_mirror_1`, `eq_124_mirror_2` |
| Step 2, p. 124 | In every SPE of G₁, 1's initial proposal is x*, accepted at once (2's payoff ≥ δu₂(y*) = u₂(x*)) | `step_2` (every history of type I; A3, not A1) |
| Step 3, pp. 124-125 | In every SPE 2 accepts every x with (x,0) ≻₂ (x*,0), rejects every x with (x,0) ≺₂ (x*,0); no restriction if indifferent | `step_3` (every history of type I) |
| Claim 7.3.r, p. 125 | Analogous arguments (book: "Steps 3 and 4") for 2's proposals and 1's acceptance rule in G₂ | `claim_7_3_r` (the generic `step_2`, `step_3` cover both players) |
| Claim 7.3.s, p. 125 | If every agreement is efficient (e.g. split-the-pie) the SPE is unique | `claim_7_3_s`, instance `proposition_122_1_splitThePieHalf` |
| Example 125.1, p. 125 | Split-the-pie with `δᵢᵗxᵢ`: `x* = (a*, 1−a*)`, `y* = (1−b*, b*)`, `1−b* = δ₁a*`, `1−a* = δ₂b*`, `a* = (1−δ₂)/(1−δ₁δ₂)`, `b* = (1−δ₁)/(1−δ₁δ₂)`; A1-A4, unique SPE | `example_125_1`, `ex125_eqs`, `linPieGame`, `ex125a`, `ex125b`, `ex125x`, `ex125y`, `splitThePieGame_spe_iff`, `splitThePieGame_commonRep` |
| Example 125.1 ↔ MWG Ex 9.B.12 | `a*`, `b*` are MWG's `xstar`; equilibrium offers are `rubOffer` | `example_125_1_xstar`, `example_125_1_rubOffer`, `toMWG_example_125_1` |
| Bridge O&R §7.2-7.3 ↔ MWG Ch 9 | strategy translation both ways; O&R SPE ⇔ MWG `IsSPNE` (linear split-the-pie, `δᵢ`) | `mwgPies`, `toMWG`, `offersOf`, `toOR`, `toOR_toMWG`, `toMWG_rubinsteinProfile`, `eq_rubinsteinProfile_of_toMWG`, `isSubgamePerfect_iff_isSPNE_toMWG`, `toOR_of_isSPNE`, `linBargaining` |
| Bridge O&R §7.3 ↔ MWG Ch 22 | (122.2) ⇔ `IsStationary`; A4 from `exercise_22_E_11a(_exists)` (common δ, concave wᵢ); O&R SPE ⇔ `UIsSPNE` | `concPieGame`, `isRubinsteinPair_iff_isStationary`, `concPieGame_assumptionA4`, `toMWG_concPieGame`, `uIsSPNE_threshold`, `isSubgamePerfect_iff_uIsSPNE_toMWG`, `concPieGame_instance` |
| Claim 7.3.t, p. 125 | Costs `xᵢ − cᵢt` violate A2 (`(x,0) ≻ᵢ (x,1)`) and A4: no pair if `c₁ ≠ c₂`, many if `c₁ = c₂` (corrected: many iff `c < 1`; none if `c > 1`) | `claim_7_3_t`, `costPref`, `isBargainingPref_costPref`, `costGame`, `costGame_isRubinsteinPair_iff`; `claim_7_3_t_printed_false` |
| Prop 122.1, p. 122 (split-the-pie instance) | Split-the-pie games satisfy A1-A3 and the standing hypotheses; SPE ⇔ stationary profile under A4 | `PieDesirable`, `pieDesirable_of_isSplitThePiePref`, `PieDesirable.assumptionA1`, `PieDesirable.assumptionA3`, `splitThePie_assumptionA2`, `splitThePie_rubinsteinHyp`, `splitThePie_spe_iff`, `splitThePieGame_commonRep`, `splitThePieGame_spe_iff` |
| Exercise 125.2(a), p. 125 | `c₁ < c₂`: unique SPE, structure of Prop 122.1 with `x* = (1, 0)`, `y* = (1 − c₁, c₁)` (`D` worst; `y* = pieOf 0 (1 − c₁)`, which is `(1 − c₁, c₁)` for `c₁ ≤ 1` and `(0, 1)` for `c₁ > 1`, where the printed `y*` is not an agreement) | `exercise_125_2_a` (all `c₁ < c₂`), `exercise_125_2_a_le_one`, `exercise_125_2_a_gt_one`, `exercise_125_2_a_printed_false`, `costYstar_apply`, `exercise_125_2_a_structure`, `costA_isSubgamePerfect`, `costSpe_some`, `costSpe_lower`, `costSpe_upper`, `costSpe_even`, `costSpe_act_even`, `costSpe_resp_odd`, `costSpe_act_odd` |
| Exercise 125.2(b), p. 125 | `c₁ = c₂ = c < 1`: many SPE outcomes (infinitely many: immediate agreement on `(a, 1 − a)`, `a ∈ [c, 1]`); if `c < 1/3` (proved for `c ≤ 1/3`) an SPE with delayed agreement (period 1, on `(1 − c, c)`) | `exercise_125_2_b`, `exercise_125_2_b_stationary`, `costDelay_isSubgamePerfect`, `costDelayProfile`, `costDelay_cell_nil`, `isSubgamePerfect_of_cells`, `costDelayZ_checks` |

## §7.3.2 Properties of equilibrium (pp. 125-127)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.3.u, pp. 125-126 | Efficiency: under A1-A4 every SPE reaches agreement immediately on an agreement on the Pareto frontier | `claim_7_3_u` (immediate agreement on the efficient x*, from every history of type I on the efficient zₜ; hypotheses of the corrected Prop 122.1), `agreementOf_outcome_eq_cellFrom`; `claim_7_3_u_printed_false` (`unitGame`: A1-A4 hold, an SPE ends in disagreement) |
| Definition, p. 126 | Stationary strategies: the same proposal after every history at which i proposes, the same response criterion after every history at which i responds | `IsStationaryProfile`, `parity_congr` |
| Claim 7.3.v, p. 126 | The SPE strategies are stationary | `rubinsteinProfile_isStationary`, `claim_7_3_v` (every SPE: stationary proposals; stationary responses except to proposals the responder finds indifferent to zₜ), `claim_7_3_v_unique` (every agreement efficient ⇒ every SPE stationary); `claim_7_3_v_printed_false` (`triGame`, `tieProfile`, `tieProfile_isSubgamePerfect`, `tieProfile_not_isStationary`, `triSet`, `triX`, `triY`, `triB`, `triGame_rep`, `triGame_isEfficient_iff`, `triGame_assumptionA1`-`A4`, `triGame_frontierAttains`, `convex_triSet`, `triGame_isRubinsteinPair`, `tieProfile_act_rounds`, `tieProfile_act_propose`) |
| Claim (verbal), p. 126 | Players are not restricted to stationary strategies; stationarity emerges as a conclusion | listed (verbal); made precise by `claim_7_3_v` (strategies are arbitrary in `altOffersForm`) |
| Claim 7.3.w, p. 126 | Example 125.1 with δ₁ = δ₂ = δ: player 1 gets a* = 1/(1+δ) > 1/2 | `claim_7_3_w`, `claim_7_3_w_outcome` (every SPE of Example 125.1 agrees at once on x*, player 1's share a*) |
| Claim (verbal), p. 126 | The only asymmetry is that player 1 moves first, so there is an advantage to proposing first | listed (verbal); made precise by `claim_7_3_w`, `claim_7_3_w2` |
| Claim 7.3.w2, p. 126 | In any game satisfying A1-A4, (x*,0) ≻₁ (y*,0) (A3 and efficiency of x*, y*) | `claim_7_3_w2` (two distinct agreements, hypotheses of Prop 122.1 without A4); `claim_7_3_w2_printed_false` (`unitGame`) |
| Claim (verbal), p. 126 | It seems reasonable that the more impatient a player the worse off he is | listed (verbal); made precise by `proposition_126_1` |
| Claim 7.3.x, p. 126 | In Example 125.1 a* is increasing in δ₁ and b* in δ₂ | `claim_7_3_x` (strict, the other factor fixed) |
| Definition 7.3.y, p. 126 | ≿'ᵢ at least as impatient as ≿ᵢ: same ordering on X × {0} and (x,1) ≾'ᵢ (y,0) whenever (x,1) ∼ᵢ (y,0) | `IsAtLeastAsImpatient`; instance `isAtLeastAsImpatient_linPieGame` |
| Prop 126.1, p. 126 | Games satisfying A1-A4, ≿'₁ at least as impatient as ≿₁, ≿'₂ = ≿₂, x*, x' the SPE agreements ⇒ (x*,0) ≿₁ (x',0) | `proposition_126_1` (G: `RubinsteinHyp` + A4; G': a solution of (122.2)), `proposition_126_1_spe` (SPE outcomes, both games under the hypotheses of Prop 122.1), `isEfficient_iff_of_agree`; instance `proposition_126_1_example_125_1` |
| Claim 7.3.z1, p. 126 | S = {(x,y): x, y efficient, (y,1) ∼₂ (x,0)} is a graph; y' with (x',y') ∈ S | `claim_7_3_z1` |
| Claim 7.3.z2, p. 126 | Since (x',1) ∼'₁ (y',0), (x',1) ≿₁ (y',0), hence (x',1) ≻₁ (y',0) by A4 | `claim_7_3_z2` (via an intermediate z, omitted by the book), `claim_7_3_z2_strict` |
| Claim 7.3.z3, pp. 126-127 | (b¹,b¹) ∈ S, (b¹,1) ≺₁ (b¹,0); the frontier is compact and connected, so some x̂ on the path from x' to b¹ has (x̂,ŷ) ∈ S, (x̂,1) ∼₁ (ŷ,0); x̂ ≠ x*, contradicting A4 | `claim_7_3_z3` (IVT for φ(a) − δφ(δa) on [u₁(x'), u₁(b¹)], under `FrontierAttains`; the frontier claim is false as printed, see `claim_7_3_j_printed_false`) |

## §7.4.1 The importance of the procedure (p. 127)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.4.a, p. 127 | The procedure matters (illustrated by Exr 127.1) | listed (verbal); illustrated by `exercise_127_1` |
| Exercise 127.1, p. 127 | Player 1 makes all offers: under A1-A3 an essentially unique SPE, agreement b¹ | `oneProposerForm`, `oneProposerGame`, `toAltProfile`, `outcomeFrom_toAltProfile`, `oneProposerGame_infiniteHistoriesWorst`, `oneProposer_isSubgamePerfect_of_cells`, `oneProposerAcceptAll`, `exercise_127_1_exists`, `exercise_127_1_unique`, `exercise_127_1` |
| Claim 7.4.b, p. 127 | Alternating offers treat players almost symmetrically; first-mover advantage a vestige of the all-offers advantage | listed (verbal); cf. `claim_7_3_w`, `exercise_127_1` |

## §7.4.2 Variants that eliminate a key feature of the model (pp. 127-128)

| Source | Claim | Lean |
|---|---|---|
| Claim 7.4.c, p. 127 | Key feature: one player can force the other to choose between agreement now and a better one later | listed (verbal) |
| Claim 7.4.d, p. 127 | Simultaneous proposals, agreement iff compatible: every efficient agreement is an SPE outcome | `simH`, `simProposalForm`, `simAgreement`, `simProposalGame`, `simConstProfile`, `claim_7_4_d` (every agreement), `claim_7_4_d_efficient` ("compatible" read as equal) |
| Claim 7.4.e, pp. 127-128 | With finitely many agreements the range of SPE payoffs depends on the richness of X | listed (verbal); illustrated by `exercise_128_1_b` (every outcome when δ ≥ 1 − ε) vs `exercise_128_1_c` (Γ(0) payoffs as ε → 0) |
| Exercise 128.1, p. 128 | The game Γ(ε) | `gridShare`, `gridPie`, `gridPie_apply`, `gridB`, `gridGame`, `gridGame_rep` (ε = 1/m) |
| Exercise 128.1 [a], p. 128 | δ close to 1: every (x, 0) is an SPE outcome of Γ(ε) | `exercise_128_1_a_profile` (δ ≥ 1 − ε), `exercise_128_1_a` |
| Exercise 128.1 [b], p. 128 | δ close to 1: every z ∈ (X × T) ∪ {D} is an SPE outcome of Γ(ε) | `gridDevProfile`, `gridDevProfile_cell`, `gridDevProfile_isSubgamePerfect`, `gridDevProfile_outcome`, `exercise_128_1_b` |
| Exercise 128.1 [c], p. 128 | ∀ δ, η ∃ ε̄: ε < ε̄ ⇒ every SPE payoff of Γ(ε) within η of the unique SPE payoff of Γ(0), immediate agreement | `grid_exists_share`, `grid_lower`, `grid_upper`, `grid_spe_bounds`, `exercise_128_1_c_bounds` (explicit: ε < (1 − δ)² ⇒ immediate, error ≤ ε/(1 − δ²)), `exercise_128_1_c` (Γ(0) = `linPieGame`, via `claim_7_3_w_outcome`) |

## §7.4.3 Opting out (pp. 128-129)

| Source | Claim | Lean |
|---|---|---|
| Definition 7.4.f, p. 128 | Opting out: player 2 may opt out only when responding; outcome (Out, t), (Out, t) ∼₁ D | `orounds`, `IsOptHist`, `optForm` (S = `evenPeriods`), `optOutcome`, `optOutGame`, `ocell`, `ocell_propose_cases`, `optPayGame`, `oVal`, `optPayGame_isContinuousAtInfinity`, `opt_isSubgamePerfect_of_cells`, `opt_spe_propose`, `opt_spe_respond` |
| Claim 7.4.g, p. 128 | If (Out, 0) ≺₂ (y*, 1), opting out has no effect on the outcome | `claim_7_4_g_general` (A1-A4: `RubinsteinHyp`, unique pair `(x*, y*)`; `(Out, t)` worth `δᵗc₂` to 2; weak inequality, covers the boundary): an SPE exists and in every SPE 1 always proposes `x*`, 2 always proposes `y*`, both accepted, outcome `(x*, 0)`; proof `optg_spe`, `optg_cells`, `shakedSutton_floor`, `floor_root`, `optg_lower`, `optg_floor`, `optg_facts`, `oNorm`, `optgProfile_isSubgamePerfect`; split-the-pie case `claim_7_4_g` (Exr 129.1 preferences); `optOutGame_eq_optPayGame`; instance `claim_7_4_gh_general_instance` |
| Claim 7.4.h, pp. 128-129 | If (Out, 0) ≻₂ (y*, 1) (A1-A4), every SPE: 1 proposes efficient x̂ with (x̂,0) ∼₂ (Out,0), 2 proposes ŷ with (ŷ,0) ∼₁ (x̂,1), both accepted; outcome equivalent for 2 to opting out | `claim_7_4_h_general` (A1-A4 as for 7.4.g, plus `(b², 0) ≻₂ (Out, 0)` so that `x̂` exists): efficient `x̂`, `ŷ` with `(x̂,0) ∼₂ (Out,0)`, `(ŷ,0) ∼₁ (x̂,1)`, an SPE exists (`optgProfile`), every SPE as stated, outcome `(x̂, 0)`; both cases at once `optg_spe`, `optg_pair`; split-the-pie case `claim_7_4_h` (Exr 129.1 preferences) |
| Claim 7.4.g (boundary, not in the book), p. 128 | (Out, 0) ∼₂ (y*, 1) | `claim_7_4_g_boundary` |
| Exercise 129.1, p. 129 | Split-the-pie with u₂(Out, t) = δᵗb, b < 1: prove the result just described | `evenPeriods`, `ooOut`, `ooGame`, `ooA`, `ooA_facts`, `ooXhat`, `ooYhat`, `ooProfile`, `ooProfile_cell`, `ooProfile_isSubgamePerfect` (existence), `act_of_ocell_eq`, `ooNorm`, `ooNorm_facts`, `oo_spe_propose`, `oo_spe_respond`, `oo_odd_lower`, `oo_even_lower`, `oo_even_floor`, `oo_odd_floor`, `exercise_129_1_cells`, `exercise_129_1_unique`, `exercise_129_1`; cases `ex125_common`, `exercise_129_1_threshold` (y*-condition ⇔ b vs δ/(1+δ)), `exercise_129_1_low`, `exercise_129_1_high` |
| Claim 7.4.i, p. 129 | "Outside option principle" not robust: opting out at the end of any period gives a great multiplicity of SPE (Shaked 1994; OR 1990 §3.12) | listed (verbal; cited result without proof in the book) |

## §7.4.4 A model in which there is a risk of breakdown (pp. 129-130)

| Source | Claim | Lean |
|---|---|---|
| Definition 7.4.j, p. 129 | Modification of the bargaining game of alternating offers: at the end of each period (after a rejection) a chance move ends the game with probability `α ∈ (0, 1)` | `BkProb`, `BkAct`, `bkChance`, `bkChance_apply_break`, `bkChance_apply_cont`, `bkChance_apply_inl`, `bkForm` (project 05 `ChanceGameForm`) |
| Definition 7.4.j, p. 129 | Six types of history: I-IV with each `R` replaced by `(R, C)`; V `(x⁰, R, C, …, xᵗ, R)` after which chance moves; VI `(x⁰, R, C, …, xᵗ, R, B)` terminal | `brounds`, `IsBkHist`, `bkTree`, `bkPlayer`, `cntC`, `isBkHist_concat`, `bk_player_cases`, `bk_chance_cases`, `baccept_terminal`, `bbreak_terminal`, `bk_infinite_history` (type IV), `brounds_ext`, `bpropose_ext` |
| Definition 7.4.j, pp. 129-130 | The outcome of a profile is a lottery over terminal histories (chance moves independent; infinite horizon) | `bkGeom`, `fillBk`, `bkLottery`, `bkLottery_eq_bind_stepLottery`, `bkLottery_eq_bind_playLottery` (consistency with project 05's `stepLottery`/`playLottery`), `bkLottery_terminal` |
| Definition 7.4.j, pp. 129-130 | Players indifferent among histories of types IV and VI; preferences over lotteries depend only on the agreement reached; represented by vNM `uᵢ : X ∪ {B} → ℝ`; `uᵢ(B) = 0`, `uᵢ ≥ 0`; time does not matter | `bkAgr`, `bkPay`, `bkExpect`, `bkGame` (project 05 `ChanceGame.ofExpectedPayoff`), `BkIsSPE`, `bkIsSPE_iff_expect` |
| Definition 7.4.j, p. 130 | (130.1) `u₁(y*) = (1 − α)u₁(x*)`, `u₂(x*) = (1 − α)u₂(y*)`; efficient agreements | `BkEq130`, `BkEfficient`, `bk_isRubinsteinPair_iff`, `bk_isEfficient_iff`, `bk_assumptionA4_iff` |
| Claim (verbal), p. 129 | The pressure to agree is the risk of breakdown, not impatience (it acts as a common discount factor `δ = 1 − α`) | listed (verbal); precise content `bkIsSPE_iff` (with `bkExpect_brounds`, `bkExpect_bpropose`, `bkExpect_embed`, `toAlt`, `ofAlt`, `toAlt_ofAlt`, `bkAltGame`, `bkAltGame_rep`) |
| Claim 7.4.k, p. 130 | Histories of type IV do not occur with positive probability whatever the strategies, so preferences need not rank `D` | `claim_7_4_k`, `claim_7_4_k_rank`, `bkOut_finite` |
| Claim 7.4.l, p. 130 | Split-the-pie with `uᵢ(x) = wᵢ(xᵢ)`, `wᵢ` increasing concave, `wᵢ(0) = 0` ⇒ unique pair of efficient agreements satisfying (130.1): FALSE as printed (needs continuity); TRUE with `wᵢ` continuous (MWG22 `exercise_22_E_11a(_exists)` with `δ = 1 − α`) | `claim_7_4_l`, `claim_7_4_l_printed_false`, `pieU`, `continuous_pieU`, `splitThePie_bkHyp` |
| Claim 7.4.m, p. 129 | (Forward reference to §15.4) as `α → 0` the SPE agreements converge to the Nash bargaining solution | `claim_7_4_m` (via MWG22 `exercise_22_E_11b`), `claim_7_4_m_instance`, `bkEq130_isStationary` |
| Exercise 130.2, p. 130 | Analog of Proposition 122.1 for the game with a risk of breakdown | `exercise_130_2` (hypotheses `BkHyp`, `BkHyp.assumptions`, `bkHyp_of_rubinsteinHyp`; profile `bkRubProfile`; moves `bk_move_brounds`, `bk_move_bpropose`), instances `exercise_130_2_splitThePie`, `exercise_130_2_linear` |

## §7.4.5 More than two players (pp. 130-131)

| Source | Claim | Lean |
|---|---|---|
| Definition 7.4.n, p. 130 | Three-player variant of split-the-pie: X = Δ = {x ∈ ℝ³ : xᵢ ≥ 0, Σxᵢ = 1}, uᵢ(x,t) = δᵗxᵢ; a proposal by j in period t is considered first by j+1, then j+2 (mod 3); both accept ⇒ x implemented, otherwise j+1 proposes in t+1 | `threeForm`, `tstep`, `tfold`, `trounds`, `threeHist_cases`, `per3`, `threeOutcome`, `threeGame`, `Pie3`, `tVal`, `threePieGame`, `threePieGame_pref`, `def_7_4_n` |
| Definition 7.4.n, p. 130 (one deviation property) | The three-player game satisfies the one deviation property (infinite histories, outcome D, are weakly worst) | `threePieGame_infiniteHistoriesWorst`, `threePieGame_oneDeviation`; sufficient condition `three_isSubgamePerfect_of_cells`; necessary conditions `three_spe_propose`, `three_spe_first`, `three_spe_second` |
| Claim 7.4.o, p. 130 | Prop 122.1 does not extend to three players: for 1/2 ≤ δ < 1 every agreement x is the outcome (x, 0) of some SPE | `claim_7_4_o`, `claim_7_4_o_not_unique` |
| Claim 7.4.p, p. 130 | The four-state profile (states x, e¹, e², e³; in state y propose y, accept z iff zᵢ ≥ δyᵢ; deviation zᵢ > yᵢ moves to eʲ, j ≠ i lowest with zⱼ < 1/2) is an SPE with outcome (x,0) for 1/2 ≤ δ < 1 | `fsTrans`, `fsState`, `fsPost`, `fsProfile`, `fsProfile_cell`, `claim_7_4_p`; general threshold profiles `thrProfile`, `thrProfile_cell`, `thrProfile_isSubgamePerfect` |
| Claim 7.4.p, p. 130 ("Such a player j exists") | If zᵢ > yᵢ (≥ 0) there is a j ≠ i with zⱼ < 1/2; devTarget is the lowest such index | `devTarget`, `claim_7_4_p_exists` |
| Claim 7.4.p, p. 130 (δ ≥ 1/2 makes j's rejection optimal) | Threshold made explicit: δ ≥ 1/2 used only for the proposer's deviation; the construction fails for 0 < δ < 1/2 | `claim_7_4_q` (j rejects), `claim_7_4_p` (hypothesis `1/2 ≤ δ`), `fsProfile_not_isSubgamePerfect` (δ < 1/2, x = e²) |
| Claim 7.4.q, pp. 130-131 | A player is rewarded for rejecting a deviant offer: after his rejection he obtains all of the pie | `claim_7_4_q` |
| Exercise 131.1, p. 131 | With stationary strategies the unique SPE gives player k the fraction δᵏ⁻¹/(1+δ+δ²) | `IsStationary3`, `IsStatData`, `statCell`, `stat_cell`, `stat_star`, `stat_all_acc`, `stat_eqs`, `stat_proposals`, `exercise_131_1` (outcome), `exercise_131_1_proposals` (proposals, immediate agreement in every period), `exercise_131_1_exists` (`statProfile`, `statProfile_isStationary`, `statProfile_isSubgamePerfect`), `exercise_131_1_printed_false` (strategies not unique) |

## Notes (p. 131)

| Source | Claim | Lean |
|---|---|---|
| Notes, p. 131 | Attributions: Rubinstein (1982), Ståhl (1972), Krelle (1976), Fishburn-Rubinstein (1982), Shaked-Sutton (1984a), Muthoo (1991), van Damme-Selten-Winter (1990), Binmore-Shaked-Sutton, Binmore-Rubinstein-Wolinsky (1986), Shaked (§7.4.5), Rubinstein (1995) | listed (verbal) |
