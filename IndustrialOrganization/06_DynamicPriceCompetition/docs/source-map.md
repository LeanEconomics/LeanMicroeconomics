# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 6, "Dynamic Price Competition
and Tacit Collusion", pp. 239-276, with the chapter's Answers and Hints (pp. 271-274). Printed
pages; Lean names relative to `TIO.DynamicPriceCompetition`. Covered: the kinked-conjecture
story, the kinked demand curve and conjectural variations (§6.1-§6.2, footnote 11);
Exercise 6.1 on efficient market sharing with asymmetric costs (6.1); supergames: the finite
and infinite repeated Bertrand game, trigger strategies, the folk theorem for this game and
Exercises 6.2-6.3 (§6.3.1); market concentration, information lags, fluctuating demand
(Rotemberg-Saloner, (6.2)-(6.7')) and Exercise 6.4 (§6.3.2.1-§6.3.2.3); cost asymmetries,
multimarket contact ((6.8)-(6.9)), Exercises 6.5-6.7 and random horizons (§6.3.2.4-§6.3.4);
the alternating-move price game, Markov perfect equilibrium, the one-period-deviation
criterion, Table 6.1, the Edgeworth cycle, (6.17) and Exercises 6.10-6.11 (§6.4, §6.7.2);
reputation in the finitely repeated prisoner's dilemma (Kreps-Milgrom-Roberts-Wilson, §6.5);
secret price cuts with price and quantity competition ((6.10)-(6.16), Exercises 6.8-6.9,
§6.7.1); and folk theorems (§6.7.3). All pages were read from the scan images; none of this
chapter's pages is missing. No Review Exercise has `[6]` as its first tag (Exercise 23 is
tagged `[5, 6]` and belongs to Chapter 5; Exercises 40-43 are untagged), so there is no
ReviewExercises module. Items marked verbal are listed only (verbal, graphical, bibliographic
or cited); OPEN items state what is missing; departures and book errors are in
[corrections](corrections.md). pp. 274-276 are the references (listed only).

## Chapter introduction (pp. 239-240)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 239-240 | Repeated interaction may upset Bertrand; Chamberlin's tacit collusion; plan of the chapter; three approaches (supergames, short-run rigidities, reputation) | verbal |
| p. 240, fn 1 | Shapiro 1986 survey | verbal (citation) |

## §6.1 Conventional wisdom (pp. 240-243)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 240, §6.1 | Repeated interaction facilitates collusion; hindering factors | verbal |
| p. 240, §6.1.1 | Industry profit `Π(p) = (p − c)D(p)`, monopoly price `pᵐ`, kinked conjecture (stay above `pᵐ`, match below) | `saIndustryProfit`, `IsSaMonopolyPrice`, `saKinkedReaction`, `saPerceivedProfit`, `saPerceivedProfit_of_le`, `saPerceivedProfit_of_gt`, `IsSaMonopolyPrice.profit_nonneg` |
| p. 240, §6.1.1 | Under the kinked conjecture deviating from `pᵐ` is unprofitable: raise -> 0, cut to `p < pᵐ` -> `Π(p)/2 ≤ Πᵐ/2` | `claim_6_1_a` |
| p. 240, §6.1.1 | Chamberlin quotation; detection lags and asymmetries as hindering factors | verbal |
| p. 241, §6.1.2 | Detection lags make collusion harder to sustain; large orders; trade associations, resale-price maintenance, most-favored-nation clauses, rule-of-thumb and basing-point pricing | verbal |
| p. 241, §6.1.2 | Price cut never observed -> as if simultaneous -> (Ch 5) price = marginal cost, zero profit | `claim_6_1_b` (bridge to `claim_5_1_c`) |
| p. 241, fn 2-6 | Scherer, Stigler, Orr–MacAvoy; Ch 3 reference; common information; coordination theory; GE/Westinghouse turbine example | verbal |
| p. 242, §6.1.3 | Low marginal cost implies low monopoly price (Ch 1 back-reference), linear costs | `claim_6_1_c` (via `claim_1_1_1_1_g`), `sa_isMonopolyPrice_iff` |
| p. 242, §6.1.3 | Heterogeneity hinders coordination; monopoly price focal under symmetry; no focal price under asymmetric costs | verbal |
| p. 242, fn 7-9 | Differentiated products; "very loose" reasoning; Schelling focal points | verbal |
| pp. 242-243, §6.1.4 | Decreasing returns a priori ambiguous; multimarket contact (Edwards, Bernheim–Whinston); concentration (Bain) | verbal |
| p. 243, fn 10 | Brock–Scheinkman (1985): collusive price not monotone in industry capacity | OPEN: cited only (dynamic capacity-constrained price game not developed in the text) |

## §6.1.3 Exercise 6.1 (p. 242; Answers pp. 271-272)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 242, Exercise 6.1 | Model: costs `c₁ < c₂`, monopoly price `pᵐ(c)`, market-sharing allocation `(p, s₁, s₂)`, `qᵢ = sᵢD(p)`, target `Π̄² ∈ [0, Πᵐ(c₂)]`; concavity of `(p − c)D(p)` | `MsAlloc`, `msProfit`, `IsMsFeasible`, `IsMsEfficient`, `MsSetting`; instances `msSetting_linear`, `msSetting_linear_drastic` |
| p. 242, Exercise 6.1 | With side payments: firm 1 produces all at `pᵐ(c₁)`, maximising industry profit; lump-sum transfer divides the pie | `exercise_6_1_contract`; transfer: `exercise_6_1_transfer` (every division of `Πᵐ(c₁)` is attained by a lump-sum transfer, and the transfer `t = Π²(x)` weakly Pareto-dominates every market-sharing allocation `x`) |
| p. 242, Exercise 6.1 | If `sᵢ < 1/2`, consumers rationed at firm `i` buy from `j` | `msRationedAt`, `ms_rationing_consistent` (with consumers split equally at the common price, the consumers rationed at `i` plus `j`'s own visitors fill `j`'s quota exactly, `j` rations nobody, all demand is served), `ms_rationing_needed` (without redirection `j` cannot sell its quota and demand goes unserved), `ms_rationing_residual` (`j`'s residual demand under efficient or proportional rationing is `sⱼD(p)`); corrections item 80 |
| p. 242, (6.1) | Efficient allocation: max `Π¹` s.t. `Π² ≥ Π̄²`, `s₁ + s₂ = 1`; substituting `s₁` gives `max_p Φ₁(p)(1 − Π̄²/Φ₂(p))` (p. 271) | `eq_6_1`, `msObjective`, `ms_feasible_bound`, `ms_feasible_of` |
| p. 242, Exercise 6.1 (i) | Objective quasi-concave; an optimum exists (p. 271) | `exercise_6_1_i` (concave, hence quasi-concave), `exercise_6_1_i_exists` |
| p. 242, Exercise 6.1 (i) | First-order condition `Φ₁'(1 − Π̄²/Φ₂) + Φ₁Π̄²Φ₂'/Φ₂² = 0` (p. 271) | `ms_objective_hasDerivAt`, `exercise_6_1_i_foc` |
| p. 271, Answer (i) | `p₁ᵐ < p₂ᵐ` | `exercise_6_1_i_pm` |
| p. 242, Exercise 6.1 (i) | `Φ₁' ≤ 0 ≤ Φ₂'` (opposite signs) and `pᵐ(c₁) ≤ p ≤ pᵐ(c₂)` | `exercise_6_1_i_bounds` (strict, for `0 < Π̄² < Πᵐ(c₂)`); endpoints `exercise_6_1_iii_zero`, `exercise_6_1_iii_top` |
| p. 271, Answer (i) | Second derivative of the objective; first three terms negative, fourth negative at the FOC | replaced by `exercise_6_1_i` (concavity on the feasible set); see corrections |
| p. 242, Exercise 6.1 (ii) | `[(p − c₁)D'(p) + D(p)] + (c₂ − c₁)Π̄²/(p − c₂)² = 0` | `exercise_6_1_ii`, `ms_foc_eq` |
| p. 271, Answer (iii) | `s₂ = −(p − c₂)Φ₁'(p)/((c₂ − c₁)D(p))` | `exercise_6_1_iii_share` |
| p. 242, Exercise 6.1 (iii) | As `Π̄²` grows, `p` and `s₂` grow | `exercise_6_1_iii` (strict) |
| p. 271, Answer (iii) | `Π̄² = 0`: `p = pᵐ(c₁)`, `s₂ = 0`, firm 1 earns its monopoly profit | `exercise_6_1_iii_zero` |
| p. 271, Answer (iii) | `Π̄² = Πᵐ(c₂)` (printed `Π̄ᵐ(c₂)`): `p = pᵐ(c₂)`, firm 2 serves the whole market | `exercise_6_1_iii_top` |
| p. 271, Answer (iii) | Trade-off between aggregate efficiency and profit sharing | verbal |
| p. 242, Exercise 6.1 (iv) | The Pareto frontier is convex | `msFrontier`, `exercise_6_1_iv` (strictly convex), `exercise_6_1_iv_convex` |
| p. 271, Answer (iv) | Envelope theorem `dΠ¹/dΠ̄² = −Φ₁/Φ₂` | `exercise_6_1_iv_envelope` (supporting-line form) |
| p. 271, Answer (iv) | `d²Π¹/dΠ̄²² > 0` | `exercise_6_1_iv_slope` (slope strictly increasing), `exercise_6_1_iv` |
| p. 271, Figure 6.7 | Price-share relation increasing from `pᵐ(c₁)` to `pᵐ(c₂)`; frontier from `A = (0, Πᵐ(c₁))` to `B = (Πᵐ(c₂), 0)`, convex, below chord `AB` | `figure_6_7`, `exercise_6_1_iii`, `exercise_6_1_iii_zero`, `exercise_6_1_iii_top` |
| p. 271, Answer (iv) | Schmalensee (1987) axiomatic bargaining on the frontier; small gains from collusion with a large cost advantage | verbal |
| p. 271, Answer (iv) | If `pᵐ(c₁) < c₂`, the low-cost firm cannot gain from colluding | `exercise_6_1_iv_drastic` |
| p. 242, Exercise 6.1 (v); pp. 271-272 | Efficient market sharing optimal only among deterministic allocations; a coin toss attains the chord `AB` | `exercise_6_1_v` |
| p. 272, Answer (v) | Taking turns as monopolist in a repeated game with little impatience | verbal |
| p. 242, Exercise 6.1 (vi); p. 272 | With different prices and efficient rationing, efficient allocations have identical prices; the low-price firm can raise its price | `exercise_6_1_vi`, `exercise_6_1_vi_raise`, `IsErFeasible`, `IsErParetoEfficient`; instance `msLin_pareto_instance` |
| p. 271, fn 52 | Exercise derived from Bishop 1960 and Schmalensee 1987 | verbal (citation) |

## §6.2 Static approaches (pp. 243-245)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 243, §6.2.1 | Focal price `pᶠ`; conjecture: rival keeps `pᶠ` above it, matches at `p ≤ pᶠ` | `saKinkedReaction`, `saPerceivedProfit` |
| p. 243, Figure 6.1 | Reaction function `R_j(p_i) = min(p_i, pᶠ)` (match / stay) | `figure_6_1` |
| p. 243, §6.2.1 / Figure 6.2 | Residual demand 0 above `pᶠ`, `D(p)/2` at `p ≤ pᶠ` (perceived-demand curve) | `figure_6_2` |
| p. 243, Figure 6.2 | Isoprofit curves `(p_i − c)q_i = const` for `c`, `c'`, `c''` | graphical |
| pp. 243-244, §6.2.1 | Single-peaked `(p − c)D(p)` (increasing left of `pᵐ`, decreasing right) | `SaSinglePeaked`, `SaSinglePeaked.isMonopolyPrice`, `saSinglePeaked_exp` (example `D = e^{−p}`, `pᵐ = c + 1`), `saExpDemand`, `saExpDemand_hasDerivAt`, `saExpDemand_pos`, `saExpDemand_strictAnti` |
| pp. 243-244, §6.2.1 | Optimal price `pᶠ` if `pᶠ ≤ pᵐ`, `pᵐ` if `pᶠ > pᵐ`; any `pᶠ` between `c` and `pᵐ` is an "equilibrium" | `IsSaKinkedEqm`, `claim_6_2_a` (iff `c ≤ pᶠ ≤ pᵐ`; correction 1), `claim_6_2_a_instance` |
| p. 244, §6.2.1 | Criticisms: embarrassment of riches, `pᶠ = pᵐ` argued focal | verbal |
| p. 244, §6.2.1 | Cost increase `c' > c`: price stays at `pᵐ(c)` (upward rigidity), since `pᵐ(c) ≤ pᵐ(c')` | `claim_6_2_b` (needs `c' ≤ pᵐ(c)`; correction 2), `sa_monopolyPrice_pos`, `claim_6_2_b_large_increase`, `claim_6_2_b_instance` |
| p. 244, §6.2.1 | Cost decrease `c'' < c` with `pᵐ(c'') < pᵐ(c)`: `pᵐ(c)` no longer focal, price goes to `pᵐ(c'')` | `claim_6_2_b_down`, `claim_6_2_b_instance` |
| p. 244, §6.2.1 | Scherer on downward rigidity; focal price adjusting; Stigler 1947; little predictive power | verbal |
| p. 244, §6.2.2 | Conjectural variations: firm 1 maximises `Π¹(p₁, R₂(p₁))` | `saCVObjective` |
| p. 244, fn 11 | FOC `Π¹₁ + Π¹₂R₂' = 0` (differentiable case) | `footnote_6_11` |
| p. 244, fn 11 | Quantity version: maximising `P(q₁ + R₂(q₁))q₁ − C₁(q₁)` gives `P − C₁' + q₁P'(1 + R₂') = 0` | `footnote_6_11_quantity` |
| p. 244, fn 11 | Cournot = zero conjectural variation | `footnote_6_11_cournot` (bridge to Ch 5 `courProfit`, `courMarg`) |
| p. 244, fn 11 | Competitive solution for `R₂' = −1` | `footnote_6_11_competitive` |
| p. 244, fn 11 | Collusive outcome for positive conjectural variations | `footnote_6_11_collusive` (symmetric duopoly: iff `v = 1`; correction 3) |
| pp. 244-245, §6.2.3 | Static modelling of dynamics not theoretically satisfactory; conjectures other than no reaction irrational | verbal |
| p. 245, fn 12 | Empirical conjectural-variations estimation (Appelbaum, Bresnahan, Iwata, Sumner) | verbal |

## §6.3.1 Supergames: the theory (pp. 245-247)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 245, fn 12 | Conjectural variations useful empirically (citations) | verbal |
| p. 245, §6.2.3 end | Static approaches need checking against the dynamic game | verbal |
| p. 245, §6.3.1 | Model: two firms of §5.1, perfect substitutes, cost `c`, lowest price takes the market, ties split; stage game repeated `T + 1` times; objective `∑ δᵗΠⁱ(p_it, p_jt)`; history `H_t`; history-dependent strategies; perfect equilibrium | `SgPrice`, `SgHist`, `SgProfile`, `sgValue`, `IsSgPerfect`, `IsSgFinitePerfect`, `sg_bound`, `sg_stage_const`, `sg_stage_undercut`, `sg_stage_cost`, `sg_stage_lead`, `sg_stage_sum_le`, `sg_osPath_add` (MWG's `bertrandStage`, `osValue`, `IsRepeatedSPNE`, `IsFiniteRepeatedSPNE`; departure 1) |
| p. 245, §6.3.1 | `δ = e^{−rτ}`; `δ` close to 1 = low impatience or rapid price changes | `sgDiscount`, `sg_discount` |
| p. 245, §6.3.1 | Finite horizon: backward induction, `p_iT = p_{i,T−1} = ⋯ = c` for every history; Bertrand outcome repeated `T + 1` times | `claim_6_3_a` (bridge to MWG `finite_repeated_bertrand`; `c > 0`) |
| p. 245, §6.3.1 | Infinite horizon: charging `c` always, regardless of history, is an equilibrium | `claim_6_3_b` (any `n ≥ 2` firms), `sg_nashReversion_const` |
| p. 246, §6.3.1 | Trigger strategies at `pᵐ` are an equilibrium if `(Πᵐ/2)(1 + δ + δ² + ⋯) ≥ Πᵐ`, i.e. `δ ≥ 1/2` | `claim_6_3_c` (iff, both forms; payoff `Πᵐ/2`), `sgTrigger`, `sg_trigger_value` (bridge to MWG `proposition_12_D_1`) |
| p. 246, fn 13 | Formal trigger strategies: `p_it(H_t) = pᵐ` if `H_t = (pᵐ, pᵐ; …)`, `c` otherwise | `footnote_6_13` |
| p. 246, §6.3.1 | Tacit collusion via grim strategy; purely noncooperative mechanism | verbal (formal content: `claim_6_3_c`) |
| p. 246, §6.3.1 | Any `p ∈ [c, pᵐ]` sustainable as a time-invariant price for `δ ≥ 1/2`; conforming `Π(p)/2` per period, deviation at most `Π(p)`, gain at most `Π(p)/2`, loss `Π(p)δ/(2(1 − δ))` | `claim_6_3_d`, `sg_deviation_le` (assumes `Π` nondecreasing on `[0, pᵐ]`; departure 2) |
| p. 246, §6.3.1 | Hence any symmetric per-period profit between `0` and `Πᵐ` is an equilibrium profit | `claim_6_3_d_profit` (IVT; departure 3) |
| p. 246, §6.3.1 | Folk theorem: every `(Π¹, Π²)` with `Π¹, Π² > 0`, `Π¹ + Π² ≤ Πᵐ` is a per-period equilibrium payoff for `δ` close to 1 (exactly) | `claim_6_3_e` (via MWG `proposition_12_AA_5`) |
| p. 246, fn 14 | `(1 − δ)` normalisation; constant stream gives `Πⁱ` | `footnote_6_14` |
| p. 246, Figure 6.3 | Attainable per-period payoffs: triangle under `Π¹ + Π² = Πᵐ` | `figure_6_3` (every eqm payoff in the closed triangle; every point with `Π¹, Π² > 0` attained) |
| p. 247, Exercise 6.2*** | Any such `(Π¹, Π²)` is an equilibrium payoff for `δ` close to 1 | `exercise_6_2` (exact payoffs; departure 4) |
| p. 272, Answer 6.2 | Choose `p` with `Π(p) = Π¹ + Π²` | `claim_6_3_d_profit` (IVT step) |
| p. 272, Answer 6.2 | Rational approximation `m/n` of `α/(1 − α)` | `sg_share_approx` |
| p. 272, Answer 6.2 | Alternating strategies; firm 1's payoff `= (1 + ⋯ + δ^{m−1})/(1 + ⋯ + δ^{n+m−1}) Π(p) ≈ m/(m + n) Π(p) ≈ αΠ(p)` | `sgAltPath`, `exercise_6_2_answer_identity`, `exercise_6_2_answer_limit`, `exercise_6_2_answer_approx` |
| p. 272, Answer 6.2 | "These strategies clearly form an equilibrium for δ close to 1" | not separately formalised (superseded by the exact `exercise_6_2`; see departure 4) |
| p. 247, Exercise 6.3*** | For `δ < 1/2` the only (pure-strategy) equilibrium profit is zero | `exercise_6_3` (zero from every history, every period; via MWG `proposition_12_D_2_part2`; `c > 0`) |
| p. 272, Answer 6.3 | Deviation by undercutting at the date of the lowest price: gain `s₁Π(p)/2` (printed) | `exercise_6_3_gain` (gain tends to `s₁Π(p)`), `exercise_6_3_printed_gain` (correction 5) |
| p. 272, fn 53 | Proof from Bernheim–Whinston 1986 | verbal (citation) |
| p. 247, §6.3.1 | With `δ` near 1 "everything" is an equilibrium: aggregate profit `≤ Πᵐ`, equilibrium profits `≥ 0` | `claim_6_3_f`, `sg_value_nonneg` |
| p. 247, §6.3.1 | Folk theorem history: Friedman; Aumann–Shapley, Rubinstein, Fudenberg–Maskin; §6.7.3 | verbal (citations) |
| p. 247, Remark | Maximal punishment = Bertrand (zero profit); a firm can always guarantee zero; sustainability can be checked with eternal Bertrand reversion | `claim_6_3_g` (minmax `0`, reversion value `0`, path is an SPNE path iff Nash reversion sustains it), `sg_minimax` |
| p. 247, fn 15 | Abreu: optimal punishments exist with a continuum of actions; optimal symmetric punishments, stick-and-carrot | OPEN: cited only (Abreu 1983, 1986, 1987 not developed in the text) |
| p. 247, §6.3.1 | Embarrassment of riches; focal equilibrium symmetric and Pareto optimal selects `Π¹ = Π² = Πᵐ/2` for `δ ≥ 1/2` | `claim_6_3_h` |
| p. 247, fn 16 | Further applications (citations) | verbal (citations) |
| — | Concrete example `D = max{0, 10 − p}`, `c = 1`, `pᵐ = 11/2` | `sg_instance`, `sgInstPm`, `sg_instance_claims` |

## §6.3.2 Applications (pp. 247-250)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 247, §6.3.2 | Applying the theory to the conventional wisdom of §6.1; illustrative examples | verbal |
| p. 247, fn 16 | Reader may skip; further applications (Mookherjee–Ray, Rotemberg–Saloner 1985a,b, Slade) | verbal (citations) |
| pp. 247-248, §6.3.2.1 | Model: homogeneous good, `n` firms, same constant marginal cost; full collusion at `pᵐ` | `sgTrigger`, `IsSgPerfect` (from `Supergame`, any `ι`) |
| p. 248, §6.3.2.1 | Per-firm profit `Πᵐ/n`; short-run undercutting gain `Πᵐ(1 − 1/n) − ε` (supremum `Πᵐ(1 − 1/n)`) | `claim_6_3_i_profit` |
| p. 248, §6.3.2.1 | `Πᵐ/n` decreasing, gain `Πᵐ(1 − 1/n)` and threshold `1 − 1/n` increasing in `n` | `claim_6_3_i_monotone` |
| p. 248, §6.3.2.1 | Discount factor must exceed `1 − 1/n` for collusion: trigger at `pᵐ` perfect iff `δ ≥ 1 − 1/n` | `claim_6_3_i` |
| p. 248, §6.3.2.2 | Punishment delayed by detection lags and infrequent interaction; infrequent interaction = lower `δ`; `δ < 1/2` no collusion, `δ ≥ 1/2` anything (weak vindication) | verbal (back-references `sg_discount`, `exercise_6_3`, `claim_6_3_c`, `claim_6_3_d`) |
| p. 248, §6.3.2.2 | Two-period observation lag: rival's lagged trigger; firm can cut for two periods | `sgaLagRival`, `sgaLagValue`, `sga_lag_stage` |
| p. 248, §6.3.2.2 | `pᵐ` sustainable iff `(Πᵐ/2)(1 + δ + ⋯) ≥ Πᵐ(1 + δ)` iff `δ ≥ 1/√2 > 1/2` | `claim_6_3_j`, `sga_inv_sqrt_two` |
| p. 248, §6.3.2.2 | "(or any other price)"; strong assumption on observing profit/demand; secret price cuts in §6.3.3, §6.7.1 | verbal (only `pᵐ` formalised) |
| p. 248, §6.3.2.3 | Rotemberg–Saloner model: i.i.d. states `D₁ < D₂`, prob. `1/2`, observed before pricing; state-contingent prices; `V` | `rsV`, `sga_rs_value_tsum`, `IsRsSustainable`, `RsNoUndercut` |
| p. 248, §6.3.2.3 | Conditions (a)-(c): sustainable pair whose payoff is not Pareto dominated | `IsRsSustainable`; optimality in `claim_6_3_l`, `claim_6_3_m` |
| p. 249, §6.3.2.3 | Maximal punishment: reversion to `c` after a deviation | `IsRsSustainable` (stage-Nash conjuncts), `sga_rs_ic`, `sga_rs_state_iff` |
| p. 249, §6.3.2.3 | Full collusion: `V = ((Π₁ᵐ + Π₂ᵐ)/4)/(1 − δ)` | `sga_rs_full_value` |
| p. 249, (6.2) | Full collusion sustainable iff `Π_sᵐ/2 ≤ δV` for all `s` | `eq_6_2` |
| p. 249, (6.3) | Since `Π₁ᵐ < Π₂ᵐ`, (6.2) iff `Π₂ᵐ/2 ≤ δV` | `eq_6_3` |
| p. 249, (6.4) | iff `δ ≥ δ₀ ≡ 2Π₂ᵐ/(3Π₂ᵐ + Π₁ᵐ)` | `eq_6_4`, `rsDelta0` |
| p. 249, §6.3.2.3 | `δ₀` strictly between `1/2` and `2/3` | `claim_6_3_k`, `claim_6_3_k_boundary` |
| p. 249, §6.3.2.3 | For `δ ∈ [1/2, δ₀)` full collusion fails in the high state (unlike deterministic demand) | `claim_6_3_k_fail` |
| p. 249, §6.3.2.3 | Temptation to undercut large in high demand; punishment loses an average of high and low profit | verbal |
| p. 249, (6.5) | Program: maximise `((1/2)Π₁(p₁)/2 + (1/2)Π₂(p₂)/2)/(1 − δ)` | `rsV`, `eq_6_5_prime` |
| p. 249, (6.6) | Low-state incentive constraint | `eq_6_6` |
| p. 249, (6.7) | High-state incentive constraint | `eq_6_7` |
| p. 249, (6.5') | Equivalent objective `Π₁(p₁) + Π₂(p₂)` | `eq_6_5_prime` |
| p. 249, (6.6') | `Π₁(p₁) ≤ KΠ₂(p₂)` | `eq_6_6_prime` |
| p. 249, (6.7') | `Π₂(p₂) ≤ KΠ₁(p₁)` | `eq_6_7_prime` |
| p. 249, §6.3.2.3 | `K ≡ δ/(2 − 3δ) ≥ 1` | `rsK`, `sga_rsK` |
| p. 249, §6.3.2.3 | Binding constraint is (6.7); solution `p₁ = p₁ᵐ`, `p₂ < p₂ᵐ` with `Π₂(p₂) = KΠ₁ᵐ`; optimal (also with (6.6') ignored, and among all sustainable pairs) | `claim_6_3_l` |
| p. 249, fn 17 | `KΠ₁ᵐ ≤ Π₂ᵐ` for `δ ≤ δ₀`; such `p₂` exists (IVT), below `p₂ᵐ` for `δ < δ₀`; (6.6') holds as `K²Π₁ᵐ ≥ Π₁ᵐ` | `footnote_6_17` |
| p. 249, fn 17 | Must choose root below `p₂ᵐ`, else undercutting to `p₂ᵐ` pays | `footnote_6_17_other_root` |
| p. 249, fn 18 | Maximising subject to (6.6') alone would need `Π₁(p₁) = KΠ₂ᵐ`, impossible | `footnote_6_18` |
| p. 250, §6.3.2.3 | For `δ ∈ [1/2, δ₀]` some collusion sustainable, `p₁ = p₁ᵐ`, `p₂ < p₂ᵐ` | `claim_6_3_m` (`δ < δ₀`); endpoint: `claim_6_3_m_endpoint`, `claim_6_3_m_endpoint_example` (correction) |
| p. 250, §6.3.2.3 | `p₂` higher or lower than `p₁` depending on demand | `claim_6_3_m_example`, `sga_lin_facts`, `sgaC0` |
| p. 250, §6.3.2.3 | Price wars during booms; countercyclicality not implied; tetracycline, cement, Porter, Bresnahan | verbal |
| p. 250, fn 19 | Other sources of price wars (rigidities, long purse) | verbal |
| p. 250, Exercise 6.4 | Demand `μᵗD(p)`, `μδ < 1`: full collusion sustainable iff `δμ ≥ 1 − 1/n` | `growU`, `IsGrowPerfect`, `sga_stage_scale`, `sga_grow_value`, `sga_grow_perfect_iff`, `exercise_6_4`, `exercise_6_4_instance` |
| p. 272, Answer 6.4 | `((n − 1)/n)Πᵐ ≤ (Πᵐ/n)(δμ + δ²μ² + ⋯)` iff `δμ ≥ 1 − 1/n` | `exercise_6_4_answer` |
| p. 250 / p. 272, Exercise 6.4 | Expanding vs declining industries: set of `δ` is `[(1 − 1/n)/μ, 1/μ)`, threshold decreasing in `μ` | `exercise_6_4_ii` (precise version; the "intuition" sentence is verbal) |
| p. 250, fn 20 | Same as Rotemberg–Saloner except perfectly anticipated shocks and a trend | verbal |

## §6.3.2.4 Application 4: Cost Asymmetries (p. 250)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 250, §6.3.2.4 | Firms with `c₁ < c₂` disagree on the price; efficient market sharing may have firm 2 supply less than its demand while firm 1 prices above its monopoly price, or the firms take turns; a variety of patterns sustainable when not too impatient | verbal (precise content in `exercise_6_5`, `exercise_6_5_set`, `exercise_6_5_turns`) |
| p. 250, Exercise 6.5 | Model: stage game with costs `c₁ < c₂`, agreed allocation `{p*, s₁*}` (shares fix production), Bertrand reversion `(c₂, c₂)`; trigger strategies | `esProfit₁`, `esProfit₂`, `esStage`, `es_stage_nash`, `sgTrigger` |
| p. 250, Exercise 6.5 | `Π¹* = s₁*D(p*)(p* − c₁)`, `Π²* = (1 − s₁*)D(p*)(p* − c₂)`; set of enforceable efficient allocations | `exercise_6_5`, `exercise_6_5_set` |
| pp. 272-273, Answer 6.5 | Firm 1's best deviation is its monopoly price; constraint (1) `Π¹ᵐ − Π¹* ≤ δ(Π¹* − (c₂ − c₁)D(c₂))/(1 − δ)` | `exercise_6_5` |
| p. 273, Answer 6.5 | (1) iff `s₁* ≥ s̲₁(δ) > 0` | `exercise_6_5_set`, `esLowShare` |
| p. 273, Answer 6.5 | Firm 2 undercuts slightly; `s₁*D(p*)(p* − c₂) ≤ δ(1 − s₁*)D(p*)(p* − c₂)/(1 − δ)` iff `s₁* ≤ δ` | `exercise_6_5`, `exercise_6_5_set` |
| p. 273, Answer 6.5 | Sustainable iff `s̲₁(δ) ≤ s₁* ≤ δ` ("not too unfair") | `exercise_6_5_set`, `exercise_6_5_instance` |
| p. 273, fn 54 | Such `s₁*` exists if `Π¹* > (c₂ − c₁)D(c₂)` and `δ` close to 1 | `footnote_6_54` (corrected, needs `s₁* < 1`), `footnote_6_54_counterexample`, `footnote_6_54_counterexample_instance` |
| p. 273, Answer 6.5 | Taking turns: firm 1 monopolist at `p₁ᵐ` in odd, firm 2 at `p₂ᵐ` in even periods; per-period profits ≈ `Π₁ᵐ/2`, `Π₂ᵐ/2` for `δ` near 1 | `esTurns`, `exercise_6_5_turns` (sustainability under reversion not formalised) |
| p. 273, Answer 6.5 | "As was noted in section 6.2 ... Pareto frontier convex" | verbal (cross-reference is to Exercise 6.1(v), `exercise_6_1_v`, `exercise_6_1_iv`) |
| p. 250, fn 21 | Bertrand reversion not the maximal punishment for the low-cost firm: Bertrand profit `(c₂ − c₁)D(c₂) > 0`, minimax `0`; worst equilibrium outcome zero profit (§6.7); qualitative analysis unaffected | `footnote_6_21` (lower bound `0` for every perfect equilibrium; attainment is §6.7, later batch; last sentence verbal) |
| p. 250, §6.3.2.4 | Choice of a focal `p*` (`s₁*`) under asymmetric costs | verbal |
| — | Instances: linear demand `max{0, 1 − p}`, `c₁ = 0`, `c₂ = 1/4`, `p* = 1/2` | `es_instance`, `exercise_6_5_instance` |

## §6.3.2.5 Application 5: Multimarket Contact (p. 251)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 251 | Single-market constraint `Πᵐ/2 ≤ δ(Πᵐ/2)(1 + δ + ⋯)` iff `1 ≤ δ/(1 − δ)` iff `δ ≥ 1/2`; `δ = 1/2` suffices; higher `δ` "overkill" | `claim_6_3_n` (last remark verbal) |
| p. 251 | Model: two identical independent markets, market 1 meets every period, market 2 every even period; triggers under single- and multimarket contact | `mmPeriod`, `mmValue`, `mmMeet5`, `mmSingle5`, `mmMulti5`, `mmLagRival`, `mmLagValue` |
| p. 251 | Implicit discount factor of market 2 is `δ²` | `mm5_single_value`, `mm5_single_iff` |
| p. 251 | `δ² < 1/2 < δ`: without contact collusion in market 1 but not in market 2 | `claim_6_3_n_multimarket`, `mm_lag_iff`, `mm_lag_necessary` |
| p. 251, (6.8) | With multimarket contact full collusion on both markets sustainable if `2 × Πᵐ/2 ≤ (Πᵐ/2)(δ + δ² + ⋯) + (Πᵐ/2)(δ² + δ⁴ + ⋯)` | `eq_6_8` (iff), `mm5_multi_iff`, `mm_series` |
| p. 251, (6.9) | Equivalently `0 ≤ 4δ² + δ − 2` (`δ ≥ 0.593`) | `eq_6_9`, `mm_root_six_nine` |
| p. 251 | Derivation: highest temptation in even periods, deviate in both markets, gain `Πᵐ`, loss = RHS of (6.8) (maximal punishment) | `mm5_multi_iff` (all deviation patterns) |
| p. 251 | `δ = 0.6`: full collusion on both markets under multimarket contact, none in market 2 under single-market contact | `claim_6_3_o` |
| p. 251 | Intuition: loss of collusion on market 1 deters deviations on market 2 | verbal |
| p. 251 | Constraints pooled into (6.8): both single-market constraints imply (6.8), not conversely; sustainable set cannot shrink under multimarket contact | `claim_6_3_p` |
| p. 251, fn 22 | Bernheim–Whinston: multimarket contact may raise profits without raising both prices | OPEN: cited result (Bernheim–Whinston 1986), not modelled in the text |

## Exercise 6.6 (pp. 251, 273)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 251, Exercise 6.6 | Model: both markets meet every period; market-1 price observed at `t + 1`, market-2 price at `t + 2` | `mmMulti6`, `mmSingle6`, `mmMeet6`, `mm6_single_value` |
| p. 251, Exercise 6.6(i) | Without multimarket contact, collusion in market 2 sustainable iff `δ ≥ 1/√2 ≈ 0.71` | `exercise_6_6_i` (via `claim_6_3_j`) |
| p. 251, Exercise 6.6(ii) | Under multimarket contact, collusion in both markets iff `δ ≥ δ̲ ≈ 0.64` | `exercise_6_6_ii`, `mm6_multi_iff`, `mm_root_six_six` |
| p. 273, Answer 6.6(i) | Implicit discount factor `δ²`: deviate two periods undetected | `exercise_6_6_i` (docstring; `claim_6_3_j`) |
| p. 273, Answer 6.6(ii) | Optimal deviation: market 2 first, then both; gain `(Πᵐ/2)(1 + 2δ)`, loss `δ²Πᵐ/(1 − δ)` | `exercise_6_6_ii_answer`, `mm6_multi_iff` |

## §6.3.3 Secret Price Cuts (pp. 251-252)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 251-252, §6.3.3 | Unobservable prices, random demand, inference garbled; Stigler; Green–Porter model description (punishment phase of length `T`, involuntary price wars in recessions) | verbal (model in §6.7.1, later batch) |
| p. 252, fn 23 | Porter 1983a test on railroad data | verbal (citation) |
| p. 252 | Maximal punishments need not be optimal under uncertainty | verbal (§6.7.1) |
| p. 252 | Under imperfect information full collusion cannot be sustained (secret undercutting yields short-run gain, no long-run loss) | verbal (claim 6.3(q); precise version in §6.7.1, later batch) |
| p. 252, fn 24 | Maskin et al. 1986: full collusion may be impossible even for `δ` near 1 under bilateral moral hazard; Fudenberg–Levine–Maskin 1988 conditions | OPEN: cited results |
| p. 252, Exercise 6.7 | Sealed bids opened publicly: adverse effects | verbal |
| p. 273, Answer 6.7 | Public quotations reduce bribery but aid tacit collusion (Cook 1963, Scherer); public bids reveal undercutting | verbal |

## §6.3.4 Discussion (pp. 252-253)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 252-253, §6.3.4.1 | Synchronic timing; bootstrap strategies; eliminating them leaves repeated Bertrand | verbal (back-references `claim_6_3_b`, `claim_6_3_c`) |
| p. 253, §6.3.4.2 | Finite horizon breaks collusion (back-reference) | verbal (`claim_6_3_a`) |
| p. 253, §6.3.4.2 | Survival probability `x ∈ (0, 1)`: game ends in finite time w.p. 1; as if infinite horizon with `δ̃ = δx`; collusion enforceable when `δ`, `x` high | `claim_6_3_r`, `srValue`, `IsSrPerfect` |
| p. 253, §6.3.4.2 | Time-varying `x` declining sharply: little known | verbal |
| p. 253, §6.3.4.3 | Multiplicity: Pareto and symmetric selection; asymmetry; renegotiation (Farrell–Maskin, Pearce, van Damme) | verbal |
| p. 253, fn 25 | Symmetric investments: must contemplate asymmetric subgames | verbal |
| p. 253, fn 26 | Managers' comments relate to §6.5 | verbal |

## §6.4 Price Rigidities (pp. 253-256)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 253-254, §6.4 | Supergames ignore payoff-relevant variables; menu costs, short-run price rigidities, goodwill/switching costs, inventories; reactions to regain market share | verbal |
| p. 254, fn 27 | Exposition follows Maskin–Tirole (1988); Eaton–Engers (1987) differentiated products | verbal |
| p. 254 | Model: two firms, perfect substitutes; firm 1 moves at odd, firm 2 at even periods; a price is locked in for two periods; objective `∑_t δᵗΠⁱ(p_it, p_jt)`; finite price grid | `IsAmReaction`, `AmHist`, `IsAmBehaviour`, `amReward`, `amJ`, `amPayoff`, `amJ_tendsto` (objective exists for `0 ≤ δ < 1`), `amJ_succ_sub` |
| p. 254 | Markov strategies `p_{1,2k+1} = R₁(p_{2,2k})`, `p_{2,2k+2} = R₂(p_{1,2k+1})` (Markov reaction functions); Markov perfect equilibrium = perfect equilibrium in Markov strategies | `amMarkov`, `amPure`, `amPure_reaction`, `amJM`, `amJ_markov`, `amValue`, `amPayoff_markov`, `IsAmBestReply`, `IsAmMPE` |
| p. 254 | Bellman: `V¹(p₂) = max_{p₁}[Π¹(p₁,p₂) + δΠ¹(p₁,R₂(p₁)) + δ²Π¹(R₁(R₂(p₁)),R₂(p₁)) + ⋯]`; in equilibrium `R₁(p₂)` maximises the bracket for all `p₂` | `claim_6_4_a` (pure MPE), `am_bellman`, `am_value_eq_of_fixed`, `amPure_sum` |
| p. 254 | One-period-deviation criterion: necessary, and sufficient since an intertemporal deviation decomposes into one-period deviations | `claim_6_4_b` (= `claim_6_7_h`), `amOneDev`, `amOneDev_behaviour`, `amPayoff_oneDev` |
| p. 254 | "Now the model is identical to the supergame model, except that asynchronicity replaces synchronicity" | verbal |
| p. 254, §6.4.1 | `D(p) = 1 − p`, `c = 0`, grid `p_h = h/6`; `p₀ = 0` competitive, `p₃ = 1/2` monopoly price | `kdPrice`, `kdProfit` (MWG `bertrandProfit`), `kd36`, `kd_profit_36`, `kdProfit_eq`, `table_6_1` |
| p. 255, Table 6.1 | Reaction function `R` (with `α` at `p₁`) and industry profit column `36Π(p) = 0, 5, 8, 9, 8, 5, 0` | `table_6_1`, `kdReaction`, `kdReaction_reaction` |
| p. 254 | These strategies form an equilibrium for any `δ` sufficiently close to 1 | `claim_6_4_c` (`δ̄ = 5/9`), `exercise_6_10` |
| p. 255 | Kinked-demand-curve story; two-stage price war, war of attrition at `p₁`, mixed strategy; reactions real and rational | verbal |
| p. 255 | Check at the focal price: `V(p₃) = (1 + δ + ⋯)4.5 = 4.5/(1 − δ)`; undercutting to `p₂` gives `8 + δ·0 + δ²·0 + (δ³ + δ⁴ + ⋯)4.5 < V(p₃)` for `δ` close to 1; gain `8 − 4.5 = 3.5` | `claim_6_4_d` (every `δ ∈ [5/9, 1)`), `kd_key` |
| p. 255 | (To compute payoffs one can take any equilibrium action when mixing: all actions played with positive probability yield the same payoff) | `claim_6_7_i` (complementary slackness in (6.17)), `isEq617_of` |
| p. 255, Remark 1 | Strategic excess capacity: stationary capacity `D(p₃)/2 = 1/4`; demand at `p₁` is `5/6` | `remark_6_4_1` (the numbers); the capacity-constrained game: `kcSales`, `kcProfit`, `kc_values` |
| p. 255, Remark 1 | With capacity `1/4` the equilibrium at `p₃` is no longer an equilibrium; firms benefit from installing capacities they will not use | `remark_6_4_1_capacity` (with capacities `1/4` and efficient rationing the Table 6.1 strategies are not an MPE for any `δ ∈ [0, 1)` and any `α`), `kcSales`, `kcProfit`, `kc_values`; "firms benefit from installing capacities they will not use": OPEN: cited (Maskin–Tirole 1985); the capacity-choice stage and the equilibria of the capacity-constrained game are not formalised |
| p. 255, fn 28 | Literature on strategic and non-strategic excess capacity | verbal |
| pp. 255-256, Remark 2 | Edgeworth-cycle strategies `R(p₆) = R(p₅) = p₄, …, R(p₁) = p₀`, `R(p₀) = p₀` w.p. `β`, `p₅` w.p. `1 − β` form an equilibrium for `δ` close to 1 | `claim_6_4_e` (every `δ ∈ [3/5, 1)`), `ecReaction`, `ecX`, `ecV`, `ecBeta`, `ecW0`, `ecWv`, `ec_facts`, `ec_eq617` |
| p. 256, Remark 2 | Cyclical market prices; mistrust is self-justifying | verbal |
| p. 256, fn 29 | Such cycles arise without capacity constraints (Edgeworth; no pure equilibrium with capacities, Ch 5) | verbal |

## §6.4.2 Discussion (p. 256)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 256 | Despite the restriction to Markov strategies, multiple equilibria exist (several kinked-demand-curve equilibria) | `exercise_6_10`, `claim_6_4_e` (two distinct MPEs of the same game) |
| p. 256 | In any MPE profits are bounded away from the competitive profit; e.g. average industry profit in a symmetric equilibrium at least half the monopoly profit for `δ` close to 1 (`claim_6_4_f`) | `claim_6_7_j` (symmetric MPE; precise bounds, see §6.7.2.3); asymmetric: `claim_6_7_j_asym`, `claim_6_7_j_asym_limit` |
| p. 256 | Intuition: a firm stuck in the competitive region could raise its price and lure the rival to a high price; tacit collusion "not only possible but necessary" | verbal |
| p. 256 | Only one pair of equilibrium strategies sustains industry profits close to monopoly profit: the symmetric KDC equilibrium of §6.7.2, the only symmetric renegotiation-proof one (`claim_6_4_g`) | OPEN: cited (Maskin–Tirole 1988), = `claim_6_7_l`; existence part `exercise_6_11` |
| p. 256 | Price adjustments more sluggish in booms than busts | verbal |
| p. 256, fn 30 | Maskin–Tirole (1988) example with unforeseen demand shocks | verbal |
| p. 256 | If firms can choose when to move subject to two-period commitment, they end up moving asynchronously; Gertner (1986) menu costs reaffirm the results | verbal (cited) |
| p. 256, fn 31 | Menu-cost literature | verbal |
| p. 256 | Price rigidities cannot formalise collusion in repeated auctions (synchronous timing); Ortega-Reichert (1967) signalling | verbal |

## §6.5 Reputation for Friendly Behavior (pp. 256-261)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 256-257, §6.5 | Price rigidities vs. reputation; history matters through beliefs; two-period signalling intuition; Chapter 9, §11.5 | verbal |
| p. 257 | Italic claim: with asymmetric information about cost or demand each firm sacrifices short-run profit by raising its price to build a reputation for high prices | OPEN: cited (Chapter 9 / §11.5 model, not built here) |
| p. 257, fn 32 | Private information not needed; unobservable actions (Riordan 1985) | verbal |
| p. 257, fn 33 | A first-bid auction is equivalent to Bertrand competition with perfect substitutes (inelastic demand) | verbal |
| pp. 257-258 | Repeated auctions; Ortega-Reichert (1967) | verbal |
| p. 258, §6.5.1, Figure 6.4 | Prisoner's dilemma payoffs `(C,C) = (3,3)`, `(C,F) = (−1,4)`, `(F,C) = (4,−1)`, `(F,F) = (0,0)` | `figure_6_4` (with `repPay`, `repStage`) |
| p. 258 | One-shot: finking strictly dominant; `(F, F)` the only Nash equilibrium | `claim_6_5_a` (MWG `IsStageNash`), `repStage_nash` |
| p. 258 | Repeated `T` times: both fink in every period (backward induction), as in Bertrand | `claim_6_5_b` (MWG `finite_repeated_unique_spne`, `finite_repeated_spne_iff`) |
| p. 258 | Infinitely repeated, δ large: `(C, C)` sustained by threats to revert to `(F, F)`; `(F, F)` still the only stage equilibrium | `claim_6_5_c` (grim trigger = MWG `nashReversion` is an SPNE iff `δ ≥ 1/4`), `claim_6_5_a` |
| p. 258 | Kreps et al. (1982): small uncertainty about preferences matters for long horizons | verbal |
| p. 258 | Model: sane w.p. `1 − α` (Fig 6.4 payoffs), crazy w.p. `α` (cooperates as long as the opponent has cooperated, else finks); types private and independent; dates `t = 0, …, T`; `δ = 1` | `RepHist`, `RepStrat`, `repSwap`, `repCont`, `repCrazy`, `repFink`, `repSeqOpt` (sequential rationality for arbitrary beliefs) |
| p. 258, fn 34, fn 35 | Interpretation of craziness (high-cost firm); metaphor imperfect | verbal |
| p. 259 | A crazy player never finks first, so a player who finks at date 0 is sane | `rep_crazy_never_first` |
| p. 259 | After a date-0 fink by player 1, both finking from date 1 on is an equilibrium continuation | `claim_6_5_d_eqm` |
| p. 259, fn 36 | ...and the only one (date `T` finking dominant / crazy retaliates; backward induction) | `footnote_6_36` (via `rep_backward`, `rep_fink_of_opt`) |
| p. 259 | Hence a sane player 1 who finks at date 0 gets at most 4 | `claim_6_5_d`, `rep_fink_payoff` |
| p. 259 | "Cooperate up to `T` unless the rival deviates, then fink" gives `3(T + 1)` vs crazy, at worst `−1` vs sane: at least `α·3(T + 1) + (1 − α)(−1) > 4` for `T` large | `claim_6_5_e_guarantee` (`repCrazy_self`, `repCrazy_ge`), `rep_horizon` |
| p. 259 | ∃ `T₀`: for `T ≥ T₀` finking at date 0 is not optimal for a sane player; similarly for player 2 | `claim_6_5_e_date0` (symmetric game: one statement serves both), `claim_6_5_e_instance` ("always fink" is not an equilibrium) |
| p. 259 | Cooperation by both observed as long as `t ≤ T − T₀` | `claim_6_5_e` (at any history of full cooperation with `T − t ≥ T₀`, finking is not sequentially rational at belief `α`); description of a full equilibrium not proved (see corrections) |
| p. 259, fn 37 | If both types cooperate at `0, …, t − 1`, beliefs at `t` are still `(1 − α, α)` | `footnote_6_37` (with `repPosterior`, `RepConsistent`, `repCrazy_consistent`) |
| p. 259 | Intuition; sane player milks his reputation near the end; complete equilibrium not described | verbal |
| p. 259, fn 38 | Formally similar to the monopolist's reputation for quality (Ch 2 suppl.) | verbal |
| p. 259, §6.5.2 | Kreps et al.: cooperation sustainable for small `α > 0`, not for `α = 0` | `α > 0`: `claim_6_5_e`; `α = 0`: `claim_6_5_f_zero`, `claim_6_5_b` |
| p. 259 | If the crazy type cooperates no matter what, collusion is not sustainable for any `α` | `claim_6_5_g` (with `repAlwaysC`) |
| p. 259, fn 39 | By backward induction finking is "dominant" for the sane type at each date; sane players play `F` in each period | `footnote_6_39`, `claim_6_5_g`, `repCont_le_fink` |
| p. 260 | Kreps et al.: the cooperative conclusion still holds with tit-for-tat craziness | guarantee half: `claim_6_5_h_guarantee` (`repTFT`, `repTFT_ge`, `repTFT_self`); crazy-type half: `claim_6_5_h_crazy` (finking first costs `≥ 2` against TFT), `repTFT_le` (best reply to TFT earns `≤ 3n + 1`), `repTFT_swap_snoc`; the `≤ 4` bound fails: `claim_6_5_h_forgives` (`repFinkFirst`, `repFinkFirst_cont`); equilibrium claim OPEN: cited (Kreps et al. 1982; after a first fink the sane rival's continuation is not pinned down by backward induction, since TFT's play depends on the history, so the fink's payoff against a sane rival cannot be bounded without the full sequential-equilibrium analysis) |
| p. 260 | Fudenberg–Maskin (1986a): "any outcome" sustainable with suitable craziness; equilibrium set = that of the supergame between sane types | OPEN: cited (see `claim_6_7_u`) |
| p. 260 | Two routes to predictive power; full rationality with unknown parameters | verbal |
| p. 260, fn 40 | Fudenberg–Levine (1987): long-run player builds his preferred reputation | OPEN: cited |
| pp. 260-261 | Axelrod (1980) tournament (`T = 200`), tit for tat wins; experiments | verbal |
| p. 261, §6.5.3 | The evolutionary approach; robust rules; Axelrod (1981) quotation | verbal |
| p. 261, fn 41-43 | Bankruptcy; automata literature; tit for tat in an evolutionary context | verbal |

## §6.6 Concluding Remarks (pp. 261-262)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 261-262, §6.6 | Value of full dynamic models; testing and comparing approaches | verbal |

## §6.7.1.1 Secret Price Cuts: Price Competition (pp. 262-264)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 262, §6.7.1.1 | Motivation: Green–Porter is ad hoc (quantity competition needs an auctioneer); Stigler's assumption that rivals' prices are unobserved and inferred from own demand | verbal |
| p. 262, fn 44 | Milgrom (1985): in one sealed-bid auction (two firms, cost `c`, one buyer) the equilibrium price is `c` | `footnote_6_44_a` (sealed bid = Bertrand with unit demand `spUnitDemand`, `v > c`: unique Nash equilibrium `p₁ = p₂ = c`), `sp_unit_dev_lt`, `sp_unit_dev_gt` |
| p. 262, fn 44 | Same for a single descending auction and for finitely many auctions of either type | `footnote_6_44_b` (open descending clock with exit prices in `[c, v]`, `spClockPay`, `spClock`, `spClockPay_cost`, `spClockPay_le`, `spClockPay_nonneg`, `spClock_update_self`, `sp_fin2_sub`: exiting at cost weakly dominates, so under the weak-dominance refinement the price is `c`; without it a Nash equilibrium at price `v` exists); finitely many auctions: OPEN (finite repetition of either auction not formalised) |
| p. 262, fn 44 | Repeated sealed-bid auction ≈ repeated price game of §6.3: collusion only with infinite horizon and `δ` high enough | verbal (precise content: `claim_6_3_a`, `claim_6_3_c`) |
| p. 262, fn 44 | Repeated descending auction: a deviation is detected at once and matched, so collusion is feasible for any discount factor; market organisation affects detection lags | `footnote_6_44_c` (rotation `spRot`, designated winner stays to cost and matches any undercut: subgame-perfect equilibrium of the infinitely repeated clock auction at price `v` for every `δ ∈ [0, 1)`, MWG's `nashReversion_spne_iff`); "market organisation affects detection lags": verbal |
| pp. 262-263 | Model: two firms, perfect substitutes, cost `c`; demand `0` w.p. `α`, `D(p)` w.p. `1 − α`, i.i.d.; `pᵐ`, `Πᵐ` in the high state; prices unobserved; zero profit of some firm is common knowledge; a firm selling nothing cannot tell low demand from a price cut | `bertrandStage` (MWG) in the high state, `spContinuation`, `spCollusiveDev`, `spPunishDev`, `IsSpOneShot`, `IsSpEquilibrium` |
| p. 263 | The all-or-nothing demand is contrived but gives a signal-extraction problem; with differentiated demand a price cut could not be perfectly inferred | verbal |
| p. 263 | In the nonrepeated or finitely repeated game both firms charge `c` (Bertrand) | `claim_6_7_a` (one-shot game with expected profits `(1 − α)Πⁱ`, `α < 1`; finite repetition verbal, cf. `claim_6_3_a` under perfect monitoring) |
| p. 263 | Strategies: collusive phase at `pᵐ` until a firm makes zero profit, then punishment at `c` for exactly `T` periods (`T` finite or infinite), then back | `spChain`, `spChainInf`, `spReward`, `spVplus`, `spVminus` (phase Markov chain, `T ∈ ℕ∞`) |
| p. 263, fn 45 | "Bang-bang": no reason to collude at a price below `pᵐ` | `footnote_6_45` (any sustainable collusive price `p` with `Π(p) > 0` ⇒ `pᵐ` sustainable with the same `T` and higher `V⁺`); contrast with Ex 6.9 verbal |
| p. 263 | Choose `T` to maximise each firm's expected discounted profit subject to equilibrium | `claim_6_7_g` |
| p. 263 | The strategies are always optimal in the punishment phase | `claim_6_7_b` |
| p. 263 | `V⁺`, `V⁻` = present discounted values from the collusive phase / the start of the punishment phase; stationary | `spMarkovValue` (expected discounted sum of the phase chain), `sp_bellman`, `sp_summable`, `sp_chain_values`, `sp_values`, `spPriceVplus`, `spPriceVminus` |
| p. 263, (6.10) | `V⁺ = (1 − α)(Πᵐ/2 + δV⁺) + α(δV⁻)` | `eq_6_10` |
| p. 263, (6.11) | `V⁻ = δ^T V⁺` | `eq_6_11` (`δ^∞ = 0`, `spPow`) |
| p. 263 | Interpretation of (6.10): high demand keeps the collusive phase, low demand starts the punishment; `T` periods of zero profit | `sp_chain_down`, `sp_chain_count`, `sp_chain_zero` |
| p. 263, (6.12) | Incentive constraint `V⁺ ≥ (1 − α)(Πᵐ + δV⁻) + α(δV⁻)`: undercutting gets `Πᵐ > Πᵐ/2` but triggers the punishment; nothing changes with low demand | `eq_6_12` (no profitable one-shot deviation iff (6.12); `SpIC`), `sp_dev_stay`, `sp_dev_under`, `sp_dev_over`, `sp_ic_necessary`, `sp_price_pos` |
| p. 263 | `V⁻` must be sufficiently below `V⁺`; punishments costly, so `T` as small as possible | verbal (precise: `claim_6_7_c`, `claim_6_7_g`) |
| p. 263, (6.13) | Given (6.10), (6.12) ⇔ `δ(V⁺ − V⁻) ≥ Πᵐ/2` | `eq_6_13` (needs `α < 1`; `eq_6_13_alpha_one`) |
| p. 263, (6.14) | `V⁺ = ((1 − α)Πᵐ/2)/(1 − (1 − α)δ − αδ^{T+1})` | `eq_6_14` (unique solution of (6.10)-(6.11)), `eq_6_14_value`, `spDen`, `spDen_pos` |
| p. 263, (6.15) | `V⁻ = ((1 − α)δ^TΠᵐ/2)/(1 − (1 − α)δ − αδ^{T+1})` | `eq_6_15` |
| p. 263, (6.16) | Substituting: `1 ≤ 2(1 − α)δ + (2α − 1)δ^{T+1}` | `eq_6_16`, `sp_ic_iff_d`, `sp_equilibrium_iff` (equilibrium iff (6.16)), `spRHS` |
| p. 264 | Program `max V⁺` s.t. (6.16) | `claim_6_7_g` |
| p. 264 | `V⁺` is decreasing in `T` | `claim_6_7_c`, `claim_6_7_c_strict` (strict for `0 < α < 1`, `0 < δ < 1`) |
| p. 264 | (6.16) fails for `T = 0` (non-negligible punishments needed) | `claim_6_7_d` |
| p. 264 | RHS of (6.16) increases with `T` iff `α < 1/2`; if `α ≥ 1/2` no `T` works; if `α < 1/2` RHS maximal at `T = +∞` | `claim_6_7_e`, `claim_6_7_e_none`, `claim_6_7_e_max` |
| p. 264 | Intuition: temptation to undercut grows as expected future gains fall | verbal |
| p. 264 | `(1 − α)δ ≥ 1/2` guarantees sustainability with `T = +∞`; generalises `α = 0` (§6.3) | `claim_6_7_f` (iff), `claim_6_7_f_deterministic` |
| p. 264 | Choose the smallest `T` satisfying the constraint: a (finite) optimal length | `claim_6_7_g`, `claim_6_7_g_finite` (`(1 − α)δ > 1/2`), `claim_6_7_g_boundary` (at `(1 − α)δ = 1/2` only `T = ∞`) |
| p. 264, fn 46 | Root of (6.16) may not be an integer: round up, or (better) randomise between adjacent integers so (6.16) binds exactly | `spRandWeights`, `spRandVplus`, `spRandVminus`, `sp_rand_weights_sum`, `footnote_6_46_values`, `sp_rand_rhs`, `footnote_6_46_equilibrium_iff`, `footnote_6_46` (unique binding `λ* ∈ (0, 1]`), `footnote_6_46_optimal` (`V⁺` decreasing in `λ`, `λ = 1` is length `T + 1`), `footnote_6_46_instance` |
| p. 264, Exercise 6.8 | Rederive the optimal punishment length (price competition, two i.i.d. states) | `exercise_6_8` (with `sp_equilibrium_iff`, `claim_6_7_g`) |
| p. 264, Exercise 6.8 | For `α = 1/4`, `δ` must exceed `2/3` | `exercise_6_8_exceed` (finite `T`: iff `δ > 2/3`), `exercise_6_8_some` (some `T ∈ ℕ ∪ {∞}`: iff `δ ≥ 2/3`), `exercise_6_8_two_thirds` |
| p. 264, Exercise 6.8 | At least two periods of punishment are required | `exercise_6_8_two_periods` |
| p. 274, Answer 6.8 | `T` lowest with `3δ − δ^{T+1} ≥ 2`; `δ ≥ 2/3` if satisfiable for some `T`; for `T = 1` not satisfied unless `δ = 1` | `exercise_6_8`, `exercise_6_8_some`, `exercise_6_8_T_one`, `exercise_6_8_instance` (`δ = 9/10`: `T* = 3`) |
| — | Instances: `D(p) = max{0, 10 − p}`, `c = 1`, `pᵐ = 11/2`, `α = 1/4` | `sp_instance`, `footnote_6_46_instance` |

## §6.7.1.2 Secret Price Cuts: Quantity Competition (pp. 264-265)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 264, Exercise 6.9 | Model: `p_t = θ_tP(q₁ₜ + q₂ₜ)`, `θ` i.i.d. with c.d.f. `F`; firms observe only `p_t`; `Π(q) = E[(θP(2q) − c)q]`; Cournot `q^c`; war when `p_t` below `p⁺`: `α(qᵢ, qⱼ) = F(p⁺/P(qᵢ + qⱼ))`; collusive `q⁺`, Cournot punishment for `T` periods | `spQProfit`, `spQSym`, `spQWar` (`F = cdf μ`), `IsSpCournot`, `spQProfit_eq`, `sp_q_punish_optimal`, `sp_q_cournot_instance` |
| p. 264, Exercise 6.9 (i) | `V⁺ = Π(q^c)/(1 − δ) + (Π(q⁺) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ)` | `exercise_6_9_i`, `sp_vplus_closed` |
| p. 264, Exercise 6.9 (ii) | Optimal `(q⁺, p⁺, T)` solve `max V⁺` s.t. `∂Πⁱ/∂qᵢ(q⁺, q⁺) = δ ∂α/∂qᵢ(q⁺, q⁺)((Π(q⁺) − Π(q^c))/(1 − α⁺δ^{T+1} − (1 − α⁺)δ))(1 − δ^T)`; optimal `T` finite or infinite | `exercise_6_9_ii` (the constraint is the first-order condition of the one-shot deviation `spQDev`; necessary at a best deviation); optimisation over `(q⁺, p⁺, T)` verbal |
| p. 264, Exercise 6.9 (iii) | Intuitively `q⁺ > q^m` (first- vs second-order effects at `q⁺ = q^m`) | Ingredients: `exercise_6_9_iii_flat` (zero first-order cost in `V⁺`), `exercise_6_9_iii_temptation` (first-order deviation gain `−θ̄q^mP'(2q^m) > 0`). Precise version: `gp_value_hasDerivAt`, `exercise_6_9_iii_local_right`, `exercise_6_9_iii_local_left` (along a feasible locus `q^m` is beaten on the side where the war probability falls), `exercise_6_9_iii_gt` (`q⁺ > q^m` at every optimum under the added hypotheses (H1), (H2)). Book wrong in general: uniform noise `θ = 1 + εη` with `P = 1 − Q` (`gpUnif`, `GpFeasible`, `IsGpOptimal`, `gp_unif_dwar`, `gp_unif_bound`, `gp_unif_witness`): every optimum has `q⁺ < q^m` for small `ε` (`exercise_6_9_iii_counterexample`, `_optimal`, `_instance`). True with Gaussian noise `θ = 1 + εη`, `η ∼ N(0, 1)` (`gpGauss`, `gp_gauss_feasible`, `gp_gauss_foc`, `gp_gauss_locus`): every optimum has `q⁺ > q^m` for `ε ≤ δφ(0)/18` (`exercise_6_9_iii_gauss_gt`). General full-support class (`IsGpNoise`, `gpNoise`): `exercise_6_9_iii_fullsupport_gt`; an optimum exists under the tail condition `zφ(z) → 0` (`exercise_6_9_iii_fullsupport_exists`, `_exists_gt`, `gp_noise_on_locus`, `gp_noise_locus_point`, `gpU`, `gpW`), in particular for Gaussian noise (`exercise_6_9_iii_gauss_exists`, `gp_gauss_isGpNoise`, `gp_gauss_tail`); uniform noise is outside the class (`gp_unif_not_fullsupport`); corrections items 76, 78, 79 |
| p. 264, Exercise 6.9 (iii) | `q⁺ → q^m` as the noise vanishes | Book wrong for the program of (ii): in the uniform family every optimum (every feasible point beating Cournot) has `q⁺(ε) → 1/6 ≠ q^m` and `V⁺(ε) → Π(q^c)/(1 − δ)` (`exercise_6_9_iii_limit`, `exercise_6_9_iii_limit_optimal`). What is true: with the trigger at the edge of the support and `T = ∞`, `q^m` is sustained with no wars and `V⁺ = Π(q^m)/(1 − δ)`, the best value of any trigger profile, for all `ε ≤ 1/20`, `δ ≥ 3/5` (`exercise_6_9_iii_kink`, `gp_unif_vplus_le`), at a kink the program excludes. Without noise nothing positive-marginal is sustainable (`exercise_6_9_iii_noiseless`, `exercise_6_9_iii_noiseless_qm`, `exercise_6_9_iii_noiseless_instance`, `sp_cdf_dirac_one`). True with Gaussian noise: every near-optimal sequence has `V⁺ → Π(q^m)/(1 − δ)` and `q⁺ → q^m` (`exercise_6_9_iii_gauss_limit`, `exercise_6_9_iii_gauss_limit_optimal`, `gp_gauss_witness`, `gp_gauss_vplus_le`); in the general full-support class: `exercise_6_9_iii_fullsupport_limit`, `exercise_6_9_iii_fullsupport_limit_optimal`; corrections items 49, 77, 78, 79 |
| p. 274, Answer 6.9 | See Green and Porter 1984 | cited |
| pp. 264-265 | Green–Porter optimal only in a limited class: Cournot punishments (worse exist, §6.7.3) and a tail test | verbal |
| p. 265 | Abreu–Pearce–Stacchetti: with concave objectives and MLRP, restrict to two phases with payoffs `V⁺`, `V⁻` (best and worst symmetric perfect-equilibrium payoffs), output `q⁺` / `q⁻`, tail test `p⁺` / inverse tail test `p⁻`, Markovian evolution | OPEN: cited (APS 1985, 1986); needs the self-generation theory for repeated games with imperfect public monitoring |
| p. 265, fn 47 | MLRP: `∂/∂p((∂f/∂Q)/f) < 0`; a low price more likely from high output | `IsSpMLRP`, `footnote_6_47_instance` (`f(p | Q) = Qe^{−Qp}`); the informal reading verbal |
| p. 265, fn 48 | With Cournot punishments optimal `T = +∞` (APS harshest punishment); Porter (1983b) finite when assumptions fail; Bertrand punishments finite; price vs quantity game differ in observability | OPEN: cited (APS, Porter 1983b); the price-game contrast is `claim_6_7_g_finite` |

## §6.7.2.1-6.7.2.2 The One-Period-Deviation Criterion and the Dynamic Programming Equations (pp. 265-266)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 265, §6.7.2.1 | One-period-deviation criterion: no profitable single deviation ⇒ `(R₁, R₂)` optimal; (a) finite sequences of deviations by induction, (b) infinite sequences since `δ < 1` | `claim_6_7_h` (against all behaviour strategies), `amJ_le_of_super` (step a), `amPayoff_le_of_super` (step b), `am_wavg_abs_le`, `am_wavg_le`, `am_wavg_add_const`, `amBound`, `amReward_abs_le` |
| p. 265 | The reasoning applies to much more general games, in particular the supergames of §6.3 | MWG's `MWG.DynamicGames.oneShot_deviation_principle_discounted_iff` (imported via `Supergame.lean`'s `IsSgPerfect`); no new bridge |
| pp. 265-266, §6.7.2.2 | Symmetric case `R₁ = R₂ = R`; finite grid; Markov chain `α_hk ≥ 0`, `∑_k α_hk = 1`; `Π(p_k, p_h)` | `IsAmReaction`, `IsAmMPE` with `α₁ = α₂` |
| p. 266 | `V_h`, `W_k`; `V_h = max_{p_k}[Π(p_k,p_h) + δW_k]` | `amValue`, `amW`, `amW_rel`, `claim_6_7_h` |
| p. 266, (6.17) | `V_h = ∑α_hk[Π + δW_k]`, `W_k = ∑α_kℓ[Π + δV_ℓ]`, `[V_h − Π − δW_k]α_hk = 0`, `V_h ≥ Π + δW_k`, `∑_k α_hk ≥ 1`, `α_hk ≥ 0` | `IsEq617` (with `= 1`), `eq_6_17_value`, `isEq617_of`, `eq_6_17_printed_counterexample` |
| p. 266 | `(R, R)` symmetric MPE iff `(V, W, α)` solves (6.17); complementary bilinear program | `claim_6_7_i`; "complementary bilinear program" verbal |
| p. 266 | To check Table 6.1 it suffices to compute `V_h`, `W_h` and check (6.17) | `kd_eq617`, `kd_mpe36` |
| p. 266 / p. 274, Exercise 6.10 | Compute the valuations for Table 6.1: `V₆ = V₅ = V₄ = 9 + δ4.5/(1 − δ) = 4.5(2 − δ)/(1 − δ)`, `V₃ = 4.5/(1 − δ) = W₃`, `V₂ = 5 + δW₁`, `V₁ = V₀ = δ4.5/(1 − δ) = W₆ = W₅ = W₄ = W₀`, `W₂ = δ²4.5/(1 − δ)`, `W₁ = α(…) + (1 − α)(…)` | `exercise_6_10_values`, `kdA`, `kdW1`, `kdV`, `kdWv`, `kdA_rel`, `kdW1_rel` |
| p. 266 / p. 274, Exercise 6.10 | Compute `α`: indifference `V₁ = 2.5 + δW₁` gives `α = (4δ + 9δ² − 5)/(5δ + 9δ²) ≈ 4/7` | `exercise_6_10_alpha_unique`, `exercise_6_10_alpha` (limit `4/7`, `α < 0` for `δ < 5/9`), `kdAlpha`, `kdAlpha_mem` |
| p. 266 / p. 274, Exercise 6.10 | Check the equilibrium for `δ` close to 1 (Answer: at `p₂` undercutting to `p₁` beats relenting) | `exercise_6_10` (all `δ ∈ [5/9, 1)`, all deviations), `exercise_6_10_alpha` (the Answer's `p₂` check) |
| — | Scale invariance (all profits ×36) | `amJ_mul`, `amPayoff_mul`, `amBestReply_mul_iff` |

## §6.7.2.3 Profits Are Bounded away from Zero (pp. 266-267)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 266 | Grid with step `k`, `Π(p) = (p − c)D(p)`, `V(p)`, `W(p)`, `p^m`; `p*` the smallest maximiser of the best-reply problem to `p^m + k`; a firm's reaction to `p^m + k` is not lower than `p*` | `bsProf`, `bsProf_of_lt`, `bsProf_of_gt`, `bsProf_nonneg`, `bsProf_ge_half`, `bsProf_le`, `mpb_W_ge`, `mpb_support`; `p*` built in `claim_6_7_j` |
| pp. 266-267, Case a | `p* ≥ p^m`: each firm's payoff when it plays `≥ δ²[Π(p^m − k) + δW(p^m − k)]`; `W(p^m − k) ≥ δ³[⋯]`, so `W(p^m − k) ≥ δ³Π(p^m − k)/(1 − δ⁴)`; payoff `≥ (δ²/(1 + δ + δ² + δ³))Π(p^m − k)/(1 − δ)` (and `δ` times this after moving); per period `≈ Π(p^m − k)/4 ≈ Π(p^m)/4` | `claim_6_7_j_case_a`, `claim_6_7_j_case_a_limit` |
| p. 267, Case b | `p* < p^m`: `Π(p*) + δW(p*) ≥ Π(p^m) + δW(p^m)`; `W(p^m) ≥ δΠ(p*)/2 + δ²W(p*)` (a firm at `p^m` is at worst undercut to `p*`); `(1 − δ)W(p^m) ≥ (δ/(1 + δ))(Π(p^m) − Π(p*)/2)`; `Π(p^m) − Π(p*)/2 ≥ Π(p^m)/2`; per firm per period `≥ ≈ Π(p^m)/4` | `claim_6_7_j_case_b` (incl. the justification that every reaction to `p^m` is `≥ p*`) |
| p. 266 | Symmetric equilibrium: average industry profit per period exceeds `Π(p^m)/2` for `δ` close to 1 | `claim_6_7_j` (precise per-firm bounds; see corrections) |
| p. 266 | Asymmetric equilibrium: at least one firm earns on average no less than `Π(p^m)/4` | `claim_6_7_j_asym` (every `δ ∈ [0, 1)`: some firm in Case a or Case b), `claim_6_7_j_asym_limit` (per-period `≥ (1/4 − ε)Π` for `δ` close to 1), `claim_6_7_j_asym_case_a`, `claim_6_7_j_asym_case_b`, `mpb_dp`, `mpb_amW_ge`, `mpb_least_argmax` |
| p. 266, fn 49 | Discrete grid is technical: with a continuum of prices and perfect substitutes there is no best way to undercut | `footnote_6_49` |
| p. 267 | In a KDC equilibrium each firm's per-period profit exceeds `(4/7)Π(p^m)` for `δ` close to 1 | per-firm reading false: `claim_6_7_k_per_firm`, `claim_6_7_k_table`; industry reading OPEN (cited Maskin–Tirole 1988) |
| p. 267 | Focal prices = `{p < p^m : Π(p) ≥ (4/7)Π(p^m)} ∪ {p > p^m : Π(p) ≥ (2/3)Π(p^m)}`; many equilibria | OPEN: cited (Maskin–Tirole 1988); instances: `p^m` focal in `exercise_6_10` |

## §6.7.2.4 The Renegotiation-Proof Equilibrium (pp. 267-268)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 267 | `p̲` below `p^m` with `(1 + δ)Π(p̲) ≥ δΠ(p^m)/2 > (1 + δ)Π(p̲ − k)`; `Π(p̲) ≈ Π(p^m)/4` for `δ` close to 1 | hypotheses C1-C2 of `exercise_6_11`; instance `exercise_6_11_instance` (grid `1/12`: `p̲ = 1/12`); the approximation is verbal |
| p. 267 | `R*(p) = p̲` if `p̲ < p < p^m`, `p^m` otherwise | `rsR`, `rsA`, `mpbRsV`, `mpbRsW`, `rs_cases` |
| p. 267, Exercise 6.11 | `(R*, R*)` forms a Markov perfect equilibrium for `δ` close to 1 | `exercise_6_11` (any grid, explicit conditions C1-C4), `exercise_6_11_instance` (`D = 1 − p`, `c = 0`, grid `1/12`, all `δ ∈ [9/10, 1)`) |
| p. 268 | `(R*, R*)` is the unique pair of equilibrium reaction functions with average industry profit close to `Π(p^m)` for `δ` close to 1; hence the unique symmetric renegotiation-proof equilibrium (`claim_6_7_l`) | OPEN: cited (Maskin–Tirole 1988); renegotiation-proofness is not defined in Lean |

## §6.7.3 Folk Theorems (pp. 268-270)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 268, §6.7.3.1 | Constituent game: action sets `Aᵢ` (finite pure sets; `Aᵢ` read as mixed strategies; correlation ignored), payoffs `Πⁱ(aᵢ, a₋ᵢ)` | MWG stage game `g : I → ((i : I) → A i) → ℝ`, bounded payoffs (pure strategies; see corrections) |
| p. 268 | Reservation utility `Πⁱ* = min_{a₋ᵢ} max_{aᵢ} Πⁱ` | MWG `minimaxValue` (pure) |
| p. 268 | Player `i` cannot get less than `Πⁱ*` in the constituent game, or on average in the repeated game | `claim_6_7_m` (MWG `minimax_le_spne_value`) |
| p. 268 | Individually rational (`Πⁱ > Πⁱ*`) and feasible (`Πⁱ = Πⁱ(a)`) payoff vectors | `IsFtIndivRational`, `IsFtFeasible`, `ft_instance` |
| p. 268 | Bertrand and Cournot: reservation profits are zero (rivals price at zero/cost or flood the market) | `claim_6_7_n` (Bertrand `sg_minimax`; Cournot `ftCournot` = MWG `cfG pLin4 1 3`, `ftCournot_minimax`, `ftCournot_flood`, `ftCournot_bound`) |
| p. 268 | "Any set of profits whose sum does not exceed the monopoly profit is feasible" | `claim_6_7_o` (nonnegative profits, independent mixtures over `{pᵐ, p'}`; `ftMixPay`, `ft_mix_solve`) |
| p. 268 | Repeated game: `Vⁱ = ∑ δᵗΠⁱ(a(t))`, `vⁱ = (1 − δ)Vⁱ`, `aᵢ(t)` a function of past history | MWG `osValue`, `OSProfile`; `footnote_6_14` (normalisation) |
| p. 268 | Friedman (1971): `v` feasible, `vⁱ > Πⁱᴺ` ⇒ ∃ `δ₀ < 1`, ∀ `δ ≥ δ₀`, `v` is a perfect equilibrium payoff | `claim_6_7_p` (pure `a`, as in the book's proof; MWG `proposition_12_AA_3`) |
| p. 268, fn 50 | Nash equilibrium: `Πⁱ(aᵢᴺ, a₋ᵢᴺ) ≥ Πⁱ(aᵢ, a₋ᵢᴺ)` | `footnote_6_50` (MWG `IsStageNash`) |
| p. 269 | Nash threats: deviation gain bounded, loss `(vⁱ − Πⁱᴺ)(δ + δ² + ⋯) → ∞` as `δ → 1` | `claim_6_7_p_loss`; strategies MWG `nashReversion` in `claim_6_7_p` |
| p. 269 | Bertrand, identical costs: Nash = reservation = 0, so all IR feasible payoffs are equilibrium payoffs for `δ` near 1; Cournot: Nash payoffs exceed reservation values | `claim_6_7_q` (Bertrand via `claim_6_3_e`; Cournot `ftCournotNash`, `ftCournotNash_nash`, `ftCournotNash_pay`) |
| p. 269, Figure 6.5 | Payoffs enforceable through Nash threats: Bertrand = whole triangle; Cournot = part of the triangle above the Cournot payoffs | Bertrand: `claim_6_3_e` / `figure_6_3`; Cournot: `figure_6_5` (with `ftCournot_sum_le`) |
| p. 269 | Aumann–Shapley (1976), Rubinstein (1979): every IR feasible payoff enforceable in perfect equilibrium (`δ = 1`); Fudenberg–Maskin quotation; Fudenberg–Maskin (1986): lower hemicontinuity at `δ = 1` | `claim_6_7_r`: OPEN: cited (the minimax-punishment folk theorem for pure minimax values in two-player games is MWG's `folk_theorem`; the cited `δ = 1` and `n`-player mixed versions are not formalised) |
| p. 269, fn 51 | Without discounting: limit (infimum) of average payoffs `(1/T)∑ Πⁱ(a(t))`, or overtaking criterion | verbal |
| p. 269, §6.7.3.2 | Finitely repeated Bertrand / prisoner's dilemma: no collusion | `claim_6_3_a`, `claim_6_5_b` |
| p. 270, Figure 6.6 | Coordination game `(U,L) = (5,5)`, `(U,R) = (0,0)`, `(D,L) = (0,0)`, `(D,R) = (1,1)` | `figure_6_6` (`ftCoord`) |
| p. 270 | Two pure Nash equilibria `(U, L)`, `(D, R)`; three repetitions without discounting: `(D, L)` sustained in period 1 by `(U, L)` twice after compliance, `(D, R)` twice after a deviation; `5 + 1 + 1 < 0 + 5 + 5` | `claim_6_7_s` (MWG `IsFiniteRepeatedSPNE` with `δ = 1`; `ftSigma`, `ftDL`, `ftSigma_cont`) |
| p. 270 | Benoit–Krishna (1985): equilibrium set converges to IR feasible outcomes | `claim_6_7_t`: OPEN: cited |
| p. 270, §6.7.3.3 | Model: finitely repeated; player `i` sane w.p. `1 − α`, crazy w.p. `α` (behaviour at the modeller's disposal) | two-player prisoner's dilemma instance: `Reputation.lean` (`repCrazy`, `repSeqOpt`) |
| p. 270 | Fudenberg–Maskin (1986): any IR feasible payoff sustainable as a perfect Bayesian equilibrium for arbitrarily small `α`, long horizon, `δ` near 1 | `claim_6_7_u`: OPEN: cited |
| p. 270 | Sketch: crazy plays `a` until a deviation, then `aᴺ`; loss `αⁿ⁻¹(vⁱ − Πⁱᴺ)T` → ∞; for `T ≥ T₀` no deviation; collusion during at least `T − T₀` periods; average payoff → `vⁱ` | `claim_6_7_v` (loss over the remaining periods exceeds any bounded gain), `claim_6_7_v_game` (`n` players, `ftCrazy`, `ftCrazy_comply`, `ftCrazy_off`: against all-crazy rivals a deviation with `R + 1` periods left earns `≤ vⁱ + G + RΠⁱᴺ` vs `(R + 1)vⁱ`; with a bounded gain `B` when some rival is sane, deviating is strictly worse for `R ≥ T₀`), `claim_6_7_v_game_instance`, `claim_6_7_v_average`; with sequential rationality of sane types, proved for the two-player prisoner's dilemma (`claim_6_5_e`) |
| p. 270 | Full folk theorem for Bertrand; general games more involved (Fudenberg–Maskin 1986a) | verbal |

## Review Exercises (pp. 460-472)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 460-472 | Review Exercises whose first tag is `[6]` | none: Exercise 23 is tagged `[5, 6]` (Chapter 5); Exercises 40-43 carry no tag |

## References (pp. 274-276)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 274-276 | References | verbal (bibliographic) |
