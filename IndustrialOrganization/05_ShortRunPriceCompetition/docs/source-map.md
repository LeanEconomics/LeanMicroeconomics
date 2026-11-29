# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 5, "Short-Run Price
Competition", pp. 209-238, with the Introduction to Part II, "Strategic Interaction" (pp.
204-208), the Answers and Hints (pp. 234-236) and the Review Exercises whose first tag is `[5]`
(Exercises 20-26, pp. 466-467). Printed pages; Lean names relative to
`TIO.ShortRunPriceCompetition`. Covered: Nash equilibrium, reaction functions and strategic
complements/substitutes (Part II introduction, equations (1)-(5)); the Bertrand paradox,
asymmetric costs and Exercise 5.1, the Edgeworth solution (§5.1-§5.2); rationing rules,
decreasing returns, the capacity-constrained example (5.2)-(5.3), Exercise 5.2, two-stage
games and the Hotelling reduced form (§5.3); Cournot oligopoly (5.4)-(5.13) and Exercises
5.3-5.5 (§5.4); concentration indices, Cowling-Waterson (5.14)-(5.15) and Exercises 5.6-5.8
(§5.5); Cournot existence, uniqueness and limit behaviour (§5.7.1); the capacity-constrained
price game, Lemmas 1-3, (5.16)-(5.17) and Kreps-Scheinkman (§5.7.2.1-§5.7.2.2); Davidson-
Deneckere, Gertner and Exercise 5.9 (§5.7.2.3-§5.7.2.5); and Review Exercises 20-26. All pages
were read from the scan images; none of this chapter's pages is missing. Items marked verbal
are listed only (verbal, graphical, bibliographic or cited); OPEN items state what is missing;
departures and book errors are in [corrections](corrections.md). pp. 237-238 are the
references (listed only).

## Introduction to Part II (pp. 205-208)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 205, Introduction | Price and nonprice competition; instruments by speed of adjustment | verbal |
| p. 206, Figure 1 | Stages of competition (ST price, MT product/cost/capacity, LT R&D) | verbal (graphical) |
| p. 206, roadmap | Chapters 5-10 outline (Bertrand paradox, capacity, repetition, differentiation, entry, R&D) | verbal |
| p. 206, (1) | Nash equilibrium of a two-firm game; bridge to MWG Ch 8 `IsNashEquilibrium` of `bcGame` | `IsNashPair`, `introII_eq_1` |
| p. 206 / p. 207 | Nash equilibrium = mutual best responses; ε-equilibrium (used in §5.1) | `isNashPair_iff_bestResp`, `IsEpsNashPair`, `isEpsNashPair_zero`, `IsNashPair.isEpsNashPair` |
| p. 206, fn 1 | Action vs strategy blurred | verbal |
| p. 206, mixed strategies | Indifference principle: support actions earn the same (expected) profit, optimal over feasible actions (probability-measure version) | `claim_introII_a` |
| p. 206, mixed strategies | Indifference principle for finite games, from MWG's `isBestResponse_iff_support` | `claim_introII_a_finite` |
| p. 206, perfect equilibrium | Two-stage game: SPE iff subgame Nash in every second-stage subgame and Nash of the reduced first-stage game | `IsTwoStageSPE`, `claim_introII_b` |
| pp. 206-207, Bayesian equilibrium | Asymmetric information, PBE | verbal |
| p. 207, collusion | Altruism, contracts, tacit collusion | verbal |
| p. 207, (2) | First-order conditions at a Nash equilibrium | `introII_eq_2` |
| p. 207, (3) | Second-order conditions `Πⁱᵢᵢ ≤ 0` | `introII_eq_3` (via `si_second_order`) |
| p. 207 | Strict concavity in own action: SOC holds, FOC sufficient, eqm = 2 equations in 2 unknowns | `claim_introII_c` (via `si_foc_sufficient`) |
| p. 207, (4) | Reaction function `Πⁱᵢ(Rᵢ(aⱼ), aⱼ) = 0` is the unique best response | `introII_eq_4` (via `si_crit_unique`) |
| p. 207, fn 2 | Existence/interiority of the reaction is assumed (strictly concave profit with no best response) | `footnote_introII_2` |
| p. 207 | Nash iff `a₁* = R₁(a₂*)`, `a₂* = R₂(a₁*)` | `claim_introII_d` |
| p. 207, (5) | `Rᵢ' = Πⁱᵢⱼ / (−Πⁱᵢᵢ)` (implicit differentiation of (4)) | `introII_eq_5` |
| p. 208 | `sign(Rᵢ') = sign(Πⁱᵢⱼ)`; upward iff `Πⁱᵢⱼ > 0`, downward iff `< 0` | `claim_introII_e` |
| p. 208, fn 3 | Strategic complements / substitutes (Bulow-Geanakoplos-Klemperer) | `StrategicComplements`, `StrategicSubstitutes` |
| p. 208, fn 4 | Complements: decrease in `aⱼ` induces decrease in `aᵢ` (R strictly increasing); substitutes conversely | `footnote_introII_4` |
| p. 207-208 | Quadratic instance of the hypothesis bundles (R(b) = kb/2) | `siQuad`, `siQuadD`, `si_quad_hyps`, `si_quad_slope` |
| p. 208, Figure 2 | Reaction curves for substitutes and complements | verbal (graphical); content in `footnote_introII_4` |
| p. 208 | Prices often complements, capacities substitutes; reaction functions a device in simultaneous games, real in sequential games | verbal |

## §5 Introduction (p. 209)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 209 | Chapter roadmap | verbal |

## §5.1 The Bertrand Paradox (pp. 209-211)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 210, model | Demand assumptions (continuous, nonnegative, nonincreasing); bridge from MWG `IsBertrandDemand`; linear instance | `IsTiroleDemand`, `isTiroleDemand_of_mwg`, `isTiroleDemand_bcLinDemand` |
| p. 210, (5.1) | `Πⁱ = (pᵢ − c)Dᵢ(pᵢ, pⱼ)` with tie-splitting (MWG's `mbProfit`) | `tieDemand`, `eq_5_1` |
| p. 210 | Bertrand equilibrium = Nash in prices; bridge to MWG `bertrandGame` | `IsBertrandEqm`, `isBertrandEqm_iff_mwg`, `bp_eqm_nonneg` |
| p. 210 | Aggregate profit = profit at min price ≤ Πᵐ | `claim_5_1_a` |
| p. 210 | Each firm guarantees ≥ 0; `0 ≤ Π¹ + Π² ≤ Πᵐ` | `claim_5_1_b` |
| p. 210 | Bertrand paradox: unique eqm `p₁ = p₂ = c`, (i) price = marginal cost, (ii) zero profit | `claim_5_1_c`, `bertrand_paradox` (via `bp_positive_near`, `bp_deviation`, `bp_lt_not_eqm`, `bp_low_ge_cost`) |
| p. 210 | Hypothesis `D(c) > 0` needed (else other equilibria) | `claim_5_1_c_needs_demand` |
| p. 211, fn 1 | Entry cost F > 0: if one firm enters the other does not; monopoly | `entryPayoff`, `footnote_5_1` |
| p. 211 | Asymmetric costs, conclusion (iii): both charge `c₂` (firm 1 ε below) — no exact eqm under (5.1); exact with ties to firm 1; ε-equilibrium | `exercise_5_1_iii_no_eqm`, `exercise_5_1_iii_tie`, `exercise_5_1_iii_eps`, `exercise_5_1_iii_instance` |
| p. 211 | Conclusion (iv): profits `(c₂ − c₁)D(c₂)` and 0 if `c₂ ≤ pᵐ(c₁)`; otherwise firm 1 charges `pᵐ(c₁)` | `exercise_5_1_iii_tie`, `exercise_5_1_iii_eps`, `exercise_5_1_iv_drastic` |
| p. 211 | Not welfare-optimal; little profit if `c₂` close to `c₁` | verbal |
| p. 211, Exercise 5.1 | Prove (iii) and (iv) (summary, non-drastic case) | `exercise_5_1` (subparts above) |

## Answer to Exercise 5.1 (p. 234)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 234, step 1 | No eqm with both prices above `c₂` | `exercise_5_1_answer_a` |
| p. 234, step 2, fn 37 | Firm 2 does not charge less than `c₂`: such prices are weakly dominated | `footnote_5_37`; also `footnote_5_37_c2` (`c₂` itself weakly dominated) |
| p. 234, step 3 | Firm 1 guarantees profit close to `(c₂ − c₁)D(c₂)` by `c₂ − ε`; highest when market price ≤ `c₂` | `exercise_5_1_answer_b` |
| p. 234, openness | No eqm stricto sensu: no best response to `p₂ = c₂` | `exercise_5_1_answer_c` (and `exercise_5_1_iii_no_eqm`) |
| p. 234, limit | Equilibrium as the limit: `p₁ → c₂`, profit `→ (c₂ − c₁)D(c₂)` | `exercise_5_1_answer_d`, `exercise_5_1_iii_eps` |
| p. 234 | `pᵐ(c₁) < c₂`: firm 1 charges its monopoly price | `exercise_5_1_iv_drastic`, `exercise_5_1_answer_e` |
| p. 234, fn 38 | Same result when firms may supply less than demand (no dominated strategies) | `freeProfit`, `freeProfit_isGreatest`, `freeProfit_of_le`, `freeProfit_of_ge`, `freeProfit_nonneg`, `footnote_5_38` |

## §5.2 Solutions to the Bertrand Paradox (pp. 211-212)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 211, §5.2 intro | Relax one of three assumptions | verbal |
| p. 211, §5.2.1 | Edgeworth: capacity of firm 1 < D(c) ⇒ (c, c) not an eqm (any rationing giving firm 2 ≥ min{k₂, D(p) − k₁}; MWG `IsCapNE`) | `claim_5_2_a` |
| p. 211, fn 2 | See §5.3, §5.7 | verbal |
| pp. 211-212 | Hotel example; capacity as special DRS; no accumulation of capacity at zero gross profit | verbal |
| p. 212, §5.2.2 | Temporal dimension (repeated play, Ch 6) | verbal |
| p. 212, §5.2.3 | Product differentiation (location example; unrelated demands ⇒ monopolies; Ch 7) | verbal |
| p. 212, §5.2.4 | What to make of the Bertrand analysis | verbal |

## §5.3.1 Rationing Rules (pp. 212-214) — module RationingRules

| Source | Claim | Lean |
| --- | --- | --- |
| p. 212, §5.3.1 | Model: `Cᵢ` increasing, convex; competitive supply `p ≡ Cᵢ'(Sᵢ(p))` | `IsCompSupply`; instance `rr_quad_compSupply`, `rr_quad_convex` |
| p. 212, §5.3.1 | With convex `C` and `C'(s) = p`, `s` maximises `pq − C(q)` (firm never supplies more than `S(p)`) | `claim_5_3_a` |
| p. 212, Figure 5.1 | Marginal cost under CRS / DRS / capacity; capacity supply is `q̄` above cost, `0` below | `figure_5_1` (capacity panel); other panels graphical |
| p. 212-213 | Residual demand depends on the rationing rule; unit-demand interpretation; downward-sloping individual demands "left to the reader"; `q̄₁ ≡ S₁(p₁)` as self-imposed capacity | verbal (built into `drSales`) |
| p. 213, §5.3.1.1 | Efficient-rationing residual demand `D̃₂(p₂) = D(p₂) − q̄₁` if `D(p₂) > q̄₁`, else `0` | `effResid`, `effResid_eq_ite` |
| p. 213, Figure 5.2 | Translated demand curve | graphical; content `claim_5_3_b_resid` |
| p. 213 | Efficient rationing maximises consumer surplus (finite unit-demand consumers) | `claim_5_3_b` (with `consSurplus`, `consSurplus_eq`, `IsEffAlloc`, `rr_sum_le_of_top`) |
| p. 213 | Efficient residual demand = outcome of costless resale among consumers | `claim_5_3_b_resid` (`IsEffAlloc` = no gains from bilateral resale), `unitDemand`, `rr_natCast_sub` |
| p. 213, fn 3 | Competitive exchange between consumers is efficient; frictionless arbitrage is strong | verbal |
| p. 213 | Parallel rationing: identical downward-sloping demands, each served `q̄₁/n` | `claim_5_3_c` |
| p. 213-214, §5.3.1.2 | Proportional (randomized) rationing residual `D(p₂)(D(p₁) − q̄₁)/D(p₁)` | `propResid` |
| p. 213, Figure 5.3 | Rotated residual demand curve | graphical |
| p. 214 | Proportional rationing not efficient: consumers with valuation `< p₂` buy at `p₁` | `claim_5_3_d` |
| p. 214 | Firm 2 prefers proportional rationing: residual demand higher at each price | `claim_5_3_e` |
| p. 214 | Other rationing rules (queueing, value of time, least eager first, resale, buying from rival); rules as substitute for consumer analysis | verbal |
| p. 214, fn 4 | Under efficient rationing firm 2 would buy firm 1's capacity: `p₂D(p₂) − p₁q̄₁ − c[D(p₂) − q̄₁] > (p₂ − c)[D(p₂) − q̄₁]` | `footnote_5_4` |

## §5.3.2 Price Competition (pp. 214-215) — module RationingRules

| Source | Claim | Lean |
| --- | --- | --- |
| p. 214 | Competitive outcome `p* = C₁'(q₁) = C₂'(q₂)`, `S₁(p*) + S₂(p*) = D(p*)` | `IsCompPrice` |
| p. 214 | Price game with decreasing returns and efficient rationing (model) | `drSales`, `drProfit`, `drSales_lt`, `drSales_gt`, `drSales_eq` |
| p. 214 | Symmetric increasing MC, efficient rationing: `(p*, p*)` not a Nash equilibrium | `claim_5_3_f`; instance `rr_quad_instance` |
| p. 214, Figure 5.4 | Residual `D(p) − q*`, shaded profit area | graphical |
| p. 214, fn 5 | Profit `p[D(p) − q*] − C[D(p) − q*]` has derivative `q* > 0` at `p*` | `footnote_5_5`, `rr_eventually_gt` |
| p. 214, fn 5 | Reader check: any residual `D̃(p, p*)` right-differentiable at `p*` (e.g. proportional) | `footnote_5_5_b`, `footnote_5_5_b_instance` |
| p. 214-215 | Intuition: second-order loss vs first-order gain | verbal (content `footnote_5_5`) |
| p. 215 | Equilibrium under increasing MC generally in mixed strategies | OPEN: mixed-strategy equilibrium of the DRS price game not formalised |
| p. 215, fn 6 | Ex post incentive to change price; price dynamics | verbal |
| p. 215 | Both firms' prices exceed the competitive price | `claim_5_3_g` (pure strategies); mixed strategies: `claim_5_3_g_mixed` (a best-responding mixed strategy puts no mass on prices below `p*` with positive supply; via `rr_sales_below`, `rr_below_dominated`: such prices are strictly dominated against every rival mixed strategy) |
| p. 215, fn 7 | Pure-strategy intuition: lowest-price firm below `p*` is a local monopolist and raises its price; tie below `p*` as fn 5 | `footnote_5_7`, `rr_supply_gain` |
| p. 215 | Decreasing returns soften price competition | verbal |

## §5.3.2.1 A Capacity-Constrained Example (pp. 215-216) — module CapacityExample

| Source | Claim | Lean |
| --- | --- | --- |
| p. 215 | Model: `D(p) = 1 − p`, capacities at unit cost `c₀ ∈ [3/4, 1]`, MC `0` then `∞`, efficient rationing | MWG `capDemandEx`, `capSales`, `capProfit`, `IsCapNE`; bridge `ce_capSales_gt_eff`; `ce_D_of_le`, `ce_D_of_ge`, `ce_sales_le`, `ce_sales_zero`, `ce_profit_le` |
| p. 215 | `max p(1 − p) = 1/4`; gross profit ≤ 1/4; net profit negative for `q̄ᵢ ≥ 1/3`; never invest more than `1/3` | `claim_5_3_h`, `ce_profit_le_quarter` |
| p. 215 | `q̄₁, q̄₂ ∈ [0, 1/3]`: `p₁ = p₂ = p* = 1 − (q̄₁ + q̄₂)` is an equilibrium | `claim_5_3_i`, `ce_eqm`, `ce_side`, `ce_guarantee` |
| p. 215 | "This equilibrium is unique" | `claim_5_3_i_unique` (positive capacities); `claim_5_3_i_zero_capacity` (counterexample with a zero capacity) |
| p. 215 | Above `p*`: Cournot profit `(1 − q − q̄ⱼ)q`, concave, derivative at `q̄ᵢ` is `1 − 2q̄ᵢ − q̄ⱼ > 0` | `claim_5_3_i_cournot` |
| p. 215 | Auctioneer interpretation; firms choose the market-clearing price | verbal |
| p. 215, (5.2) | `Πⁱᵍ(q̄ᵢ, q̄ⱼ) = [1 − (q̄ᵢ + q̄ⱼ)]q̄ᵢ` | `eq_5_2`; every subgame equilibrium: `ce_eqm_payoff`, `ce_payoff_alone`, `ce_profit_le_cournot` |
| p. 216, (5.3) | `Πⁱⁿ = {[1 − (q̄ᵢ + q̄ⱼ)] − c₀}q̄ᵢ`; "exact Cournot reduced form" | `eq_5_3` |
| p. 216, Exercise 5.2 | Proportional rationing, `q̄ᵢ < 1/4`: both firms charge `p*` | `exercise_5_2_i` (model `propCapSales`, `propCapProfit`, `propCapSales_lt/gt/eq`); `exercise_5_2_needs_small` |
| p. 216, Exercise 5.2 | `Πⁱᵍ(q̄ᵢ, q̄ⱼ) = q̄ᵢ(1 − q̄ᵢ − q̄ⱼ)` | `exercise_5_2_ii` |
| p. 234, Answer 5.2 | Residual `(1 − p)(1 − p* − q̄₁)/(1 − p*)` above `p*`; unconstrained optimum `1/2 < p*`; concavity ⇒ charge `p*` | `exercise_5_2_side` (proved under `q̄₁ + q̄₂ ≤ 1/2`) |
| p. 216 | Large investment costs meant to guarantee small capacities | verbal (`claim_5_3_h`) |
| p. 216 | Exact Cournot form for small capacities (Beckmann: proportional; Levitan–Shubik: efficient) | cited; in the example `claim_5_3_i`/`eq_5_2`, `exercise_5_2_i`/`exercise_5_2_ii` |
| p. 216 | Larger capacities: no pure-strategy equilibrium unless each firm can supply the whole demand at the competitive price | `claim_5_3_j` (example: no pure eqm if `q̄₁ > (1 − q̄₂)/2 > 0`, `q̄₂ > 0`; Bertrand eqm if `q̄₁, q̄₂ ≥ 1`) |
| p. 216 | Mixed equilibria computed (Beckmann; Levitan–Shubik symmetric; Kreps–Scheinkman asymmetric, §5.7) | cited; OPEN here (§5.7 module) |
| p. 216, fn 8 | Further references | verbal |

## §5.3.3 Ex Ante Investment and Ex Post Price Competition (pp. 216-217) — module CapacityExample

| Source | Claim | Lean |
| --- | --- | --- |
| p. 216 | Two-stage game (capacities observed, then prices) ≡ one-stage Cournot game in the example | `claim_5_3_k` (with `CapSet`, `ceU₁`, `ceU₂`, `ceK`, `cePolicy`, `ce_hred`, `ce_policy_nash`, `ce_cournot_nash`, `ce_br`) |
| p. 216, fn 9 | Davidson–Deneckere trace the idea to Sherman | verbal |
| p. 216, fn 10 | Nash eqm of the quantity game = Cournot(-Nash) equilibrium | verbal (= `IsNashPair` of `ceK`) |
| p. 216 | Kreps–Scheinkman (1983): concave demand, efficient rationing, any `c₀` ⇒ two-stage outcome = Cournot outcome | `kreps_scheinkman` (= `claim_5_7_ab`, §5.7.2.2) |
| p. 216, fn 11 | Reduced form not exactly Cournot for large capacities | verbal (§5.7); in the example `claim_5_3_j` |
| p. 216-217 | Two-stage games in Ch 7-8 (location, differentiation); investment before prices | verbal |

## §5.3.4 Discussion (pp. 217-218) — module CapacityExample

| Source | Claim | Lean |
| --- | --- | --- |
| p. 217 | Hotel / street-vendor examples | verbal |
| p. 217 | Definitions: exact Cournot reduced form; Cournot outcome in the two-stage game | hypothesis `hred` / conclusion `IsNashPair K₁ K₂` of `claim_5_3_m` |
| p. 217 | The first result implies the second | `claim_5_3_m` (via `claim_introII_b`; instance `ce_hred`) |
| p. 217 | Allows variants (sequential capacity choice) | verbal |
| p. 217 | Davidson–Deneckere (1986): other rationing rules, small `c₀` ⇒ no Cournot outcome | cited, verbal |
| p. 217, fn 12 | Capacities must be observable before prices (§5.7) | verbal |
| p. 217 | Signalling caveat (Ch 9); no rigid capacity in general | verbal |
| p. 217-218 | Three points: foundations in extreme cases (high `c₀`); non-price actions soften competition | verbal |
| p. 218, fn 13 | Ghemawat (1986) | verbal |
| p. 218 | Strategic substitutes `∂²Πⁱ/∂q̄ᵢ∂q̄ⱼ = P' + P''q̄ᵢ < 0` | `claim_5_3_n`, `claim_5_3_n_instance` |
| p. 218 | Quantity competition = choice of scale | verbal |
| p. 218 | Hotelling reduced form `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/(2t)` (equilibrium derived) | `claim_5_3_o`, `ce_hotelling_ordered`, `hotReduced` (MWG `lcProfit`, `exercise_12_C_17`) |
| p. 218 | `∂²Πⁱ/∂Iᵢ∂Iⱼ < 0` (and `∂²Πⁱ/∂cᵢ∂cⱼ < 0`) | `claim_5_3_p`, `claim_5_3_p_invest` |

## §5.4 Traditional Cournot Analysis (pp. 218-221)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 218, §5.4 | Model: one-stage quantity game, exact Cournot form `Πⁱ = qᵢP(qᵢ + qⱼ) − Cᵢ(qᵢ)`, quantities `≥ 0`; equilibrium | `courProfit`, `IsCourBR`, `IsCourEqm`; bridges `courEqm_iff_genNE` (MWG `IsCournotGenNE`), `courEqm_iff_NE` (MWG `IsCournotNE`), `courBR_iff_residualMonopoly` (MWG `IsMonopolyOptimum`) |
| p. 218, (5.4) | Reaction curve `qᵢ = Rᵢ(qⱼ)` defined by `Πⁱᵢ(Rᵢ(qⱼ), qⱼ) = 0` under strict concavity | `eq_5_4` (via `introII_eq_4`) |
| p. 218 | Marginal profit decreasing in `qⱼ` ⇒ reaction curves downward sloping | `claim_5_4_a` (via `footnote_introII_4`, `cour_hasFDerivAt_marg`); instance `claim_5_4_a_instance` |
| p. 218, Figure 5.5 | Intersection of reaction curves; need not be unique (multiple equilibria) | graphical / verbal |
| p. 218, (5.5) | FOC `P(qᵢ + qⱼ) − Cᵢ'(qᵢ) + qᵢP'(qᵢ + qⱼ) = 0` | `eq_5_5` (with `courMarg`, `cour_hasDerivAt_profit`) |
| p. 219 | Interpretation: competitive firm has no third term; monopoly has `qᵢ` = industry output | verbal |
| p. 219 | Negative externality: each firm's output exceeds the industry-optimal output | `claim_5_4_b` (industry-profit derivative `qⱼP' < 0` at equilibrium; `cour_hasDerivAt_industry`, `cour_exists_left`) |
| p. 219, fn 14 | Industry-optimal FOC: replace `qᵢP'` in (5.5) by `(qᵢ + qⱼ)P'` | `footnote_5_14` |
| p. 219 (italic) | Market price lower than monopoly price | `claim_5_4_c` (common constant cost, via MWG `proposition_12_C_2`), `claim_5_4_c_linear` (asymmetric linear) |
| p. 219 (italic) | Aggregate profit lower than monopoly profit | `claim_5_4_d` (multi-plant joint optimum), `claim_5_4_d_symmetric` (MWG `IsMonopolyOptimum`) |
| p. 219 | Cournot equilibrium does not equalise marginal costs except in the symmetric case | `claim_5_4_e` |
| p. 219 (italic) | Industry cost of production not minimised | `claim_5_4_f` (with `cour_exists_right`) |
| p. 219, (5.6) | `Lᵢ = αᵢ/ε` with `Lᵢ = (P − Cᵢ')/P`, `αᵢ = qᵢ/Q` | `eq_5_6` (ε = TIOMonopoly `elasticity` of `P⁻¹`); printed `ε ≡ −(P'/P)Q` refuted: `eq_5_6_printed_false` |
| p. 219 | Lerner index positive, firms price above marginal cost; Cournot equilibrium not socially efficient | `claim_5_4_g` (with `courWelfare`) |
| p. 219, (5.7) | `Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ''` | `eq_5_7` |
| p. 219, (5.8) | `Πⁱᵢⱼ = P' + qᵢP''` | `eq_5_8`; jointly `cour_hasFDerivAt_marg` |
| p. 219 | `C'' ≥ 0`, `P'' ≤ 0` suffice for concavity; `P'' ≤ 0` for strategic substitutes; both hold for linear demand, constant returns | `claim_5_4_h` |
| p. 219 | More on concavity and existence in §5.7 | verbal (forward reference) |
| p. 219 | Linear model `P = 1 − Q`, `Cᵢ = cᵢqᵢ`: `Rᵢ(qⱼ) = (1 − qⱼ − cᵢ)/2` | `claim_5_4_i` (via MWG `example_12_C_1_br`) |
| p. 219-220 | Cournot equilibrium `qᵢ = (1 − 2cᵢ + cⱼ)/3`, profit `(1 − 2cᵢ + cⱼ)²/9` (unique, interior conditions explicit) | `claim_5_4_j` |
| p. 220 | Output decreases with own marginal cost, increases with rival's (linear); residual-demand intuition | `claim_5_4_k`; intuition verbal |
| p. 220 | Same comparative statics under (a) downward-sloping reaction curves and (b) unique crossing with `R₂` flatter than `R₁` | `claim_5_4_l` |
| p. 220, fn 15 | Stability condition (Ch 8); sufficient `|Rᵢ'| < 1`; output decrease lowers aggregate output after rival's reaction; linear `|Rᵢ'| = 1/2` | `footnote_5_15`, `footnote_5_15_aggregate`, `footnote_5_15_linear`; "treated in chapter 8" verbal |
| p. 220 | Increase in a firm's marginal cost shifts its reaction curve down (monopoly on residual demand; completely general; "go through the argument again as an exercise") | `claim_5_4_m` (via `TIO.Monopoly.costDiff_strictMonoOn`), `courBR_iff_residualMonopoly` |
| p. 220, Figure 5.6 | Effect of an increase in firm 1's marginal cost: firm 1's output falls, firm 2's rises | `figure_5_6`, `figure_5_6_instance` |
| p. 220, (5.9) | `n` firms: `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0` | `eq_5_9` (via MWG `cc_foc`) |
| p. 220 | Lerner index = market share / elasticity for `n` firms | `claim_5_4_n` |
| p. 220, (5.10) | Symmetric linear: `1 − Q − c − qᵢ = 0` | `eq_5_10` (via MWG `footnote_12_12`, bridge `cour_genNE_linear_iff`) |
| p. 220, (5.11) | Symmetric equilibrium `q = (1 − c)/(n + 1)` (unique) | `eq_5_11` (via MWG `exercise_12_C_7`) |
| p. 220, (5.12) | `p = 1 − nq = c + (1 − c)/(n + 1)` | `eq_5_12` |
| p. 220, (5.13) | `Π = (1 − c)²/(n + 1)²` | `eq_5_13` |
| p. 220 | Price and per-firm profit decrease with `n`; aggregate profit `nΠ` decreases; price `→ c` as `n → ∞` | `claim_5_4_o` |
| p. 221 | Cournot with many firms approximately competitive; §5.7 for convergence, existence, uniqueness | verbal |
| p. 221, Exercise 5.3(i) | Three firms, `1 − Q`, zero cost: Cournot equilibrium `q = 1/4`, `Π = 1/16` | `exercise_5_3_i` |
| p. 221, Exercise 5.3(ii) | Two-firm merger lowers the merging firms' profit (`1/9 < 2/16`); "explain" | `exercise_5_3_ii`; explanation verbal |
| p. 221, Exercise 5.3(iii) | All three merge: monopoly profit `1/4` | `exercise_5_3_iii` (via MWG `example_12_B_1`) |
| p. 221, Exercise 5.3(iv) | Price competition, differentiated products, strategic complements: is a two-firm merger profitable? (intuitive) | verbal; precise instance `exercise_5_3_iv` (merger profitable, all prices rise) |
| p. 221, Exercise 5.4(i) | `c₁ = w + r`, `c₂ = 2w + r`: `q₁ = (1 − r)/3`, `q₂ = (1 − r − 3w)/3` | `exercise_5_4_i` |
| p. 221, Exercise 5.4(ii) | Firm 1's profit unaffected by `w` (over some range); envelope theorem; explain | `exercise_5_4_ii`; explanation verbal |
| p. 221, Exercise 5.5(i) | Cost `q²/2`, demand `1 − (q₁ + q₂)`: Cournot equilibrium `q₁ = q₂ = 1/4` | `exercise_5_5_i` (with `cx_kkt`) |
| p. 221, Exercise 5.5(ii) | Second market `a − x₁`: `q₁ = (2 − a)/7`, `q₂ = (5 + a)/21` over the relevant range | `exercise_5_5_ii` (`1/4 ≤ a ≤ 2`, unique, `x₁ = (8a − 2)/21`), `exercise_5_5_ii_corner` (`a ≤ 1/4`), `cx_mm_kkt`, `cxMM2_eq` |
| p. 221, Exercise 5.5(iii) | At `a = 1/4` a small increase in `a` hurts firm 1 (envelope theorem); interpret | `exercise_5_5_iii` (right derivative `−1/84`, left derivative `0`, not differentiable; `V(a) < V(1/4)` on `(1/4, 71/228)`); interpretation verbal |
| p. 235, Answer 5.3 | (i)-(iii) values; (iv) multiproduct firm internalises, third firm raises price, "puppy-dog strategy"; references | values in `exercise_5_3_i`-`exercise_5_3_iii`, `exercise_5_3_iv`; rest verbal |
| p. 235, Answer 5.4 | `Π¹ = max q₁[1 − q₁ − q₂ − (r + w)]`, `∂Π¹/∂w = q₁(−∂q₂/∂w − 1) = 0`; two effects, either may dominate in general | `exercise_5_4_ii`; "either may dominate" verbal |
| p. 235, Answer 5.5 | `1 − 3q₁ − q₂ = 0`, `Π¹ = Π² = 3/32`, marginal cost `1/4`; `dΠ¹/da = −q₁/21 + x₁`; lean-and-hungry interpretation | `exercise_5_5_i`, `exercise_5_5_iii`; interpretation verbal |

## §5.5 Concentration Indices and Industry Profitability (pp. 221-223)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 221, §5.5 | Motivation: Bertrand/Cournot as basic models; prices uninformative without cost data; profit rates and market shares more readily observed | verbal |
| p. 221 | Concentration index; market shares `αᵢ = qᵢ/Q`, `Σ αᵢ = 1` | `marketShare`, `IsShares`, `marketShare_isShares` |
| p. 221 | `m`-firm concentration ratio `Rₘ = Σᵢ₌₁ᵐ αᵢ` (shares ordered `α₁ ≥ ⋯ ≥ αₙ`, `m < n`) | `concRatio` (largest share of at most `m` firms); bridge to the sorted sum `concRatio_antitone` |
| p. 221 | Herfindahl index `R_H = Σ αᵢ²` | `herfindahl` |
| p. 221, fn 16 | `R_H` usually denoted `H` | verbal |
| p. 222 | Entropy index `R_e = Σ αᵢ ln αᵢ` | `entropyIndex` |
| p. 222 | Encaoua–Jacquemin properties: (a) symmetry, (b) Lorenz condition (mean-preserving spread increases `R`), (c) `R(1/n, …) ≥ R(1/(n+1), …)` | `EJSymmetric`, `EJLorenz` (with `Majorizes`), `EJTransfer`, `EJEntry` |
| p. 222 | A family satisfying these properties: `R = Σ αᵢ h(αᵢ)`, `h` nondecreasing, `α h(α)` convex | `IsEJFamily`, `ejIndex`; `claim_5_5_a` ((a), (b) in footnote 17's majorization form (Hardy–Littlewood–Pólya–Karamata, via `footnote_5_17_c`), transfer principle, (c)), `claim_5_5_a_extremes` (minimum at equal shares, maximum at monopoly); Tirole does not claim the family is the only one |
| p. 222 | Herfindahl (`h(α) = α`) and entropy (`h(α) = ln α`) belong to the family | `claim_5_5_b` |
| p. 222 | `Rₘ` satisfies the properties but does not belong to the family | `claim_5_5_c` ((a), (b), transfer, (c)); `claim_5_5_d` (`m ≥ 1`: no `h` whatever) |
| p. 222, fn 17 | Majorization (`Rₘ ≥ R̃ₘ` for all `m`) ⇒ `R` higher (Lorenz criterion) | definition `EJLorenz` (with `Majorizes`) |
| p. 222, fn 17 | Lorenz criterion equivalent to the transfer principle | Lorenz ⇒ transfer: `footnote_5_17_a` (with `ci_concRatio_transfer`); transfer ⇒ Lorenz for symmetric indices: `footnote_5_17_c` (Muirhead's lemma `ci_muirhead_sorted`: majorization is reached by finitely many transfers between ordered shares; `ciPartial`, `ci_partial_succ`, `ci_sort_antitone`, `ci_concRatio_sorted`, `ci_isShares_comp`); without symmetry false: `footnote_5_17_c_needs_symmetry` (`ciAsymIndex`) |
| p. 222, fn 17 | Lorenz criterion ⇒ `R` minimal at equal shares, maximal at single-firm monopoly | `footnote_5_17_b` (with `ci_concRatio_equal_le`, `ci_concRatio_le_mono`) |
| p. 222 | Bain's concentration–collusion hypothesis; cross-section studies | verbal |
| p. 222, fn 18 | Empirical literature (Scherer, Schmalensee, Hannah–Kay, Curry–George) | verbal |
| p. 222 | Symmetric firms: `Rₘ = m/n`, `R_H = 1/n`, `R_e = ln(1/n)`, decreasing in `n` | `claim_5_5_e` |
| p. 222 | Bertrand: market price and industry profits independent of the number of firms | `claim_5_5_f` (all `n ≥ 2`, via MWG `exercise_12_C_1`) |
| p. 222 | Cournot: negative correlation between number of firms and profitability | `claim_5_5_g` (via `claim_5_4_o`) |
| p. 222, fn 19 | Endogenous number of firms (entry cost) may offset | verbal (Ch 7) |
| p. 222 | Asymmetric shares: no unambiguous measure of concentration | verbal |
| p. 222, (5.14) | Cowling–Waterson: `Π = Σ (p − cᵢ)qᵢ = Σ pαᵢqᵢ/ε = (pQ/ε) Σ αᵢ²` | `eq_5_14` (true elasticity; with `ci_foc`, `ci_lerner`); printed elasticity refuted: `eq_5_14_printed_false` |
| p. 223, (5.15) | Unit-elastic demand `Q = k/p`: `Π = k R_H` | `eq_5_15` (also `ε = 1`); hypotheses instance `eq_5_15_instance` |
| p. 223 | Herfindahl an exact measure of profitability up to a constant | `eq_5_15` |
| p. 223, Exercise 5.6 (i) | CRS + Cournot: industry profit / industry revenue = `R_H/ε` | `exercise_5_6_i` |
| p. 223, Exercise 5.6 (ii) | Cournot: average Lerner index `Σ αᵢLᵢ = R_H/ε` | `exercise_5_6_ii` |
| p. 223 | Demsetz: asymmetries yield high concentration and high profit; Bertrand with constant costs: lowest-cost firm prices at second-lowest cost, takes all the market (highest concentration for any E–J index), positive profit; symmetric firms: no profit | `claim_5_5_h` (via `exercise_5_1`, `footnote_5_17_b`, `claim_5_1_c`) |
| p. 223, Exercise 5.7 | Linear demand, `c₁ + c₂ = 2c`: more asymmetric costs ⇒ higher concentration index and higher industry profit | `exercise_5_7` (equilibrium, `Q = 2(1 − c)/3`, shares, `R_H`, profit formula of the answer), `exercise_5_7_spread` (`R_H` and profit strictly up in `|d|`), `exercise_5_7_lorenz` (every Lorenz index up; with `ci_two_majorizes`) |
| p. 223 | Intuition (cost asymmetries ⇒ output asymmetries and rents); Schmalensee 1987 | verbal |
| p. 223 | Symmetric case: number of firms unrelated to welfare under Bertrand | `claim_5_5_f` (price `c` for every `n ≥ 2`) |
| p. 223 | Symmetric case: number of firms positively related to welfare under Cournot | `claim_5_5_i` (linear model, `W(n) = ((1 − c)²/2)(1 − 1/(n+1)²)`) |
| p. 223 | Asymmetric firms: concentration need not be systematically related to welfare or profitability | verbal |
| p. 223, Exercise 5.8 (i) | `δW = Σ (p − Cᵢ')δqᵢ` | `exercise_5_8_i` (`ciWelfare` = gross surplus − cost; derivative along `δq`) |
| p. 223, Exercise 5.8 (ii) | Under Cournot, the upper bound on `δW` subject to `Σ (δqᵢ)² ≤ k` is proportional to `√R_H`; discuss | `exercise_5_8_ii` (`IsGreatest`, value `(p√k/ε)√R_H`); discussion verbal |
| p. 223 | Indices easily computable but endogenous; no causal interpretation | verbal |
| p. 235, Answer 5.6 | Computations for Exercise 5.6 | `exercise_5_6_i`, `exercise_5_6_ii` |
| pp. 235-236, Answer 5.7 | `Q = (2/3)(1 − c)` independent of asymmetry; `α₁` up, `α₂` down ⇒ any Lorenz index up; `Π = (1/9)[18c₁(c₁ − 2c) + (2 − 4c + 20c²)]`, convex in `c₁`, minimum at `c₁ = c` | `exercise_5_7`, `exercise_5_7_spread`, `exercise_5_7_lorenz` |
| p. 236, Answer 5.8 | `W` = gross surplus − total cost; Lagrangian; `δW = (p√k/ε)√R_H` ("industry performance gradient index") | `exercise_5_8_i`, `exercise_5_8_ii`; discussion (small changes, open question, Dansby–Willig) verbal |

## §5.6 Concluding Remarks (pp. 223-224)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 223-224, §5.6 | Bertrand gives competitive outcomes; softening by rising marginal costs, repeated interaction, differentiation | verbal |
| p. 224 | Capacities then prices: under strong assumptions, market-clearing (auctioneer) prices, a foundation for Cournot | verbal (proved in the capacity modules of this chapter) |
| p. 224 | Bertrand for flat marginal costs, Cournot for sharply rising ones; capacity justification must be checked per model; quantity competition as choice of scale | verbal |

## §5.7.1.1 Existence of a Pure-Strategy Equilibrium (pp. 224-226)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 224, §5.7.1 | One-stage Cournot model (no price competition); incomplete account of the literature | verbal |
| p. 224, §5.7.1.1 | Merits of pure-strategy equilibria (simplicity, no ex post regret, sensitivity of mixed equilibria to adjustment); two firms, extension straightforward; profits `C²` | verbal |
| p. 224 | First approach (Szidarovszky–Yakowitz): profit concave in own output; sufficient `Cᵢ'' ≥ 0`, `P'' ≤ 0` | `claim_5_4_h` (restated from §5.4) |
| p. 224 | With concave profits one can define continuous reaction functions `Rᵢ(qⱼ)` | `claim_5_7_a` (with `ce_argmax_continuousOn`; compactness via `P(Q) ≤ 0` for `Q ≥ Q̄`, `C` nondecreasing, which also gives `Rᵢ ≤ Q̄`) |
| p. 224, fn 20 | `Πⁱᵢᵢ < 0` ⇒ reaction functions single-valued | `footnote_5_20` (strict concavity on `[0, ∞)` and uniqueness of the maximizer; `ce_max_unique`), `footnote_5_20_instance` |
| p. 224 | `P(0) > Cᵢ'(0)`: each firm would produce a small quantity as a monopolist | `claim_5_7_b`, `claim_5_7_b_instance` |
| pp. 224-225, Figure 5.7 | `Rⱼ⁻¹(0) > Rᵢ(0) = qᵢᵐ` ⇒ reaction curves intersect | `figure_5_7` (IVT; one of the two conditions suffices) |
| p. 225 | These conditions + strict concavity ⇒ pure-strategy Cournot equilibrium exists | `claim_5_7_c` |
| p. 225 | Conditions satisfied for linear demand and constant marginal costs "not too high" | `claim_5_7_d` (`0 ≤ cᵢ < 1`, `1 − 2c₂ + c₁ > 0`; via `ce_strictConcave_linear`, `claim_5_4_i`) |
| p. 225, fn 21 | `qᵢ(Q)` from `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0`, or `0` if no solution; continuous and nonincreasing | definitions `ceAggFOC`, `IsAggResponse`; `footnote_5_21_mono` (nonincreasing, strictly while positive; `P'' ≤ 0`, `Cᵢ'' ≥ 0` suffice), `footnote_5_21_response_unique`; continuity assumed in `footnote_5_21` and proved for the instance |
| p. 225, fn 21 | Cournot equilibrium obtained from `Q = Σᵢ qᵢ(Q)` | `footnote_5_21_eqm` (`n` firms, MWG's `IsCournotGenNE` ⟺ every `qᵢ` is the aggregate response to `Σ q`) |
| p. 225, fn 21 | Brouwer: fixed point exists (compactness: `Σ qᵢ(0) ≥ 0`, `Σ qᵢ(Q) < Q` where `P(Q) = 0`); unique since the `qᵢ` decrease | `footnote_5_21` (IVT; existence and uniqueness), `footnote_5_21_instance` (`n` firms, `P = 1 − Q`, `Cᵢ = cᵢq + q²/2`: fixed point and Cournot equilibrium) |
| p. 225, Remark | Second derivative of `Πⁱ` is `qᵢP''(Q) + 2P'(Q) − Cᵢ''(qᵢ)` | `eq_5_7` (restated) |
| p. 225, Remark | Large `n`, `Cᵢ'' ≥ 0`, `P'(Q) →` strictly negative constant, `qᵢ → 0` ⇒ `Πⁱ` eventually strictly concave | `claim_5_7_e` (sign at the relevant outputs, `P''` bounded), `claim_5_7_e_instance` |
| p. 225, Remark | If `qᵢ ↛ 0`: Novshek–Sonnenschein (1978), equilibrium with vanishing proportion of mixed strategies under replication | OPEN: cited result (their construction is not in the text) |
| p. 225, fn 22 | General-equilibrium demand downward sloping in a large economy | OPEN: cited (Novshek–Sonnenschein), verbal |
| p. 225 | Profits need not be concave (sufficiently convex demand; Friedman 1983, Roberts–Sonnenschein 1977 counterexamples); reaction functions may jump | verbal; nonexistence without quasiconcavity: MWG's `smallType_12_C_393_nonexistence` |
| p. 225 | Second approach (McManus, Roberts–Sonnenschein, Vives): symmetric firms, convex cost ⇒ jumps in the common reaction function are jumps up | `claim_5_7_f` (`q + R(q)` nondecreasing, left limit ≤ right limit; no `P''` assumption; from MWG's `exercise_12_C_8c_monotone`, `exercise_12_C_8c_jump` via `ce_courBR_iff_isBROn`), `claim_5_7_f_instance` |
| p. 226, Figure 5.8 (left) | Jumps down and nonexistence (no `q` optimal against itself) | `figure_5_8` (`ceJumpDown`) |
| p. 226, Figure 5.8 (right) | Jumps up and existence: symmetric pure-strategy equilibrium | `claim_5_7_g` (convex nondecreasing `C`, `P` continuous strictly decreasing, `P ≤ 0` beyond `Q̄`; from MWG's `cbr_symmetric_fixed_point`), `claim_5_7_g_instance` |
| p. 225, fn 23 | `P'' ≥ 0`, zero costs: reaction `q₂` at `q₁ − ε`, `q₂' < q₂` at `q₁ + ε`; adding optimality conditions + first-order Taylor ⇒ contradiction, no jump down | `footnote_5_23` (the footnote's setting is contradictory; proof needs the first-order conditions, not `P'' ≥ 0`; `ce_symm_quot`), `footnote_5_23_gap` (added inequalities alone consistent for `P'' = 0`), `footnote_5_23_instance` |
| p. 225, fn 23 | Reader may check the property for general convex costs | `claim_5_7_f` |
| p. 225 | Novshek (1985), Bamon–Fraysse (1985): marginal revenue increasing in the other's output ⇒ pure-strategy equilibrium exists | OPEN: cited result (Novshek's existence proof for `n` asymmetric firms is not given in the text) |

## §5.7.1.2 Uniqueness (pp. 225-226)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 225-226, Figure 5.9 | Pure-strategy Cournot equilibrium need not be unique (multiple Cournot equilibria) | `figure_5_9` (continuum `(t, 2 − t)`, from MWG's `cbrDemandE_br`) |
| p. 226 | Differentiating `Πⁱᵢ(Rᵢ(qⱼ), qⱼ) = 0`: `|Rᵢ'(qⱼ)| = |Πⁱᵢⱼ/Πⁱᵢᵢ|` | `claim_5_7_h` (from `introII_eq_5`) |
| p. 226 | Sufficient for a unique intersection: `R₁` steeper than `R₂` whenever they intersect (points A, C) | `claim_5_7_i` (as `R₁'R₂' < 1` at intersections; `ce_two_zeros_false`) |
| p. 226 | Sufficient: `|Rᵢ'| < 1` over the relevant range; `|Πⁱᵢᵢ| > |Πⁱᵢⱼ|` sufficient for uniqueness | `claim_5_7_j` (`|Πⁱᵢᵢ| > |Πⁱᵢⱼ|` ⇒ `|Rᵢ'| < 1`), `claim_5_7_k` (`|Rᵢ'| < 1` ⇒ at most one intersection) |
| p. 226 | Linear demand, constant returns: condition satisfied, slope `1/2` | `claim_5_7_l` (also `footnote_5_15_linear`, `claim_5_4_j`) |
| p. 226, fn 24 | `n` firms: `|Πⁱᵢᵢ| > |Σ_{j≠i} Πⁱᵢⱼ|` (where `pᵢ ≥ Cᵢ'`) sufficient; does not require perfect substitutes (Friedman 1983) | corrected: `footnote_5_24` (row dominance `Σ_{j≠i}|Πⁱᵢⱼ| < |Πⁱᵢᵢ|` ⇒ at most one solution of the first-order conditions), `footnote_5_24_instance`; `footnote_5_24_cournot` (perfect substitutes: the two conditions coincide); counterexample `footnote_5_24_printed_false` (three differentiated goods, two equilibria) |

## §5.7.1.3 Convergence to the Competitive Equilibrium (pp. 226-228)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 226 | Small firms more willing to expand (expansion mostly a negative externality on others) | verbal |
| p. 226, fn 25 | Roberts–Postlewaite (1976) | verbal (cited) |
| pp. 226-227 | Ways of increasing `n`: replication of firms, of consumers, free entry with fixed costs or lower MES; literature (Gabszewicz–Vial, Novshek–Sonnenschein, Hart, Roberts, Mas-Colell, JET 1980) | verbal |
| p. 227, fn 26 | Hart (1985) survey | verbal (cited) |
| p. 227, Figure 5.10 | U-shaped average cost `C(q)/q`, MES `1`, minimum `c`, `C(0) = 0`; family `C_α(q) = αC(q/α)` | `clScaledCost` |
| p. 227 | MES of `C_α` is `α` | `claim_5_7_m` |
| p. 227, fn 27 | `min_q C_α(q)/q = min_q C(q/α)/(q/α)`, reached at `q/α = 1`, equal to `c` | `footnote_5_27` (`cl_avg`) |
| p. 227 | Free entry, infinitely many potential firms; operating firms earn `≥ 0`, nonoperating ones `≤ 0` on entering | `IsFreeEntryCournot` |
| p. 227 | If an equilibrium exists, `Q ∈ [Q* − α, Q*]`, `Q* = D(c)` | `claim_5_7_n`, `claim_5_7_n_instance` (`P = 2 − Q`, `C = clCostU`, `α = 1`: one firm at `2/3`) |
| p. 227 | Existence of the free-entry equilibrium (Novshek–Sonnenschein 1978, or the Remark) | OPEN: cited existence result |
| p. 227 | Competitive equilibrium in the limit `α → 0` | `claim_5_7_o` (total output and price converge), `claim_5_7_o_instance` |
| p. 227 | Hart (1979): smallness relative to the market, not numbers, matters | verbal |
| p. 227 | Monopolist with ten units, ten unit-demand consumers with valuations `10, …, 1`, sells only the monopoly quantity 5 | corrected: `claim_5_7_p` (maximal revenue `30` from 5 units at price 6 or 6 units at price 5); `claim_5_7_p_printed` (5 is not the unique optimum); definitions `hartDemand`, `hartSales`, `hartRevenue` |
| p. 227 | Consumption replicated ≥ 10 times: sells all ten units at price 10, no distortion | `claim_5_7_q` |
| pp. 227-228, Figure 5.11 | `K ≥ 1` islands, `q = KD(p)`, `P(q/K) = P(q̃)`; `C̃_K(q̃) = C(Kq̃)/K`, `C̃_K' = C'(Kq̃)` shifts northwest | `claim_5_7_r`, `claim_5_7_r_instance` |
| p. 228 | Monopolist equates per-island marginal revenue and cost; large `K`: operates on the upper part of demand, takes price ≈ highest valuation | verbal |
| p. 228 | Allen–Hellwig (1986): capacity-constrained price game, `n → ∞`, exogenous capacities: equilibrium price distribution converges in distribution to the competitive outcome | OPEN: cited result (mixed-strategy equilibria of the capacity game with many firms) |
| p. 228, fn 28 | Proportional rationing; no convergence in support (monopoly prices persist with vanishing probability); Vives (1986): with efficient rationing the support converges | OPEN: cited results |

## §5.7.2.1 The Price Game (pp. 228-231)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 228, §5.7.2 | Roadmap: pure equilibrium iff capacities "not too high"; mixed otherwise; highest-capacity firm earns Stackelberg follower profit; Cournot capacities lead to the pure region | verbal; precise content in `claim_5_7_v`, `claim_5_7_w`, `claim_5_7_z`, `claim_5_7_ab` |
| p. 228 | Model: two firms, rigid capacities `q̄ᵢ`, `c = 0`, efficient rationing, `P` concave, simultaneous prices | `KSDemand`, `ks_linear`; MWG `capSales`/`capProfit`/`IsCapNE` with `c = 0`; bridge `ks_demand_concave` (`P` concave ⇒ `D` concave where positive) |
| p. 228, fn 29 | Efficient rationing: see §5.3 | verbal (cross-reference; `effResid` in RationingRules) |
| p. 229, Lemma 1 | In a pure equilibrium `p₁ = p₂ = P(q̄₁ + q̄₂)`, firms sell up to capacity | `claim_5_7_s`; needs `P(q̄₁ + q̄₂) > 0`: `claim_5_7_s_needs_positive_price` |
| p. 229 | `Rᵢ(qⱼ)`: Cournot best response without capacity cost | MWG `IsCournotBRc P 0`; `ks_br`, `ks_br_pos_price`, `ks_below_peak` |
| p. 229 | Concave demand ⇒ `Rᵢ` single-valued | `claim_5_7_t` |
| p. 229 | ... and decreasing | `claim_5_7_t_anti` |
| p. 229, Lemma 2 | In a pure equilibrium `pᵢ ≥ P(q̄ⱼ + Rᵢ(q̄ⱼ))` | `claim_5_7_u` |
| p. 229 | Pure equilibrium exists only if `q̄ᵢ ≤ Rᵢ(q̄ⱼ)` for all `i` | `claim_5_7_v`; false as printed for huge capacities: `claim_5_7_v_printed_false` |
| p. 229 | Above either reaction curve only a mixed equilibrium is possible | `claim_5_7_v` (no pure equilibrium); mixed equilibria: `claim_5_7_z` |
| p. 229 | Conversely, under both curves `p₁ = p₂ = P(q̄₁ + q̄₂)` is an equilibrium (lowering pointless; raising sells `qᵢ ≤ Rᵢ`) | `claim_5_7_w`, `ks_eqm_side`, `ks_res_le` |
| p. 230, Fig. 5.12 | Pure-strategy region under both reaction curves, corner at Cournot capacities | `figure_5_12` |
| p. 230 | At Cournot capacities the equilibrium price is `P(q₁* + q₂*)` | `claim_5_7_x` |
| p. 230 | In the pure region the reduced-form profits are exactly Cournot | `claim_5_7_x_general` (pure equilibria), `claim_5_7_x_mixed` (all equilibria, mixed included) |
| p. 230 | Proportional rationing: firm 1's profit for `p > p*` is `[pD(p)]q₁*/(q₁* + q₂*)` | `claim_5_7_y` |
| p. 230 | Hence firm 1 charges the monopoly price, which exceeds `p*` (§5.4): not an equilibrium | `claim_5_7_y_not_eqm` (revenue comparison as hypothesis), `claim_5_7_y_instance` (linear: `1/8 > 1/9`) |
| p. 230 | The analysis cannot be extended to proportional rationing | verbal (see §5.7.2.3) |
| p. 230 | Mixed equilibria exist (Dasgupta–Maskin 1986) | OPEN: cited, existence for discontinuous games not formalised; one instance `claim_5_7_z_instance` |
| p. 230 | Mixed strategy = cdf on `[p̲ᵢ, p̄ᵢ]`; optimal iff only profit-maximising prices are chosen | `ksExpSales`, `ksPay`, `IsKSMixedEqm`, `ksExpSales_eq_integral`, `ksExpSales_dirac`, `ks_mixed_of_pure`, `IsKSMixedEqm.symm` (indifference principle: `claim_introII_a`) |
| p. 230, fn 30 | `Fᵢ` nondecreasing, right-continuous; atom at `p` iff `F(p) > lim_{p'↑p} F(p')` | `footnote_5_30` |
| p. 230, fn 30 | Equilibrium distributions have densities, possibly an atom at the upper bound | OPEN: cited (Kreps–Scheinkman 1983); not needed for Lemma 3 |
| p. 230, Lemma 3 | In the mixed region the highest-capacity firm earns `Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))` | `claim_5_7_z`; upper half for all `q̄ᵢ ≥ q̄ⱼ > 0`: `ks_lemma3_le`; instance: `claim_5_7_z_instance` |
| p. 230, proof step (1) | `p̲₁ = p̲₂ = p̲`; at `p̲` each sells its capacity; profit `p̲q̄ᵢ`; `p̲ > P(q̄₁ + q̄₂)` | `claim_5_7_z_step1` (as `V₁ ≤ p̲·min{q̄₁, D(p̲)}` and `V₂ ≥ p·min{q̄₂, D(p)}` for `p < p̲`), `ks_link` (`V₁q̄₂ ≤ V₂q̄₁`); the equalities themselves are not needed |
| p. 230, fn 31 | `p̲` optimal by continuity if it is an infimum | inside `claim_5_7_z_step1` (limit argument) |
| p. 230-231, proof step (2) | At the top price the high firm earns `p̄ᵢ(D(p̄ᵢ) − q̄ⱼ) = qᵢP(qᵢ + q̄ⱼ)`, so `qᵢ = Rᵢ(q̄ⱼ)` and its profit is `Π^F(q̄ⱼ)` | `eq_5_16`, with `ks_res_le_br` / `ks_res_le` |
| p. 231, fn 32 | `qᵢ > Rᵢ`: raise price toward `P(q̄ⱼ + Rᵢ)`; `qᵢ < Rᵢ`: then `qᵢ = q̄ᵢ`, pure equilibrium | `footnote_5_32` (strict loss off `Rᵢ`, higher price); equilibrium part inside `ks_lemma3_le` (case `q̄ⱼ ≤ R(q̄ᵢ)`) |
| p. 231 | Definition of the Stackelberg follower profit `Π^F(q̄ⱼ) = Rᵢ(q̄ⱼ)P(q̄ⱼ + Rᵢ(q̄ⱼ))` | written out as `b * P (q + b)` with `IsCournotBRc P 0 q b` |
| p. 231, (5.16) | `Π^F(q̄ⱼ) = p̲q̄ᵢ` | `eq_5_16` (the top firm's profit `≤` its follower bound; with `claim_5_7_z_step1` the `p̲` link) |
| p. 231 | If `q̄ⱼ > q̄ᵢ`, `j` guarantees `Π^F(q̄ᵢ)` by charging `P(q̄ᵢ + Rⱼ(q̄ᵢ))` | `eq_5_17` |
| p. 231, fn 33 | Reaction slope `> −1`: `q̄ᵢ < q̄ⱼ ⇒ P[q̄ᵢ + R(q̄ᵢ)] > P[q̄ⱼ + R(q̄ⱼ)]` | `footnote_5_33` (weak, no derivatives), `footnote_5_33_strict` (strict, differentiable `P`) |
| p. 231, (5.17) | `p̲q̄ⱼ ≥ Π^F(q̄ᵢ)` | `eq_5_17` (equilibrium profit `≥ Π^F(q̄ᵢ)`) |
| p. 231 | Eliminating `p̲`: `Π^F(q̄ⱼ)q̄ⱼ ≥ Π^F(q̄ᵢ)q̄ᵢ` | inside `ks_lemma3_le` (`ks_link` + `eq_5_16`) |
| p. 231, fn 34 | `q̄ᵢ < q̄ⱼ ⇒ Δ = Π^F(q̄ⱼ)q̄ⱼ − Π^F(q̄ᵢ)q̄ᵢ < 0` (integral/envelope argument) | `footnote_5_34` (`Δ ≤ 0` when `R(q̄ⱼ) ≤ q̄ᵢ`), `footnote_5_34_strict`; proved algebraically, no integral |
| p. 231, proof step (3) | No common atom at `p̄ > P(q̄₁ + q̄₂)`: each firm better off slightly below `p̄` | `claim_5_7_z_step3` |
| p. 231 | Conclusion: the firm with the highest capacity earns `Π^F(q̄ⱼ)` | `claim_5_7_z` |
| p. 231 | Construction of a mixed equilibrium (increasing distributions on `[p̲, p̄]`, K–S 1983) | cited; worked linear symmetric instance `claim_5_7_z_instance` (`F(p) = (8p − 1)/(16p²)` on `[1/8, 1/4]`, `ksMixCdf`, `ksMixMeasure`) |

## §5.7.2.2 Choice of Capacities (pp. 231-232)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 231 | Model: prior simultaneous capacity choice at unit cost `c₀ > 0`; `q**` maximises `q[P(q + q**) − c₀ − c]`, `c = 0` | hypotheses `hc0`, `hqs` of `claim_5_7_ab` |
| p. 231, Fig. 5.13 | Reaction curves move out once capacity is sunk: `R(q**) > q**`; `q** < q*` | `figure_5_13` (`R(q**) ≥ q**`, `q** ≤ q*`), `claim_5_7_aa` (strict, differentiable `P`) |
| pp. 231-232 | The Cournot outcome `(q**, q**)` is an equilibrium of the two-stage game; second-stage price `P(2q**)` | `claim_5_7_ab` = `kreps_scheinkman`; `claim_5_7_ac` (Nash equilibrium of the reduced capacity game for every selection of price equilibria) |
| p. 232 | `j` playing `q ≤ R(q**)` gets `q[P(q + q**) − c₀] ≤ q**[P(2q**) − c₀]` | inside `claim_5_7_ab` (via `claim_5_7_x_mixed`, `footnote_5_33`, `claim_5_7_t_anti`) |
| p. 232 | `j` playing `q > R(q**)` "gets exactly `Π^F(q**) = R(q**){P[R(q**) + q**] − c₀}`" | corrected: `claim_5_7_ab_printed` (gross exactly `Π^F(q**)`, net strictly less) |
| p. 232 | `Π^F(q**) ≤ q**[P(2q**) − c₀]` since `q**` is the best first-period reaction | inside `claim_5_7_ab` |
| p. 232 | Uniqueness of the capacity equilibrium | OPEN: cited (Kreps–Scheinkman 1983) |
| p. 232 | Existence of a price equilibrium after every capacity pair (needed for a full SPE) | OPEN: cited (Dasgupta–Maskin 1986 / K–S construction); `claim_5_7_ac` is stated for any selection |
| p. 216, §5.3 (pointer) | Kreps–Scheinkman: concave demand, efficient rationing, any `c₀` ⇒ two-stage outcome = Cournot | `kreps_scheinkman` (= `claim_5_7_ab`), `claim_5_7_ac` |

## §5.7.2.3 Discussion of the Rationing Rule (pp. 232-233)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 232, §5.7.2.3 | Davidson–Deneckere: for virtually any rule other than efficient rationing the Cournot outcome is not an equilibrium of the two-stage game | verbal overview; precise content `claim_5_7_aj`, `claim_5_7_ak` |
| p. 232 | Firm 2's Cournot first-order condition `P'(q₁ + q₂)q₂ + P(q₁ + q₂) − c − c₀ = 0` at `q₁ = q₂ = q**` | `claim_5_7_ad` |
| p. 232 | `p** ≡ P(2q**)`; `D(p₂∣p₁)` residual demand; `D(p**∣p**) = q**` at Cournot capacities | definitions; `D(p**∣p**) = q**` is the hypothesis `R ps = qs` (market clearing), instance `dd_instance` |
| p. 232 | With capacity sunk, firm 2's gain from a slight price rise above `p**` is proportional to `A = D(p**∣p**) + (p** − c)D'(p**∣p**)` (right derivative) | `claim_5_7_ae` (`ddA`) |
| p. 232 | Assumption: `D(p₂∣p**) > D(p₂) − q**` for `p₂` just above `p**` | hypothesis of `claim_5_7_ag`; satisfied in `dd_instance` |
| p. 232 | Efficient rationing yields the lowest residual-demand curve | `claim_5_7_af` (any allocation of firm 1's units; equality for efficient: `claim_5_3_b_resid`; proportional above: `claim_5_3_e`) |
| p. 232, fn 35 | Microfoundations; with non-instantaneous rationing residual demand could be even worse for firm 2 | verbal |
| p. 232 | `D'(p**∣p**) > D'(p**)` is "slightly stronger" than the previous assumption | `claim_5_7_ag` (the previous assumption gives `D'(p**∣p**) ≥ D'(p**)`) |
| p. 232 | `D'(p**) = 1/P'(2q**)` | `claim_5_7_ah` |
| p. 232 | Using the Cournot FOC, `A > c₀/P'(2q**)` | `claim_5_7_ai` |
| p. 233 | If `c₀ = 0` then `A > 0`: firm 2 raises its price above the market-clearing price; the Cournot outcome is not an equilibrium of the two-stage game | `claim_5_7_aj` (profitable deviation via `dd_deviation`) |
| p. 233 | More generally the same holds if `c₀` is small and the residual demand is sufficiently above the efficient one | `claim_5_7_ak` (`A = c₀/P' + (p** − c)(D'(p**∣p**) − 1/P')`; `A > 0` iff `(p** − c)(D'(p**∣p**) − 1/P') > −c₀/P'`) |
| pp. 232-233 | Hypotheses are consistent (linear demand, proportional rationing, `c = c₀ = 0`) | `dd_instance` |

## §5.7.2.4 Discussion of the Timing (pp. 233-234)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 233 | Prices adjust faster than capacities; observed capacity acts as a commitment; unobservable capacities are as if chosen simultaneously | verbal |
| p. 233 | Gertner (1985) simultaneous quantity–price game: each firm chooses `(qᵢ, pᵢ)` unobserved, cost `cqᵢ` paid whether or not sold, two firms | `GertnerRule`, `gSales`, `gProfit`, `IsGertnerNE`; rules `gertnerRule_eff`, `gertnerRule_prop`; basic facts `gSales_bounds`, `gProfit_zero`, `gProfit_le`, `gProfit_undercut`, `gProfit_vs_zero` |
| p. 233 | Gertner's decreasing/increasing returns cases | OPEN: cited (Gertner 1985); only constant returns formalised |
| p. 233 | No pure-strategy equilibrium exists (Bertrand–Edgeworth argument: prices equal, then equal to `c`, then `(c, c)` fails) | `claim_5_7_al` (steps `g_no_ne_lt`, `g_no_ne_eq`, `g_tie_dev`); needs `c > 0`: `claim_5_7_al_c_zero` |
| p. 233 | Gertner: a (unique) mixed-strategy equilibrium exists | existence: `exercise_5_9_iii`; uniqueness OPEN: cited (Gertner 1985), not formalised |
| p. 233 | Firms make zero expected profit (Bertrand-like) | `exercise_5_9_i` (every equilibrium in the class producing `D(p)` at price `p`); joint `(q, p)` strategies: `exercise_5_9_i_joint` (no under-production), `exercise_5_9_i_joint_noCommonAtom` (no common atom), `exercise_5_9_i_joint_general` (half-share ties, monotone residual), `exercise_5_9_i_joint_all_rules` (every rule with `res ≤ D(pₕ)`); see the Exercise 5.9 (i) row |
| p. 233, fn 36 | With decreasing returns firms make a profit | OPEN: cited (Gertner 1985); decreasing-returns game not formalised |
| p. 233 | Expected price exceeds `c` (Cournot-like): firms never charge less than `c` and `(c, c)` is not an equilibrium | `claim_5_7_am` (for the equilibrium of Exercise 5.9 (iii)); `(c, c)` not an equilibrium: `claim_5_7_al` |
| p. 233 | A firm cannot commit not to flood the market; the lower-price firm supplies the whole market with positive profit, the higher-price firm makes a negative profit | `claim_5_7_an`; commitment remark verbal |
| p. 233, Exercise 5.9 | Two-firm simultaneous quantity–price game; `p̄` with `D(p̄) = 0`; look for a mixed equilibrium | `IsGertnerMixedEqm`, `gExpProfit`, `gPay`, `gExpProfit_eq` |
| p. 233, Exercise 5.9 (i) | Both firms make zero profit | `exercise_5_9_i` (steps `gPay_zero`, `gPay_pos`, `gPay_le_H`, `gPay_undercut`, `g9_bottom`, `g9_top_facts`, `g9_top`) for strategies producing `D(p)` at the price charged; joint mixed strategies over `(q, p)` (`IsGertnerBR`, `IsGertnerJointEqm`, `gjSales`, `gjProfit`; old class = `gjLift`, `isGertnerJointEqm_lift_iff`, `exercise_5_9_i_mixed_of_joint`): zero profit when neither firm under-produces (`exercise_5_9_i_joint`; steps `gj_bottom`, `gj_le_of_pos`, `gj_top_facts`, `gj_top_noatom`, `gj_undercut_limit`, `gj_atom_point`, `gj_top_contra`), equal payoffs in every joint equilibrium (`gertnerJoint_values_eq`), zero profit when the price distributions have no common atom (`exercise_5_9_i_joint_noCommonAtom`; steps `gj_under_point`, `gj_no_underproduction`), both with `res pₗ s pₕ ≤ D(pₕ)` added (corrections item 66); zero profit in every joint equilibrium, under-production and common atoms allowed, when tie sales are at most `D(p)/2` and residual demand does not fall with the higher price (`exercise_5_9_i_joint_general`; step `gj_under_point_tie`, `gj_tie_arith`), covering efficient and proportional rationing with equal sharing (`exercise_5_9_i_joint_eff`, `exercise_5_9_i_joint_prop`; `gHalfTie_le_half`, `gj_tie_half_of_indep`, `gEffRes_mono`, `propResid_mono`); for every rule in `GertnerRule` with `res pₗ s pₕ ≤ D(pₕ)`, with no tie or residual-monotonicity restriction (`exercise_5_9_i_joint_all_rules`; steps `gjUnserved`, `gj_unserved_integrable`, `gj_sales_le_unserved`, `gj_under_point_all`, `gj_undercut_limit_Ici`, `gj_all_arith`, `gj_under_bound_all`, `gj_no_underproduction_all`; corrections item 68); positive profit needs under-production (`gertnerJoint_pos_needs_underproduction`). OPEN only for rules violating `res pₗ s pₕ ≤ D(pₕ)` (a firm selling more than the demand at its own price), where even equal payoffs are unproved |
| p. 233, Exercise 5.9 (ii) | Each firm produces `D(p)` when charging `p` if the rival produces to meet demand at its price | `exercise_5_9_ii` (formulas `{[1 − F]p − c}q`, `[1 − F]pD − cq`; optimum `D(p)` or `0`) |
| p. 233, Exercise 5.9 (iii) | `F(p) = 1 − c/p` for `p < p̄`, `F(p̄) = 1` is a symmetric equilibrium price distribution | `exercise_5_9_iii` (`gtCdf`, `gtCdf_formula`, `gtMeasure`, `gt_prob`, `gt_single_pb`, `gt_pay_le`, `gt_pay_supp`) |
| p. 233, Exercise 5.9 (iii) | Do these results depend on the rationing rule? | `exercise_5_9_iii_rationing` (no, for every rule in `GertnerRule`); (i) holds for every such rule (`exercise_5_9_i`) |
| pp. 233-234 | Mixed strategies call for price dynamics (Edgeworth cycles); inventories | verbal |
| p. 236, Answer to Exercise 5.9 (i) | Highest prices: the firm with the higher top (or no atom there) earns zero; lowest prices: the other earns zero; common atoms at `p̄` with `D(p̄) = 0` | guide; `g9_top`, `g9_bottom` (the proof of `exercise_5_9_i` follows it); joint strategies: `gj_bottom`, `gj_top_noatom`, `gj_atom_point` (the proof of `exercise_5_9_i_joint` follows it) |
| p. 236, Answer (ii) | Profit `{[1 − Fⱼ(pᵢ)]pᵢ − c}qᵢ` for `qᵢ ≤ D(pᵢ)`, `[1 − Fⱼ]pᵢD(pᵢ) − cqᵢ` above; optimal `qᵢ = D(pᵢ)` or `0` | `exercise_5_9_ii` |
| p. 236, Answer (iii) | `{[1 − F(p)]p − c}D(p) = 0` on `[c, p̄)`; each firm plays an atom at `p̄` | `exercise_5_9_iii` |

## §5.7.2.5 Competition for Inputs (p. 234)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 234 | Firms competing for inputs with monopsony power can overbid and foreclose the rival's access (capacity) | verbal |
| p. 234 | Stahl (1985): with a competitive input-supply industry, the bid-for-inputs-then-price game has a competitive outcome | OPEN: cited (Stahl 1985); the model's "other conditions" are not given in the text |

## Review Exercises (pp. 466-467)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 466, Review Exercise 20 | Duopoly, concave inverse demand, convex costs: `Rᵢ(qⱼ)` monotonic, slope between −1 and 0 | `review_exercise_20` (via `re_br_antitone`, `re_decreasing_differences`, `claim_5_7_f`); instance `review_exercise_20_instance` |
| p. 466, Review Exercise 21 | Discuss rationing rules, their relevance, why the choice matters | verbal; precise content in §5.3 (`claim_5_3_b`, `claim_5_3_e`, `claim_5_7_af`) and §5.7.2 (`claim_5_7_y`, `claim_5_7_aj`, `claim_5_7_al`) |
| p. 466, Review Exercise 22 (i) | `P = Q^{−1/ε}`, `n` firms, cost `c`: Cournot equilibrium `P = cnε/(nε − 1)`, `Q = P^{−ε}`, `q = Q/n` | `review_exercise_22_i` (equilibrium, price, unique symmetric; best response `re22_br`) |
| p. 466, Review Exercise 22 (ii) | Each firm's profit goes down when `c` goes up | `review_exercise_22_ii` |
| p. 466, Review Exercise 22 (iii) | `n = 2`: `q₂` strategic complement for `q₁` if `0 ≤ q₂ ≤ q₁/ε` | `review_exercise_22_iii` (strict iff `q₂ < q₁/ε`); `review_exercise_22_iii_printed` (zero at the boundary) |
| p. 466, Review Exercise 23 (i) | Homogeneous good, constant cost `c`, one-period simultaneous pricing: price `c` | `review_exercise_23_i` (= `claim_5_5_f`; duopoly `bertrand_paradox`) |
| p. 466, Review Exercise 23 (ii) | Repeated interaction: can firms tacitly collude? Describe theories and stylised facts | verbal (Ch 6); one precise theory: `review_exercise_23_ii` (Nash reversion sustains `p` iff `δ ≥ (n − 1)/n`, MWG `exercise_12_D_2_corrected`) |
| pp. 466-467, Review Exercise 24 (model) | Free entry, entry cost `f`, symmetric output `q(n)`, `Q(n) = nq(n)`; `n^c` free-entry, `n*` constrained optimum; real `n` in (i), (ii) | `reCQ`, `reCW`, `reMWProfit`, `reMWWelfare` |
| p. 466, Review Exercise 24 (i) | Linear Cournot: `q(n) = (a − c)/((n + 1)b)` | `review_exercise_24_i` (FOC for real `n`; Cournot equilibrium for integer `n` via MWG `exercise_12_C_7`) |
| p. 466, Review Exercise 24 (i) | `(n^c + 1)² = (a − c)²/(bf)` | `review_exercise_24_i_entry` |
| p. 466, Review Exercise 24 (i) | `(n* + 1)³ = (a − c)²/(bf)` | `review_exercise_24_i_optimum` (`W'`, its zero, global maximiser over `n ≥ 0`; `re24_welfare`) |
| p. 467, Review Exercise 24 (i) | Too little or too much entry? | `review_exercise_24_i_excess` (too much entry when `(a − c)²/(bf) > 1`) |
| p. 467, Review Exercise 24 (ii) | Mankiw–Whinston A1-A3: profit per firm decreasing in `n`; `W` decreasing at `n^c`; hence `n^c > n*` | `review_exercise_24_ii`; instance `review_exercise_24_ii_instance` (linear model) |
| p. 467, Review Exercise 24 (iii) | Integer constraint: `n^c ≥ n* − 1` | `review_exercise_24_iii` (= MWG `proposition_12_E_1`) |
| p. 467, Review Exercise 24 (iii) | A homogeneous-good industry with `n^c < n*` (hint: Chapter 2) | `review_exercise_24_iii_example` (Bertrand after entry: `n^c = 1`, `n* = 2`) |
| p. 467, Review Exercise 25 (model) | Kreps–Scheinkman with `D(p) = 1` for `p ≤ 1`, `0` for `p > 1`, efficient rationing | `reStepD` (demand), `reStepP` (inverse demand), price game `ksPay`/`IsKSMixedEqm` of §5.7.2 |
| p. 467, Review Exercise 25 | Reduced-form profit functions for all capacities | `reKSGross`; `review_exercise_25_reduced` (an equilibrium achieving them for all `q̄₁, q̄₂ ≥ 0`) |
| p. 467, Review Exercise 25 | Equilibrium price strategies, pure region `q̄₁ + q̄₂ ≤ 1` | `review_exercise_25_pure` (both charge `1`; every equilibrium pays `q̄ᵢ`) |
| p. 467, Review Exercise 25 | Equilibrium price strategies, mixed region | `review_exercise_25_mixed` (explicit cdfs `reG`, `reF1`, atom at `1`, payoffs `1 − q̄₂` and `q̄₂(1 − q̄₂)/min{q̄₁, 1}`); `re25_exists_le` (zero capacity: monopoly at `1`; both `≥ 1`: price `0`); instance `reMixPar_instance`; bounds valid in every equilibrium `re25_bounds`; uniqueness of the mixed-region payoffs `review_exercise_25_unique` (Lemma 3 analogue: `re25_bottom`, `re25_top`, `re25_top_facts`, `re25_ae_top`, `re25_pay_formula`); every price equilibrium pays `reKSGross`, all capacities: `review_exercise_25_payoffs` (with `re25_unique_le`) |
| p. 467, Review Exercise 25 | Equilibrium capacities (capacity cost `c₀`, implicit) | `review_exercise_25_capacity` (`c₀ ∈ (0, 1)`: `q̄₁ + q̄₂ = 1`, `(1 − c₀)q̄ⱼ ≤ q̄ᵢ`); the same for any selection of price equilibria `review_exercise_25_capacity_all` |
| p. 467, Review Exercise 25 | The outcome is the Cournot outcome | `review_exercise_25_cournot` (Cournot equilibria: `q₁ + q₂ = 1`), `review_exercise_25` (capacity equilibria ⊂ Cournot equilibria, symmetric one in both, proper subset) |
| p. 467, Review Exercise 26 (model) | Regression of profit rate on concentration ratio, MES, advertising/sales, capital/output across `n` industries | verbal (empirical) |
| p. 467, Review Exercise 26 (i) | Define the concentration-ratio and minimum-efficient-scale variables | verbal; definitions in the library: `concRatio` (§5.5), MES `claim_5_7_m` / `footnote_5_27` (§5.7.1.3) |
| p. 467, Review Exercise 26 (ii) | Why estimate such relationships | verbal |
| p. 467, Review Exercise 26 (iii) | Is concentration a good proxy for competition | verbal (cf. `claim_5_5_f`: Bertrand price `c` whatever the concentration) |
| p. 467, Review Exercise 26 (iv) | What the other right-hand-side variables pick up | verbal |
| p. 467, Review Exercise 26 (v) | Causal interpretation | verbal |
