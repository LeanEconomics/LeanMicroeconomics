# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 4, "Vertical Control", pp.
169-203, with the Answers and Hints (pp. 198-201) and the only Review Exercise whose first tag is
`[4]` (Exercise 19 `[4, 7, 8]`, pp. 465-466; Exercise 2 is `[0, 4]` and Exercises 15-16 are
`[3, 4]`, so they belong to Chapters 0 and 3). Printed pages; Lean names relative to
`TIO.VerticalControl`. Covered: the basic framework and contract types, double
marginalization and Exercise 4.1 (§4.1-§4.2.2 Example 1); complementary monopolies (Exercise
4.2), sufficient restraints (franchise fee, RPM, price ceilings, quantity forcing), downstream
moral hazard and Exercises 4.3-4.4; input substitution, (4.1)-(4.3), footnotes 16-19 and
Exercise 4.5; intrabrand competition and retail services, (4.4)-(4.5), Exercise 4.6, the
free-riding externality and dealer cartels (§4.3); the supplementary section on retail
competition under uncertainty, (4.6), Arrow-Pratt, Propositions 1 and 2 and Exercise 4.7
(§4.6.1), and Aghion-Bolton contracts as barriers to entry (§4.6.2); Review Exercise 19
(Rey-Stiglitz). All pages were read from the scan images; none of this chapter's pages is
missing. Items marked verbal are listed only (verbal, graphical, bibliographic or cited); OPEN
items state what is missing; departures and book errors are in [corrections](corrections.md).
pp. 201-203 are the references (listed only).

## §4 Introduction (pp. 169-170)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 169-170 | Upstream monopolist, downstream firms; reasons for vertical control | verbal |
| p. 170 | Chicago argument: a monopolist can exhaust his power by raising the linear price | verbal; examined precisely: holds with a competitive downstream sector `claim_4_2_2_h`, fails under double marginalization `claim_4_2_2_e_manufacturer`, `claim_4_2_2_g` |
| p. 170 | "Vertically integrated profit" = maximum aggregate profit | `aggregateProfit`, `IsIntegratedPrice`, `aggregateProfit_eq_priceProfit` (bridge to Ch 1 `priceProfit`) |
| p. 170, fn 1 | Sources (Rey-Tirole, Blair-Kaserman, Caves) | verbal |

## §4.1 Linear Prices versus Vertical Restraints (pp. 170-173)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 170 | Linear prices vs vertical restraints (introduction) | verbal |
| §4.1.1, pp. 170-171; Figure 4.1 | Basic framework: manufacturer cost `c`, retailer, `p_w`, `p`, `q = D(p)`, 1:1 technology, no retail cost | `Contract`, `retailerProfit`, `manufacturerProfit`, `aggregateProfit`, `IsRetailerChoice`, `retailer_add_manufacturer`; figure listed only |
| p. 171 | Contract forms: linear price, franchise fee, nonlinear payment, RPM, price ceiling/floor, quantity fixing, forcing, rationing | `Contract.linear`, `Contract.franchise`, `Contract.nonlinear`, `Contract.rpm`, `Contract.priceCeiling`, `Contract.priceFloor`, `Contract.quantityFixing`, `Contract.quantityForcing`, `Contract.rationing`, `Contract.addFee` |
| p. 171 | Under a linear price the retailer is Ch 1's monopolist with marginal cost `p_w` | `retailerProfit_linear`, `manufacturerProfit_linear`, `isRetailerChoice_linear_iff`, `isIntegratedPrice_iff` |
| p. 171 | RPM is a price ceiling plus a price floor with `p̲ = p̄` | `claim_4_1_1_a` |
| p. 171 | Demand known, depends on price only, no disposal: quantity forcing ≡ price ceiling, rationing ≡ price floor, fixing ≡ RPM | `claim_4_1_1_b` (`isRetailerChoice_congr`) |
| p. 171 | Deterministic environment, concave retailer objective: no loss from a two-part tariff | `claim_4_1_1_c`, `vc_le_of_concaveOn_hasDerivAt_zero`, `vc_isLocalMax_of_choice`; instance `claim_4_1_1_c_instance` (T(q) = q², D = 1 − p) |
| p. 171 | Stochastic/asymmetric information: constant marginal price not generally desirable; arbitrage; two-part tariffs despite arbitrage | verbal |
| p. 171, fns 2-3 | Citations (adverse selection, moral hazard) | verbal |
| p. 172 | Feasible restraints depend on the informational environment; RPM impossible with hidden discounts; quantity fixing meaningless with arbitrage | verbal |
| p. 172, fns 4-5 | Hidden discounts; tracing customers | verbal |
| §4.1.2, p. 172; Figure 4.2 | Intrabrand competition, exclusive territories | verbal |
| §4.1.3, p. 172; Figure 4.3 | Several inputs: tie-in, bundling vs requirements contracting; royalty | verbal |
| p. 172, fn 6 | Incompatibility as a tie-in | verbal |
| p. 172, fn 7 | Royalty `r` with wholesale price `p_w` ≡ wholesale price `p_w + r` | `Contract.royalty`, `footnote_4_7` |
| p. 172, fn 7 | Nonlinear royalties superior to linear ones (as in Ch 3) | verbal |
| §4.1.4, p. 173 | Interbrand competition, exclusive dealing; advertising provisions | verbal |
| p. 173, fn 8 | Length of contracts / penalties (supplementary section) | verbal |
| §4.1.5, p. 173 | Legal status of restraints | verbal |

## §4.2.1 Methodology (p. 173)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 173 | Instruments vs targets; aggregate profit; transfers are not targets | `aggregateProfit`, `retailer_add_manufacturer` |
| p. 173 | Sufficient set of instruments (Mathewson-Winter) | `IsSufficient`, `isSufficient_of_feeClosed`, `franchiseClass`, `franchiseClass_isSufficient` |
| p. 173 | Manufacturer offers the contract; retailer accepts iff non-negative profit | `Accepts`, `IsOptimalContract` (with `u = 0`) |
| p. 173, fn 9 | Fees and wholesale prices affect targets only through incentives | verbal |
| p. 173, fn 10 | Constrained efficient contract; with a franchise fee and no uncertainty the optimal contract is constrained efficient, independently of bargaining power (up to the fee) | `FeeClosed`, `IsConstrainedEfficient`, `footnote_4_10`, `footnote_4_10_independent`, `retailerProfit_addFee`, `manufacturerProfit_addFee`, `isRetailerChoice_addFee`; instance `footnote_4_10_instance`, `franchiseClass_feeClosed` |
| p. 173, fn 10 | Without franchise fees the integrated profit may not be reached and the outcome depends on bargaining power | verbal; the first part illustrated by `claim_4_2_2_e_manufacturer` |

## §4.2.2 Example 1 (pp. 174-175, Answer p. 198)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 174 | Basic vertical externality: each extra unit gives the manufacturer `p_w − c` | `claim_4_2_2_a_increment` |
| p. 174 | The retailer ignores `(p_w − c)D'(p)`; too low consumption | `claim_4_2_2_a_externality` |
| p. 174 | Integrated `qᵐ = D(pᵐ)`, `pᵐ` maximises `(p − c)D(p)` | `IsIntegratedPrice` (Ch 1 `IsMonopolyPrice`) |
| p. 174 | Monopoly price increasing in marginal cost (Ch 1) | `vc_choice_mono` (linear-cost version of `TIO.Monopoly.claim_1_1_1_1_g`, no sign condition on D) |
| p. 174; Figure 4.4 | `p = pᵐ(p_w) > pᵐ(c)` when `p_w > c` | `claim_4_2_2_a` (correction 1) |
| p. 174 | Linear-pricing game: manufacturer first, retailer monopolist second | `IsLinearPricingEqm` |
| p. 174 | `D = 1 − p`: `p = (1 + p_w)/2`, `q = (1 − p_w)/2`, `Π_r = ((1 − p_w)/2)²` | `linearDemand`, `claim_4_2_2_b` (correction 2) |
| p. 175 | Manufacturer: `p_w = (1 + c)/2` | `claim_4_2_2_c`, `claim_4_2_2_c_eqm` |
| p. 175 | `Πⁿⁱ = (1 − c)²/8 + (1 − c)²/16 = (3/16)(1 − c)²`, `p = (3 + c)/4` | `claim_4_2_2_d` |
| p. 175 | Integrated `p = (1 + c)/2`, `Πⁱ = (1 − c)²/4 > Πⁿⁱ` | `claim_4_2_2_e`, `claim_4_2_2_e_manufacturer` |
| p. 175 | Consumer price lower under integration | `claim_4_2_2_f` |
| p. 175 | "Very general": `Πⁱ > Πⁿⁱ` and `pⁱ < pⁿⁱ` | `claim_4_2_2_g_le` (`Πⁱ ≥ Πⁿⁱ`, any demand), `claim_4_2_2_g` (strict, with `c < p_w`; correction 3); instance `claim_4_2_2_g_instance` (`D = e^{−p}`: `expDemand`, `expDemand_choice`, `expDemand_manufacturer`, ...) |
| p. 175 | Objective of integration: avoid the double price distortion; "chain of monopolies" | verbal |
| Exercise 4.1, p. 175; Answer p. 198 | Eqs. (1)-(3); `dp*/dp_w = 1/(2 − DD''/D'²)`; ratio `(p − p_w)/(p_w − c) = dp*/dp_w` | `exercise_4_1`, `vc_retailer_foc`; instances `exercise_4_1_linear_instance`, `exercise_4_1_convex_instance` |
| Exercise 4.1 | Ratio `= 1/2` for linear demand | `exercise_4_1_linear` |
| Exercise 4.1 | Ratio `> 1/2` for convex demand | `exercise_4_1_convex` (`D''(p) > 0`; correction 4), `exercise_4_1_convex_counterexample` |
| Exercise 4.1 | Ratio `< 1/2` for concave demand | `exercise_4_1_concave` (`D''(p) < 0`; correction 4) |
| p. 175, fn 11 | Bresnahan-Reiss test | verbal |
| p. 175; Figure 4.5 | One competitive firm (pricing at marginal cost): integration does not raise the monopolist's profit | `claim_4_2_2_h` (competitive downstream), `claim_4_2_2_h_upstream` (competitive upstream) |
| p. 175 | Fails with several downstream inputs (Example 3) | verbal (later batch) |

## §4.2.2 Exercise 4.2: complementary monopolies (p. 176; Answer, pp. 198-199)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 176, Exercise 4.2 | Two complementary monopolies, `q = D(p₁ + p₂)`, costs `cᵢ`; best responses, Nash, Stackelberg | `cmProfit`, `IsCMBestResponse`, `IsCMNash`, `IsCMStackelberg`, `cm_bestResponse_iff` |
| p. 176, Exercise 4.2 (i); Answer p. 198 | Manufacturer-retailer model fits: `p₁ = p_w`, `p₂ = p − p_w`, `c₂ = 0` | `exercise_4_2_i_profits`, `exercise_4_2_i_bestResponse`, `exercise_4_2_i` (Stackelberg ↔ `IsLinearPricingEqm`) |
| p. 176 | Constant elasticity `ε = −D'p/D` | `ceDemand`, `ceDemand_elasticity` (Ch 1 `elasticity`), `ce_foc`, `ce_isMax_iff`, `ce_markup` |
| p. 176, Exercise 4.2 (ii); Answer p. 198 | Integrated price `p = c/(1 − 1/ε)` | `exercise_4_2_ii` |
| p. 176, Exercise 4.2 (iii); Answer pp. 198-199 | Follower: as if marginal cost `p₁ + c₂`, `p = (p₁ + c₂)/(1 − 1/ε)` | `exercise_4_2_iii_follower`, `ce_bestResponse_iff`, `ceFollower` |
| Answer p. 199 | `p' = 1/(1 − 1/ε)`: increase in first price magnified | `exercise_4_2_iii_magnified` |
| p. 176, Exercise 4.2 (iii) | Stackelberg: `p = c/(1 − 1/ε)²`, Lerner index above integration | `exercise_4_2_iii`, `exercise_4_2_iii_price`, `ce_leader_payoff`; Lerner in `exercise_4_2_iv_comparison` |
| p. 176, Exercise 4.2 (iv); Answer p. 199 | Nash: `p = c/(1 − 2/ε)` (needs `ε > 2`) | `exercise_4_2_iv`, `exercise_4_2_iv_price`, `exercise_4_2_iv_none` (no eqm for `1 < ε ≤ 2`) |
| Answer p. 199 | `p > c/(1 − 1/ε)²`; Lerner index even higher than (iii) | `exercise_4_2_iv_comparison` |
| p. 176, hint; Answer p. 199 "Explanation" | From the simultaneous eqm a small cut in firm 1's price is profitable when it leads | `exercise_4_2_iv_interpret` |

## §4.2.2 Sufficient vertical restraints (pp. 176-177)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 176 | Franchise fee `p_w = c`: retailer maximises `(p − c)D(p) − A`, picks `pᵐ`, earns `Πᵐ − A`; `A = Πᵐ` appropriates all | `claim_4_2_2_i` (reuses `franchiseClass_isSufficient`) |
| p. 176 | "Selling the vertical structure", residual claimant; the two-part tariff also solves promotional-effort and input externalities | verbal; services case `claim_4_2_2_p`; input choices: Example 3 (other batch) |
| p. 176 | Drawbacks: risk-averse retailer bears too much risk; lower fee + higher `p_w` gives insurance (see §4.6) | verbal (risk sharing in §4.6) |
| p. 176, fn 12 | Demand uncertainty: margin per unit at given price falls with `p_w`, less risk | `footnote_4_12_demand` |
| p. 176, fn 12 | Retail-cost uncertainty: higher `p_w` raises `p`, contracts demand, reduces variability of total retail cost | `footnote_4_12_cost` |
| p. 177 | Private information of the retailer: screening; optimal two-part tariff has `p_w > c`, fee = profit of low-demand/high-cost retailer (by analogy with Ch 3) | verbal (claim_4_2_2_j: cited analogy with Ch 3 screening, not derived in the text) |
| p. 177, fn 13 | Manufacturer privately informed: `p_w = c` when demand low, `p_w > c` when high (signalling, Spence-Mirrlees; Gallini-Wright) | verbal (cited) |
| p. 177 | Several retailers: franchise fees will not suffice in general | verbal (forward reference) |
| p. 177 | RPM: `p_w = pᵐ`, `p = pᵐ`: retailer zero profit, manufacturer `Πᵐ`; RPM sufficient | `claim_4_2_2_k`, `rpmClass` |
| p. 177 | Price ceiling `p ≤ pᵐ`, equivalently quantity forcing `q ≥ qᵐ`, also sufficient | `claim_4_2_2_l`, `ceilingClass`, `forcingClass` |
| p. 177 | Price floor would not allow this | `claim_4_2_2_m`, `claim_4_2_2_m_instance` (`D = 1 − p`), `floorClass` |
| p. 177 | Other explanations for price floors; RPM not sufficient under uncertainty (poor insurance) | verbal |
| p. 177 | Welfare: integration (sufficient restraints) raises profit and lowers the price, welfare unambiguously up | `claim_4_2_2_n`, `claim_4_2_2_n_instance` (`D = e^{−p}`), `consumerSurplusAt`, `welfareAt` |
| p. 177 | "The same conclusion holds for" Examples 2 and 3 | Example 3: `claim_4_2_2_n_example3`, `claim_4_2_2_n_example3_instance`, `isWelfare`; Example 2: `claim_4_2_2_n_example2_profit` (profit and demand, any `D`), `claim_4_2_2_n_example2` (surplus and welfare, vertical-shift demand `d(p − g(s))`), `claim_4_2_2_n_example2_mono` (`D` increasing in `s`, integrated price lower and services higher), `mh_surplus_shift`, `mh_exp_sq_bound`, `claim_4_2_2_n_example2_instance`, `mhSurplus`, `mhWelfare`; general service-rotating demand not established (correction 12) |

## §4.2.2 Example 2: downstream moral hazard (pp. 177-179)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 177 | Model: `q = D(p, s)`, `D_p < 0`, `D_s > 0`, unobservable services cost `Φ(s)` per unit; integrated `(pᵐ, sᵐ)` maximise `[p − c − Φ(s)]D(p, s)` | `mhRetailerProfit`, `mhManufacturerProfit`, `mhAggregateProfit`, `IsMHRetailerChoice`, `IsMHIntegrated`, `IsMHSufficient`, `mh_retailer_add_manufacturer` |
| — | Bridge to the price-only framework | `mh_bridge` |
| p. 177, fn 14 | Double marginalization and input substitution also relate to moral hazard | verbal |
| p. 178 | Decentralised profits `(p_w − c)D(p, s)`, `[p − p_w − Φ(s)]D(p, s)`; `p_w > c` | `mh_linear_profits` |
| p. 178 | Retailer ignores `(p_w − c)∂D/∂s` | `claim_4_2_2_o_externality` |
| p. 178 | For any retail price the retailer provides too few services, demand too small | `claim_4_2_2_o`, `claim_4_2_2_o_strict`, `claim_4_2_2_o_instance` (`D = e^{−(p−s)}`, `Φ(s) = s`), `mh_revealed` |
| p. 178 | Extreme case `q = D(p − s)`, `Φ(s) = s`: services perfect substitutes for discounts | `claim_4_2_2_o_extreme`, `mhExpDemand` |
| p. 178 | Franchise fee `p_w = c`, `A = Πᵐ` sufficient | `claim_4_2_2_p` |
| p. 178 | RPM alone not sufficient: service externality remains | `claim_4_2_2_q`, `claim_4_2_2_q_instance`, `mhExp_integrated` |
| p. 178, fn 15 | Control of services, supervision, termination threats | verbal |
| p. 178, Exercise 4.3; Answer p. 199 | Quantity forcing with a linear price yields the integrated profit (`q̲ = qᵐ`, `p_w = pᵐ − Φ(sᵐ)`) | `exercise_4_3`, `exercise_4_3_instance` |
| Answer p. 199 | Without the constraint the retailer would induce demand below `qᵐ` | `exercise_4_3_unconstrained` |
| p. 178 | Bilateral moral hazard: a simple two-part tariff no longer sufficient; both residual claimants via a third party | verbal (made precise in Exercise 4.4) |
| pp. 178-179, Exercise 4.4 (model) | `D(p, s, S)`, manufacturer cost `φ(S)`; marginal source | `e44Integrated`, `IsE44Integrated`, `e44Retailer`, `e44Manufacturer`, `e44Source`, `IsE44Eqm`, `e44Coalition` |
| p. 179, Exercise 4.4 (i); Answer pp. 199-200 | Three-way contract realises integrated profit; `A = [pᵐ − c − Φ(sᵐ)]D(pᵐ, sᵐ, Sᵐ)`; third party zero profit | `exercise_4_4_i`, `exercise_4_4_instance` |
| p. 179, Exercise 4.4 (ii); Answer p. 200 | Marginal source loses `c + Φ(sᵐ) − pᵐ < 0` per extra unit; coalition margin exceeds `p − c − Φ(s)`; collusion raises output above `qᵐ`, source loses | `exercise_4_4_ii`, `exercise_4_4_ii_deviation` |
| Answer p. 199 | Third parties break the budget balance (Groves 1973, Holmström 1982) | verbal (cited) |

## §4.2.2 Example 3: input substitution (pp. 179-181)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 179, Example 3 | Model: inputs `x` (manufacturer, cost `c`) and `x'` (competitive, cost `c'`), `q = f(x, x')` homogeneous of degree 1, `P = D⁻¹`; `Πᵐ = max P(f)f − cx − c'x'` | `isProfit`, `IsISIntegrated`, `IsHomOne`, `ISContract`, `isDownstreamProfit`, `isUpstreamProfit`, `IsISDownstreamChoice`, `IsISSufficient`; bridge `is_bridge` |
| p. 179 | Downstream ignores the manufacturer's margin `(p_w − c)`; no externality on the second input industry | `is_downstream_add_upstream` |
| p. 180 (used throughout) | Downstream choices and the integrated inputs minimise cost; revealed preference; CRS scaling | `is_downstreamChoice_costMin`, `is_integrated_costMin`, `is_costMin_revealed`, `is_costMin_scale`, `IsCostMin` |
| p. 179 | Linear pricing `p_w > c`, `p'_w = c'`: downstream substitutes toward `x'` (`x/x' ≤ xᵐ/x'ᵐ`) | `claim_4_2_2_r` (weak, general CRS), `claim_4_2_2_r_strict` (differentiable `f(·,1)`), `claim_4_2_2_r_cobbDouglas` (exact ratios) |
| p. 179, Bowman | Fixed proportions (bolts and nuts): no substitution | `claim_4_2_2_r_fixedProportions` |
| p. 179, Figs 4.6, 4.7 | Structure diagrams; integration with the downstream unit suffices | graphical; content in `claim_4_2_2_s` |
| p. 180 | Franchise fee `p_w = c`, `A = P(f(xᵐ,x'ᵐ))f(xᵐ,x'ᵐ) − cxᵐ − c'x'ᵐ` sufficient; input mix efficient | `claim_4_2_2_s` |
| p. 180 | Vertical control increases welfare: lower marginal price, lower final price | `claim_4_2_2_s_price` (output weakly higher, price weakly lower); surplus and welfare `claim_4_2_2_n_example3` (correction 20) |
| p. 180, (4.1) | Tie-in prices proportional to costs `p_w/p'_w = c/c'` give the efficient cost-minimising bundles | `eq_4_1` |
| p. 180, (4.2) | Cost minimisation: MRS = price ratio (= `c/c'` = MRS at `(xᵐ, x'ᵐ)`) | `eq_4_2` (interior, CRS, `f(·,1)` differentiable), `is_ratio_min`, `is_partials` |
| p. 180, (4.3) | `p_w xᵐ + p'_w x'ᵐ = pᵐ f(xᵐ, x'ᵐ)` with (4.1) | `eq_4_3` |
| p. 180, Fig 4.8 | Tie-in diagram | graphical |
| p. 180 | "Equation 4.2 determines x' as a function of x; one more instrument (RPM)" | verbal; precise content in `claim_4_2_2_t` |
| p. 180 | Tie-in + RPM: downstream cannot improve on the monopoly allocation, zero profit; manufacturer gets `Πᵐ` | `claim_4_2_2_t`, `is_tie_bound` |
| p. 180 | Limit of tie-ins: many inputs must be tied | verbal |
| p. 180, fn 16 | Cobb-Douglas `x/x' = [α/(1−α)](c'/c) = xᵐ/x'ᵐ` | `footnote_4_16_cobbDouglas`, `cobbDouglas`, `cobbDouglas_isHomOne`, `cobbDouglas_hasDerivAt` |
| p. 180, fn 16 | Partials of a degree-1 homogeneous `f` are degree-0 homogeneous | `footnote_4_16` |
| p. 180, fn 16 | Solutions of (4.2) have the form `λ(xᵐ, x'ᵐ)` | `footnote_4_16_rays` (needs strict concavity of `f(·,1)`); converse `is_costMin_scale` |
| p. 180, fn 17 | Along the ray `λ(xᵐ, x'ᵐ)`, `λ ≥ 0`, `p_w x + p'_w x' = pᵐ f(x, x')` (zero profit) | `footnote_4_17`, `isHomOne_zero` |
| p. 181 | Competitive downstream industry: sells at marginal cost given `p_w`, `p'_w` | `IsISCompetitive`, `IsISCompSufficient` |
| p. 181, fn 18 | CRS: marginal (unit) cost independent of scale | `footnote_4_18` |
| p. 181 | Franchise fee with `p_w = c` no longer sufficient: price = structure's marginal cost, no profit, no fee | `claim_4_2_2_u` |
| p. 181 | Tie-in with prices (4.1), (4.3) sufficient; RPM not needed | `claim_4_2_2_v` |
| p. 181 | Royalty on final output with `p_w = c` sufficient | `claim_4_2_2_w` |
| p. 181, fn 19 | Adequate royalty `(pᵐqᵐ − cxᵐ − c'x'ᵐ)/qᵐ` | `footnote_4_19` |
| p. 181, fn 20 | Models do not "explain" restraints; franchise fees costlier to administer | verbal |
| p. 181 | Conclusion: monopoly power per se is the issue; restraints may be privately desirable and socially undesirable | verbal |
| p. 179-181 | Worked example `f = 2√(xx')`, `P(q) = 1 − q`, `c = c' = 1/4`, `p_w = 1` (hypothesis instances) | `is_instance`, `cobbDouglas_half` |
| p. 181, Exercise 4.5; Answer p. 200 | Durable good at cost `c`, maintenance at `c'`, hazard `α(x')`, interest `r`: present value `C = p_w + ∫₀^∞ αe^{−αt}e^{−rt}C dt ⇒ rC = p_w(r + α)` | `exercise_4_5_i_presentValue`, `exercise_4_5_i_presentValue_solution` |
| p. 181, Exercise 4.5 (i) | Final price `p = c'x' + p_w[r + α(x')]`, `x'` minimising the RHS | `exercise_4_5_i` |
| p. 181, Exercise 4.5 (ii); Answer p. 200 | `α'' > 0`, `p_w > c`: downstream maintenance `x'(p_w) > x'(c)` (FOCs `c' + p_wα' = 0`, `c' + cα' = 0`) | `exercise_4_5_ii` |
| p. 181, Exercise 4.5 (ii); Answer p. 200 | Remedy: tie-in (maintenance at `c'p_w/c`) or royalty restores efficient maintenance | `exercise_4_5_ii_remedy` |
| Answer p. 200 | Rental policy yields cost minimisation (Schmalensee 1974); counting-device explanation (Ch 3) | verbal |
| p. 181, Exercise 4.5 (iii); Answer p. 200 | Analogy: `x ≡ r + α(x')`, minimise `c'x' + p_w x` on the input requirement set | `exercise_4_5_iii` |
| Answer p. 200 | `dx/dx' < 0`, convex isoquant | `exercise_4_5_iii_shape` |

## §4.3 Intrabrand Competition (pp. 181-185; Exercise 4.6 and Answer, pp. 182, 200)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 181, §4.3 intro, fn 21 | Polar case of a competitive downstream sector; promotional services; differentiated retailers intermediate | verbal |
| p. 182, §4.3.1, fn 22 | Caillaud-Rey model: `q = D(p, s)`, identical consumers with net surplus `S(p, s)`, `∂S/∂p = −D`; retail cost `Φ(s)` per unit; integrated `max [p − c − Φ(s)]D` | `IsMHIntegrated`, `mhAggregateProfit` (reused from `DownstreamMoralHazard`); `ccr_surplus_hasDerivAt_price` (`S = ∫_p^∞ D` has `∂S/∂p = −D`) |
| p. 182, (4.4) | Integrated FOC for services `[pᵐ − c − Φ(sᵐ)]∂D/∂s = Φ'(sᵐ)D` | `eq_4_4` |
| p. 182 | Perfect retail competition: maximise `S(p, s)` s.t. `p = p_w + Φ(s)`, i.e. `max_s S(p_w + Φ(s), s)` | `IsCompetitiveRetail`, `ccr_competitive_hasDerivAt` |
| p. 182, (4.5) | Competitive FOC `∂S/∂s = Φ'(s)D` | `eq_4_5` |
| p. 182 | Marginal surplus `∂S/∂s = ∫_p^∞ ∂D/∂s(u, s)du` | `claim_4_3_1_a` (dominated differentiation), `claim_4_3_1_a_separable`, `claim_4_3_1_a_instance` |
| p. 182 | Comparison of (4.4) and (4.5): RHS equal, LHS marginal revenue vs marginal surplus; analogy with ch. 2 quality | `claim_4_3_1_b` (slope = marginal surplus − marginal revenue at the fictitious price); analogy verbal |
| p. 182 | Competitive retailers may provide too few OR too many services | `claim_4_3_1_b`, `claim_4_3_1_b_tooMany` (instance A: `log 2 > 0 = sᵐ`), `claim_4_3_1_b_tooFew` (instance B: `0 < log 2 = sᵐ`) |
| p. 182 | Services under retail competition socially optimal given the wholesale price | `claim_4_3_1_c`, `ca_deadweight` (instance of its hypothesis) |
| p. 182 | Welfare analysis of vertical integration ambiguous; the wholesale price may exceed the fictitious one | `IsCRLinearEqm`, `ccrWelfare`, `claim_4_3_1_c_integrationWorse`, `claim_4_3_1_c_integrationBetter` (there `p_w = 2 > 1`) |
| p. 182, fn 23 | Fictitious wholesale price `pᵐ − Φ(sᵐ)`; one retailer / exclusive territories + franchise fee give integrated profit; eliminating retail competition raises the manufacturer's profit | `footnote_4_23`, `footnote_4_23_instance` |
| Exercise 4.6 (i), p. 182; Answer p. 200 | A franchise fee is not sufficient (competition drives `A` to 0) | `IsCRFranchiseSufficient`, `exercise_4_6_i_fee`, `exercise_4_6_i`, `exercise_4_6_i_instance` |
| Exercise 4.6 (ii), p. 182; Answer p. 200 | RPM is sufficient: `p = pᵐ`, `p_w = pᵐ − Φ(sᵐ)`, competitive services `Φ(s) = p − p_w` | `IsRPMCompetitive`, `exercise_4_6_ii`, `exercise_4_6_ii_instance` |
| Answer 4.6, p. 200 | Quantity fixing is also sufficient | `IsQFCompetitive`, `exercise_4_6_ii_quantityFixing`, `exercise_4_6_ii_instance` |
| pp. 182-183, §4.3.2 | Pre-sale information free riding (Telser 1960) | verbal; model below |
| p. 183, fn 24 | Polar case: `q = D(p, s̄)`, `s̄` maximal service, `p` lowest price, `Φ(0) = 0`; competitive price for given `s̄` is `p_w`; `p − [p_w + Φ(s̄)] ≤ 0`; no services | `hxShare`, `hxProfit`, `IsHXNash`, `hx_sum`, `hx_undercut`, `claim_4_3_2_a`, `claim_4_3_2_a_instance`; fn 24 verbal |
| p. 183 | Public good undersupplied; RPM and exclusive territories suffice; welfare-enhancing (caution) ; fn 25 | verbal |
| p. 183 | Mathewson-Winter (1984): with exclusive territories the optimal two-part tariff has `p_w < c` | OPEN: cited result, the spatial spillover model is not given in the text (no Lean declaration) |
| p. 183, fns 26-28 | Horizontal externality and RPM; quality certification | verbal |
| p. 184, §4.3.3, fn 29 | Differentiated retailers; no location conflict on the circle | verbal |
| p. 184, §4.3.4 | Retail competition as an incentive device (insurance) | verbal (formal model in §4.6) |
| pp. 184-185, §4.3.5 | Dealer cartels: retailers buying at `p_w = c` compete to `p = c`, zero profit | `claim_4_3_5_a_bertrand` (MWG Prop. 12.C.1 imported) |
| p. 185 | Phony trademark imposing RPM above `c` or exclusive territories: profits for retailers, lower welfare as monopoly pricing | `claim_4_3_5_a`, `ccr_bertrand_integrableOn`, `claim_4_3_5_a_instance` |
| p. 185, fns 30-31 | Chicago school, legality of retailer-imposed restraints | verbal |

## §4.4 Interbrand Competition (pp. 185-186)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 185, fn 32 | Two cases: efficiency, upstream strategic behaviour | verbal |
| p. 185, §4.4.1 | Exclusive dealing and efficiency (Marvel 1982) | verbal |
| pp. 185-186, §4.4.2, fn 33 | Barrier to entry; RPM and collusion (Telser, Posner); Bonanno-Vickers, Gal-Or, Rey-Stiglitz; review exercise 19 | verbal |

## §4.5 Concluding Remarks (p. 186)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 186 | Rule of reason; competition-reducing restraints | verbal |

## §4.6 Supplementary Section: Competition-Reducing Restraints (p. 187)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 187, §4.6 intro | Two models of foreclosure; private contracting yields too much foreclosure | verbal |

## §4.6.1 The Role of Retail Competition in Promoting Efficiency (p. 187)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 187, fn 34 | Comments derived from Rey-Tirole 1986b | verbal |
| p. 187 | Without uncertainty exclusive territories (retailer buying at marginal cost, franchise fee) yield the integrated profit and cannot hurt the manufacturer | `claim_4_6_1_noUncertainty_et` (ET with `p_w = c`, fee `Πᵐ/n` gives `Πᵐ`, an upper bound for any accepted arrangement) |
| p. 187 | Nor can RPM: the manufacturer can impose the retail price that would prevail | `claim_4_6_1_noUncertainty_rpm` |
| p. 187 | With uncertainty and asymmetric information restraints misuse information and give inadequate insurance; competition socially superior | verbal (made precise below) |
| p. 187, fn 35 | Product competition disciplines managers (Hart) | verbal |

## §4.6.1.1 Uncertainty, Delegation, and Insurance (pp. 187-189)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 187-188 | Framework: `n > 1` retailers, two-part tariffs `T(q) = A + p_w q`, demand `q = D(p, d)`, retail cost `γ`, `(d, γ)` uncertain at contract date, learned before pricing; competition / exclusive territories (`D/n` each) / RPM | `RCDist`, `RCDist.expect`, `rcRetailerProfit`, `rcManufacturerProfit`, `IsRCTerritoryChoice`, `rcCompProfits`, `rcTerritoryProfits` (finite state space; RPM verbal) |
| p. 188, fn 36 | ET on top of RPM redundant | verbal |
| p. 188 | Ex post integrated profit `max_p (p − c − γ)D(p, d)`; `pᵐ(d, γ)` grows with `d`, `γ` (assumed) | `IsIntegratedPrice (c + γ) (D · d)` (reused); monotonicity is a hypothesis of `exercise_4_7` |
| p. 188 | Linear `D = d − p`: `pᵐ(d, γ) = (d + c + γ)/2` | `claim_4_6_1_a` |
| p. 188, fn 37 | Competition: `p = p_w + γ` (Bertrand, no tacit collusion) | `claim_4_6_1_b` (MWG Prop. 12.C.1 via `claim_4_3_5_a_bertrand`), `rc_maxLinear_bertrand`, `claim_4_6_1_b_instance`; fn 37 verbal |
| p. 188 | Competitive price unresponsive to `d`, embodies all of `γ`; linear integrated price embodies 50 percent | `claim_4_6_1_b_linear` |
| p. 188 | RPM: price fixed before uncertainty resolved, unresponsive | verbal |
| p. 188 | ET with `p_w = c`: each retailer maximises `(p − c − γ)D/n − A`, chooses `pᵐ(d, γ)` | `claim_4_6_1_c`, `rc_territoryChoice_iff` |
| p. 188, fn 38 | Retailers' objective `E U((p − p_w − γ)q − A)`, `U` concave vNM, `E` over `d`, `γ` | `IsRCParticipating`, `rcRetailerProfit` |
| p. 188, fn 39 | Manufacturer risk-neutral (many independent markets) | verbal (modelled: manufacturer maximises expected profit) |
| pp. 188-189 | Competing retailers perfectly insured: margin zero in every state, profit deterministic | `claim_4_6_1_d` |
| p. 189 | RPM: retailers bear retail-cost fluctuations; demand fluctuations iff positive margin | verbal |
| p. 189 | ET with `p_w = c`: retailers bear all fluctuations, manufacturer none | `claim_4_6_1_e` |
| p. 189 | Competition superior insurance (from the vertical structure's viewpoint) | verbal (precise content in `claim_4_6_1_d`, `claim_4_6_1_e`) |

## §4.6.1.2 A Model of Retail Competition (pp. 189-191; Exercise 4.7 and Answer, pp. 191, 201)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 189 | Model: `q = D(p, d)`, common uncertain retail cost `γ`, identical retailers; timing contract / learn `(d, γ)` / price | `RCDist`, `rcRetailerProfit`, `IsRCTerritoryChoice` (finite states) |
| p. 189, Assumptions 1-3, fn 40 | Manufacturer observes purchases and carrying, not `(d, γ)`, sales, prices, profits; many independent markets, bootlegging; hence only two-part tariffs (common marginal price), RPM unenforceable | verbal; modelled as contracts `(A, p_w)` not contingent on the state, uniform across retailers (`rcCompProfits`, `rcTerritoryProfits`); fn 40 verbal |
| p. 189 | Services interpretation `p̃ = p − s`, `Φ(s) = s`, margin `p − s − p_w − γ`; competition as incentive device | verbal |
| p. 190, Assumption 4 | Manufacturer can create exclusive territories | modelled by the choice between `rcCompProfits` and `rcTerritoryProfits` |
| p. 190, fn 41 | Yardstick competition / announcement games; no auctioning after realization | verbal |
| p. 190 | Manufacturer's profit `n(A + p_w q)`; retailer's `(p − p_w − γ)q − A`, `U' > 0`, `U'' ≤ 0`, reservation 0 | `rcManufacturerProfit`, `rc_manufacturerProfit_eq`, `rc_profit_split`, `rcRetailerProfit` |
| p. 190, (4.6) | `E U((p − p_w − γ)q − A) ≥ U(0)` | `eq_4_6` (`IsRCParticipating`) |
| p. 190 | (4.6) binds in equilibrium (fee raised otherwise) | `claim_4_6_1_f`, `claim_4_6_1_f_instance` |
| p. 190 | Family indexed by `−U''/U'`; polar cases risk neutrality `E U(x) = E x` and infinite risk aversion `E U(x) = min x` | `IsRCParticipating P id` (risk neutral), `IsRCParticipatingMin` (min criterion, a modelling definition) |
| p. 190, fn 42 | Arrow-Pratt: more risk-averse (`−U₁''/U₁' ≥ −U₂''/U₂'`) gives lower certainty equivalent | `footnote_4_42` (`U₁ = h ∘ U₂`, `h` concave, Jensen), `footnote_4_42_pratt` (index condition gives such `h`), `rc_exists_certaintyEquiv`, `rc_jensen` |
| p. 190, fn 42 | Exponential family `U = −e^{−ξx}`, `ξ` the index | `rcExpUtility`, `footnote_4_42_exp_index`, `footnote_4_42_exp` |
| p. 190, Proposition 1 | Difference (competition − ET profit) grows with risk aversion | `claim_4_6_1_prop1`, alias `rc_proposition_1`; `claim_4_6_1_prop1_instance` |
| p. 190, Proposition 1 | Sufficient conditions `∂D/∂d ≥ 0`, `∂pᵐ/∂d ≥ 0`, `∂pᵐ/∂c ≤ 1`; satisfied by `D = d − p` (1, 1/2, 1/2) | `claim_4_6_1_prop1_linear`, `rc_sufficient_of_deriv` |
| p. 191 | Under competition profit independent of risk aversion (perfect insurance); fee zero | `claim_4_6_1_g`, `claim_4_6_1_g_fee`, `rc_comp_participating_iff` |
| p. 191 | Under ET profit decreases with risk aversion (certainty equivalent of `max_p (p − p_w − γ)D/n − A`) | `claim_4_6_1_h`, `rc_participating_of_moreRiskAverse` |
| p. 191 | Risk neutrality: ET yields the integrated profit, more than competition | `claim_4_6_1_i` (weak, general), `claim_4_6_1_i_strict` (strict instance: `5/4 > 1`) |
| p. 191 | Infinite risk aversion: competition more profitable | `exercise_4_7` |
| Exercise 4.7, p. 191; Answer p. 201 | ET profit ≤ competitive arrangement with no fee and `p_w' = pᵐ(p_w + γ̄, d̲) − γ̄` | `exercise_4_7`, `exercise_4_7_fee` (fee = worst-state profit), `exercise_4_7_demand_bound` (the Answer's chain), `rc_maxLinear_integrated`, `exercise_4_7_instance` |
| p. 191 | Conclusion: competition may be desirable; ET forces `p_w > c` to share risk; vertical externality, lack of information | verbal |

## §4.6.1.3 Welfare analysis (pp. 191-193)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 191, §4.6.1.3 | Vertical contracts efficient for the signatories but ignore consumers (third parties); externalities may call for intervention; contrast with §4.2.2 | verbal |
| p. 191, fn 43 | Efficiency of contracts under symmetric information at signing | verbal |
| p. 191 | Linear demand `q = D(p, d) = d − p`; net surplus `S = (d − p)²/2` | `rwSurplus`, `claim_4_6_1_surplus` (`∫_p^d (d − u) du`, Ch 3 `consSurplus`) |
| p. 191 | Printed `S = ∫_p^∞ (d − u) du` (misprint: diverges) | `claim_4_6_1_surplus_misprint` (not integrable; `consumerSurplusAt` is `0`), `claim_4_6_1_surplus_truncated` (truncated demand `max(d − u, 0)` gives `(d − p)²/2`) (correction) |
| p. 192 | `E S = E[(d − p)²/2] = [(dᵉ − pᵉ)² + var(d − p)]/2` | `claim_4_6_1_j` (`rwVar`, `rw_expect_mul_sq_sub`) |
| p. 192 | Expected net surplus decreases with the average retail price, increases with the variance of consumption | `claim_4_6_1_j_mono` (average price below `dᵉ`) |
| p. 192 | Aggregate welfare = expected net surplus + manufacturer's profit; retailers at reservation utility | `rwAggWelfare`, `claim_4_6_1_welfare` |
| p. 192 | The two arrangements with linear demand (competition `p = p_w + γ`; exclusive territories), optimal tariffs | `rwCompPrices`, `rwTerrPrices`, `rwManufProfit`, `rwRetailProfit`, `IsRWCompOptimal`, `IsRWTerrOptimal`, `rw_manuf_comp`, `rw_manuf_terr`, `rw_surplus_comp`, `rw_surplus_terr`, `rw_retail_terr`, `rw_retail_terr_expect` |
| p. 192, Proposition 2 | `D = d − p`: for any concave `U` both expected net consumer surplus and aggregate welfare are higher under competition than under exclusive territories | `claim_4_6_1_prop2` (alias `rw_proposition_2`; weak, strict when `var(d − γ) > 0`), `claim_4_6_1_prop2_min` (infinite risk aversion), `rw_prop2_core` (abstract acceptance criterion; `rw_concave_spread`, `rw_concave_chord`, `rw_concave_mean`, `rw_concave_accept`, `rw_min_mean`, `rw_min_accept`, `rw_min_comp_iff`, `rw_concave_comp_iff`), `claim_4_6_1_prop2_instance` (correction: precise form) |
| p. 192, fn 44 | Proof in Rey-Tirole 1986b | verbal (the result is proved here: `claim_4_6_1_prop2`) |
| p. 192 | Consumers prefer competition; with low risk aversion the manufacturer imposes a socially undesirable restraint | `claim_4_6_1_prop2_planner` (with `claim_4_6_1_i_strict`) |
| p. 192 | Intuition: under competition the expected retail price is lower and consumption variance higher | `claim_4_6_1_k`, `claim_4_6_1_variance` |
| p. 192 | Deterministic case: two-part tariff with competition or ET is a sufficient restraint, retail price = integrated price | verbal (see `claim_4_6_1_noUncertainty_et`, §4.2-§4.3) |
| p. 192, fn 45 | Argument "competition reduces the retailers' margin" is fallacious (ignores wholesale price adjustment) | verbal |
| p. 192 / fn 46 | Competition: retail price `p_w + γ`, fee zero; manufacturer maximises `(p_w − c)(dᵉ − p_w − γᵉ)`; `p_w` and `p_w + γᵉ` unaffected by uncertainty around the means | `footnote_4_46`, `rw_comp_optimal_eq`, `rw_comp_optimal_of` |
| p. 192 | Exclusive territories: manufacturer shares risk by setting `p_w > c` (vs `p_w = c` deterministic) | `claim_4_6_1_k_wholesale` (`p_w ≥ c`, every concave `U` and infinite risk aversion), `claim_4_6_1_k_riskNeutral` (`p_w = c`), `claim_4_6_1_k_strict_min` + `claim_4_6_1_k_strict_min_instance` (strict, infinite risk aversion); strict for smooth strictly concave `U` (`U` differentiable, `U'` strictly decreasing and positive, `var(d − γ) > 0`): `claim_4_6_1_k_strict_improve`, `claim_4_6_1_k_strict`, `claim_4_6_1_k_strict_instance` (CARA) (correction) |
| p. 192 | The wholesale price rise is partly passed into the retail price: average ET retail price higher | `claim_4_6_1_k` (difference exactly `(p_w − c)/2 ≥ 0`) |
| p. 192 | Consumption `d − p_w − γ` reacts fully under competition, partially under ET | `claim_4_6_1_variance`, `footnote_4_47` |
| p. 192, fn 47 | ET retailer maximises `(p − p_w − γ)(d − p)/n − A`: `p = (d + p_w + γ)/2`, `∂p/∂d = ∂p/∂γ = 1/2`, `|∂(d − p)/∂d| = |∂(d − p)/∂γ| = 1/2` | `footnote_4_47_choice` (via `IsRCTerritoryChoice`), `footnote_4_47`, `rwTerrPrice` |
| p. 192 | Consumers prefer competition on this count as well; a social planner prohibits the restraint even when the manufacturer prefers it | `claim_4_6_1_prop2_planner` |
| p. 192, fn 48 | Observable retail price: RPM enforceable (not necessarily optimal); for linear demand expected net surplus and welfare higher under competition than RPM | `IsRWRPMOptimal`, `rwTotalProfit`, `rw_manuf_split`, `rw_rpm_total`, `rw_rpm_total_vertex`, `rw_rpm_optimal_riskNeutral`, `rw_rpm_optimal_eq`, `rw_surplus_rpm`; risk-neutral retailers: `footnote_4_48_welfare` (welfare gap `var γ/2 ≥ 0`), `footnote_4_48_surplus` (surplus higher iff `var(d − γ) ≥ var d`), `footnote_4_48_counterexample` (surplus claim false with correlated `d`, `γ`); general concave `U`: `footnote_4_48_welfare_gap` (exact gap for any RPM contract), `footnote_4_48_welfare_concave` (welfare higher whenever `p₀ ∉ (p* − (E(d − γ) − c), p*)`, e.g. `p₀ ≥ p*`), `rw_rpm_optimal_demandOnly`, `footnote_4_48_welfare_demandOnly` (`γ` constant: equal welfare); OPEN: whether the risk-averse optimal RPM price can lie in `(p* − (E(d − γ) − c), p*)` with a small enough risk premium (optimal RPM contract with both `d`, `γ` random not characterised) (correction) |
| p. 193 | Whinston's analogy: retailer risk neutrality + demand shocks: ET = third-degree discrimination over `d`, competition = uniform price; Proposition 2 = Robinson's theorem (§3.2.2.1) | `claim_4_6_1_l` (bridge to Ch 3 `welfareCRS`, `claim_3_2_2_1_d`), `rw_welfareCRS_eq` |
| p. 193 | The analogy highlights the role of linearity of demand | verbal |
| p. 193 | Destructive aspect of competition (reduces industry profit; contrast with §4.3.2 services, where rent dissipation hurt consumers) | verbal |

## §4.6.2 Market foreclosure and §4.6.2.1 Generalities on market foreclosure (pp. 193-196)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 193, §4.6.2 | Definition of upstream/downstream foreclosure; tools (integration, tapered integration, refusal to deal, price squeeze, exclusive dealing/territories, tie-in, incompatibility) | verbal |
| p. 193, §4.6.2.1 | Two kinds of foreclosure: exploiting an existing monopoly vs creating monopoly | verbal |
| pp. 193-194 | Foreclosure as efficient exploitation of existing monopoly power (Rey-Tirole exclusive territories, price discrimination, Joskow's price squeeze, Alcoa) | verbal |
| p. 193, fn 49 | Foreclosure by a monopoly buyer; multiple sourcing vs non-duplication of fixed costs | verbal |
| p. 194, fn 50 | Further examples of discrimination and price squeezes (cited) | verbal |
| p. 194 | Complementary products: rail bottleneck A-B-C, transfer price for trackage rights; AT&T local network access | verbal |
| p. 194, fn 51 | Post-1984 divestiture equal-access constraints | verbal |
| p. 194 | Tie-in and incompatibility (International Salt, IBM; Ordover-Willig) | verbal |
| pp. 194-195 | Monopolization: Interstate Circuit, Alcoa covenants, raising rivals' costs, Brown Shoe, Standard Fashion, computer reservation systems | verbal |
| p. 195, fns 52-54 | Krattenmaker-Salop discussion; Standard Stations; computer reservation systems (switching costs, display bias) | verbal |
| p. 195 | Vassiliakis (1985): fixed cost vs double marginalization trade-off gives an equilibrium fraction of integrated firms | verbal (cited) |
| p. 195, fn 55 | As demand side is replicated, number of firms → ∞, fraction integrated → 0, welfare does not converge to social optimum (Vassiliakis) | verbal (cited result; model not given in the text) |
| pp. 195-196, fns 56-58 | Open questions: integrated firms on the intermediate market, alternative instruments to mergers, dynamics (bandwagon effect) | verbal |
| p. 196, fn 59 | Horizontal foreclosure: Aspen Ski, Northwest Stationers, Associated Press; network externalities | verbal |

## §4.6.2.2 Contracts as barriers to entry (pp. 196-198)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 196 | United Shoe Machinery; Posner-Bork critique | verbal |
| p. 196 | Aghion-Bolton model: incumbent cost `1/2`, buyer unit demand valuation `1`, entrant cost `c ∼ U[0, 1]` private | `fcUnifExp`, `fcProb`, `fcCdf`, `fcCdf_of_nonpos`, `fcCdf_of_one_le`, `fcCdf_of_mem`, `fc_unifExp_split`, `fc_exp_ite`, `fc_prob` |
| p. 196 | Integrated structure minimises `p Prob(c ≤ p) + ½ Prob(c > p) = p² + ½(1 − p)`; `p = 1/4` | `fcIntegratedCost`, `fcIntegratedCost_cdf`, `fcIntegratedCost_eq`, `fcIntegratedCost_ge`, `claim_4_6_2_a` (unique minimiser over all real `p`, value `7/16`) |
| p. 196 | Offer accepted "iff it exceeds `c`" (formula uses `c ≤ p`) | `claim_4_6_2_a_strict` (same cost) (correction) |
| p. 196 | Inefficient production structure: for `c ∈ (1/4, 1/2)` the incumbent supplies | `fcSocialCost`, `fcSocialCost_eq`, `claim_4_6_2_b` (social cost `13/32` vs efficient `3/8`) |
| pp. 196-197 | Contract price `3/4`, damages `1/2`; entrant TIOLI; buyer accepts iff offer ≤ `1/4`; entrant offers exactly `1/4` iff `c < 1/4`; same allocation and expected profit as integrated | `fcEntrantProfit`, `fc_entrant_best`, `fcBuyerPay`, `fcIncProfit`, `fcEntProfit`, `fcBuyerPay_eq`, `fc_pair_exp`, `fc_inc_exp`, `claim_4_6_2_c` |
| p. 197 | Choice of rejection outcome affects only price and penalty, not their difference (division of profit, not allocation) | `fc_pair_exp` (joint payoff depends only on `P − d`); otherwise verbal |
| p. 197 | No contract: Bertrand price `1/2` if `c < 1/2`; monopoly price `1` otherwise; expected price `3/4` | `fcBertEntrant`, `fcBertIncumbent`, `IsFCBertrandNash`, `fcMonopolyProfit`, `fcNoContractPrice`, `claim_4_6_2_d` (correction: Bertrand modelled directly, equilibrium selection) |
| p. 197 | Accepting the contract the buyer pays `3/4` whatever `c` (penalty included), so accepts | `claim_4_6_2_e` |
| p. 197, fn 60 | Incumbent cannot get the integrated profit `9/16`; his profit is `5/16` since the buyer gets `1/4` by rejecting | `footnote_4_60` (also entrant `1/32`; no acceptable contract gives more than `5/16`) |
| p. 197, fn 61 | Division of surplus depends on bargaining powers and rejection assumptions; incentive to exploit monopoly over the entrant remains | verbal |
| p. 197 | Inefficiently low entry probability: too much foreclosure | `claim_4_6_2_f` (`1/4` vs `1/2`; threshold `1/2` uniquely minimises social cost; pair's joint payoff maximal iff `P − d = 1/4` over all contracts; incumbent's best acceptable contract uniquely `(3/4, 1/2)`) (correction: precise form) |
| p. 197, fn 62 | Recontracting biased toward incumbent with transferable investments (Laffont-Tirole 1987) | verbal (cited) |
| p. 197 | Several buyers: constant returns → no externality, same contract; fixed cost → negative externalities | verbal |
| p. 197 | Many small buyers, large fixed cost: no threat to turn to the entrant; incumbent obtains natural-monopoly price `1`; can do better by allowing entry with some probability | `claim_4_6_2_g` (precise small version: `F > 1` makes supplying one buyer unprofitable; monopoly price `1`); rest verbal |
| p. 198 | Optimal timing of contracts; staggered contracts | verbal |
| p. 198 | Incumbent with private information signals low entry probability by low penalties (Aghion-Bolton) | verbal (cited) |

## Review Exercises (pp. 465-466)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 465, Review Ex. 19 [4, 7, 8] (setup) | Two manufacturers, symmetric demands `D_i(p_i, p_j)`, cost `c`; own elasticity `ε` (Ch 1 `TIO.Monopoly.elasticity`), cross elasticity `ε̃`; symmetric two-player games as MWG normal forms | `rsGame`, `rs_rev_ne`, `rs_nash_symm_iff`, `rsCrossElasticity`, `rsResponseElasticity` (correction 1) |
| p. 465, Review Ex. 19 (i) | Manufacturers distribute themselves: symmetric Nash price satisfies `(p − c)/p = 1/ε(p)` | `rsDirectProfit`, `review_exercise_19_i`; instance `review_exercise_19_i_instance` (`q_i = 12 − 2p_i + p_j`, `c = 1`, unique symmetric equilibrium `14/3`, `ε = 14/11`) |
| p. 465, Review Ex. 19 (ii) | Stage 2: intrabrand Bertrand among two undifferentiated retailers drives brand `i`'s retail price to `p_{w_i}`, zero retail margin (MWG Prop. 12.C.1) | `rsBrandPrice`, `rsRetailGame`, `rs_retailGame_nash_iff`, `review_exercise_19_ii_bertrand`; `rs_linPos_bertrand` |
| p. 465, Review Ex. 19 (ii) | Stage 1: `A_i = 0` and the outcome is the same as in (i) | `rsTwoRetailerPayoff`, `review_exercise_19_ii`, `review_exercise_19_ii_outcome`; instance `review_exercise_19_ii_instance` (correction 2) |
| p. 466, Review Ex. 19 (iii) | Exclusive retailer maximises `(p_i − p_{w_i})D_i − A_i`; stage-2 equilibrium prices `p_i*(p_{w_i}, p_{w_j})` | `rsETRetailProfit`, `IsRSRetailNash`, `rsETPayoff`, `rsETProfit`; `rs_linResponse_retailNash` |
| p. 466, Review Ex. 19 (iii) | "Assume that `m` and `m̃` are positive. Comment on this assumption" | verbal (strategic complementarity of retail prices); `m = 4/25`, `m̃ = 1/25` in `review_exercise_19_iii_instance` |
| p. 466, Review Ex. 19 (iii) | `A_i = [p_i* − p_{w_i}] D_i(p_i*, p_j*)` | `review_exercise_19_iii_fee` (correction 3) |
| p. 466, Review Ex. 19 (iii) | Symmetric first-period equilibrium: `(p − c)/p = 1/(ε − ε̃ m̃/m)` | `review_exercise_19_iii` (explicit differentiability, chain rule through `p_i*`); instance `review_exercise_19_iii_instance` (unique symmetric equilibrium with trade `A = 49/2`, `p_w = 3/2`, `p = 5`) |
| p. 466, Review Ex. 19 (iii) | "What does this suggest concerning the private desirability of retail competition?" | `review_exercise_19_iii_markup` (markup above (i)'s at given elasticities), `review_exercise_19_iii_private` (instance: retail price `5 > 14/3`, manufacturer profit `28 > 242/9`) (correction 4) |
| p. 466, Review Ex. 19 (iii) | "What strategy in the taxonomy of chapter 8 does the choice of monopoly retailing resemble?" | verbal (a "puppy dog" commitment to soft pricing under strategic complements) |
