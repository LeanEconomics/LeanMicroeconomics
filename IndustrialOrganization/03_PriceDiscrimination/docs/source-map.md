# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 3, "Price Discrimination", pp.
133-168, with the Answers and Hints (pp. 163-166) and the Review Exercises whose first tag is
`[3]` (Exercises 10-14 `[3]`, 15-16 `[3, 4]`, 17-18 `[3, 7]`, pp. 463-465). Printed pages; Lean
names relative to `TIO.PriceDiscrimination`. Covered: perfect discrimination and two-part tariffs
(§3.1); third-degree discrimination, the inverse-elasticity rule, the welfare bounds (3.1)-(3.2),
Robinson and Schmalensee for linear demands, spatial discrimination and vertical controls (§3.2);
two-part tariffs in the two-type model, tie-in sales, fully nonlinear tariffs, quality
discrimination and the individual-rationality remark (§3.3); the two-type and continuum-of-types
nonlinear-pricing problems (envelope formula, necessity and sufficiency, (3.14)-(3.15), tariff
concavity and quantity discounts, general `V(q, θ)`, hazard rates), Ramsey prices, commodity
bundling and monopoly insurance screening (§3.5); every in-text exercise (3.1-3.10) and the
exercise inside footnote 6. All pages were read from the scan images. The images of pp. 141-147
are cropped (part of the right column is missing): unreadable items are **OPEN** ("cropped in
source copy"). Items marked verbal are listed only (verbal, graphical, bibliographic or cited);
OPEN items state what is missing; departures and book errors are in
[corrections](corrections.md). pp. 166-168 are the references (listed only).

## §3 Introduction (pp. 133-135)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 133-135 | Definition of price discrimination, arbitrage (transferability of commodity / of demand), Pigou's three degrees, plan of chapter | verbal |
| fn 1, p. 134 | Cement as spatially differentiated goods; extension to differentiated products | verbal |
| fn 2, p. 134 | Literature (Phlips, Varian, Wilson) | verbal |
| fn 3, p. 135 | Ch. 1 durable-good screening as second-degree discrimination; monopolist loses from it there | verbal (cross-reference to Ch. 1 supplementary section) |

## §3.1 Perfect price discrimination (pp. 135-137)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 135 | Unit demand, valuation `v`: price `p = v` extracts the whole surplus | `claim_3_1_a` |
| p. 135 | `n` identical consumers with demand `D(p)/n` (inverse demand `P(nx)`) | `indivGross`, `indivGross_eq`, `pd_identical_integrable`, `pd_identical_signs` |
| p. 136 | Tariff / pricing schedule; linear and affine (two-part) tariffs | `twoPartTariff`, `IsBestResponse`, `tariffProfit`, `socialSurplus` |
| p. 136 | Net consumer surplus `Sᶜ = ∫₀^{qᶜ}[P − pᶜ]` | `netSurplusAt`, `netSurplusAt_eq`, `pd_indiv_fee` |
| p. 136 | Competitive outcome `pᶜ`, `qᶜ` (figure 3.1) | `IsCompetitiveOutcome`, `isCompetitiveOutcome_example`, `pd_gross_sub_le` |
| p. 136 | Premium may go as high as `Sᶜ/n` without consumers refraining from buying | `claim_3_1_b` |
| p. 136 | Two-part tariff `T(q) = pᶜq + Sᶜ/n`: profit `Π = Sᶜ + pᶜqᶜ − C(qᶜ)` | `claim_3_1_c` |
| p. 136 | `Π` is the social surplus at the optimum; consumers keep zero surplus | `claim_3_1_d` |
| p. 136 | The two-part tariff gives the maximal profit (consumers can guarantee zero; CS + profit = total surplus) | `claim_3_1_e`, `claim_3_1_g` |
| p. 136 | More profit than the optimal linear schedule `pᵐqᵐ − C(qᵐ)` | `claim_3_1_f` (correction 3) |
| Figure 3.1, p. 136 | `Π` is the shaded area | `claim_3_1_c`, `claim_3_1_d` (graphical) |
| Exercise 3.1 (i), pp. 136, 163 | Tariff equal to gross surplus also realises the optimal profit; `ε`-perturbation makes `qᶜ/n` the strict choice | `exercise_3_1_i`, `epsGrossTariff`, `exercise_3_1_i_printed_counterexample` (correction 1) |
| Exercise 3.1 (ii), pp. 136, 163 | Competitive fringe at `p₀ > pᶜ`: optimal two-part tariff `p = c`, `A = ∫₀^{qᶜ}[P̃ − c]` | `exercise_3_1_ii`, `residualInvDemand`, `fringePayoff`, `pd_residual_low`, `pd_residual_high` (correction 7) |
| Exercise 3.1 (ii), pp. 136, 163 | Redefined gross surplus: fully nonlinear tariff `T(q) = ∫₀^q P̃` | `exercise_3_1_ii_gross` |
| Figure 3.9, p. 163 | Residual demand and fee `A` | `exercise_3_1_ii` (graphical) |
| p. 136 | Known heterogeneous demands: marginal price `pᶜ`, personalised fee `Sᵢᶜ`; optimal | `claim_3_1_g` |
| p. 136 | Unit demands: two-part tariff = personalised prices equal to willingness to pay | `claim_3_1_h` |
| p. 137 | Disclosure problems | verbal |
| p. 137 | Unknown valuations, unit demands: single price, the monopoly price for aggregate (summed unit) demand | `claim_3_1_i`, `unitAggDemand`, `postedPriceProfit`, `postedPriceProfit_eq` (correction 2) |
| fn 4, p. 137 | Random mechanisms not optimal under risk neutrality | `footnote_3_4`, `IsMenuOutcome`, `isMenuOutcome_posted` (correction 2) |

## §3.2.1 The inverse-elasticity rule again (p. 137)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 137 | `m` markets, profit `∑ pᵢDᵢ(pᵢ) − C(∑ Dᵢ(pᵢ))` | `multimarketProfit`, `IsDiscriminatoryOptimum`, `isDiscriminatoryOptimum_example`, `multimarketProfit_update` |
| p. 137 | Inverse elasticity rule `(pᵢ − C'(q))/pᵢ = 1/εᵢ` (special case of the multiproduct problem of Ch. 1) | `claim_3_2_1_a` (uses `TIO.Monopoly.eq_1_1`, `TIO.Monopoly.elasticity`) |
| p. 137 | Charge more in markets with lower elasticity | `claim_3_2_1_b`, `td_price_lt_of_elasticity_lt` |
| p. 137 | Applications (students, senior citizens, legal services, countries, magazines) | verbal |
| fn 5, p. 137 | Matching / Ch. 1 interpretation of subscription discounts | verbal |

## §3.2.2 Welfare aspects (pp. 137-140)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 137 | Monopolist better off discriminating (can charge uniform price in each market) | `claim_3_2_2_a` |
| pp. 137-138 | Consumers in low-elasticity markets lose and prefer a uniform price; high-elasticity markets gain | `claim_3_2_2_b`, `td_price_le_of_margin_le`, `consSurplus_antitone` (correction 4) |
| p. 138 | CRS; welfare = surplus + profit; `ΔW` | `welfareCRS`, `multimarketProfit_crs`, `consSurplus`, `consSurplus_sub` |
| p. 138 | `S'(p) = −D(p)` | `claim_3_2_2_c` |
| p. 138 | `S` convex in the price | `claim_3_2_2_d` |
| Figure 3.2, p. 138 | Convex function above its tangents: `Sᵢ(pᵢ) − Sᵢ(p̄) ≥ Sᵢ'(p̄)(pᵢ − p̄)` and symmetric | `figure_3_2` |
| (3.1), p. 138 | `ΔW ≥ ∑ (pᵢ − c)Δqᵢ` | `eq_3_1` |
| (3.2), p. 138 | `ΔW ≤ (p̄ − c)∑ Δqᵢ` | `eq_3_2` |
| p. 138 | Discrimination reduces welfare if it does not increase total output (necessary condition for social preference: output rises) | `claim_3_2_2_e` (correction 5) |
| p. 138 | Marginal rates of substitution differ; bounds use no assumption on firm behaviour | verbal (`eq_3_1`, `eq_3_2` carry no optimality hypothesis) |
| fn 6, p. 138 | Uniform margin `(p̄ − c)/p̄ = −∑Dᵢ/(p̄∑Dᵢ') = ∑Dᵢ/∑Dᵢεᵢ`; inverse margin = quantity-weighted average of elasticities | `footnote_3_6_foc` |
| fn 6 (exercise), p. 138 | Margin = weighted average of inverse elasticities; `min(1/εᵢ) ≤ margin ≤ max(1/εᵢ)` | `footnote_3_6` |
| fn 7, p. 138 | Varian; Hausman–Mackie-Mason (increasing returns) | verbal (cited) |
| §3.2.2.1, p. 139 | Linear demand `qᵢ = aᵢ − bᵢp`, `aᵢ > cbᵢ`: `pᵢ = (aᵢ + cbᵢ)/2bᵢ`, `qᵢ = (aᵢ − cbᵢ)/2` | `claim_3_2_2_1_a` |
| §3.2.2.1, p. 139 | Uniform `p̄ = [∑aᵢ + c∑bᵢ]/2∑bᵢ`, `∑q̄ᵢ = [∑aᵢ − c∑bᵢ]/2` | `claim_3_2_2_1_b` |
| fn 8, p. 139 | All markets served iff `aᵢ − bᵢp̄ ≥ 0` | `footnote_3_8` |
| §3.2.2.1, p. 139 | Robinson: total output unchanged, `∑Δqᵢ = 0` | `claim_3_2_2_1_c` |
| §3.2.2.1, p. 139 | Schmalensee: welfare lower under discrimination (from (3.2)) | `claim_3_2_2_1_d`, `td_linear_welfare_change`, `consSurplus_linear_sub` (correction 9) |
| §3.2.2.2, p. 139 | Uniform pricing "robs Peter to pay Paul": raises price in high-elasticity, lowers in low-elasticity markets | `claim_3_2_2_2_a` |
| §3.2.2.2, p. 139 | Price rise may make consumers in high-elasticity markets stop purchasing | verbal (formal content in `claim_3_2_2_2_b`) |
| §3.2.2.2, p. 139 | Caveat: second market unserved under uniform price; `p̄ = p₁ᵐ`; welfare higher by (3.1); Pareto improvement | `claim_3_2_2_2_b` (correction 6) |
| §3.2.2.3, pp. 139-140 | Summary: ambiguous welfare effects; closure of markets; redistribution from low-elasticity groups to high-elasticity groups and the monopolist | verbal (precise parts: `claim_3_2_2_a`, `claim_3_2_2_b`, `claim_3_2_2_2_b`) |
| fn 9, p. 139 | Posner: with full rent dissipation, discrimination harmful iff CS lower; perfect discrimination leaves no surplus, clearly detrimental; caveat via two-class example | `footnote_3_9` (precise part; correction 10); remainder verbal |
| fn 10, p. 139 | High-elasticity groups in the examples | verbal |

## §3.2.3 Applications: spatial discrimination (p. 140)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 140, §3.2.3 | "A few examples of discrimination based on observable characteristics" | verbal |
| p. 140, §3.2.3.1 | Location model: transport cost `tx`, delivered price `p(x)`, f.o.b. price `p(x) − tx`, seller maximises `(p − tx − c)D(p)` | `spatialProfit`, `IsSpatialPrice` |
| p. 140, §3.2.3.1 | f.o.b. pricing lends itself to arbitrage (parenthetical); same price at a location (arbitrage within a site) | verbal |
| p. 140, §3.2.3.1 | Transport cost analogous to an excise tax (consumer vs producer price, Ch. 1) | `claim_3_2_3_1_a` |
| p. 140, §3.2.3.1 | Tax pass-through recalled from Ch. 1 (linear: half; exponential: all; constant elasticity: more than all; Exercise 1.3) | `claim_3_2_3_1_b`, `claim_3_2_3_1_c`, `claim_3_2_3_1_d` (Ch. 1: `TIO.Monopoly.exercise_1_3_i_a` etc.) |
| p. 140, §3.2.3.1 | Exponential demand: `dp = t dx`; no price discrimination, f.o.b. price the same for all customers | `claim_3_2_3_1_b` |
| p. 140, §3.2.3.1 | Linear demand: `dp = t dx/2`; freight absorption, discrimination against nearest customers | `claim_3_2_3_1_c` |
| p. 140, §3.2.3.1 | Constant elasticity: `dp = t dx/(1 − 1/ε)`; discrimination against the farthest consumers | `claim_3_2_3_1_d` |
| p. 140, §3.2.3.1 | Arbitrage (transport technology commonly available) invalidates constant-elasticity discrimination; freight absorption immune to arbitrage | `IsArbitrageProof`, `claim_3_2_3_1_e` |
| p. 140, §3.2.3.1 | "Only freight absorption will be observed"; freight absorption common in practice; alternative explanation (demand differs by location, cement example; elasticity increasing with distance); spatial oligopoly in Ch. 7 | verbal |
| fn 11, p. 140 | Phlips 1983; uniform delivered prices; basing-point system as collusive device | verbal |
| pp. 140-141, Exercise 3.2 (setup) | Linear demand `a − b(p + tx)`, customers uniform on `[0, 1]` (Answers, p. 163) | `fobProfit`, `uniformFobProfit`, `uniformFobProfit_eq`, `fobProfit_continuous` |
| p. 141, Exercise 3.2 (i) | Optimal discriminatory f.o.b. prices `a/2b + c/2 − tx/2`; delivered `a/2b + c/2 + tx/2` (50% freight absorption) | `exercise_3_2_i`, `sv_linear_max` |
| p. 141, Exercise 3.2 (ii) | Optimal uniform f.o.b. price `a/2b + c/2 − t/4` with the whole market served | `exercise_3_2_ii` |
| p. 141, Exercise 3.2 (ii) | Cross-subsidisation from distant customers to local ones | `exercise_3_2_ii_cross` |
| p. 141, Exercise 3.2 (iii) | Which arrangement serves the larger market: discrimination | `exercise_3_2_iii`, `exercise_3_2_iii_served`, `exercise_3_2_iii_hint` |

## §3.2.3.2 Vertical controls as an instrument of discrimination (pp. 141-142)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 141, §3.2.3.2 | Two competitive downstream industries, one-for-one technology: final price = input price ("veil"), monopolist in effect sells to final consumers | built into the model of `claim_3_2_3_2_a` (verbal argument) |
| p. 141, §3.2.3.2 | Optimal input prices `pᵢ* = c/(1 − 1/εᵢ)` (constant elasticities) | `claim_3_2_3_2_a`, `claim_3_2_3_2_example` |
| p. 141, §3.2.3.2 | `ε₂ > ε₁` gives `p₂* < p₁*` | `claim_3_2_3_2_b` |
| p. 141, right column | Vertically integrated solution; caveat (arbitrage between the two industries); integration into industry 2 (Figure 3.3); Alcoa price squeeze; vertical integration as substitute for price discrimination | verbal; OPEN: right column partly cropped in source copy |
| p. 141, Figure 3.3 | Monopolist M, input prices `p₁*`, `p₂*` to C, `ε₁ < ε₂` | verbal (figure; right edge cropped in source copy) |
| fn 12, p. 141 | Perry 1978 on vertical control and third-degree discrimination | verbal |
| fn 13, p. 141 | Joskow 1985; Learned Hand's "transfer price test" (Alcoa) | verbal; OPEN: right-column continuation cropped in source copy |
| p. 142, §3.2.3.2 | "Reverse policy": serve low-elasticity market directly; White Motor Company case | verbal |

## §3.2.4 Third-degree price discrimination in intermediate-goods markets (p. 142)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 142, §3.2.4 | Robinson-Patman act; Katz 1987: interdependent demands, backward integration by chain store | verbal |
| p. 142, §3.2.4 (right column) | Katz's model (chain store vs local stores, integration cost `F + vq`), prices under discrimination vs uniform pricing, welfare | OPEN: right column cropped in source copy (only fragments legible; no complete precise statement) |
| fn 14, p. 142 | Raising the local store's price reduces the chain store's incentive to integrate: not trivial; other patterns may emerge | verbal; OPEN: right-column part cropped in source copy |

## §3.3 Personal arbitrage and second-degree price discrimination (pp. 142-143)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 142-143, §3.3 | Monopolist who can tell consumers apart offers bundles and perfectly discriminates; without signals he offers a menu subject to self-selection (incentive-compatibility) constraints, which in general make perfect discrimination impossible (cf. §3.1 unit demands) | verbal (right column of p. 142 cropped in source copy); the two-type instance is `claim_3_3_1_1_e`, `footnote_3_18` |
| fn 15, p. 143 | Discrimination within a class identified by a signal | verbal |
| p. 143, §3.3 | Plan of the section (two-part, nonlinear, price-quality, supplementary section, insurance) | verbal |

## §3.3.1 Two-part tariffs: the model (pp. 143-144)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 143, §3.3.1 | Two-part tariff `T(q) = A + pq`: a menu of bundles on a line not through the origin | `twoPartTariff` (§3.1 module), `claim_3_3_1_c` |
| fn 16, p. 143 | Further references on two-part tariffs (Oi, ...) | cited (cropped in source copy) |
| p. 143, Table 3.1 | Examples of two-part tariffs (telephone, Polaroid, amusement park, taxi) | verbal (right columns cropped in source copy) |
| p. 143, §3.3.1 | Appeal of two-part tariffs: simplicity, limited arbitrage; average price decreasing in quantity | verbal (partly cropped in source copy) |
| p. 143, §3.3.1 | Preferences `U = θV(q) − T` if buying, `0` otherwise; `V(0) = 0`, `V' > 0`, `V'' < 0` | `typeNetSurplus`, `IsTypeDemand`, `typeSurplus`, `quadV_zero`, `quadV_deriv` |
| pp. 143-144, §3.3.1 | Income interpretation: `U(I − T) + V(q) ≈ U(I) − TU'(I) + V(q)`, behaviour as `θV(q) − T`, `θ = 1/U'(I)` | `claim_3_3_1_a` (approximation itself verbal; partly cropped in source copy) |
| p. 144, §3.3.1 | Apparent taste differences from income differences (`θ` increasing in income) | `claim_3_3_1_b` |
| fn 17, p. 144 | Extension to `V(q, θ) − T` with `∂V/∂θ > 0`, `∂²V/∂q∂θ > 0` | `footnote_3_17` (the model satisfies the conditions; "could easily be extended" verbal) |
| p. 144, §3.3.1 | Two groups `θ₁` (proportion `λ`), `θ₂` (`1 − λ`), `c < θ₁ < θ₂`; absolute numbers irrelevant, normalised to 1 | `twoTypeDemand`, `twoTypeWelfare`; normalisation verbal |
| p. 144, §3.3.1 | Example `V(q) = (1 − (1 − q)²)/2`, `V'(q) = 1 − q` | `quadV`, `quadV_deriv`, `quadV_pos` |
| p. 144, §3.3.1 | The fixed premium affects only the decision whether to buy | `claim_3_3_1_c` |
| p. 144, §3.3.1 | Demand: maximise `θᵢV(q) − pq`, `θᵢV'(q) = p`, `Dᵢ(p) = 1 − p/θᵢ` | `claim_3_3_1_d`, `quad_isTypeDemand_zero`, `quadDemandCut`, `quadDemandCut_isTypeDemand` |
| p. 144, §3.3.1 | Net surplus `Sᵢ(p) = θᵢV(Dᵢ(p)) − pDᵢ(p) = (θᵢ − p)²/2θᵢ` | `claim_3_3_1_e`, `quad_netSurplus_eq` |
| p. 144, §3.3.1 | `Sᵢ(θᵢ) = 0` (rest of the parenthesis) | `claim_3_3_1_f`; remainder OPEN: cropped in source copy |
| p. 144, Figure 3.4 | Demands and surpluses as areas under the demand curves | `figure_3_4` |
| p. 144, §3.3.1 | Harmonic mean `1/θ = λ/θ₁ + (1 − λ)/θ₂`; aggregate demand `D(p) = 1 − p/θ` | `harmonicMean`, `claim_3_3_1_g`, `harmonicMean_mem`, `harmonicMean_bounds`, `harmonicMean_eq` |
| — | Revealed-preference lemmas (demand antitone, surplus bounds, interior demand not optimal at another price) | `tt_demand_anti`, `tt_surplus_ge`, `tt_surplus_le`, `tt_surplus_nonneg`, `tt_demand_not_max_of_ne` |

## §3.3.1.1 Perfect discrimination (pp. 144-145)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 144-145, §3.3.1.1 | Observing types, the monopolist charges marginal price `c` and fee `Aᵢ = Sᵢ(c) = (θᵢ − c)²/2θᵢ`, extracting all surplus | `claim_3_3_1_1_a` |
| p. 145, §3.3.1.1 | The fixed premium is higher for the high-demand consumer | `claim_3_3_1_1_b` |
| p. 145, §3.3.1.1 | `Π₁ = λ(θ₁ − c)²/2θ₁ + (1 − λ)(θ₂ − c)²/2θ₂` | `claim_3_3_1_1_c`, `perfectDiscProfit` |
| p. 145, §3.3.1.1 | Welfare is optimal (no redistributive concern) | `claim_3_3_1_1_d` |
| p. 145, §3.3.1.1 | Without observing types, high-demand consumers would claim to be low-demand (personal arbitrage) | `claim_3_3_1_1_e` |
| fn 18, p. 145 | They would get utility `(θ₂ − θ₁)V(D₁(c)) > 0` | `footnote_3_18` |
| p. 145, §3.3.1.1 | The low-demand consumers would not | `claim_3_3_1_1_f` |
| p. 145, §3.3.1.1 | Preventing the high type from buying the low bundle is costly (§3.3.2) | verbal (forward reference) |

## §3.3.1.2 Monopoly price (p. 145; Exercise 3.3, Answers p. 163)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 145, §3.3.1.2 | Full arbitrage forces a linear tariff `T(q) = pq`; `p₂ = (c + θ)/2` maximises `(p − c)D(p)`, `Π₂ = (θ − c)²/4θ` | `linearProfit`, `linearPrice`, `linearMonopolyProfit`, `claim_3_3_1_2_a` |
| p. 145, §3.3.1.2 | Caveat: serving only type `θ₂` at `(c + θ₂)/2` | `highOnlyProfit`, `claim_3_3_1_2_b`, `quadLinearProfit`, `tpt_lp_low`, `tpt_lp_mid`, `tpt_lp_high`, `tpt_lp_le_max` |
| p. 145, §3.3.1.2 | Serving only `θ₂` optimal if `(c + θ₂)/2` exceeds `θ₁` and [λ small] | `exercise_3_3_iii`, `exercise_3_3_iv`; the second condition OPEN as printed: cropped in source copy |
| p. 145, §3.3.1.2 | Assume `(c + θ₂)/2 ≤ θ₁` or λ not too small, so both are served under a linear tariff | `claim_3_3_1_2_c` (first alternative), `exercise_3_3_ii` (second) |
| p. 145, Exercise 3.3* | Linear pricing serves both classes iff λ is "large enough" (statement partly cropped in source copy; legible in the Answers) | `exercise_3_3_i`, `exercise_3_3_ii`, `exercise_3_3_iii`, `exercise_3_3_iv`, `serveBothThreshold`, `tpt_gap_eq` |
| p. 163, Answers 3.3 | `Π₂ − Π₂'` grows with λ; `Π₂ − Π₂' < 0` at λ = 0 | false as printed: `exercise_3_3_lambda_zero`, `exercise_3_3_not_monotone` (corrected version `exercise_3_3_i`) |
| p. 163, Answers 3.3 | `Π₂ − Π₂' = Π₂ > 0` at λ = 1 | `exercise_3_3_i` (with `exercise_3_3_iv`: `lam* < 1`) |
| p. 163, Answers 3.3 | If `θ₁ > (c + θ₂)/2`, monopoly pricing for type `θ₂` yields consumption by type `θ₁` | `exercise_3_3_iv`, `claim_3_3_1_2_c` |

## §3.3.1.3 Two-part tariff (p. 145)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 145, §3.3.1.3 | Assume the monopolist serves both types [cropped] | verbal; OPEN: cropped in source copy |
| p. 145, §3.3.1.3 | The highest fee consistent with type `θ₁` buying is `A = S₁(p)` | `claim_3_3_1_3_a` |
| p. 145, §3.3.1.3 | `S₂(p) > S₁(p) = A`, so type `θ₂` buys too | `claim_3_3_1_3_b` |
| p. 145, §3.3.1.3 | The monopolist maximises `S₁(p) + (p − c)D(p)` | `twoPartProfit`, `claim_3_3_1_3_c` |
| p. 145, §3.3.1.3 | "The monopolist always d[...]": the two-part tariff as an extension of the linear tariff with `A = 0` | verbal; OPEN: cropped in source copy |
| p. 145, §3.3.1.3 | First-order conditions yield `p₃ = c/(2 − θ/θ₁)` | `twoPartPrice`, `claim_3_3_1_3_d`, `tpt_quad_twoPart_max`, `tpt_twoPart_square`, `tpt_twoPart_quad_eq` |

## §3.3.1.4 Comparison (pp. 145-146; Exercise 3.4, Answers pp. 163-164)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 145, §3.3.1.4 | `Π₁ ≥ Π₃ ≥ Π₂` (perfect discrimination gets the most; replacing a linear tariff by a two-part tariff raises profit) | `claim_3_3_1_4_a` (general), `claim_3_3_1_4_b` (example, `Π₃ > Π₂`) |
| p. 146, §3.3.1.4 | `p₁ = c < p₃ < p₂ = pᵐ` (all types served) | `claim_3_3_1_4_c` |
| p. 146, §3.3.1.4 | From `pᵐ`, a price cut has a second-order effect on variable profit; the fee rises by `δA = δS₁(p) = −D₁(p)δp > 0` | `claim_3_3_1_4_d` (envelope), `claim_3_3_1_4_e`, `tpt_quadSurplus_deriv`, `tpt_quadDemand_deriv`, `tpt_example_deriv_at_monopoly` |
| p. 146, §3.3.1.4 | From `c`, raising price and lowering the fee to keep type `θ₁` indifferent: second-order effect on profit from type `θ₁`, first-order effect `(1 − λ)[D₂(p) − D₁(p)]δp > 0` in total | `claim_3_3_1_4_f`, `tpt_example_deriv_at_cost` (right column partly cropped in source copy) |
| p. 146, §3.3.1.4 | The optimal price is between `c` and `pᵐ` "(as it actually is)" | `claim_3_3_1_4_c` |
| p. 146, §3.3.1.4 | Welfare higher under the two-part tariff than under a linear tariff (lower marginal price reduces the distortion) | `claim_3_3_1_4_g`, `tpt_quad_welfare_eq`; remaining sentences verbal, cropped in source copy |
| fn 19, p. 146 | `W = λS₁ᵍ(p) + (1 − λ)S₂ᵍ(p) − c[λD₁(p) + (1 − λ)D₂(p)]` decreases with `p` for `p ≥ c` | `footnote_3_19` |
| p. 146, Exercise 3.4** | Any linear tariff `pq` with `p > c` is Pareto-dominated by offering in addition a two-part tariff `Ã + p̃q` (statement partly cropped in source copy; construction from the Answers) | `exercise_3_4` (general model), `exercise_3_4_example` (`c < p < θ₂`), `exercise_3_4_example_high` (`p ≥ θ₂`) |
| pp. 163-164, Answers 3.4 | `c < p̃ < p`, `pD₂(p) = Ã + p̃D₂(p)`; type `θ₁` keeps `T`; type `θ₂` better off, consumes `D₂(p̃) − D₂(p)` more; profit gain `(1 − λ)(p̃ − c)[D₂(p̃) − D₂(p)] > 0` | `exercise_3_4`; "type `θ₁` sticks" for every such `p̃` false: `exercise_3_4_answer_counterexample` |
| p. 164, Figure 3.10 | Indifference curves of the two types and the two tariffs | graphical; content in `exercise_3_4` |
| p. 164, Answers 3.4 | With interrelated demands no Pareto-superior nonlinear tariff may exist (Ordover-Panzar 1980) | cited |
| fn 20, p. 146 | Special case of Willig (1978) | cited (cropped in source copy) |
| fn 21, p. 146 | Everybody can gain relative to a linear tariff; this does not mean the optimal nonlinear tariff dominates or is welfare-superior | verbal (cropped in source copy) |
| p. 146, Figure 3.5 | A two-part tariff with the two types' indifference curves | graphical; content in `claim_3_3_1_c`, `claim_3_3_1_3_b` |

## §3.3.1.5 A variant: tie-in sales as a counting device (pp. 146-148)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 146-147, §3.3.1.5 | Tie-in sales (IBM punch cards, Xerox per-copy fee); consumption of the complement meters the valuation θ | verbal (right column of p. 146 cropped in source copy) |
| fn 22, p. 147 | The tied good need not be complementary; literature on tying and bundling | verbal |
| fn 23, p. 147 | SCM copying-machine industry (electrofax paper markups) | verbal |
| p. 147, §3.3.1.5 | Model: one unit of the basic good (cost `c₀` per customer), `q` units of a competitively produced complement (cost `c`); utility `θV(q) − T(q)` | `tieInPayoff`, `tieInProfit`, `noTiePayoff`, `noTieProfit`, `noTieWelfare` |
| p. 147, §3.3.1.5 | Tie-in = two-part tariff of §3.3.1.3 less `c₀`: buys iff fee `A ≤ S(p)`; profit at `A = S₁(p)` is `S₁(p) + (p − c)D(p) − c₀` | `claim_3_3_1_5_a` |
| p. 147, §3.3.1.5 | When both types are served the magnitude of `c₀` is irrelevant (same optimal tariff) | `claim_3_3_1_5_b` (rest of sentence cropped in source copy) |
| p. 147, §3.3.1.5 | Without a tie-in the consumer buys the complement at `c`; willingness to pay for the basic good is `S(c) = max{θV(q) − cq}` | `claim_3_3_1_5_c` |
| p. 147, §3.3.1.5 | Without a tie-in, serving both, the manufacturer charges the lower willingness to pay `S₁(c)` | `claim_3_3_1_5_d`, `tiein_noTieProfit_values` |
| fn 24, p. 147 | When `lam` is small the manufacturer serves only `θ₂` and charges `S₂(c)` | `footnote_3_24` (explicit threshold `lam < (S₂(c) − S₁(c))/(S₂(c) − c₀)`) |
| fn 24, p. 147 | "One can also easil[y] ..." examples with both types served under a tie-in but only the high type when tie-ins are prohibited | OPEN: cropped in source copy (Exercise 3.5(ii) is such an example under the high-only tie-break: `exercise_3_5_ii`) |
| p. 147, §3.3.1.5 | The price of the complement exceeds `c` under a tie-in, `p > c`; the basic good sells at `S₁(p) < S₁(c)` | `claim_3_3_1_5_e`, `claim_3_3_1_5_e_example` |
| fn 25, p. 147 | SCM supplies, repair parts priced above cost | verbal (cropped in source copy) |
| p. 147, §3.3.1.5 | Curiosum: the cost `c₀` of the basic good and the price structure; for `c₀` sufficiently high (but not too high) the basic good's price is below its marginal cost | OPEN: statement cropped in source copy (right column of p. 147) |
| p. 147, §3.3.1.5 | The tie-in reduces welfare if the manufacturer serves both types: without it the complement is bought at `c` and the full social surplus is realised; the tie-in creates a marginal price distortion | `claim_3_3_1_5_f`, `claim_3_3_1_5_f_example` (strict) |
| fn 26, p. 147 | Profit `S₁(c) − c₀` + type-`θ₁` surplus `0` + type-`θ₂` surplus: `S₁(c) − c₀ + (1 − lam)[S₂(c) − S₁(c)] = lam S₁(c) + (1 − lam)S₂(c) − c₀` | `footnote_3_26` |
| p. 148, §3.3.1.5 | Caveat: prohibiting tie-ins makes it more likely that only the high types are served; the welfare result may then be reversed | `claim_3_3_1_5_g`, `tiein_highOnly_le` (precise version); reversal: `exercise_3_5_ii` |
| Exercise 3.5(i), p. 148; Answers p. 164 | `c₀ = 0`: without tie-ins the social surplus is `(1 − lam)S₂(c)` if `(1 − lam)S₂(c) ≥ S₁(c)` (otherwise `lam S₁(c) + (1 − lam)S₂(c)`) | `exercise_3_5_i`, `tiein_noTie_isMaxOn_iff` |
| Exercise 3.5(ii), p. 148; Answers p. 164 | `c = 1`, `θ₁ = 2`, `θ₂ = 3`, `lam = 5/8`, `Dᵢ = 1 − p/θᵢ`: prohibiting tie-ins decreases welfare | `exercise_3_5_ii` (high-only tie-break), `exercise_3_5_ii_tiebreak` (other tie-break: welfare increases), `tiein_ex35_harmonicMean`, `tiein_ex35_twoPart`, `tiein_ex35_tieInWelfare` |
| Answers p. 164, Exercise 3.5(ii) | Optimal tie-in price "`p = 7/8`" | `exercise_3_5_answer_price` (correct value `7/6`; `7/8` refuted) |
| Exercise 3.6, p. 148; Answers p. 164 | Chicken Delight tied packaging to the franchise: "can you think of a potential explanation" (metering across differentiated territories) | verbal |

## §3.3.2 Fully nonlinear tariffs and quantity discrimination (pp. 148-149)

| Source | Claim | Lean |
| --- | --- | --- |
| fn 27, p. 148 | The subsection is more abstract; the techniques recur in taxation, regulation, contracts, auctions | verbal |
| p. 148, §3.3.2 | A manufacturer who prevents commodity (not personal) arbitrage can beat the optimal two-part tariff | `claim_3_3_2_b` |
| Figure 3.6, p. 148 | `(q, T)` space: two-part tariff line, concave indifference curves, bundles `B₁`, `B₂`, `C₂`; monopolist's indifference curves `T − cq` flatter than the tariff since `c < p` | graphical (content in `claim_3_3_2_a`, `claim_3_3_2_b`, `claim_3_3_2_c`) |
| p. 148 + fn 28 | Sorting (single-crossing, Spence-Mirrlees) condition: type-`θ₂` indifference curve steeper, slope `θV'(q)` | `footnote_3_28`, `footnote_3_28_single_crossing` |
| p. 148, §3.3.2 | Under the optimal two-part tariff the low type has no net surplus, the high type a positive one | `claim_3_3_1_3_a` (earlier batch); strictness in `claim_3_3_2_a` |
| p. 148, §3.3.2 | Under a two-part tariff none of the personal-arbitrage constraints binds; high types strictly prefer `B₂` to `B₁` | `claim_3_3_2_a` |
| p. 148, §3.3.2 | Offering `C₂` on type `θ₂`'s indifference curve through `B₁` raises profit; the two-part tariff is not optimal | `claim_3_3_2_b`, `ntC2Tariff` |
| p. 148, §3.3.2 | Optimal such point `C₂`: tangency of the monopolist's and type `θ₂`'s indifference curves | `claim_3_3_2_c`, `claim_3_3_2_c_foc` |
| p. 148, §3.3.2 | Since `θ₂`'s curve is steeper it cannot contain the origin; type `θ₂` makes a rent | `claim_3_5_1_1_c`, `claim_3_3_2_d` |
| fn 29, p. 148 | Type `θ₁` does not want to choose `C₂` | `footnote_3_29` |
| p. 149, §3.3.2 | At `C₂` type `θ₂`'s consumption is socially optimal, `q₂ = D₂(c)` | `claim_3_3_2_c`, `eq_3_6` |
| p. 149, §3.3.2 | The optimal nonlinear tariff maximises profit subject to no personal arbitrage and willingness to buy; it resembles `(B₁, C₂)` | `IsNTOptimal`, `claim_3_5_1_1_d`, `claim_3_5_1_1_e` |
| Conclusion 1, p. 149 | Low-demand consumers derive no net surplus, high-demand consumers a positive one | `claim_3_3_2_d` |
| Conclusion 2, p. 149 | The binding personal-arbitrage constraint prevents high-demand consumers from buying the low bundle | `claim_3_3_2_e` |
| Conclusion 3, p. 149 | High-demand consumers buy `q₂ = D₂(c)`, low-demand consumers `q₁ < D₁(c)` | `claim_3_3_2_f`, `claim_3_5_1_1_f` |
| fn 30, p. 149 | "Absence of distortion at the top" (Mirrlees, Seade) | verbal |
| p. 149, §3.3.2 | The monopolist enlarges the spectrum of consumption patterns: `(D₁(c), D₂(c))` becomes `(q₁ < D₁(c), D₂(c))`; intuition | `claim_3_5_1_1_f` (precise content); intuition verbal |
| fn 31, p. 149 | `δT₁ = θ₁V'(q₁)δq₁` keeps `θ₁` indifferent; type `θ₂`'s utility changes by `(θ₂ − θ₁)V'(q₁)δq₁ < 0` | `footnote_3_31` (exact, non-infinitesimal version) |
| p. 149, §3.3.2 | Supplementary section develops more than two types and the Ramsey link | verbal (later batch) |

## §3.3.2.1 Welfare (p. 149)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 149, §3.3.2.1 | The monopolist's nonlinear tariff is socially suboptimal | `claim_3_5_1_1_f` (`q₁ < D₁(c)`) |
| p. 149, §3.3.2.1 | Forced linear pricing makes the monopolist worse off (max over linear ≤ max over nonlinear) | `claim_3_3_2_1_a`, `claim_3_3_2_1_b` |
| p. 149, §3.3.2.1 | Consumers need not gain; under linear pricing the monopolist may stop serving low types; output may decrease | verbal (exclusion under linear pricing: `exercise_3_3_iii`, earlier batch) |
| p. 149, §3.3.2.1 | References (Spence 1977, Roberts 1979, Katz 1983) | verbal |

## §3.3.3 Quality discrimination (pp. 149-150)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 150, §3.3.3 | Model: unit demands, `U = θs − p(s)`, unit cost `c(s)` increasing and convex | `qdUtil`, `qdProfit`, `QDFeasible`, `IsQDOptimal`, `QualityCost`, `qdSquareCost` |
| fn 32, p. 150 | Inspired by Maskin and Riley (1984) | verbal |
| p. 150, §3.3.3 | `q = c(s)`, `s = V(q) = c⁻¹(q)`; `c` increasing and convex implies `V` increasing and concave | `claim_3_3_3_a` |
| p. 150, §3.3.3 | `U = θV(q) − p̃(q)`; monopolist's cost linear in `q` with coefficient 1 | `claim_3_3_3_b` |
| p. 150, §3.3.3 | At a formal level the two models are identical | `claim_3_3_3_c`, `qd_isQDOptimal_iff`, `qd_reducedSolution`, `qd_social_iff` |
| Conclusion 3', p. 150 | High-valuation consumers buy the socially optimal quality, low-valuation consumers a suboptimal one | `claim_3_3_3_d`, `qd_square_instance` |
| fn 33, p. 150 | Socially optimal qualities: `c'(sᵢ) = θᵢ` | `footnote_3_33` |
| p. 150, §3.3.3 | The monopolist enlarges the quality spectrum (Mussa-Rosen 1978, O'Keefe 1981) | `claim_3_3_3_d` (precise content); citations verbal |
| p. 150, §3.3.3 | Dupuit (1849) quotation on railroad classes | verbal |
| fn 34, p. 150 | Source of the quotation | verbal |
| p. 150, §3.3.3 | The optimal policy gives the rich the socially optimal quality, not a superfluous one | `claim_3_3_3_d` (ii) |

## §3.3.3.1 Application 1: discrimination in insurance policies (pp. 150-151)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 150, §3.3.3.1 | Type = accident probability, quality = reimbursement; high-risk consumers value reimbursement more ("it can be shown") | verbal (not derived in the text; cited) |
| p. 150, §3.3.3.1 | Analogue of Conclusion 3: full insurance for high risks, partial for low risks (Rothschild-Stiglitz 1976, Stiglitz 1977, Wilson 1977) | verbal (cited; the insurance model is not set up in the text) |
| p. 151, §3.3.3.1 | Optimal discrimination in insurance studied in the supplementary section | verbal (outside this batch) |

## §3.3.3.2 Application 2: discrimination through waiting time or price dispersion (pp. 151-152)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 151, §3.3.3.2 | Disamenities ("bads") tied to the good; with homogeneous consumers the firm should minimise them | verbal |
| fn 35, p. 151 | The monopolist would rather bundle a positive amenity related to willingness to pay | verbal |
| p. 151 + fn 36 | Chiang-Spatt: unit demand, utility `v(θ) − θt − p`, `v' > 0`; highest willingness to pay = highest distaste | `csUtil`, `footnote_3_36` |
| p. 151, §3.3.3.2 | High (low) price associated with low (high) consumption of the bad | verbal |
| fn 37, 38, p. 151 | Search costs; price-dispersion literature | verbal |
| p. 151, §3.3.3.2 | Salop (1977), Chiang-Spatt (1982) models | verbal (cited) |
| p. 151, §3.3.3.2 | Welfare ambiguous; Chiang-Spatt: waiting-time discrimination can be Pareto superior to uniform pricing | OPEN: cited result (Chiang and Spatt 1982), the model's equilibrium is not set up in the text |
| p. 152, §3.3.3.2 | In the quantity and quality models individual rationality need only be imposed for the lowest-demand consumers | `claim_3_3_3_2_a`, `claim_3_3_3_2_b` |
| p. 152, §3.3.3.2 | With waiting-time or search discrimination it is not clear that high-demand consumers derive more net surplus | `claim_3_3_3_2_c` (counterexample: lowest-type IR does not suffice) |

## §3.4 Concluding remarks (p. 152)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 152, §3.4 | Price discrimination in oligopoly; multidimensional discrimination (Panzar-Sibley, Oren-Smith-Wilson); priority servicing (Wilson 1986) | verbal |
| fn 39, 40, 41, p. 152 | Literature on competitive price discrimination, capacity/usage tariffs, priority servicing | verbal |

## §3.5.1 Nonlinear prices: model (p. 153)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 153, §3.5 | Supplementary section overview | verbal |
| fn 42, 43, 44, 45, p. 153 | Regulation, auctions, expositions, multiproduct and multidimensional types | verbal |
| p. 153, §3.5.1 | Model: utility `θV(q) − T(q)` if buying, `0` otherwise; unit cost `c` | `ntUtil`, `IsTypeDemand` (earlier batch) |

## §3.5.1.1 The two-type case (pp. 153-154)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 153, §3.5.1.1 | Bundles `(q₁, T₁)`, `(q₂, T₂)`; profit `Πᵐ = λ(T₁ − cq₁) + (1 − λ)(T₂ − cq₂)`; IR and IC constraints | `ntProfit`, `NTFeasible`, `IsNTOptimal` |
| p. 153, §3.5.1.1 | Both types served, "which will occur if λ is sufficiently large" | `claim_3_5_1_1_a` (necessary: `λ > (θ₂ − θ₁)/θ₂`), `claim_3_5_1_1_a_example` (example: iff `λ > (θ₂ − θ₁)/(θ₂ − c)`) |
| (3.3), p. 153 | `θ₁V(q₁) − T₁ ≥ 0`; then the high type is willing to buy (`θ₂V(q₁) − T₁ > 0` printed) | `eq_3_3` (≥, strict iff-type conditions), `eq_3_3_counterexample` (printed strict inequality refuted) |
| (3.4), p. 153 | `θ₂V(q₂) − T₂ ≥ θ₂V(q₁) − T₁` | `eq_3_4` |
| p. 153, §3.5.1.1 | Ignore the low type's IC and check it later | `claim_3_5_1_1_d`, `claim_3_5_1_1_g` |
| p. 153, §3.5.1.1 | At the optimum `T₁ = θ₁V(q₁)`, `T₂ = θ₂V(q₂) − (θ₂ − θ₁)V(q₁)` | `claim_3_5_1_1_b`, `ntHighTariff` |
| p. 153, §3.5.1.1 | `T₁` appropriates the low type's surplus; the high type keeps `θ₂V(q₁) − T₁ = (θ₂ − θ₁)V(q₁)` | `claim_3_5_1_1_c` |
| p. 154, §3.5.1.1 | The reduced unconstrained problem; its solution solves the full problem (and conversely) | `ntReduced`, `IsNTReducedSolution`, `nt_reduced_eq`, `claim_3_5_1_1_d`, `claim_3_5_1_1_e` |
| (3.5), p. 154 | `θ₁V'(q₁) = c/(1 − ((1 − λ)/λ)(θ₂ − θ₁)/θ₁)` | `eq_3_5` (demand form, virtual taste `ntVirtualTaste`), `eq_3_5_foc`, `ntLowPrice` |
| (3.6), p. 154 | `θ₂V'(q₂) = c` | `eq_3_6`, `eq_3_6_foc` |
| p. 154, §3.5.1.1 | `q₂` socially optimal; `q₁` suboptimal, `θ₁V'(q₁) > c`; hence `q₂ > q₁`; proves Conclusion 3 | `claim_3_5_1_1_f`, `claim_3_3_2_f` |
| p. 154, §3.5.1.1 | Low type's IC `0 ≥ θ₁V(q₂) − T₂` ⇔ `0 ≥ −(θ₂ − θ₁)[V(q₂) − V(q₁)]`, satisfied | `claim_3_5_1_1_g` |
| p. 154, §3.5.1.1 | Example `V(q) = (1 − (1 − q)²)/2` in closed form | `nt_quad_optimum`, `nt_quad_instance` |
| p. 154, §3.5.1.1 | Upward-binding IR: substitute with utility `kθV(q̃)`, `k ≥ 1`, sold at `c̃ ≥ kc`; IR may be upward binding | `IsSubstituteValue`, `claim_3_5_1_1_h`, `claim_3_5_1_1_i` (lowest-type IR no longer suffices) |
| fn 46, p. 154 | Constraint `θ₂V(q₂) − T₂ ≥ Ũ(θ₂) = max_q̃[kθ₂V(q̃) − c̃q̃]` | `footnote_3_46` |
| p. 154, §3.5.1.1 | The spectrum may be enlarged the opposite way: high types' consumption may exceed the social optimum (Champsaur-Rochet 1986) | OPEN: cited; the optimum with type-dependent outside options (countervailing incentives) is not derived in the text |
| fn 47, p. 154 | Vertical integration as the substitute (Katz) | verbal |

## §3.5.1.2 The continuum-of-types case (pp. 154-158)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 154, §3.5.1.2 | Model: `θ` with density `f`, cdf `F` on `[θ̲, θ̄]`, `0 ≤ θ̲ < θ̄` (MWG `TypeDensity`); menu `q(θ)`, `T(q(θ))`; utility `U(θ)` | `ncU`, `ntUtil` (earlier batch) |
| p. 154 | `Πᵐ = ∫ (T(q(θ)) − cq(θ)) f(θ) dθ` | `ncProfit`, `claim_3_5_1_2_a` |
| (3.7), p. 154 | Individual rationality for all `θ` | `NCIR`, `NCFeasible` |
| p. 154-155 | Exclusion represented by `q(θ) = T(q(θ)) = 0` | verbal (allowed: `q ≥ 0`, `T` free; e.g. `exercise_3_7_iii`) |
| (3.8), p. 155 | IR of the lowest type suffices: `θV(q(θ̲)) − T(q(θ̲)) ≥ (θ − θ̲)V(q(θ̲)) ≥ 0` | `eq_3_8` |
| (3.9), p. 155 | Incentive compatibility; = MWG `LinearIC` | `NCIC`, `eq_3_9`, `nc_U_eq_ocU`, `nc_profit_eq_ocPayoff`, `nc_feasible_ocFeasible` |
| p. 155 | It suffices to require IC "locally" (see fn 52) | `footnote_3_52` |
| (3.10), p. 155 | `θV'(q(θ)) − T'(q(θ)) = 0` (q, T differentiable, `q' ≠ 0`) | `eq_3_10` |
| (3.11), p. 155 | `T'(q) = α(q)V'(q)`, `α` the inverse of `q(·)` | `eq_3_11` |
| fn 48, p. 155 | From (3.9) `q` nondecreasing, hence a.e. differentiable; `T` nondecreasing in `q`, a.e. differentiable | `footnote_3_48`, `nc_tariff_le_of_quantity_le`, `footnote_3_48_tariff` |
| fn 49, p. 155 | Trick first used by Mirrlees (1971) | verbal |
| p. 155 | `U(θ) = max_θ̂ [θV(q(θ̂)) − T(q(θ̂))]` (a max of affine functions: convex) | `nc_U_convexOn` |
| (3.12), p. 155 | Envelope theorem `U'(θ) = V(q(θ))` | `eq_3_12` (at differentiability points), `eq_3_12_ae` (a.e.) |
| (3.13), p. 155 | `U(θ) = ∫_θ̲^θ V(q(u)) du + U(θ̲)`; with `U(θ̲) = 0`; IC ⇔ monotone + integral formula (necessity and sufficiency) | `eq_3_13_iff`, `eq_3_13` |
| p. 155 | `U(θ̲) = 0` (use of IR) at an optimum | `nc_U_lo_eq_zero` |
| fn 50, p. 155 | Two-type analogue `U(θ₂) = (θ₂ − θ₁)V(q(θ₁))` | `footnote_3_50` |
| p. 155-156 | Utility differentials grow with `q`; reduce `q` more for low types; highest type socially optimal; quantity spectrum enlarged toward low quantities | verbal; precise content in `claim_3_5_1_2_e`, `claim_3_5_1_2_f` |
| p. 156 | `Πᵐ = ∫ (θV(q(θ)) − ∫_θ̲^θ V(q(u))du − cq(θ)) f(θ) dθ` | `claim_3_5_1_2_b` |
| p. 156 + fn 51 | Integration by parts: `Πᵐ = ∫ {[θV(q) − cq] f − V(q)[1 − F]} dθ`; `−[1 − F]` as integral of `f` | `ncVirtualSurplus`, `claim_3_5_1_2_c`, `footnote_3_51` |
| p. 156 | Maximising `Πᵐ` ⇔ maximising the integrand pointwise (sufficiency with `T` from (3.13), IC, IR, optimality; necessity a.e.) | `ncTariff`, `claim_3_5_1_2_d`, `claim_3_5_1_2_d_necessity` |
| (3.14), p. 156 | `θV'(q(θ)) = c + ((1 − F)/f)V'(q(θ))` | `eq_3_14` |
| p. 156 | Marginal willingness to pay exceeds marginal cost except at `θ̄` | `claim_3_5_1_2_e` |
| p. 156 | The monopolist induces a suboptimal quantity | `claim_3_5_1_2_f` |
| p. 156 | `T'(q(θ)) = θV'(q(θ))` (consumer optimisation) | `eq_3_10` |
| (3.15), p. 156 | `(p − c)/p = (1 − F(θ))/(θf(θ))`, `p = p(q(θ))` | `eq_3_15` |
| p. 156 | Increasing hazard rate ⇒ `θ − (1 − F)/f` increasing | `claim_3_5_1_2_g` |
| p. 156 | Satisfied by the uniform and any nondecreasing density | `claim_3_5_1_2_h`, `claim_3_5_1_2_h_uniform` |
| p. 156 | Satisfied by the normal | `claim_3_5_1_2_h_normal` (any `N(μ, v)`, Mathlib `gaussianReal`/`gaussianPDFReal`; strictly increasing), via `hr_normal_shift`, `hrMills`, `hr_mills_integrable`, `hr_normal_tail`, `hr_mills_pos_strictAnti` |
| p. 156 | Satisfied by the Pareto | `claim_3_5_1_2_h_pareto` (FALSE as printed: hazard `α/x` strictly decreasing; counterexample), `hrParCdf`, `hrParPdf` |
| p. 156 | Satisfied by the logistic | `claim_3_5_1_2_h_logistic` (hazard `= F`, strictly increasing), `hrLogCdf`, `hrLogPdf` |
| p. 156 | Satisfied by the exponential | `claim_3_5_1_2_h_exponential` (constant hazard `r`, weakly), `hrExpCdf`, `hrExpPdf` |
| (supplement) p. 156 | Truncation to `[a, b]` preserves a nondecreasing hazard rate | `claim_3_5_1_2_h_truncation` |
| p. 156 | From (3.14) (increasing hazard rate) `q(θ)` increases with `θ` | `claim_3_5_1_2_i` |
| fn 52, p. 156 | Local first-order condition; `U_θ̂θ = V'(q)q' ≥ 0`; global second-order argument | `footnote_3_52_cross`, `footnote_3_52` |
| fn 53, p. 156 | Why it is called the hazard rate | verbal |
| pp. 156-157 | `(1 − F)/(θf)` decreases with `θ`, hence the margin decreases with type and with output | `claim_3_5_1_2_j` |
| p. 157 | `dp/dθ < 0` from (3.15) | `claim_3_5_1_2_k_price` |
| p. 157 | `T'' = (dp/dθ)/(dq/dθ) < 0`: the tariff is concave | `claim_3_5_1_2_k` |
| Figure 3.7, p. 157 | Concave tariff with tangent two-part tariffs; ray `T(q)/q` | graphical (content in `claim_3_5_1_2_k`, `claim_3_5_1_2_l`, `claim_3_5_1_2_m`) |
| p. 157 + fn 54 | Average price `T(q)/q` decreases (Maskin-Riley quantity discount); `θ̲V'(q(θ̲)) < θ̲V(q(θ̲))/q(θ̲)` | `claim_3_5_1_2_l`, `footnote_3_54`, `ts_avg_strictAntiOn` |
| p. 157 | Concave tariff = lower envelope of tangents; a menu of two-part tariffs implements it, type `θ` choosing slope `p(q(θ))` | `claim_3_5_1_2_m`, `ts_tangent_le` |
| fn 55, p. 157 | Laffont-Tirole regulation: linear contracts | verbal |
| fn 56, p. 157 | Two types: two two-part tariffs do not implement the optimum | `TPImplements`, `tp_implements_instance`, `footnote_3_56`, `footnote_3_56_instance` |
| fn 56, p. 157 | Two-point distribution: hazard rate not monotonic | verbal |
| p. 157 | Model: general `V(q, θ)`, `V_θ ≥ 0`, `V_qθ > 0` (integrated), regularity | `gvU`, `GVIC`, `GVIR`, `GVRegular`, `GVFeasible`, `gvVirtualSurplus`, `gvTariff`, `gv_continuousOn`, `gv_ftc` |
| p. 157 | Sorting condition ⇒ increasing differences; IC ⇒ `q` nondecreasing | `gv_increasing_differences`, `claim_3_5_1_2_o_monotone` |
| p. 157 | "The above theory holds": envelope `U(θ) = U(θ̲) + ∫ V_θ(q(u), u) du` for IC menus | `claim_3_5_1_2_o` |
| p. 157 | Integration by parts: `Πᵐ = E[V − cq − V_θ(1 − F)/f] − U(θ̲)` | `claim_3_5_1_2_o_profit` |
| p. 157 | Sufficiency: nondecreasing pointwise maximiser of `[V − cq]f − V_θ(1 − F)` + (3.13)-type `T` is IC, IR, optimal | `claim_3_5_1_2_p` |
| p. 157 (instance) | `V = [1 − (1 − q)²]/2 + θq`, uniform `[2, 3]`: `q = 2θ − 2 − c`, `T = V(q, θ) − (θ − 2)(θ − c)`, optimal | `gv_regular_ex37`, `gvEx37Q`, `claim_3_5_1_2_p_instance` |
| (3.14'), p. 157 | `V_q = c + ((1 − F)/f)V_qθ` | `eq_3_14_prime` |
| Exercise 3.7 (i), p. 157 | `θ = −t`, `V(q, θ) = [1 − (1 − q)²]/2 + θq`, `V_θ = q`, `V_θq = 1`, `F(θ) = 1 − G(−θ)`, `f(θ) = g(−θ)` | `ex37V`, `exercise_3_7_i`, `exercise_3_7_i_cdf` |
| Exercise 3.7 (ii), p. 157 | `p(q) = 1 − q + θ` and `p(q) = c + (1 − F)/f` | `exercise_3_7_ii` |
| Exercise 3.7 (iii), p. 157 | `G(t) = t^α`: `(1 − F)/f = t/α`; optimal tariff `T(q) = ((1 + αc)q − q²/2)/(1 + α)`, `p(q) = (α/(1 + α))c + (1/(1 + α))(1 − q)`, optimal among feasible menus | `ex37dens`, `ex37_integral`, `ex37Density`, `ex37Star`, `ex37Q`, `ex37Tariff`, `Ex37Feasible`, `ex37_ocFeasible`, `ex37_profit_eq`, `ex37_quad_max`, `exercise_3_7_iii` |
| Exercise 3.7 (iii), p. 157 | Quantity discounts (`p(q)` and `T(q)/q` decreasing) | `exercise_3_7_iii_discount` |
| p. 158 | Quantity premia example: `T(1) = 1`, `T(2) = 4` optimal (perfect discrimination); average prices 1 and 2 | `premiaLow`, `premiaHigh`, `PremiaFeasible`, `premiaProfit`, `claim_3_5_1_2_n` |
| p. 158 + fn 57 | Quality premia (automobiles, Scherer); cannot determine a priori | verbal |
| p. 158 | Katz (1983): nonlinear pricing may give too little or too much output; with single crossing generally too little | verbal (cited); underprovision per type in `claim_3_5_1_2_f` |
| (instance) | Uniform `[2, 3]`, `V = quadV`: `q = 1 − c/(2θ − 3)`, closed-form `T`, optimal | `ncQuadQ`, `ncQuadQ_continuous`, `ncQuadQ_of_mem`, `nc_quad_integral`, `nc_quad_uniform_instance` |

## §3.5.1.3 Optimal nonlinear tariffs as Ramsey prices (p. 158)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 158 | `D_q(p) = 1 − F(θ*_q(p))`, `θ*_q(p)V'(q) = p`; `dD_q/dp = −f dθ*/dp`, `dθ*/θ* = dp/p` | `claim_3_5_1_3_a` |
| p. 158 | Inverse elasticity rule `(p − c)/p = −(dp/dD_q)(D_q/p)` | `claim_3_5_1_3_b` |
| p. 158 | Hence (3.15) | `claim_3_5_1_3_c` |
| fn 58, p. 158 | Inspired by Brown-Sibley, Goldman et al. | verbal |
| p. 158 + fn 59 | Demands for different units independent (no income effects) | verbal |

## §3.5.2 Commodity bundling (pp. 159-160)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 159, §3.5.2.1 | Quantity discounts as bundling; discrimination may lead to suboptimal consumption | verbal |
| p. 159 | Mixed bundling (Adams–Yellen) vs pure bundling (two-unit bundle only); basket model | `BdBasket`, `bdTariff`, `bdCost`, `BdOptimal`, `bdPureAvail`, `bdAllAvail` |
| fn 60, p. 159 | Mixed bundling (bundle at `pB`, units at `pB − c`) weakly dominates pure bundling | `footnote_3_60`, `bd_mixed_dominates_pure_consumer` |
| p. 159 | Pure bundling justified by economies of scale | verbal |
| p. 159 | Two types, efficient 1 and 2 units; high share of high-demand types ⇒ low type excluded; optimum = two-unit package at the high type's gross surplus | `claim_3_5_2_a` (in Exercise 3.8's setting, `lam < 4/5`) |
| p. 159 | Single-size constraint makes pure bundling more likely | verbal; precise content `exercise_3_8_ii` |
| fn 61, p. 159 | No economies of scale; sizes mutually incompatible | verbal |
| fn 62, p. 159 | Strict concavity, `V(0) = 0`: `θ₂V(1) − θ₂V(2)/2 > θ₂V(2) − 2(θ₂V(2)/2) = 0` | `footnote_3_62` |
| Exercise 3.8 (i), p. 159 | No technological constraint: pure bundling iff `lam < 4/5` | `exercise_3_8_i`, `exercise_3_8_i_bound`, `exercise_3_8_i_optimal`, `exercise_3_8_pure_menu`, `exercise_3_8_mixed_menu`, `exercise_3_8_i_tie`, `exercise_3_8_i_combining` (uses `NTFeasible`, `ntProfit`; `bdV38`, `bdQ38`) |
| Exercise 3.8 (ii), p. 159 | One package size: size 2 iff `lam < 6/7` | `exercise_3_8_ii`, `exercise_3_8_ii_size1_bound`, `exercise_3_8_ii_size2_bound`, `Bd38Size1Opt`, `Bd38Size2Opt`, `bd38Size1Profit`, `bd38Size2Profit` |
| A&H Ex 3.8, pp. 165-166 | Hint numbers: `2(1 − lam)`, `lam/4 + (1 − lam)`, `T(2) = 5/2`; size-1 profits at `p = 1, 3/4, 2, 3/2`; size-2 `1/4` | `exercise_3_8_pure_menu`, `exercise_3_8_mixed_menu`, `exercise_3_8_ii_hint` (all correct; see corrections for the weak/strict slip) |
| Exercise 3.9, pp. 159-160 | Season tickets: "Discuss" | verbal |
| p. 160, Heterogeneous goods | Restaurants, banks, tour operators; little a priori structure; literature by examples | verbal |
| fn 63, p. 160 | Spence–Mirrlees assumption as an example | verbal |
| Exercise 3.10, p. 160 | Block booking (Stigler): producer wants to bundle (8 separately vs 10 bundled) | `exercise_3_10`, `exercise_3_10_separate`, `exercise_3_10_strict`, `exercise_3_10_upper`, `exercise_3_10_film1`, `bd_unb_consumer`, `bdAdd`, `bdUnb` |
| A&H Ex 3.10, p. 166 | Film 1 `max(4, 2 × 3) = 6`; film 2 "`max(2, 2 × 1) = 4`"; total 8; bundle `2 × 5 = 10` | `exercise_3_10_film1`, `exercise_3_10_hint_film2` (typo: value is 2), `exercise_3_10` |
| p. 160 | Mixed bundling dominates pure bundling (weakly) | `footnote_3_60` |
| p. 160 | Mixed bundling dominates unbundled sales | `claim_3_5_2_b` |
| p. 160 | Schmalensee: no gain from bundling with a competitively produced good under independent valuations | `claim_3_5_2_c`, `bd_sch_consumer`, `bdSchMargin`, `bdThr` |
| fn 64, p. 160 | Bundle at `pB` replicated by own good at `pB − c` | `footnote_3_64`, `footnote_3_64_same`, `footnote_3_64_counterexample` |
| fn 64, p. 160 | Does not extend to correlated valuations; negative correlation ⇒ mixed bundling may strictly gain (Schmalensee) | `footnote_3_64_correlated` (example) |
| p. 160 | McAfee–McMillan–Whinston (1987): monopolist strictly prefers mixed bundling under general conditions, even with independent reservation prices | OPEN: cited result; its "very general conditions" are not stated in the text |
| fn 65, p. 160 | Chae 1987 | verbal |

## §3.5.3 The insurance market (pp. 160-162)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 160 | Model: income `I`, accident probability `θ`, loss `L`; vNM `U`; contract `(p, s)`; expected utility; profit `p − θs` | `InsUtility`, `insCARA`, `insEU`, `insProfit`, `ins_EU_full` |
| (3.16), p. 161 | Individual rationality | `InsIR`, `eq_3_16` |
| p. 161 | Full information: profit maximisation subject to (3.16) implies `s = L` | `claim_3_5_3_a` |
| p. 161 | Borch's rule: `U'(I − p − L + s)/U'(I − p) = 1/1` ⇔ `s = L` | `claim_3_5_3_b`, `ins_dU_strictAnti` |
| fn 66, p. 161 | States of nature as different goods (Debreu) | verbal |
| p. 161 | Rothschild–Stiglitz–Wilson: two types `θ₁ < θ₂`, contracts `{p₁, s₁}`, `{p₂, s₂}` | `InsFeasible`, `insMenuProfit` |
| fn 67, p. 161 | Monopoly case in Stiglitz 1977; RS and Wilson competitive | verbal |
| p. 161 | MRS `(∂u/∂s)/(−∂u/∂p)` | `insMRS`, `claim_3_5_3_c` |
| (3.17), p. 161 | `∂/∂θ [(∂u/∂s)/(−∂u/∂p)] > 0` | `eq_3_17`, `ins_denom_pos` |
| p. 161 | Higher accident probability ⇒ more eager to buy insurance | `claim_3_5_3_d` |
| p. 161 | (3.17) implies `s₂ ≥ s₁` at any discriminating menu | `claim_3_5_3_e` |
| p. 161 | Analogy with quality discrimination | verbal |
| fn 68, p. 161 | Maskin–Riley includes insurance; the eager type benefits iff the other type is served | `footnote_3_68`, `ins_optimal_dichotomy` (Maskin–Riley framework: verbal) |
| p. 161 | Conclusion 3: `s₂ = L`, `s₁ < L` (Stiglitz 1977) | `InsOptimal`, `claim_3_5_3_f`, `claim_3_5_3_i` (`s₂ = L`, `s₁ ≤ L`, minimal rent; `ins_improve_low_over`, `ins_improve_high`), `claim_3_5_3_j` (`s₁ < L`; `ins_improve_pool`, `ins_improve_pool_dir`, `ins_eventually_pos`); existence `ins_optimal_exists`, `ins_bounded` |
| p. 161 | Reducing services to low risks is relatively less costly to them than to high risks | verbal; precise content `claim_3_5_3_d` |
| fn 69, p. 161 | Under full information the low type pays a lower premium for `s = L` | `footnote_3_69` |
| Fig. 3.8a, p. 162 | Isoprofit slope `−(1 − θ)/θ`; low-risk indifference curves steeper; tangency on the 45° line | `figure_3_8`, `figure_3_8_isoprofit` |
| p. 162 | Full information: full insurance at the level where IR binds (point `A_i`) | `claim_3_5_3_a` |
| p. 162 | High risks would like the low risks' full-insurance policy | `claim_3_5_3_g` |
| Fig. 3.8b, p. 162 | Screening regions `R₁`, `R₂` | graphical; region `R₂` is the IC pair, `claim_3_5_3_e` |
| p. 162 | Gains from trade require positive insurance (move from `E` toward the diagonal) | `claim_3_5_3_h`, `ins_tangent` |
| Fig. 3.8c, p. 162 | `lam` small: low risks do not buy, high risks fully insured at zero net surplus | `figure_3_8_c`, `figure_3_8_c_threshold`, `ins_exclusion_bound`, `ins_low_profit_bound`; instance `figure_3_8_cd_instance` |
| Fig. 3.8d, p. 162 | `lam` large: low risks buy suboptimal insurance at zero surplus; high risks get the minimum rent | `figure_3_8_d`, `figure_3_8_d_threshold`, `claim_3_5_3_k` (zero surplus), `claim_3_5_3_i` (minimum rent); instance `figure_3_8_cd_instance` |
| p. 162 | In both cases high risks fully insured, low risks underinsured | `claim_3_5_3_i`, `claim_3_5_3_j` |
| p. 162 | "When the proportion of low-risk consumers is smaller, ... (figure 3.8d)" | misprint for "larger" (caption): `figure_3_8_cd_instance` |
| p. 162 | Derivation by "simple geometrical considerations (see Stiglitz 1977)" | verbal; the precise results are the rows above |

## Review Exercises

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 463-466, tags | Review Exercises with first tag [3]: 10-14 [3], 15-16 [3, 4], 17-18 [3, 7] (checked on the page images; Exercise 19 is [4, 7, 8]) | verbal |
| p. 463, Review Exercise 10 | Model: `q₁ = 1 − p₁`, `q₂ = 1/2 − p₂` (minus sign under the scan's binding line), zero costs | `rxDem`, `rxLin`, `rx10Uniform`, `rx10Dem` |
| p. 463, Review Exercise 10 (i) | Uniform monopoly price `3/8` (profit `9/32`), unique, both regions served | `review_exercise_10_i`, `rx10Uniform_le` |
| p. 463, Review Exercise 10 (ii) | Third-degree prices `1/2`, `1/4` (profit `5/16`) | `review_exercise_10_ii` (uses `IsDiscriminatoryOptimum`, `multimarketProfit`) |
| p. 463, Review Exercise 10 (iii) | Discrimination decreases welfare (`15/32 < 31/64`); output unchanged | `review_exercise_10_iii`, `rxWelfare` |
| p. 463, Review Exercise 10 (iii) | "Is this a general result?" No: when uniform pricing closes a market, discrimination raises welfare | `review_exercise_10_iii_not_general` |
| p. 463, Review Exercise 10 (iv) | Forward integration replicates discrimination; he integrates into market 2 (more elastic, lower price); integration into market 1 earns at most the uniform profit | `review_exercise_10_iv`, `rxIntProfit`, `rx_int_high_le`, `rx_int_low_eq` |
| p. 463, Review Exercise 11 | Model: basic good (monopoly, zero cost), competitive complement at `c`; two types; assumptions | `RxEx11`, `rxEx11Example`, `rxSurplus`, `rxNet`, `rxRev`, `RxBR`, `rx11Profit` |
| p. 463, Review Exercise 11 | "Indicate first-, second-, third-degree discrimination" | verbal ((ii) first degree, (iv) third degree, (v) second degree; stated in the docstrings) |
| p. 463, Review Exercise 11 (i) | Efficient consumptions: type 1 basic only, type 2 basic + complement | `review_exercise_11_i` |
| p. 463, Review Exercise 11 (ii) | Known types: prices `v₁` and `w₂ − c` (full extraction) | `review_exercise_11_ii` |
| p. 463, Review Exercise 11 (iii) | Single price `v₁` is the monopoly price and gives the efficient allocation | `review_exercise_11_iii` |
| pp. 463-464, Review Exercise 11 (iv) | Signal: student price `v₁`, nonstudent price `w₂ − c`; inefficient | `review_exercise_11_iv` (inefficiency for `β < 1`), `review_exercise_11_iv_beta_one` |
| p. 464, Review Exercise 11 (v) | Tie-in: basic alone at `v₁`, bundle at `v₁ + (w₂ − v₂)`; profit rises | `review_exercise_11_v`, `rxTieNet`, `rxTieRev`, `rx11TieProfit` |
| p. 464, Review Exercise 11 | Ordover-Sykes-Willig reference | verbal |
| p. 464, Review Exercise 12 (i) | No explicit discrimination ⇒ incentive to integrate into a final-goods market | `review_exercise_12_i`, `review_exercise_12_i_strict` |
| p. 464, Review Exercise 12 (ii) | Integration into the market with the most elastic demand | `review_exercise_12_ii`, `rxElast` (linear demands) |
| p. 464, Review Exercise 12 (iii) | Competitors in the integrated market squeezed out | `review_exercise_12_iii` (price-cost squeeze); the "why" is verbal |
| p. 464, Review Exercise 13 (i) | Disneyland packages more profitable than a per-ride fee | `review_exercise_13_i`, `review_exercise_13_i_single`, `rxRideU` (diagrams: verbal) |
| p. 464, Review Exercise 13 (ii) | Polaroid / electrofax: fixed charge plus per-use charge, compare with Disneyland | verbal |
| p. 464, Review Exercise 14 (i) | Fringe at `p₀ < a`: linear optimum `min(a/2, p₀)`; two-part optimum `p = 0`, fee `S(0) − S(p₀)` | `review_exercise_14_i`, `rx14Lin_max`, `rx14S`, `rx14Lin`, `rx14TP` |
| p. 464, Review Exercise 14 (ii) | Third-degree vs uniform linear pricing; would uniform pricing increase welfare; compare with Robinson-Schmalensee | `review_exercise_14_ii`, `review_exercise_14_ii_uniform_lowers`, `review_exercise_14_ii_output`, `review_exercise_14_ii_welfare`, `rx14W` |
| p. 464, Review Exercise 14 (iii) | Second degree: linear monopoly price vs two-part marginal price | `review_exercise_14_iii`, `review_exercise_14_iii_both`, `rx14TP2`, `rx14TP_le_zero_above`, `rx14TP_nonneg`, `rx14TP_part`, `rx14TP_not_part`, `rx14_part_mono` |
| p. 464, Review Exercise 15 | Motives for tie-ins; empirical distinction | verbal (metering content: `review_exercise_16_iii`) |
| p. 464, Review Exercise 16 (i) | Define "tie-in sale" | verbal (definition) |
| p. 464, Review Exercise 16 (ii) | Why Chicken Delight's arrangement | verbal |
| pp. 464-465, Review Exercise 16 (iii) | Tied prices vs prices franchisees would otherwise pay | `review_exercise_16_iii`, `rx16Profit` |
| p. 465, Review Exercise 16 (iv) | Tie-in rather than franchise fee | verbal |
| p. 465, Review Exercise 16 (v) | Tie-in rather than profit share | verbal |
| p. 465, Review Exercise 16 "(iv)" (= (vi)) | Several tied inputs rather than one | verbal (printed "(iv)"; see corrections) |
| p. 465, Review Exercise 16 | Siegal v. Chicken Delight | verbal |
| p. 465, Review Exercise 17 (i) | Uniform pricing: generalized cost between `c + t` and `c + 3t/2` | `review_exercise_17_i`, `rxHotD`, `rx_clamp_le` |
| p. 465, Review Exercise 17 (ii) | Type of discrimination | verbal (third degree by location; perfect discrimination per location for a monopolist) |
| p. 465, Review Exercise 17 (ii) | Location-based Bertrand: generalized cost between `c + t/2` and `c + t` | `review_exercise_17_ii`, `review_exercise_17_ii_bounds`, `rx_loc_ne`, `rxLocU₁`, `rxLocU₂`, `RxLocNE` |
| p. 465, Review Exercise 17 (ii) | Comparison with monopoly (Ch. 3) | `review_exercise_17_ii_monopoly` (uses `IsSpatialPrice`, `spatialProfit`) |
| p. 465, Review Exercise 18 | Models for Bresnahan's findings: larger price-cost margins for larger (higher-quality) cars | `review_exercise_18`, `rxVD₁`, `rxVD₂` (vertical differentiation, Ch. 7 model built here) |
| p. 465, Review Exercise 18 | Larger vehicles farther apart in quality space | verbal (profits rise with the quality gap: `review_exercise_18`) |

## References (pp. 166-168)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 166-168 | References | listed only |
