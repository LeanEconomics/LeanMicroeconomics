# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 2, "Product Selection, Quality, and
Advertising", pp. 95-131 (with the Review Exercises whose first tag is `[2]`: Exercises 7, 8 and
9, pp. 462-463). Printed pages; Lean names relative to `TIO.ProductSelection`. Covered: vertical
and horizontal differentiation, the characteristics and CES approaches (§2.1); Spence's quality
distortion, Swan's durability theorem, the Dorfman-Steiner condition, under- and overprovision of
quality, too few and too many products (§2.2); moral hazard with informed consumers, the lemons
problem and Wilson's used-car market, the informational externality of §2.3.3 (§2.3); goodwill and
introductory offers, price and expenditure signalling, quality premia, and the KMRW reputation
model in two and `T` periods (§2.6); every in-text exercise (2.1-2.9) and the Answers and Hints.
All pages were read from the scan images; p. 132 (end of the references) is not in the source
copy. Items marked **listed only** are verbal, graphical or bibliographic; **OPEN** items are
stated with what is missing; departures are in [corrections](corrections.md).

## 2.1 The notion of product space (pp. 95-100)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 95; chapter introduction | Overview | listed only |
| §2.1, p. 96 | Product space, vertical versus horizontal differentiation | listed only |
| §2.1.1, p. 96 | Taste `θ` with distribution `F`, utility `θs − p` | `tasteCDF`, `vertDemand` |
| p. 96 | Reinterpretation `U = s − (1/θ)p` | `claim_2_1_1_a` |
| fn 1, p. 97 | `θ = 1/u'(I)`: wealthier consumers have higher `θ` | `footnote_2_1` |
| p. 97 | `D(p) = N[1 − F(p/s)]` | `claim_2_1_1_b` |
| p. 97 | Two qualities: choice sets | `BuysHigh`, `BuysLow`, `demandHigh`, `demandLow` |
| p. 97 | Chain of inequalities when `s₂/p₂ ≥ s₁/p₁` | `claim_2_1_1_c` |
| p. 97 | Dominated low quality: `D₂ = N[1 − F(p₂/s₂)]`, `D₁ = 0` | `claim_2_1_1_d` |
| p. 97 | Nondominated case, `θ̃ = (p₂ − p₁)/(s₂ − s₁)`: `D₂ = N[1 − F(θ̃)]`, `D₁ = N[F(θ̃) − F(p₁/s₁)]` | `claim_2_1_1_e` |
| §2.1.2, p. 97-98 | Linear city: utilities, choices, demands | `cityU₁`, `cityU₂`, `BuysShop₁`, `BuysShop₂`, `cityD₁`, `cityD₂`, `xTilde` |
| p. 98 | Indifferent consumer `x̃ = (p₂ − p₁ + t)/2t` | `claim_2_1_2_a` |
| p. 98 | `D₁ = Nx̃`, `D₂ = N(1 − x̃)` | `claim_2_1_2_b` |
| p. 98 | `p₂ − p₁ ≥ t`: shop 2 has no demand | `claim_2_1_2_c` |
| p. 98 | Shop 1's demand `N` or `N(s̄ − p₁)/t` | `claim_2_1_2_d` |
| p. 98 | Indifferent consumer does not buy iff `p₁ + p₂ + t > 2s̄` | `claim_2_1_2_e` |
| p. 98 | Local monopolies | `claim_2_1_2_f` |
| Figure 2.2a-c, p. 98 | Demand regimes | listed only (graphical; content in `claim_2_1_2_b`-`claim_2_1_2_f`) |
| Figure 2.2d, p. 99 | Kink of the residual demand: slopes `1/t` and `1/2t` | `figure_2_2d` |
| fn 2, p. 99 | Marketing literature | listed only (bibliographic) |
| §2.1.3, p. 99 | Three foods: one unit each of foods 1 and 2 equals three of food 3 | `claim_2_1_3_a` |
| fn 3, p. 99 | Rosen on indivisibilities | listed only |
| §2.1.4, p. 99 | CES subutility; quasi-concavity requires `ρ ≤ 1` | `cesIndex`, `claim_2_1_4_a` (correction 2) |
| p. 100; fns 4-5 | Discussion of the approaches; references | listed only |

## 2.2 Product selection (pp. 100-106)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.2.1, p. 100 | `W(q, s)`, `Πᵐ(q, s)` | `planWelfare`, `monoProfit` |
| (2.1), p. 100 | `P = C_q` | `eq_2_1` |
| (2.2), p. 100 | `∫₀^q P_s = C_s` | `eq_2_2`, `hasDerivAt_grossSurplus_quality` |
| (2.3), p. 101 | `P + qP_q = C_q` | `eq_2_3` |
| (2.4), p. 101 | `qP_s = C_s` | `eq_2_4` |
| p. 101 | Spence: undersupply when average exceeds marginal valuation, and conversely | `claim_2_2_1_a`, `claim_2_2_1_b`, `concave_max_gt_of_deriv_pos`, `concave_max_lt_of_deriv_neg`, `claim_2_2_1_a_instance` (correction 1) |
| p. 101 | Services that are perfect substitutes for price reductions: no bias | `claim_2_2_1_c` |
| §2.2.1.1, p. 102 | Swan: `W` and `Πᵐ` depend on `q̃ = qs` and `c(s)/s` | `claim_2_2_1_1_a`, `claim_2_2_1_1_c` |
| p. 102 | Planner and monopolist minimise `c(s)/s` | `claim_2_2_1_1_b`, `claim_2_2_1_1_d`, `swan_invariance` |
| fn 6, p. 102 | `sU'(qs) = p` | `footnote_2_6` |
| fn 7, p. 102 | References on durability | listed only |
| p. 103 | Advertising: conditions in quantities and in prices | `adProfit`, `claim_2_2_1_1_e`, `claim_2_2_1_1_f` |
| p. 103 | Dorfman-Steiner `s/pq = ε_s/ε_p` | `elastP`, `elastS`, `claim_2_2_1_1_g`, `dorfman_steiner` |
| fn 8, p. 103 | Butters: `(1 − 1/N)^s ≤ e^{-s/N}` and the limit | `footnote_2_8_a`, `footnote_2_8_b` |
| fn 9, p. 103 | Dynamic advertising references | listed only |
| Exercise 2.1, p. 103 | Constant advertising/sales ratio `β/α` | `exercise_2_1` |
| p. 103-104 | Underprovision in the vertical model | `claim_2_2_1_1_h`, `avg_lt_of_strictMonoOn`, `lt_avg_of_strictAntiOn` |
| Exercise 2.2 (i), p. 104 | Average `1 − q/2` exceeds marginal `1 − q` | `exercise_2_2_i` |
| Exercise 2.2 (ii), p. 104 | Monopoly `(1/3, 2/3c)`, planner `(2/3, 2/3c)`: same quality | `ex22Profit`, `ex22Welfare`, `ex22Welfare_eq`, `exercise_2_2_ii_monopoly`, `exercise_2_2_ii_planner`, `concaveOn_quadratic` |
| p. 104 | Overprovision with utility `θ + (α − θ)s − p` | `claim_2_2_1_1_i` |
| §2.2.2.1, p. 104 | `W > Πᵐ` | `claim_2_2_2_1_a` (correction 3) |
| p. 104 | Never too many single products | `claim_2_2_2_1_b` |
| p. 104 | Possibly too few (triangle `CDE`) | `claim_2_2_2_1_c` |
| Remark 1, p. 105 | Too few products even at the monopoly price | listed only (content: `claim_2_2_2_1_a`, `claim_2_2_2_1_c`) |
| Remark 2, p. 105 | Perfect discrimination appropriates the whole surplus | `claim_2_2_2_1_d` |
| Remark 3, p. 105 | Schumpeter, chapter 10 | listed only |
| Remark 4, p. 105 | Constant elasticity: appropriable fraction rises with the elasticity | `claim_2_2_2_1_e` (imports `TIO.Monopoly.exercise_1_1_iii_profit`) |
| §2.2.2.2, p. 105 | Multiproduct monopoly and overprovision of diversity | listed only (instance: Exercise 2.3) |
| Exercise 2.3, p. 105 | Monopolist sets up two shops | `oneSiteDemand`, `twoSiteDemand`, `oneSiteDemand_le`, `oneSiteDemand_cover`, `twoSiteDemand_cover`, `exercise_2_3_monopoly` (correction 4) |
| Exercise 2.3, p. 105 | Planner sets up one | `oneSiteWelfare`, `twoSiteWelfare`, `exercise_2_3_planner` |
| Exercise 2.3, p. 105 | "Explain" | listed only (business stealing from the firm's own site) |
| p. 105 | Third effect under monopolistic competition | listed only (chapter 7) |
| §2.2.3, pp. 105-106 | Product selection and discrimination | listed only (chapter 3) |

## 2.3 Quality and information (pp. 106-114)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.3, p. 106 | Search, experience and credence goods; warranties | listed only |
| fn 10, p. 107 | Wolinsky | listed only |
| §2.3.1.1, p. 107 | Model and equilibrium without informed consumers | `qualCost`, `qualValue`, `mhProfit`, `MHEquilibrium` |
| p. 107 | No equilibrium selling high quality | `claim_2_3_1_1_a` |
| p. 107 | `c₀ = 0`: `s = 0`, `p = 0` | `claim_2_3_1_1_b` |
| p. 107 | `c₀ > 0`: the market disappears | `claim_2_3_1_1_c` |
| p. 107 | Informed fraction `α`: continuation equilibria | `highProfit`, `lowProfit`, `IsContEq`, `contProfit`, `InfEquilibrium`, `contProfit_le` |
| p. 107 | Uninformed cannot all stay out | `claim_2_3_1_1_d` |
| p. 108 | High quality iff `αp ≥ c₁ − (1 − α)c₀` | `claim_2_3_1_1_e` |
| p. 108 | Equilibrium `p = θ`, high quality | `claim_2_3_1_1_f` |
| fns 11-13, p. 108 | Equivalent condition; `p > c₁`; producer realises all gains | `footnote_2_11`, `footnote_2_12`, `footnote_2_13` |
| fn 14, p. 108 | Government intervention by contract | listed only |
| p. 108 | More likely the higher `α` | `claim_2_3_1_1_g` |
| Exercise 2.4, p. 108 | Partial purchase by the uninformed, randomised quality | `exercise_2_4`, `exercise_2_4_mono` (correction 5) |
| §2.3.1.2, pp. 108-109 | Robinson and Friday | `robinsonValue`, `avgOffered` (MWG `condMean`) |
| p. 109 | Trade is Pareto optimal | `claim_2_3_1_2_a` |
| p. 109 | `sᵃ(p) = p/2θ₁` | `claim_2_3_1_2_b`, `acceptSet_robinson` |
| p. 109 | `sᵃ(p) ≤ s_max/2` | `claim_2_3_1_2_c` |
| p. 109 | Friday buys iff `θ₂ ≥ 2θ₁` | `claim_2_3_1_2_d` |
| fn 16, p. 109 | `p ≥ θ₁s_max` | `footnote_2_16` |
| p. 109 | Market breakdown if `θ₂ < 2θ₁` | `claim_2_3_1_2_e` |
| fns 15, 17-21, pp. 109-110; insurance | Akerlof, income effects, references | listed only |
| Exercise 2.5 (i), p. 110 | Efficient volume and mix | `IsAssignment`, `pairGain`, `tradeSurplus`, `IsEfficientAssignment`, `exercise_2_5_i_exists`, `tradeSurplus_update`, `exists_free_car`, `exercise_2_5_i_volume`, `exercise_2_5_i_count`, `exercise_2_5_i_mix` (correction 6) |
| Exercise 2.5 (ii), p. 110 | Supply, demand, `dsᵃ/dp > 0`; demand may slope upward | `carCDF`, `carAvg`, `carCut`, `carSupply`, `carAvgQ`, `carDemand`, `IsCarEq`, `exercise_2_5_ii_deriv`, `unifCDF`, `rampDensity`, `carCDF_ramp`, `carMoment_ramp`, `exercise_2_5_ii_upward` |
| Exercise 2.5 (iii), p. 110 | Uniform case: equilibrium and suboptimal trade | `carCDF_one`, `carAvg_one`, `exercise_2_5_iii` |
| Exercise 2.5 (iv), p. 110 | Multiple equilibria; higher price Pareto dominates | `twoEqCDF`, `twoEqCDF_mono`, `exercise_2_5_iv_multiple`, `exercise_2_5_iv`, `exercise_2_5_iv_counterexample` (correction 7) |
| Exercise 2.5 (iv), p. 110 | Compare with the first welfare theorem | listed only |
| Exercise 2.5 (v), p. 110 | A minimum quality standard can improve welfare | `tradeGains`, `exercise_2_5_v` |
| §2.3.2, pp. 110-113; fns 22-25 | Repeat purchases (overview of §2.6) | listed only (models in §2.6) |
| p. 112 | Finite horizon: the bad equilibrium unravels | `claim_2_6_2_1_h` |
| §2.3.3, p. 113; fns 26-27 | Policy; the Coase theorem | listed only |
| §2.3.3.1, p. 113 | Imperfect information: informed consumers exert a positive externality; subsidising information can raise welfare | `claim_2_3_3_1_a` |
| pp. 113-114; fns 28-29 | Transaction costs, product liability | listed only |
| §2.3.3.2, p. 114; fns 30-31 | Creation of information | listed only |
| §2.3.3.3, p. 114; fns 32-34 | Consumers' misperceptions (Spence, Shapiro) | listed only (fn 32's unbounded bets is a verbal remark on a cited model) |

## 2.4-2.5 Advertising; concluding remarks (p. 115)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.4, p. 115; fns 35-36 | Hard and soft information; Dorfman-Steiner reinterpreted | listed only (models: `claim_2_2_1_1_g`, `footnote_2_8_a`, §2.6.1.2) |
| §2.5, p. 115 | Concluding remarks | listed only |

## 2.6 Supplementary section: repeat purchases (pp. 116-126)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.6, p. 116; fns 37-38 | Introduction, references, commitment | listed only |
| §2.6.1.1, p. 116 | Period-1 demand `1 − F(p₁/x)` | `claim_2_6_1_1_a` |
| p. 116 | Profit `x(p̃₁ − c̃)[1 − F(p̃₁)]` | `claim_2_6_1_1_b` |
| p. 117 | `p₁ ≥ xpᵐ(c)` | `claim_2_6_1_1_c` (imports `TIO.Monopoly.claim_1_1_1_1_g`) |
| Figure 2.3, p. 117 | Demand with goodwill | `gwDemand2` |
| p. 117; fn 39 | Myopic period 2: `p₂ = p̃₁` | `claim_2_6_1_1_d`, `footnote_2_39`, `gw_profit_nonneg` |
| p. 117 | New customers dominated | `claim_2_6_1_1_e` (correction 8) |
| p. 117 | `p₂ = p₁/x`, no introductory offer | `claim_2_6_1_1_f` |
| fn 40, p. 117 | Expected-match adjustment | listed only |
| p. 118 | Nonmyopic consumers: marginal consumer myopic | `claim_2_6_1_1_g` |
| p. 118 | No catering to part of the goodwill | `claim_2_6_1_1_h` |
| Exercise 2.6, p. 118 | Prices decrease with `δ` | `gwCost`, `exercise_2_6_reduction`, `gwCost_strictAnti`, `gwCost_tendsto`, `exercise_2_6`, `gwExpInstance` (correction 9) |
| Exercise 2.6, p. 118 | Intuition | listed only (in the docstring of `exercise_2_6`) |
| §2.6.1.2, pp. 118-119; fn 41 | Model of signalling an existing quality | `RevAccept`, `highPayoff`, `lowPayoff`, `IsRevealingEq`, `highPayoff_self`, `isRevealingEq_of` |
| p. 119 | No revealing equilibrium if `δ(θ − c₁) < c₁ − c₀` | `claim_2_6_1_2_a` |
| p. 119 | Pooling: highest price `xθ` | `claim_2_6_1_2_e` |
| fn 42, p. 119 | No equilibrium with sales (Bayes' rule) | `footnote_2_42` (correction 10) |
| p. 120 | Revealing equilibrium at `p₁ = c₀` | `claim_2_6_1_2_b` |
| p. 120 | Below marginal cost, introductory offer | `claim_2_6_1_2_c` |
| p. 120 | `c₁ < c₀`: always exists | `claim_2_6_1_2_d` |
| fns 43-45, p. 120 | Lemons analogy, dominated strategies, intuitive criterion | listed only |
| Remark, p. 120 | Wasteful expenditures and introductory prices are substitutes | `remark_2_6_1_2` |
| p. 120 | Profitable low quality: the price is uninformative | `claim_2_6_1_2_f` (correction 11) |
| fns 46-47, p. 121; Bagwell | Discussion | listed only |
| Exercise 2.7 (i), p. 121 | Full information under `S₁` and `S₂` | `twoTypeProfit`, `highOnlyProfit`, `v2All`, `v2High`, `twoTypeProfit_le`, `highOnlyProfit_le`, `exercise_2_7_i_S1`, `exercise_2_7_i_S2` (correction 12) |
| Exercise 2.7 (ii), p. 121 | Revealing equilibria: high price under `S₁`, low under `S₂` | `period1`, `period2`, `devPayoff`, `BuyConsistent`, `IsTwoTypeSepEq`, `exercise_2_7_ii_S1`, `exercise_2_7_ii_S2` |
| §2.6.2.1, p. 122 | Klein-Leffler-Shapiro: model and value | `kpBuys`, `kpReward`, `kpNext`, `kpState`, `kpPayoff`, `kpValue`, `kp_bellman`, `kpPrescribed` |
| pp. 122-123 | Equilibrium under no-milking and no-rebuilding | `claim_2_6_2_1_a` |
| p. 122 | `(p₁ − c₁)/(1 − δ)`, reputation rent `(p₁ − c₁)/r` | `claim_2_6_2_1_b` |
| p. 122 | No milking: `p₁ − c₁ ≥ r(c₁ − c₀)` | `claim_2_6_2_1_c` |
| p. 123 | No rebuilding: `p₁ − c₁ ≤ rc₁` | `claim_2_6_2_1_d` |
| p. 122 | Premium price | `claim_2_6_2_1_e` (correction 13) |
| p. 123 | Premium increases with `r` | `claim_2_6_2_1_f` |
| p. 123 | Bootstrap equilibrium | `claim_2_6_2_1_g` |
| p. 123 | Finite horizon: lowest quality every period | `fhValue`, `FHRational`, `claim_2_6_2_1_h` (correction 14) |
| p. 123 | Survival probability: `δ = (1 − y)/(1 + r)` | `claim_2_6_2_1_i` |
| p. 123; fns 48-50 | Free entry and introductory losses; references; Adam Smith | listed only |
| §2.6.2.2, p. 124; fns 51-53 | KMRW two-period model | `repPosterior`, `repGain`, `IsRepEq`, `repPrice`, `repAlpha`, `repPosterior_mem` |
| p. 125 | `c₁ − c₀ > δ(θ − c₀)`: low quality dominant | `claim_2_6_2_2_a` |
| p. 125 | `c₁ − c₀ < δ(θx₁ − c₀)`: pooling on high | `claim_2_6_2_2_b` |
| p. 125; fn 54 | Middle region: randomisation; borderline cases | `claim_2_6_2_2_c` (correction 15) |
| p. 125 | Lower cost saving, higher first-period price | `repAlphaClamp`, `claim_2_6_2_2_d` |
| Exercise 2.8, p. 125 | `α = x₁[δ(θ − c₀) − (c₁ − c₀)]/((1 − x₁)(c₁ − c₀ + δc₀))` | `claim_2_6_2_2_c` |
| Exercise 2.8, p. 125 | `lim_{x₁→0} α = 0` | `exercise_2_8_limit` |
| Exercise 2.8, p. 125 | Interpret | listed only (in the docstring of `exercise_2_8_limit`) |
| pp. 125-126 | Comparison with the full-information outcome; `T`-period discussion | listed only (model: Exercise 2.9) |
| Exercise 2.9, p. 126 | `K ≤ 1`: revelation in the first period | `kmrwLow`, `kmrwHigh`, `kmrwCont`, `KMRWEq`, `kmrwK`, `exercise_2_9_K`, `exercise_2_9_reveal`, `exercise_2_9_reveal_exists` |
| Exercise 2.9, p. 126 | `K > 1`: pooling iff `x_t ≥ 1/K^{T−t}` | `kmrwV`, `kmrwα`, `kmrwV_cut`, `kmrwV_mono`, `exercise_2_9_pool` (correction 16) |
| Exercise 2.9, p. 126 | Interpret; `x̄_t → 0` | `exercise_2_9_long`; interpretation listed only |

## Answers and Hints (pp. 126-129) and references

| Source | Claim | Lean |
| --- | --- | --- |
| Answers 2.1-2.9, pp. 126-129 | Worked solutions | proved with the exercises above; the Answers' displays appear in `exercise_2_2_ii_monopoly`, `exercise_2_3_monopoly`, `exercise_2_4`, `exercise_2_5_iii`, `exercise_2_5_v`, `exercise_2_6_reduction`, `exercise_2_7_ii_S1`, `claim_2_6_2_2_c`, `exercise_2_9_pool` |
| fn 55, p. 126 | (2.3)-(2.4) specialise the general formulas | listed only |
| pp. 129-131 | References | listed only |
| p. 132 | End of the references (not in the source copy) | OPEN (page not in source copy) |

## Review Exercises (pp. 462-463)

| Source | Claim | Lean |
| --- | --- | --- |
| Review Exercise 7 (i), p. 462 | Railroad: private incentive too small | `review_exercise_7_i` |
| Review Exercise 7 (ii), p. 462 | Alternative mode run by the railway company: incentive can be too large | `review_exercise_7_ii` |
| Review Exercise 7 (ii), p. 462 | Alternative mode run by another company | listed only (business stealing, chapter 7) |
| Review Exercise 8, p. 462 | Model; period 2 | `re8Expect`, `re8Posterior`, `re8Period2`, `re8Pay`, `review_exercise_8_period2` |
| Review Exercise 8 (i), p. 462 | Monopoly equilibrium path | `review_exercise_8_i` (correction 17) |
| Review Exercise 8 (i), p. 462 | Welfare `(v − c)(1 + δ) + x(1 + δ) + (1 − x)(1 − c')` | `re8MonoWelfare`, `review_exercise_8_i_welfare` |
| Review Exercise 8 (ii), p. 462 | Hint: Bertrand in period 2 | `re8Share`, `re8Profit2`, `IsRe8NE`, `re8_profit_nonneg`, `re8_profit_le_zero`, `review_exercise_8_ii_bertrand`, `review_exercise_8_ii_separated` |
| Review Exercise 8 (ii), p. 462 | Both firms cannot supply high quality for sure | `review_exercise_8_ii`, `review_exercise_8_ii_instance` |
| Review Exercise 8 (ii), p. 462 | `c'/2 > δ(1 − x)`: low quality in period 1 | `re8Cont`, `re8DuoPay`, `review_exercise_8_ii_low` |
| Review Exercise 8 (ii), pp. 462-463 | Welfare lower in duopoly iff `xδ < 1 − c'` | `re8DuoWelfare`, `review_exercise_8_ii_welfare`, `review_exercise_8_instance` |
| Review Exercise 9 (i), p. 463 | Differentiated goods | `re9Demand`, `review_exercise_9_i` (correction 18) |
| Review Exercise 9 (ii), p. 463 | Monopoly prices; Lerner index versus inverse elasticity | `re9Profit`, `re9Joint`, `review_exercise_9_ii` |
| Review Exercise 9 (ii), p. 463 | "Comment" | listed only (in the docstring) |
| Review Exercise 9 (iii), p. 463 | Strategic complements iff `d > 0` | `re9BR`, `review_exercise_9_iii` |
| Review Exercise 9 (iv), p. 463 | Nash prices `a/(2b − d)`, compared with (ii) | `review_exercise_9_iv` |
