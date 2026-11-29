# Source map

Jean Tirole, *The Theory of Industrial Organization*, "The Theory of the Firm" (chapter [0]),
pp. 15-60 (main text, Supplementary Section and Answers and Hints; pp. 56-60 are references),
and Review Exercises 1 [0] and 2 [0, 4] (p. 461). Printed pages; Lean names relative to
`TIO.TheoryOfTheFirm`. The chapter is largely discursive: every model and precise claim is
formalized, and verbal passages are listed as **verbal**. Items marked **OPEN** are results Tirole
only cites (or sketches) and that are not formalized here, with what is missing. MWG names refer
to the dependencies `MWGPrincipalAgent` (MWG Chapter 14, namespace `MWG.PrincipalAgent`) and
`MWGMechanismDesign` (MWG Chapter 23, namespace `MWG.MechanismDesign`). Departures are in
[corrections](corrections.md).

## Introduction (pp. 15-17)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 15-17, fn 1-4 | What a firm is and how firms behave; horizontal and vertical integration; plan of the chapter; economies of scale and scope (fn 4) | verbal; fn 4 made precise in §1.2 (`ACStrictAnti`, `StrictSubadditiveM`) |

## §1.1 The firm as a loophole for the exercise of monopoly power (pp. 17-18)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 17 "Price Discrimination" | Integration to prevent arbitrage or to circumvent equal-treatment laws | verbal |
| p. 17 "Intermediate Price Controls" | Legal price below the shadow price creates appropriable rents, collected through internal transactions | `claim_1_1_a` |
| p. 17 | A sales tax is avoided at the intermediate stage by integration; a value-added tax is neutral | `salesTax`, `valueAddedTax`, `claim_1_1_b` |
| p. 17, fn 5-6 | Rate-of-return regulation and transfer prices; internal transactions unobserved | verbal |
| p. 17-18 Remark, fn 7-8 | Horizontal mergers to eliminate dissipation of monopoly profit | verbal (Ch. 5-6) |

## §1.2 The firm as a static synergy (pp. 18-21)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 18, fn 9-12, Figure 1 | Product-specific economies, massed reserves, U-form | verbal |
| p. 19 | Cost function `C(q) = F + ∫₀^q C'` for `q > 0`, `C(0) = 0` | `costOf` (corrections 3) |
| p. 19 | Strictly decreasing average cost; strict subadditivity | `ACStrictAnti`, `StrictSubadditive`; printed definition `PrintedStrictSubadditive`, `printed_subadditivity_impossible` (corrections 1) |
| p. 19, fn 15 | Decreasing marginal cost implies decreasing average cost | `footnote_15` |
| p. 19, fn 16 | Decreasing average cost implies subadditivity | `footnote_16` |
| p. 19, Figure 2a | `C = F + cq`: AC decreasing, MC constant; the first converse is false | `figure_2a`, `claim_1_2_a` |
| p. 19 | The second converse is false (Baumol et al., Prop. 2A1) | `tofVarCost`, `claim_1_2_b` (own counterexample, corrections 2) |
| p. 19, Figure 2b | `C = F + aq²`: U-shaped AC, minimum at MES where MC = AC | `figure_2b` |
| p. 19, Figure 2c, fn 13-14 | Flat-bottomed average cost; rare factors | verbal |
| p. 19-20 Remark | Natural monopoly for a planner (subadditivity) and in an unregulated industry, `Π(1) > 0 > Π(2)` | `NaturalMonopoly`, `claim_1_2_c` |
| fn 17, p. 20 | Natural duopoly `Π(2) > 0 > Π(3)` | `NaturalDuopoly`, `footnote_17` |
| p. 20 | Regulator with incomplete information | verbal |
| p. 20 | Multiproduct subadditivity; single-product case as homogeneous goods | `StrictSubadditiveM`, `claim_1_2_d` (corrections 1) |
| p. 20 | Economies of scope, stand-alone costs | `claim_1_2_e` |
| p. 20, fn 18 | Is the technological view a theory of the firm; conglomerates | verbal |
| p. 21 | A firm can set up independent divisions, so it has no diseconomies of this kind | `divisionCosts`, `firmCost`, `divisionCosts_nonneg`, `claim_1_2_f` |
| p. 21 | Williamson's puzzle of selective intervention | verbal (element of answer in §1.4) |

## §1.3 The firm as a long-run relationship (pp. 21-29)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 21-22, fn 19-22 | Idiosyncratic investment, asset specificity, switching costs | verbal |
| p. 22 | Two periods, unit trade, value `v`, cost `c`, surpluses `v - p`, `p - c` | `claim_1_3_a` (setting) |
| p. 22, fn 23 | Values may include outside opportunities | verbal |
| p. 22 | Under symmetric information bargaining is efficient (Coase) | `claim_1_3_a` |
| p. 22, fn 24 | Values and costs as private information | verbal |
| p. 22, (1) | Supplier's take-it-or-leave-it offer; first-order condition (1) | `tiolProfit`, `eq_1` |
| fn 25, p. 22 | Local second-order condition iff increasing hazard rate | `hazard_hasDerivAt`, `footnote_25` (corrected), `footnote_25_counterexample`, `fn25F`, `fn25f`, `fn25F_hasDerivAt`, `fn25f_hasDerivAt` (corrections 4) |
| p. 23 | `p > c`; the volume of trade is suboptimal | `claim_1_3_b` |
| fn 26, p. 23 | With `v̲ > c` the volume of trade may or may not be efficient | `uniformSurvival`, `footnote_26_efficient`, `footnote_26_inefficient` (corrections 5) |
| p. 23 | (1) is monopoly pricing for `D(p) = 1 - F(p)` | `tiolProfit` (definition) |
| fn 27, p. 23 | Dynamic bargaining as intertemporal price discrimination | verbal |
| p. 23 Remark, fn 28 | Myerson-Satterthwaite: no efficient bargaining with two-sided private information and overlapping supports | `msSupplierProfit`, `msBuyerProfit`, `MSIncentive`, `MSParticipation`, `MSEfficient`, `msY`, `msT`, `ms_linU_seller`, `ms_linU_buyer`, `ms_seller_integral`, `ms_buyer_integral`, `ms_bridge`, `ms_bridge_eff`, `footnote_28` (alias `myerson_satterthwaite`; bridge to MWG's `proposition_23_E_1_general`), `footnote_28_densities` (MWG's `TypeDensity`), instance `footnote_28_instance`; "some probability that `v < c`" alone is not enough: `footnote_28_needs_gains` (corrections 17) |
| fn 28, sketch | `V̇(v) = G(v)`, `Ċ(c) = -[1 - F(c)]`, `V(v̲) ≥ 0`, `C(c̄) ≥ 0`, hence `V(v) ≥ ∫_{v̲}^{v} G`, `C(c) ≥ ∫_c^{c̄} (1 - F)` | `msQB`, `msQS`, `footnote_28_envelope` (with the interim trade probabilities; MWG's `proposition_23_D_2`); the final integration by parts (`∫ V f + ∫ C g > W`) is replaced by MWG's comparison argument (corrections 17) |
| p. 23 "Contracting" | Giving the price decision to the informed buyer (`c` known) is efficient | `claim_1_3_c` |
| p. 23 | Symmetric case: supplier sets the price when `v` is known | `claim_1_3_c` (by symmetry: `claim_1_3_o` gives the supplier's pricing) |
| p. 24 | Fixed-price contract "the buyer determines the quantity; the price is `c`" | `claim_1_3_c` |
| p. 24 | Rigid norm efficient iff ex ante certain gains; generally superior then | `claim_1_3_d`, `claim_1_3_e` |
| fn 29, p. 24 | Expected-externality mechanism: truthful announcements, efficient | `agvA`, `agvB`, `agvBuyer`, `agvSeller`, `footnote_29_buyer`, `footnote_29_seller`, `footnote_29_efficient` (corrections 14); "violates ex post nonnegative surplus", extensions: verbal |
| p. 24 | Power to the informed party; publisher-printer example | verbal (formal content in `claim_1_3_c`) |
| p. 24, fn 30 | Too little trade lowers investment incentives | verbal |
| pp. 24-25, fn 31 | Numerical hold-up example (Nash bargaining) | `nashPrice`, `claim_1_3_f` |
| p. 25 | Nash price `p(I) = [c(I) + v]/2`, supplier profit `v/2 - c(I)/2 - I` | `claim_1_3_g` |
| p. 25 | Private optimum `-c'(I) = 2`, social `-c'(I) = 1` | `holdUp_foc`, `claim_1_3_h`, instance `holdUpExample` |
| p. 25, fn 32 | The privately optimal investment is suboptimal | `claim_1_3_i`, instance `holdUpExample` |
| p. 25 | Opportunism, power plants near coal mines, employees' skills | verbal |
| p. 25 | Outside opportunities: price, intertemporal payoff | `outsidePrice`, `claim_1_3_j` |
| p. 25 | First-order condition `-[c'(I) + λc'(λI)] = 2`; `λ = 1` gives `p = v` and the social optimum; `λ = 0` the case without outside opportunities | `claim_1_3_k` |
| p. 25 | Outside opportunities raise the incentive to invest | `claim_1_3_l` |
| p. 25 | Investment increases with `λ` if curvature is not too high | `claim_1_3_m` (corrections 6), `claim_1_3_m_instance` |
| p. 26 "Contracting" | Observable but not verifiable investments; penalties for breach | verbal |
| p. 26 | A price fixed "no matter what" eliminates the dependence of `p` on `I` | `claim_1_3_n` |
| p. 26 | Random `v`, `c`, common knowledge ex post: the supplier choosing the price is efficient | `claim_1_3_o` |
| fn 33, p. 26 | The supplier's program equals the social program | `footnote_33` |
| p. 26, fn 34 | "The party investing should have the authority"; two-sided cases | verbal (fn 34 refers to fn 29) |
| Exercise 1(i), p. 26 | Efficient investment | `ex1Value`, `exercise_1_i` |
| Exercise 1(ii), p. 26 | Nash bargaining: investment suboptimal, externality | `ex1NashPayoff`, `exercise_1_ii` |
| Exercise 1(iii), pp. 26-27 | Buyer's right to buy at `p`; supplier's right to sell at `p` | `ex1OptionPayoff`, `exercise_1_iii`, `exercise_1_iii_sell` (corrections 7) |
| Exercise 1(iv), p. 27 | Supplier chooses the price ex post | `exercise_1_iv` |
| p. 27 Remark, fn 35-38 | Auditing; integration and auditing | verbal |
| p. 27, fn 39-41 | Limitations of long-run relationships | verbal |
| p. 28, fn 42-45 | Repeated franchise bidding | verbal |
| pp. 28-29, fn 46 | Empirical investigations (Joskow) | verbal |

## §1.4 The firm as an incomplete contract (pp. 29-34)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 29, fn 47-49 | Transaction costs; complete contract (fn 48) | verbal |
| pp. 29-30, fn 50-53 | External and internal arbitration | verbal |
| p. 30, fn 54 | Authority: decision `d ∈ D`, payoffs `Bᵢ(d)`, Nash renegotiation from `d₁*` | `claim_1_4_a` |
| p. 31 | Party 1 benefits from having authority | `claim_1_4_b` |
| p. 31, fn 55 | Supplier control, buyer control, integration, nonintegration; examples | verbal |
| pp. 31-32 Example | Social optimum `x* = v - c`, `W* = (v - c)²/2` | `ghmSurplus`, `claim_1_4_c` |
| p. 32 | Unconstrained bargaining `x^B = x*/2`, `W^B = 3W*/4` | `ghmBargainPayoff`, `claim_1_4_d` |
| p. 32 | Supplier control equivalent to bargaining | `ghmSCExPost`, `ghmBargainExPost`, `claim_1_4_e` |
| pp. 32-33 | Buyer control `x^BC = v - c/2 > x*`, `W^BC = ½(v - c/2)(v - 3c/2)`; overinvestment | `ghmBCPayoff`, `claim_1_4_f` |
| p. 33 | Either allocation of authority may be optimal (`c = 0`; `v = c > 0`) | `claim_1_4_g` |
| pp. 33-34 | Scope of authority; empirical investigations; reputation; dual sourcing; fn 56-59 | verbal |

## §2 The profit-maximization hypothesis (pp. 34-51)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 34-35, fn 60-63 | Separation of ownership and control | verbal |
| p. 35, fn 64 | Risk-neutral and risk-averse objectives | `claim_2_1_a` (setting) |
| p. 36 | Optimal risk sharing: `u'(wᵢ) = 1/λ`, full insurance | `claim_2_1_a` |
| p. 36 | The same for a continuous distribution | `footnote_103` (MWG Prop. 14.B.1) |
| p. 36 | Residual claimancy for a risk-neutral agent | `claim_3_b` |
| p. 36 Example 1 | Two profits, two efforts, `u(w - Φ)`, `U₀ = u(w₀)` | `Ex1IC`, `Ex1PC` |
| p. 37 | Observable effort: full insurance, profits for low and high effort | `claim_2_1_b` |
| p. 37, (2) | High effort optimal iff `(x - y)(Π₂ - Π₁) > Φ` | `eq_2` |
| p. 37, (3), fn 65 | Incentive constraint; it implies `w₂ > w₁` | `Ex1IC`, `footnote_65` |
| p. 37, (4) | Participation constraint | `Ex1PC` |
| p. 37, (3')-(4') | Both constraints bind | false for general concave `u`: `ex1u`, `ex1u_of_nonneg`, `ex1u_of_nonpos`, `ex1u_le`, `ex1u_sub_ge`, `ex1u_strictMono`, `ex1u_concave`, `ex1u_hasDerivAt`, `ex1u_book_hypotheses`, `ex1u_key`, `ex1u_cost_bound`, `claim_2_1_d_false` ((4) slack), `claim_2_1_d_false_ic` ((3) slack); corrected: `claim_2_1_d` (CARA, both bind), instance `claim_2_1_d_instance`; `claim_2_1_d_ic` ((3) binds for strictly concave `u`), instance `claim_2_1_d_ic_instance` (corrections 8) |
| p. 37, fn 66, Figure 3 | Expected wage bill exceeds `w₀ + Φ` | `footnote_66` (corrections 9) |
| p. 37 | The full-information wage still induces low effort | `claim_2_1_c` |
| pp. 37-38 | Shareholders may prefer low effort although (2) holds | `cara`, `cara_sub`, `cara_strictMono`, `cara_neg`, `caraInv`, `cara_caraInv`, `caraInv_cara`, `ex1_cara_bound`, `claim_2_1_e` |
| p. 38 summary | Incentives destroy insurance; slacking may be tolerated | `footnote_66`, `claim_2_1_e` |
| p. 38, fn 67 | Observability vs verifiability; principal would claim `Π₁` | `claim_2_1_f` (remark in docstring) |
| pp. 38-39, fn 68-70 | Many agents: fixed wage bill, no incentive to misrepresent | `claim_2_1_f` |
| p. 39 Remark | Reputation for fair rewards | verbal |
| p. 39, fn 71 | Limited punishment `wᵢ ≥ w₀` | `claim_2_1_g` |
| p. 39, fn 72-73 | Participation not binding: managerial rent; `w₁ = w₀`, `w₂` from (3') | `claim_2_1_g`, `claim_2_1_h` (CARA; corrections 10) |
| pp. 39-40 Example 2, (5), fn 74 | Continuous effort, `u(w - Re²/2)`, `Π = e + ε` | `ex2EU`, `ex2Profit`, `ex2Phi`, `ex2EU_eq_phi`, `ex2_integrable` (corrections 11) |
| p. 40 | Observable effort: `w̄ = w₀ + Re²/2`, `e* = 1/R` (if `w₀ ≤ 1/2R`) | `claim_2_1_i` |
| p. 40, fn 75 | Linear schemes: `e = b/R`, expected utility, `Πᵉ = b(1 - b)/R - a`; `b = 1` gives `e*` | `claim_2_1_j` |
| p. 40, (6) | The participation constraint binds; `b` maximizes the left side of (6) | `ex2_deriv_antitone`, `ex2_shift`, `ex2_lower`, `eq_6`, instance `ex2_instance_eq6` |
| p. 40, (7) | First-order condition (7) | `eq_7` |
| p. 40 | Risk-neutral manager: `b = 1` | `claim_2_1_k` |
| p. 40 | Strictly risk-averse manager: `0 < b < 1` | `claim_2_1_l` |
| pp. 40-41 Remark, fn 76 | Stock options | verbal |
| p. 41, fn 77 | Yardstick competition idea | verbal |
| p. 41 | Yardstick contract in Example 1: both working is an equilibrium | `claim_2_2_a` |
| fn 78, p. 41 | Both not working is also an equilibrium | `footnote_78` |
| Exercise 2(i), pp. 41-42 | Full information: `w = w̄`, `e = e*`, cost `w̄ + Eβ - e*` | `ex2s_pointwise`, `exercise_2_i` |
| Exercise 2(ii), p. 42 | Optimal contract under asymmetric information, cost `w̄ + β̄ - e*` | `Ex2sBestResponse`, `ex2s_four`, `exercise_2_ii` (corrections 12) |
| Exercise 2(iii), p. 42 | Two managers: optimal yardstick contract; dual sourcing iff `w̄ ≤ β̄ - Eβ` | `exercise_2_iii` |
| Exercise 2, "Interpret" | Interpretation | verbal |
| p. 42 Remark | Imperfect correlation; wage depends only on own performance iff performances independent (Baiman-Demski, Holmström) | finite model (own performance `i`, other's performance `j` with effort-independent distribution): "if" `claim_2_2_remark_if`; "only if" for two own-performance levels `claim_2_2_remark_informative`, `claim_2_2_remark_only_if`; false with three levels: `sigCex`, `claim_2_2_remark_counterexample` (corrections 18) |
| p. 42 Remark, fn 79 | Yardstick competition vs authority; applications and limits | verbal |
| pp. 42-43 "Takeovers", fn 80-82 | Discipline through takeovers | verbal |
| p. 43 | Grossman-Hart free-rider problem | `claim_2_2_b` |
| p. 43 | Dilution | `claim_2_2_c` |
| p. 43 | Large shareholder; incentive too small | `claim_2_2_d` |
| pp. 43-44 | Poison pills, greenmail, perverse effects | verbal |
| p. 44, fn 83-85 | Career concerns, outside offers (Fama, Holmström) | verbal |
| p. 45 "Supervision", fn 86 | Team free riding with equal shares | `claim_2_2_e` |
| p. 45 Remark | Holmström: the budget constraint must be broken | `claim_2_2_f` |
| fn 87, p. 45 | Employees would collude to expand production | `footnote_87` |
| pp. 45-46, fn 88, Figure 4 | Hierarchies, collusion | verbal |
| pp. 46-47, fn 89-93 | Product-market competition (Hart, Scharfstein) | verbal |
| pp. 47-48, fn 94-95, Figure 5 | The M-form firm | verbal |
| pp. 48-50, fn 96-98 | §2.3 Doubts about the neoclassical methodology | verbal |
| p. 50, fn 99 | §2.4: profit function `Π = P(q)q - c(e, ε)q - w` | `claim_2_4_a` (setting) |
| p. 50 | `w(c)` depends only on `c` (sufficient statistic) | `eq_13`, `eq_14` (the statistic result of §3) |
| p. 50 | Risk-averse manager: `e ≠ e*` (X-inefficiency) | `claim_2_4_b` (Example 2) |
| p. 50 | Separability: observational equivalence with monopoly pricing | `claim_2_4_a` |
| pp. 50-51, fn 100 | Separability is not the rule | verbal |

## §3 Supplementary section: the principal-agent relationship (pp. 51-55)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 51, fn 101 | Model: effort `e ∈ [e̲, ē]`, `Π(e, ε)`, `w(Π)`, `U(w, e)` | MWG `HAModel` (parametrized distribution, p. 53) |
| p. 52, (8)-(9), fn 102 | Participation and incentive constraints; the shareholders' problem | MWG `HAModel.ObsFeasible`, `HAModel.IC`, `HAModel.IsHAOptimal` |
| p. 52, fn 103 | Full information: full insurance | `footnote_103` (MWG Prop. 14.B.1) |
| p. 52 | At most the full-information profit with fewer observables | `claim_3_a` |
| p. 52 | Risk-neutral manager: participation binds; selling the firm | `claim_3_b` (MWG Prop. 14.B.2) |
| p. 53 | Infinitely risk-averse manager with a fixed support: lowest effort, constant wage | `LexPrefers`, `claim_3_c` |
| fn 104, p. 53 | Moving support: penalties implement any effort | `footnote_104` (lexicographic manager; corrections 15); expected-utility version and Mirrlees (1974): verbal |
| p. 53 | Separable utility, parametrized distribution, FOSD | MWG `HAModel.Standing`, `HAModel.FOSD` (corrections 13) |
| p. 53, (10) | The manager's first-order condition | `eq_10` |
| p. 53, (11) | Participation | MWG `HAModel.ObsFeasible` |
| p. 53, (12) | First-order approach: `1/u'(w) = λ + η f_e/f` (a.e.) | `laIntegrand`, `eq_12` |
| p. 53 | `λ, η` strictly positive | `claim_3_e` |
| p. 53 | Second-order conditions "left to the reader" | `claim_3_d` (in `w(Π)`); in `e`: not a precise statement, listed only |
| p. 54, (3'), (12') | Two efforts | `eq_12'` (MWG Lemma 14.B.1) |
| p. 54 | Wage increasing iff likelihood ratio decreasing | `claim_3_f` (MWG, p. 485) |
| p. 54 | Validity of the first-order approach under MLRP and CDFC (Mirrlees, Grossman-Hart, Rogerson) | finitely many profit levels: `rog_cheb`, `rogerson_foa` (alias `claim_3_i`: `η > 0`, monotone wage, the manager's first-order condition is sufficient, the scheme solves the true program), instance `rogerson_instance` (`rogP`, `rogDP`, `rogW`); existence of the multipliers at a relaxed optimum not re-proved (MWG's `foa_necessary`); continuous profits **OPEN** (corrections 19) |
| fn 105, p. 54 | Integration by parts; concavity of the manager's objective | `footnote_105` |
| p. 54 | Convexity of the distribution function as decreasing returns | verbal |
| p. 54, (12''), (13), (14) | Extra signal; same wage iff (13); (13) iff factorization (14) | `eq_13`, `eq_14` |
| p. 54 | Optimal scheme uses `s` iff informative (Holmström, Shavell) | finite version: `sigEU`, `sigCost`, `SigFeasible`, `SigUninformative`; "if" (any effort set) `holmstrom_shavell_if`, `holmstrom_shavell_if_optimal`, instance `holmstrom_shavell_if_instance`; "only if" (two efforts) `sigBump`, `sig_sum_bump`, `sig_eventually_gt`, `sig_hasDerivAt`, `holmstrom_shavell_only_if`, `holmstrom_shavell_only_if_optimal`, instance `holmstrom_shavell_instance` (`sigInf`, `sig_negexp_hasDerivAt`) (corrections 20) |
| pp. 54-55 | A `$1` profit increase need not raise the wage by between `$0` and `$1` (Grossman-Hart 1983) | three profit levels, separable utility: `ghProb`, `ghProfit`, `ghEU`, `GHFeasible`, `ghValue`, `ghW`, `ghStep`, `ghStep_adm`, `ghStep_pts`, `gh_EU_bridge`, `gh_EW_bridge`, `ghStep_ghW`, `gh_costMin` (bridge to MWG's `exA_optimal`), `claim_3_h` (optimal contract with slope `< 0`) (corrections 21) |
| p. 55 | "One can prove only that the reward function must be increasing at some level and has slope `< 1` at some level" (Grossman-Hart's Proposition) | **OPEN** (cited): needs Grossman-Hart's general existence/characterization of the optimal contract with the effort chosen by the shareholders |
| p. 55 | With two profit levels `0 < (w₂ - w₁)/(Π₂ - Π₁) < 1` | `claim_3_g` (corrections 13) |

## Answers and Hints (pp. 55-56)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 55, Exercise 1 | Answers (i)-(iv) | `exercise_1_i`, `exercise_1_ii`, `exercise_1_iii`, `exercise_1_iii_sell`, `exercise_1_iv` |
| pp. 55-56, Exercise 2 | Answers (i)-(iii) | `exercise_2_i`, `exercise_2_ii`, `exercise_2_iii` |

## Review exercises (p. 461)

| Source | Claim | Lean |
| --- | --- | --- |
| Review Exercise 1(i) [0] | Define relationship-specific investment | verbal (the degree of specificity `λ` of §1.3: `claim_1_3_j`-`claim_1_3_m`) |
| Review Exercise 1(ii) [0] | Underinvestment without an ex ante price | `review_exercise_1_ii` (corrections 16) |
| Review Exercise 1(iii) [0] | Both parties invest | `review_exercise_1_iii` |
| Review Exercise 1(iv) [0] | Alternative rationales; empirical evidence | verbal |
| Review Exercise 2(i) [0, 4] | Integrated profit | `review_exercise_2_i` |
| Review Exercise 2(ii) [0, 4] | Linear tariff | `review_exercise_2_ii` |
| Review Exercise 2(iii) [0, 4] | Two-part tariff | `review_exercise_2_iii` |
| Review Exercise 2(iv) [0, 4] | Investment under a linear tariff | `review_exercise_2_iv` (with `review_exercise_2_ii` at `a = 2`) |
| Review Exercise 2(v) [0, 4] | Investment under a two-part tariff; more profit under a linear tariff; explain | `review_exercise_2_v` (with `review_exercise_2_iii`); explanation verbal |
