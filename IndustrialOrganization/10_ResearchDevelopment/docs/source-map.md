# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 10, "Research and Development and
the Adoption of New Technologies", pp. 389-422, with the chapter's Answers and Hints
(pp. 415-418). No Review Exercise has `[10]` as its first tag (Exercise 34, tagged `[8, 10]`,
belongs to Chapter 8). Printed pages; Lean names relative to `TIO.ResearchDevelopment`.
Covered: the chapter introduction; the value of innovation to a social planner, a monopolist, a
competitive firm and a monopoly threatened by entry, Arrow's replacement effect and the
efficiency effect, equation (10.1), and Exercises 10.1-10.4 (§10.1); memoryless patent races
with exponential hazards, expected discounted values as integrals, Reinganum's result,
Exercise 10.5 with equations (10.4)-(10.5), choice of technology and Exercise 10.6, experience
in races (§10.2), and the verbal §10.3-§10.4; preemption and diffusion of an innovation,
Figure 10.1, quick imitation and delayed joint adoption, and Exercises 10.7-10.8 (§10.5);
network externalities, excess inertia and momentum, the bandwagon model, equations
(10.2)-(10.3), Figure 10.2, and Katz-Shapiro fulfilled-expectations Cournot competition
(§10.6-§10.7); patent licensing, royalties and fixed fees, Exercises 10.9-10.10, ex ante
licensing and research joint ventures (§10.8). Page images were read for every page of the
chapter (p. 422, the end of the references, is not in the source copy and carries no
mathematics). Items marked verbal are listed only (verbal, graphical, bibliographic or cited);
OPEN items state what is missing; departures and book errors are in
[corrections](corrections.md).

## Chapter introduction (pp. 389-390)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 389 | Two parts (§§10.1-10.4 incentives; §§10.5-10.6 adoption); Solow (1957) residual; three stages of research; product vs process innovation | verbal |
| p. 389, fn 1 | Residual partly due to other factors (Denison 1962); technical progress major component | verbal (citation) |
| p. 390 | Schumpeter's two arguments; patents as compensation; dilemma of the patent system; roadmap of §§10.1-10.8 | verbal |
| p. 390, fn 2 | Schumpeter vague on monopoly power vs bigness; reasons large firms do more R&D | verbal |
| p. 390, fn 3 | Follows Dasgupta-Stiglitz 1980, Guesnerie-Tirole 1985 | verbal (citation) |
| p. 390, fn 4 | Limited patent life / obsolescence "treated similarly": PV `(1 − e^{−rT})v/r`, comparisons unchanged | `footnote_10_4` |

## §10.1 Incentives as a function of market structure (pp. 390-394)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 390-391 | Arrow (1962) thought experiment; pure incentive; cost of innovation deferred | verbal |
| p. 391, model | Process innovation `c̄ → c̲`, demand `D`, rate `r`, flows discounted by `∫₀^∞ e^{−rt}` | `viSocialFlow`, `vi_pvTail_zero` (Ch 8 `pvTail`) |
| p. 391, §10.1.1 | Planner prices at marginal cost; `vˢ = ∫_{c̲}^{c̄} D` | `claim_10_1_a` |
| p. 391, §10.1.1 | `Vˢ = ∫₀^∞ e^{−rt}vˢ dt = (1/r)∫_{c̲}^{c̄} D` | `claim_10_1_b` |
| p. 391, §10.1.2, model | Monopoly price function `pᵐ(c)` (bridge to Ch 1 `IsMonopolyPrice`) | `IsMonoPriceFn`, `vi_isMonopolyPrice_iff`, `vi_lin_isMonoPriceFn` |
| p. 391, §10.1.2 | Envelope theorem `dΠᵐ/dc = −D(pᵐ(c))` | `claim_10_1_c` (chain rule + FOC), `claim_10_1_c_danskin`, `vi_foc` |
| p. 391, §10.1.2 | `Vᵐ = (1/r)[Πᵐ(c̲) − Πᵐ(c̄)] = (1/r)∫ D(pᵐ(c)) dc` | `claim_10_1_d` |
| p. 391, §10.1.2 | `pᵐ(c) > c` ⇒ `Vᵐ < Vˢ` (underproduction; same as Ch 2) | `claim_10_1_e`, `claim_10_1_e_weak`, `vi_pm_gt_cost`; Ch 2 comparison verbal |
| p. 391, §10.1.3, model | Bertrand at `c̄`; innovator's price `min(c̄, pᵐ(c̲))`; drastic iff `pᵐ(c̲) ≤ c̄` | `viCompPrice`, `viCompProfit`, `viValueComp`, `IsDrastic` |
| p. 391, fn 5 | Innovator charges `c̄ − ε`; strict concavity ⇒ wants to be as close as possible to unconstrained optimum | `footnote_10_5` (with Ch 5 `exercise_5_1_answer_c`) |
| p. 392 | Nondrastic: `Πᶜ = (c̄ − c̲)D(c̄)`, `Vᶜ = (1/r)(c̄ − c̲)D(c̄)` | `claim_10_1_f` (with Ch 5 `exercise_5_1_answer_b`) |
| p. 392 | Nondrastic: `c̄ < pᵐ(c̲) ≤ pᵐ(c)` ⇒ `Vᵐ < Vᶜ` | `claim_10_1_g`, `vi_demand_pm_antitone`, `vi_danskin` |
| p. 392 | `D(c̄) < D(c)` for `c < c̄` ⇒ `Vᶜ < Vˢ` | `claim_10_1_h`, `vi_rect_lt_integral` |
| p. 392, Exercise 10.1 | Drastic: `Vᵐ < Vᶜ < Vˢ` | `exercise_10_1`, `vi_drastic_comp_lt_social` |
| p. 392 | "In both cases" `Vᵐ < Vᶜ < Vˢ`; replacement effect | `claim_10_1_i`, `claim_10_1_i_linear`; interpretation verbal |
| p. 392, Exercise 10.2 | Definitions of `Wᵐ`, `Wᶜ` (V plus change in consumer surplus) | `viWelfareMono`, `viWelfareComp` |
| p. 392, Exercise 10.2(i) | `Wᵐ > Vᵐ` and `Wᶜ ≥ Vᶜ` | `exercise_10_2_i`, `vi_pm_strictMono` |
| p. 392, Exercise 10.2(ii) | Drastic: `Wᵐ > Wᶜ`; nondrastic with linear demand | `exercise_10_2_ii`, `exercise_10_2_ii_linear` |
| p. 392, Exercise 10.3 | Cournot, `n` firms, linear demand: value of drastic innovation, how it changes with `n` | `exercise_10_3`, `viCournotValue`, `vi_cour_br`, `vi_cour_zero` |
| p. 392, Exercise 10.4 | Nordhaus: optimal patent length `T*`, dependence on `b` and `K` | `exercise_10_4`, `exercise_10_4_innovator`, `exercise_10_4_model`, `exercise_10_4_welfare`, `exercise_10_4_statics`, `nord_zeta_spec`, `nord_zeta_mono` |
| p. 392-393, §10.1.4, model | Incumbent at `c̄`, entrant with infinite cost; sole acquirer gives `Vᵐ` / `Vᶜ`, "suggests `Vᶜ > Vᵐ`" | `claim_10_1_i` (the comparison); verbal |
| p. 393 | No acquisitional monopoly (auction by third firm / patent race) | verbal |
| p. 393 | `Vᶜ = Πᵈ(c̲,c̄)/r`, `Vᵐ = [Πᵐ(c̲) − Πᵈ(c̄,c̲)]/r` | `claim_10_1_j`, `viEntrantValue`, `viIncumbentValue` |
| p. 393, (10.1) | Efficiency effect `Πᵐ(c̲) ≥ Πᵈ(c̄,c̲) + Πᵈ(c̲,c̄)` (assumption) | `EfficiencyEffect`; instances `eq_10_1_bertrand`, `eq_10_1_cournot` |
| p. 393, fn 6 | Efficiency effect met in persistence of monopoly, §8.6.2 | `footnote_10_6` (bridges Ch 8 `claim_8_6_v`, `footnote_8_93`) |
| p. 393 | Drastic: `Πᵈ(c̄,c̲) = 0`, `Πᵈ(c̲,c̄) = Πᵐ(c̲)`, (10.1) with equality | `claim_10_1_k` (with Ch 5 `exercise_5_1_iv_drastic`) |
| p. 393 | (10.1) ⇒ `Vᵐ ≥ Vᶜ` (equality if drastic); monopolist bids `Πᵈ(c̲,c̄)`, keeps monopoly (Gilbert-Newbery) | `claim_10_1_l`, `gnIncPayoff`, `gnEntPayoff` |
| pp. 393-394 | Not necessarily faster in a patent race (replacement effect) | verbal (patent races: §10.2) |
| pp. 393-394 | Patent shelving: patenting a technology not superior to the monopolist's to prevent entry | `claim_10_1_m` |
| p. 394, fn 7 | SCM v. Xerox; Scherer; Tauman-Weiss; compulsory licensing; renewal fees; Pakes (option value, optimal stopping) | verbal (citations) |

## Answers and Hints (pp. 415-416)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 415, Answer 10.1 | Formulas for `Vᶜ`, `Vᵐ < Vᶜ`, `Vˢ` | `exercise_10_1` |
| p. 415, Figure 10.3 | Rectangle `Vᶜ` inside area `Vˢ` (linear demand, drastic) | `figure_10_3`, `figure_10_3_instance` |
| p. 415, Answer 10.2(i) | Monopoly lowers price ⇒ `Wᵐ > Vᵐ`; nondrastic `Wᶜ = Vᶜ` | `exercise_10_2_i`, `vi_pm_strictMono` |
| p. 415, Answer 10.2(ii) | Drastic `Wᵐ > Wᶜ` (ex post equal, ex ante higher under competition) | `exercise_10_2_ii` |
| p. 415, Answer 10.2(ii) | `dWᵐ/dc̲ = −D(pᵐ(c̲))(1 + dpᵐ/dc̲)`, `dWᶜ/dc̲ = −D(c̄)` | `answer_10_2_deriv` |
| p. 415, Answer 10.2(ii) | Linear: `pᵐ = (a + bc̲)/(2b)`, `dWᵐ/dc̲ = −(3/4)(a − bc̲)`, `dWᶜ/dc̲ = −(a − bc̄)`, boundary `−(3/2)(a − bc̄)` | `answer_10_2_linear` |
| p. 415, Answer 10.2(ii) | "This implies `Wᵐ > Wᶜ`"; `Wᵐ < Wᶜ` small, `Wᵐ > Wᶜ` bigger nondrastic | `exercise_10_2_ii_linear`, `answer_10_2_linear` (corrected inference; threshold `2A/(3b)`) |
| p. 415, Answer 10.3 | Value `(a − bc̲)²/(4b) − (a − bc̄)²/(b(n+1)²)` | `exercise_10_3` |
| p. 416, Answer 10.4 | `Δ(ζ) = ζD/(rK)`, envelope `∂V/∂ζ = ΔD/r`, `W(ζ)`, `dW/dζ`, quadratic `(3/2)bζ² + (rK − b)ζ − rK = 0`, root in `(0,1)`, `dζ/db < 0`, lower elasticity ⇒ longer patent | `exercise_10_4_innovator`, `exercise_10_4_welfare`, `exercise_10_4`, `exercise_10_4_statics` |
| p. 416, Answer 10.4 | "Draw a diagram, compare profit and consumer surplus for various elasticities" | verbal |

## §10.2 Introduction to patent races (p. 394)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 394 | R&D competition as a race for a patent; rent dissipation (Ch 1) | verbal |
| p. 394, fn 8 | Focus on strategic aspects; decision-theoretic and search-theoretic literature (Kamien-Schwartz, Grossman-Shapiro 1986a, Weitzman, Roberts-Weitzman) | verbal (citation) |

## §10.2.1 A model (pp. 394-396)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 394, model | Memoryless ("Poisson") race: discovery probability depends only on current expenditure | `prV1`, `prV2` |
| p. 394, fn 9 | Reinganum 1984 review | verbal (citation) |
| p. 394, model | Persistence of monopoly: incumbent at `c̄`, entrant, innovation to `c̲`, infinite-life patent; profits `Πᵐ(c̄)`, `Πᵐ(c̲)`, `Πᵈ(c̄,c̲)`, `Πᵈ(c̲,c̄)`; assumption (10.1) | `prV1`, `prV2`, `EfficiencyEffect` (b1) |
| p. 394, model | `h` concave increasing, `h'(0)` "very large"; hazard `h(xᵢ)dt` | hypotheses of `claim_10_2_g`, `Ex5Tech` |
| p. 394, fn 10 | Gilbert-Newbery 1984, Salant 1984, Baldwin 1987 | verbal (citation) |
| p. 394, fn 11 | "Big bang" assumption debatable | verbal |
| p. 395 | No experience ⇒ no memory; continuation game identical to the initial game ⇒ time-independent strategies | `claim_10_2_stationary` (constant intensities; departure) |
| p. 395 | Probability that nobody has discovered by `t` is `e^{−[h(x₁)+h(x₂)]t}` | `claim_10_2_a`, `pr_first_prob` |
| p. 395 | `V₁` as integral and closed form | `claim_10_2_b`, `claim_10_2_b_expected`, `pr_integral` |
| p. 395 | `V₂` as integral and closed form | `claim_10_2_c` |
| p. 395 | Nash equilibrium: `xᵢ*` maximises `Vᵢ` given `xⱼ*` | `prIsNash`, `claim_10_2_d` (bridge to Ch 5 `IsNashPair`), `claim_10_2_d_foc`, `pr_global_br` |
| p. 395 | Efficiency effect `Πᵐ(c̲) − Πᵈ(c̄,c̲) ≥ Πᵈ(c̲,c̄)` in the numerators "suggests" the monopolist spends more | `claim_10_2_e` (the comparison of gains; the suggestion itself is heuristic) |
| p. 395 | Replacement effect `∂/∂Πᵐ(c̄) (∂V₁/∂x₁) < 0` | `claim_10_2_f` |
| pp. 395-396 | Drastic case: no efficiency effect, replacement effect dominates, `x₁* < x₂*` from the FOCs (Reinganum 1983) | `claim_10_2_g`, `claim_10_2_e` (drastic equality), `claim_10_2_g_instance` |
| p. 396 | Unnumbered FOCs `∂V₁/∂x₁ = ∂V₂/∂x₂ = 0` | `pr_foc_of_max`, `pr_W_hasDerivAt`, `pr_foc_iff`, `claim_10_2_d_foc` |
| p. 396 | Drastic: tendency (probabilistic) toward "entry" | `claim_10_2_h` |
| p. 396, fn 12 | "Entry" = one monopolist replaces another | verbal |
| p. 396 | Large-scale technologies `λh(x/λ)`, `λ → ∞`: preemption dominates, `x₁* > x₂*`; nondrastic monopoly persists (Fudenberg-Tirole 1986) | `claim_10_2_i` (for `h = √·`: above an explicit threshold in `λ`, every interior equilibrium of a race with a strict efficiency effect has `x₁* > x₂*` and the incumbent wins with probability `> 1/2`), `claim_10_2_i_instance`, `prSqrtFamily`, `pr_sqrt_family_nonneg`, `pr_sqrt_family_hasDerivAt`, `pr_sqrt_family_tangent`, `pr_sqrt_family_foc₁`, `pr_sqrt_family_foc₂`; general concave `h` and existence of equilibria for every large `λ` OPEN (Fudenberg-Tirole 1986 not reproduced) |
| pp. 396-397, fn 13 | `λh(x/λ) ≃ x h'(0)` | `footnote_10_13` |
| p. 397, fn 13 | "It can be shown that this leads to very fast innovation" | `footnote_10_13_fast` (for `h = √·`: for every `M` and `λ > (2rM + 2M²)/Πᵈ(c̲,c̄)` the total hazard at any equilibrium with `x₂* > 0` exceeds `M`); general `h` OPEN |
| p. 396, Exercise 10.5, model | `n` symmetric firms, value `V`, `h' > 0`, `h'' < 0`, `h(0) = 0`, `h'(0) = ∞`, `h'(∞) = 0` | `Ex5Tech`, `ex5Profit`, `ex5_sqrt_tech` (instance) |
| p. 396, Exercise 10.5 (i) | Profit `(h(y)V − y)/(h(y) + (n−1)h(x) + r)` | `exercise_10_5_i_profit` |
| p. 396, Exercise 10.5 (i) | Reaction curve `y = R(x)`: unique global best response | `exercise_10_5_i`, `ex5IsBR`, `ex5_isBR_iff` |
| p. 396, Exercise 10.5 (i) | Reaction curve upward sloping; interpret | `exercise_10_5_i_slope` (`n ≥ 2`); interpretation verbal (`answer_10_5_more_rivals`) |
| p. 396, Exercise 10.5 (ii) | Symmetric Nash equilibrium | `eq_10_5`, `exercise_10_5_ii_exists`, `exercise_10_5_ii_unique` (stability), `exercise_10_5_ii_sqrt_stable` |
| p. 396, Exercise 10.5 (ii) | Variation of equilibrium intensity with `n` | `exercise_10_5_ii_statics` |
| p. 396, Exercise 10.5 (ii) | Socially too much R&D when `V` is the social value | `exercise_10_5_ii`, `ex5Welfare`, `ex5_welfare_eq` |

## §10.2.2 Discussion (pp. 396-399)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 396 | Two refinements: choice of technologies (risk, correlation); learning | verbal |
| p. 396, §10.2.2.1 | Market chooses excessively risky technologies (Dasgupta-Maskin 1986, Judd 1985, Klette-de Meza 1986); convexity in own discovery date; negative externality | OPEN in general (cited models); precise versions: `claim_10_2_k`, `exercise_10_6_i`, `exercise_10_6_ii` |
| p. 396, fn 14 | Risk = increasing risk / mean-preserving spreads | hypotheses `hRS`, `hD` of `exercise_10_6_i` (Rothschild-Stiglitz integral condition) |
| p. 397 | Safe U[1,2] vs risky U[0,3], payoff `v(4 − t)`: monopolist indifferent (`2.5v`); rivals choose risky; negative externality | `claim_10_2_k`, `rk_ex_SS`, `rk_ex_SR`, `rk_ex_RS`, `rk_ex_RR`, `rk_ex_mono`, `claim_10_2_k_pareto` |
| p. 397, fn 15 | Under discounting the monopolist enjoys mean-preserving spreads (`e^{−rt}` convex) | `footnote_10_15` |
| p. 397, fn 16 | Managers may be too cautious (Holmström 1983, Holmström-Ricart i Costa, Lambert) | verbal (citation) |
| p. 397, Exercise 10.6, model | Two firms, family `F(t,ρ)`, density `f`, `r = 0`, payoff `v(T − t)`, `F(T,ρ) = 1`, cost `C(ρ)`, increasing risk | `rkPayoff`, hypotheses of `exercise_10_6_i`; instance `rkSmoothF`, `rkSmoothf`, `exercise_10_6_i_instance` |
| p. 397, Exercise 10.6 (i) | Increase in `ρ₂` hurts firm 1 if `f − (T − t)f_t ≥ 0` | `exercise_10_6_i`, `rk_ibp`, `rk_G_nonneg`, `exercise_10_6_i_strict` |
| p. 397, Exercise 10.6 (i) | "(as is the case for the uniform distribution)" | true for lower endpoint 0 (`exercise_10_6_i_instance`); counterexample for lower endpoint > 0: `exercise_10_6_i_uniform_fails`, `rk_ce_payoff`, `rk_ceG_nonneg` |
| p. 397, Exercise 10.6 (ii) | From a symmetric equilibrium both gain by symmetrically reducing `ρ` slightly | `exercise_10_6_ii_local`, `exercise_10_6_ii_instance` |
| p. 397, Exercise 10.6 (ii) | Cooperative symmetric `ρ` lower than competitive; socially excessive risk | `exercise_10_6_ii`, `exercise_10_6_ii_instance`, `exercise_10_6_ii_weak_fails` |
| pp. 397-398 | Correlation: equilibrium has socially too much correlation (Bhattacharya-Mookherjee, Dasgupta-Maskin, Glazer) | OPEN: cited; the correlation model (joint distribution of discovery dates indexed by project characteristics) is not specified in the text |
| p. 398, fn 17 | Holmström 1982: too-similar technologies for yardstick competition | verbal (citation) |
| p. 398, §10.2.2.2, model | Hazard `hᵢ(ωᵢ(t))`, `dωᵢ/dt = xᵢ(t)`, cost `Cᵢ(xᵢ)` | `claim_10_2_experience` (survival `exp(−∫₀ᵗ λ)`) |
| p. 398, fn 18 | More complex technologies (environment-contingent, nonmonotonic) | verbal |
| p. 398 | ε-preemption (Fudenberg-Gilbert-Stiglitz-Tirole 1983; Harris-Vickers 1985) | OPEN: cited; the game (strategy spaces, information, payoffs of the natural-monopoly race) is only described verbally |
| p. 398, fn 19 | Memoryless race with constant value and technology: no firm drops out | `claim_10_2_stationary` (continuation game identical at every date); the no-drop-out conclusion is verbal |
| pp. 398-399 | Leapfrogging via information lags; foot race with a wall | verbal |
| p. 399 | Discrete-time race, 0/1/2 units at costs `0, c₁, c₂ > 2c₁`: monopolist accumulates one unit per period | `claim_10_2_n_monopoly_pace` |
| p. 399 | Equilibrium: tied ⇒ two units each; leader one ahead randomises 1/2, follower 0/2; lead ≥ 2 ⇒ follower drops out | OPEN: cited (Fudenberg et al. 1983). The text fixes only the per-period increments `0/1/2` and costs `0, c₁, c₂ > 2c₁` (and that intensities are observed with a one-period lag); it does not give the experience level that wins the patent, the prize (value of the patent, and of losing/tie), the discount factor, the tie-breaking rule, nor the mixing probabilities, and fn 20 says the profile holds only with "sufficient experience" (unspecified). The randomisation probabilities are pinned down by indifference conditions that depend on exactly these missing data, so the profile cannot be stated, let alone checked by one-shot deviations |
| p. 399, fn 20 | Holds with sufficient experience (Fudenberg et al. 1983; Lippman-McCardle 1987) | verbal (citation) |
| p. 399 | Multistage race: leapfrogging, competition most intense when even, leader invests more (Grossman-Shapiro 1987, Harris-Vickers 1987, Judd 1985) | OPEN: cited, verbal |
| p. 399, fn 21 | Grossman-Shapiro: licensing of intermediate results, joint venture | verbal (citation) |

## §10.3 Welfare analysis of patent protection (pp. 399-400)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 399 | Product innovation as product selection; appropriability vs business stealing; patent races typically overinvest and duplicate research | verbal; precise version of the overinvestment result: `exercise_10_5_ii` |
| p. 399, fn 22 | Lee-Wilde 1980 and Exercise 10.5 | `exercise_10_5_ii` |
| p. 399, fn 23 | Several research programmes not bad per se; overinvestment from non-internalised rivals' losses | verbal; the first-order externality: `answer_10_5_externality` |
| p. 399 | Theories rudimentary | verbal |
| p. 400 | Several technologies, managers, patent effectiveness, imitation (Arrow 1962, Nelson 1959), spillovers, subsidies (Spence 1984), creative destruction | verbal |
| p. 400, fn 24 | Spillovers raise licensees' status-quo payoff, so the threat of imitation lowers the licensor's payoff even with licensing | `footnote_10_24` (symmetric Nash bargaining; departure) |
| p. 400, fn 25 | Absorptive capacity (Cohen-Levinthal 1987) | verbal (citation) |
| p. 400, fn 26 | Successive patent races (Dasgupta-Stiglitz 1981, Futia 1980, Nelson-Winter 1982, Reinganum 1985) | verbal (citation) |
| p. 400 | Optimal patent length (Nordhaus 1969), subsidies (1981 ERTA, R&D Limited Partnership Act), patent length, scope | verbal (Nordhaus: Exercise 10.4, b1) |

## §10.4 Alternative inducements to R&D (pp. 400-401)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 400 | Patents not necessary for appropriability; Schumpeterian view; award system and contractual mechanism | verbal |
| p. 401 | Award system: advantages and difficulties (information, hold-up, transmission, research competition; Scherer 1980) | verbal |
| p. 401, fn 27 | Scherer: USSR | verbal (citation) |
| p. 401 | Procurement / contractual mechanism | verbal |
| p. 401, fn 28 | Often only one firm | verbal |
| p. 401, fn 29 | Customer may be a private firm | verbal |
| p. 401, fn 30 | Ponssard 1981 | verbal (citation) |

## Answers and Hints (pp. 416-417), Exercises 10.5 and 10.6

| Source | Claim | Lean |
| --- | --- | --- |
| p. 416, Answer 10.5 (i) | Survival `exp{−[h(y)+(n−1)h(x)]t}` and profit integral | `exercise_10_5_i_profit` |
| p. 416, (10.4) | FOC `[H(x)+r][h'(y)V − 1] − h(y) + h'(y)y = 0` | `eq_10_4` |
| p. 416, Answer 10.5 | "(The objective function is strictly concave.)" | corrected: `answer_10_5_quasiconcave`, `ex5_phi_anti`; counterexample `answer_10_5_not_concave` |
| p. 416, Answer 10.5 | `dR/dH > 0`; more or more intense rivals ⇒ firm speeds up | `ex5_root_mono`, `exercise_10_5_i_slope`, `answer_10_5_more_rivals` |
| p. 416, (10.5) | Symmetric equilibrium `x = R(x)` | `eq_10_5` |
| p. 416, Answer 10.5 (ii) | LHS of (10.5) positive at 0, negative at ∞; unique `x*(n)` under stability (Lee-Wilde p. 432) | `exercise_10_5_ii_exists`, `exercise_10_5_ii_unique`, `exercise_10_5_ii_sqrt_stable` |
| p. 416, Answer 10.5 (ii) | `h(x) > xh'(x)`, `h'(x*)V − 1 > 0`, `dx*/dn > 0` | `ex5_h_gt`, `exercise_10_5_ii_statics` |
| p. 416, Answer 10.5 (ii) | Socially optimal expenditure per firm lower than `x*` | `exercise_10_5_ii` |
| p. 416, fn 57 | Drawn from Lee and Wilde 1980 | verbal (citation) |
| p. 417, Answer 10.5 | Basic externality: second-order own loss, first-order gain to rivals | `answer_10_5_externality` |
| p. 417, Answer 10.6 (i) | `Π¹(ρ₁,ρ₂)`; derivative in `ρ₂`; integration by parts | `rkPayoff`, `rk_ibp`, `exercise_10_6_i` |
| p. 417, Answer 10.6 (ii) | `d/dρ*[Π¹(ρ*,ρ*)] = ∂Π¹/∂ρ₂ < 0` | `exercise_10_6_ii_local` |
| p. 417, Answer 10.6 (ii) | Adding the Nash and joint-maximisation inequalities gives `ρ̃ ≤ ρ*` | `exercise_10_6_ii` (needs strict (i)), `exercise_10_6_ii_weak_fails` |
| p. 417, fn 58 | Follows Klette-de Meza 1986 and Dasgupta-Maskin 1986 | verbal (citation) |

## §10.5 Strategic Adoption of New Technologies (pp. 401-402)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 401, §10.5 | Few innovations are adopted instantaneously (expected demand growth; expected fall in adoption cost or uncertainty) | verbal |
| p. 401, fn 31 | Basic oxygen furnace (Austria 1949; US shares 3.7%, 56.9%, 85%; Oster 1982); steam turbines | verbal (data) |
| p. 402, §10.5 | Diffusion paths are S-shaped (Mansfield 1968) | verbal |
| p. 402, fn 32 | "S" is the shape of the cumulative distribution of adoptions over time | verbal |
| p. 402, fn 33 | Kamien-Schwartz 1982 (faster diffusion in nonconcentrated industries); Hannan-McDowell 1984 (ATMs) | verbal (citation) |
| p. 402, §10.5 | Model: nonproprietary adoption at any date `t` at sunk cost `C(t)`, `C' < 0`, `C'' > 0`, `C(0)` large; duopoly chooses adoption dates; no information lags | `TaCost`, `taLeader`, `taPhi`, `ta_exp_cost` |
| p. 402, fn 34 | Drawn from Fudenberg-Tirole 1985, 1987; Scherer 1967, Reinganum 1981 (precommitment, Quirmbach 1986): no strategic preemption under precommitment | verbal (citation); the discrete-time commitment version is `footnote_10_36` |
| p. 402, §10.5 | Two polar cases (process innovation: preemption, long diffusion lag, rent dissipated; product innovation with immediate imitation: delayed joint adoption); speed of imitation is key | verbal (the two cases are §10.5.1 and §10.5.2 below) |

## §10.5.1 Imitation-Deterring Innovation: Preemption and Diffusion (pp. 402-403)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 402, §10.5.1 | Model: Bertrand duopoly at cost `c̄`, adoption lowers cost to `c̲`, `V = (c̄ − c̲)/r`, sole adopter earns `c̄ − c̲` per unit time (nondrastic), imitation never occurs | `claim_10_5_model` |
| p. 402, Figure 10.1 | Leader's payoff `L(t) = [V − C(t)]e^{−rt}` negative before `t^c`, zero at `t^c`, positive after, tends to 0; follower's `F(t) = 0` | `figure_10_1`, `figure_10_1_instance` |
| p. 402, §10.5.1 | The equilibrium adoption time `t^c` is given by `V = C(t^c)` | `claim_10_5_a` |
| pp. 402-403, §10.5.1 | Any proposed equilibrium date `t̄ > t^c` is vulnerable to preemption (Dasgupta-Stiglitz 1980) | `claim_10_5_b` |
| p. 403, fn 35 | The equilibrium requires mixed strategies of a special kind (Fudenberg-Tirole 1985) | OPEN: the continuous-time timing game with Fudenberg-Tirole (1985) extended mixed strategies is not formalised; only the leader/follower inequalities behind it (`claim_10_5_b`, `figure_10_1`) are proved |
| p. 403, §10.5.1 | Posner's postulates: rent totally dissipated (`C(t^c)` = discounted monopoly profit); dissipation socially wasteful (price stays `c̄`); fails if drastic | `claim_10_5_c`, `claim_10_5_c_drastic` |
| p. 403, §10.5.1 | Proprietary adoption date `t^m` maximises `[V − C(t)]e^{−rt}`; FOC `r(V − C(t^m)) = |C'(t^m)|` | `claim_10_5_d`, `ta_max_of_root`, `figure_10_1_instance` |
| p. 403, §10.5.1 | `V > C(t^m)`, hence `t^m > t^c`: adopted later when proprietary | `claim_10_5_e` |
| p. 403, §10.5.1 | No imitation is an artefact; with product differentiation the preempted firm eventually adopts; long diffusion lags more realistic | verbal |

## §10.5.2 Quick Imitation and Delayed Joint Adoption (pp. 403-404)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 403, §10.5.2 | Model: discrete time, flow `Π > 1`, constant cost `C`, `1 < C < (1 + r)/r`; leader `Π + 1`, follower `Π − 1`, both `Π`; perfect equilibria | `taDelta`, `taInd`, `taW`, `taFlow`, `taPay`, `taResp`, `taOwn`, `taFollowDate`, `TaSymSPE`, `taPreempt`, `taDelay`; payoffs `ta_pay_follow`, `ta_pay_sole`, `ta_pay_imitated`, `ta_pay_never`, `ta_pay_sym` |
| p. 403, §10.5.2 | Reaction is immediate: the other adopts at `t + 1` because `1 > Cr/(1 + r)` | `claim_10_5_f`, `ta_follow_opt` |
| p. 403, §10.5.2 | Pareto-inferior preemptive equilibrium: each adopts at date 0, payoff `((1 + r)/r)Π − C < ((1 + r)/r)Π` ("super" rent dissipation) | `claim_10_5_g`, `ta_preempt_spe` |
| p. 403, §10.5.2 | Pareto-superior delayed-adoption equilibrium: adoption never takes place, payoff `((1 + r)/r)Π`; an equilibrium because `C > 1` | `claim_10_5_h`, `ta_delay_spe`, `ta_delay_not_spe` |
| pp. 403-404, fn 36 | With commitment (or unobserved dates) adopting as early as possible is dominant; unique equilibrium outcome is preemptive | `footnote_10_36` |
| p. 403, fn 37 | US compact cars in the 1950s (White 1971) | verbal (empirical) |
| p. 404, §10.5.2 | Coordination on the Pareto-superior equilibrium expected (stronger with shorter lags) | verbal |
| p. 404, §10.5.2 | The duopoly adopts more slowly than a proprietor; a proprietary innovation is adopted immediately | `claim_10_5_i` |
| p. 404, §10.5.2 | Relationship between property rights and speed of adoption depends on the kind of rent | verbal |
| p. 404, §10.5.2 | Location models give a similar payoff structure (introduction to Exercise 10.7) | verbal; see Exercise 10.7 |
| p. 404, §10.5 | Katz-Shapiro 1984 development game: licensing and imitation, war of attrition vs preemption | verbal (citation) |

## Exercises 10.7 and 10.8 (p. 404) and their Answers (pp. 417-418)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 404, Exercise 10.7 | Industry flow profit with 0, 1, 2 adopters; independent to second order in `Δs̄` | `exercise_10_7`, `exercise_10_7_eqm`, `exercise_10_7_profits` (helpers `ta_lcg_nash_iff`, `ta_eqm_br`, `ta_lin_demand`) |
| p. 404, Exercise 10.7 | The location model fits the late-adoption paradigm | `exercise_10_7_flows`, `exercise_10_7_paradigm`, `exercise_10_7_paradigm_instance` (precise version: to first order; needs `C` above the leader's one-period gain) |
| p. 404, Exercise 10.7 | A proprietary innovation would be adopted instantaneously | `exercise_10_7_proprietary` |
| p. 417, Answer 10.7 | Cutoff location; demands `D₁ = (t + Δs̄ + p₂ − p₁)/2t`, `D₂ = (t − Δs̄ + p₁ − p₂)/2t` | `answer_10_7_demand` |
| p. 417, Answer 10.7 | Nash prices `c + t ± Δs̄/3`; profits `(t ± Δs̄/3)²/2t`; 0 or 2 adopters as in Ch 7 | `exercise_10_7_eqm`, `exercise_10_7_profits` |
| p. 417, Answer 10.7 | `Π¹ + Π² = t + (Δs̄)²/3t ≃ t` (misprint: `/9t`) | `exercise_10_7`, `answer_10_7_printed_false` |
| p. 417, Answer 10.7 | `Δs̄/3 < t` ensures firm 2 remains active | `exercise_10_7_profits` (firm 2's profit `(t − Δs̄/3)²/2t > 0`), `exercise_10_7_eqm` |
| p. 417, Answer 10.7 | Follower's incentive `((1 + r)/r)(t/2 − (t − Δs̄/3)²/2t) − C ≃ ((1 + r)/r)Δs̄/3 − C`, positive on the exercise's assumption | `answer_10_7_follow`; positivity false as stated: `answer_10_7_follow_printed_false` |
| p. 418, Answer 10.7 | With much larger quality improvements the leader drives its rival out; early preemption | verbal |
| p. 404, Exercise 10.8 (i) | Interpret the flow-profit assumptions | `exercise_10_8_i` (efficiency effect, signs of the follower gains); interpretation verbal |
| p. 404, Exercise 10.8 (ii) | The entrant is a "faster second" | `exercise_10_8_ii`, `exercise_10_8_ii_weak`, `exercise_10_8_ii_instance`, `ta_follower_pay` |
| p. 404, Exercise 10.8 (iii) | Draw the leader and follower curves | graphical (the curves are `taLeader`-type payoffs via `ta_follower_pay`) |
| p. 404, Exercise 10.8 (iv) | The incumbent preempts the entrant | false as printed: `exercise_10_8_iv_entrant_first`, `exercise_10_8_iv_printed_false` (counterexample); corrected (`Π₁ᵈ = 0`, strict efficiency effect): `exercise_10_8_iv`, `exercise_10_8_iv_instance`; decomposition `exercise_10_8_iv_gap`; payoffs `ta8L₁`, `ta8F₁`, `ta8L₂`, `ta8F₂`, `ta8_phi1_eq`, `ta8_phi2_eq`, `ta8_phi1_cont`, `ta8_phi2_cont`, `ta8_ivt` (the continuous-time equilibrium strategies of Fudenberg-Tirole are not formalised; preemption dates = first indifference dates on `[0, T₂ᶠ]`) |
| p. 404, Exercise 10.8 (v) | Alternative payoffs with adoption by the entrant first | `exercise_10_8_v`; open-ended part made precise (corrections item 64): gains from leading `ta8G₁`, `ta8G₂`, handicap `ta8Delta`, "adopts first" `Ta8First` (`ta8_first_date`, `ta8_first_of_dom`, `ta8_first_exclusive`, `ta8_entrant_gain_pos_before`, `ta8_exp_gains`); gap and handicap `exercise_10_8_v_gap`, `exercise_10_8_v_delta`; drastic (`Π₁ᵈ = 0`): entrant first iff the efficiency effect fails, incumbent first iff it holds strictly, tie if it binds `exercise_10_8_v_entrant_first_iff`; nondrastic: uniform dominance iff `exercise_10_8_v_dominance_iff`, entrant first `exercise_10_8_v_nondrastic`, `exercise_10_8_v_no_efficiency`; instances `exercise_10_8_v_cbar_instance`, `exercise_10_8_v_drastic_instance`, `exercise_10_8_v_drastic_incumbent_instance`, `exercise_10_8_v_handicap_instance`, `exercise_10_8_v_nondrastic_incumbent_instance` |
| p. 418, fn 59 | Answer 10.8 is only a sketch; Fudenberg-Tirole 1986, pp. 36-41 | verbal (citation) |
| p. 418, Answer 10.8 (i) | `Π₁ᵈ + Π₂ᵈ ≤ Π₁ᵐ` is the efficiency effect; new technology superior | `exercise_10_8_i`; superiority verbal |
| p. 418, Answer 10.8 (ii) | `rC(T₁ᶠ) + |C'(T₁ᶠ)| = Πᵈ − Π₁ᵈ`, `rC(T₂ᶠ) + |C'(T₂ᶠ)| = Πᵈ`, so `T₁ᶠ > T₂ᶠ` | `exercise_10_8_ii` (strict needs `Π₁ᵈ > 0`) |
| p. 418, Answer 10.8 (iv) | The incumbent preempts at `T₂` with `L₂(T₂) = F₂(T₂)` | `exercise_10_8_iv` (under `Π₁ᵈ = 0` and a strict efficiency effect: at the entrant's indifference date the incumbent strictly gains from leading, and its own indifference date is earlier); false in general: `exercise_10_8_iv_printed_false` |
| p. 418, Answer 10.8 (v) | New technology only lets production at `c̄`: only the entrant ever adopts | `exercise_10_8_v` |

## §10.6 Network Externalities, Standardization, and Compatibility (pp. 404-406)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 404, §10.6 | Section scope: adoption with complementarity in consumption/production; network externalities and compatibility shape diffusion | verbal |
| p. 405, §10.6 | Direct (telephone, software) and indirect (complementary products, returns to scale) network externalities; network firm-specific or industry-wide | verbal |
| p. 405, §10.6 | Demand side: coordination problems, excess inertia and excess momentum; technologies supplied competitively | verbal (made precise in §10.6.1 below) |
| p. 405, §10.6 | Supply side: mandated/committee standards (light bulbs, sockets, railroads, stereo TV/FCC) avoid excess inertia, reduce search costs (Carlton-Klamer 1983), may impose an inefficient approach and reduce diversity; firm-sponsored standards (AT&T, IBM, HBO); QWERTY | verbal |
| p. 405, §10.6 | Installed base, penetration pricing, preannouncements, compatibility decisions (adapters, committees) | verbal |
| p. 405, fn 38 | AM stereo hampered by lack of standards | verbal |
| p. 405, fn 39 | Besen-Johnson 1986: FCC's decision not to standardise teletext/videotext | verbal (citation) |
| p. 405, fn 40 | Dvorak keyboard; David 1985 | verbal (citation) |
| p. 405, fn 41 | Individual adoption vs agreement; noncooperative adoption resembles preemption, cooperative resembles war of attrition (Farrell-Saloner 1987) | verbal (citation) |
| p. 406, §10.6 | Farrell-Saloner (demand side), Katz-Shapiro (supply side); reviews Besen-Johnson 1986, Besen-Saloner 1987; multiplicity, inefficiency, coordination, product diversity, games of timing | verbal |
| p. 406, fn 42 | Adams-Brock 1982, Arthur 1985, Dybvig-Spatt 1983, Rohlfs 1974 | verbal (citation) |

## §10.6.1 The Demand Side: Users' Coordination of Expectations (pp. 406-408)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 406, §10.6.1 | Model: two users, old or new incompatible technology; `u(q)`, `v(q)`; `u(2) > u(1)`, `v(2) > v(1)`, `u(2) > v(1)`, `v(2) > u(1)` | `neCoordPay`, `NeCoordHyp`, `ne_coordHyp_instance` |
| p. 406, §10.6.1 | Simultaneous choice: exactly two pure-strategy equilibria (both stick, both adopt) | `claim_10_6_a` (Ch 5 `IsNashPair`) |
| p. 406, fn 43 | A mixed-strategy equilibrium gives both users lower expected utility than either pure one | `footnote_10_43`, `footnote_10_43_all` (all mixed equilibria), `NeMixEqm`, `ne_mixEqm_iff_isNashPair`, `ne_mix_br_iff`, `ne_mixPay_pure` |
| p. 406, §10.6.1 | Excess inertia (`v(2) > u(2)`, both stick) and excess momentum (`u(2) > v(2)`, both switch) as Pareto-dominated equilibria | `NeExcessInertia`, `NeExcessMomentum`, `claim_10_6_b_inertia`, `claim_10_6_b_momentum`, `ne_excess_instances` |
| p. 406, §10.6.1 | Inefficiency an artifact of simultaneity; in real time (Farrell-Saloner 1985) excess inertia not an issue with congruent preferences, excess momentum not an issue with quick reaction | verbal (citation); the quick-reaction statement is `footnote_10_44` |
| p. 406, fn 44 | With immediate response to the other user's switch it is weakly dominant not to initiate the switching process | `neImmSwitch`, `neImmPay`, `footnote_10_44` (case `u(2) > v(2)`); `footnote_10_44_inertia` (fails when `v(2) > u(2)`) |
| p. 406, fn 45 | With long lags coordination important; congruent firms could agree through a committee | verbal |
| p. 406-407, §10.6.1 | Bandwagon model (Farrell-Saloner 1985): types `θ` uniform on `[0, 1]`, `v_θ(2) − u_θ(1)` increasing, `v_1(1) > u_1(2)`, `v_0(2) < u_0(1)`, two dates, irreversible switching, payoffs at end of date 2 | `neSwitches`, `neBWReal`, `neBWCut`, `neBWPay`, `ne_bw_probs`, `ne_bw_pay_some`, `ne_bw_pay_none`, `NeBWHyp`, `ne_bw_instance` |
| p. 407, §10.6.1 | Three strategies (never; bandwagon; switch at date 1); the fourth (switch at date 2 even if the other has not) is dominated by switching at date 1 | `neS1`, `neS2`, `neS3`, `claim_10_6_c`; unlisted fifth strategy `claim_10_6_c_fifth` |
| p. 407, §10.6.1 | Incentive compatibility: equilibrium behaviour takes the cutoff form (low `θ`: 1, intermediate: 2, high: 3) | `claim_10_6_d` (monotone gains against cutoff profiles) |
| p. 407, §10.6.1 | Solution concept: symmetric perfect Bayesian equilibrium | `NeBWEqm`, `NeBWDate2`, `NeBWPBE` |
| p. 407, (10.2) | `u_{θ*}(1) = v_{θ*}(2)`: indifference between strategies 1 and 2 | `eq_10_2` (indifference), `eq_10_2_eqm` (necessary in any interior cutoff equilibrium) |
| p. 407, (10.3) | `v_{θ**}(2)(1 − θ*) + v_{θ**}(1)θ* = v_{θ**}(2)(1 − θ**) + u_{θ**}(2)θ**`: indifference between strategies 2 and 3 | `eq_10_3`, `eq_10_3_eqm`, `neBWG`, `ne_bw_three_two` |
| p. 407, §10.6.1 | (10.3) and `θ** > θ*` imply `u_{θ**}(2) > v_{θ**}(1)`; (10.3) implies `v_{θ**}(2) > u_{θ**}(2)` | `claim_10_6_e` |
| p. 407, §10.6.1 | Existence of the symmetric equilibrium with `0 < θ* < θ** < 1` (asserted) | `claim_10_6_f`, `ne_bw_pbe_of` (sufficiency) |
| p. 407, Fig. 10.2 | A bandwagon situation: `[0, θ*)` do not switch, `[θ*, θ**)` jump on the bandwagon at date 2, `[θ**, 1]` switch at date 1 | `figure_10_2` |
| p. 407, §10.6.1 | The equilibrium exhibits excess inertia: users just below `θ**` would like to coordinate on the new technology but neither switches | `claim_10_6_g` |
| p. 407, §10.6.1 | Analogy with asymmetric-information war of attrition (§9.9); switching first like supplying a public good; exit from a natural monopoly | verbal |
| p. 407-408, §10.6.1 | Remedies: communication (Farrell-Saloner 1985), contracts/committees, subsidies and "pump-priming" (Postrell 1986) | verbal (citation) |
| p. 408, fn 46 | Voluntary standard committees; Farrell-Saloner 1987 | verbal (citation) |
| p. 408, fn 47 | Asymmetric information limits the efficiency of contracts | verbal |
| p. 408, §10.6.1 | Public-good analogy incomplete (negative externality on old-technology users); Farrell-Saloner 1986b continuous-time model: multiple equilibria, excess inertia or momentum, preannouncements, futures contracts; welfare ambiguous | OPEN: cited model (Farrell-Saloner 1986b) not specified in the text |
| p. 408, fn 48 | Adoption may be inefficient even if all users ex ante prefer the new technology (sunk costs of old users) | verbal |

## §10.6.2 The Supply Side: Sponsorship and Strategic Behavior (pp. 408-409)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 408, §10.6.2 | Model (Katz-Shapiro 1985a): incompatible perfect substitutes, unit demands, surplus `v(qᵢ) + s̄`, generalised price `p̃ᵢ = pᵢ − v(qᵢᵉ)`, demand `q = 1 − p̃` | `ksProfit` |
| p. 408, §10.6.2 | Cournot: `p̃ = 1 − (q₁ + q₂)`, `pᵢ = v(qᵢᵉ) + 1 − q₁ − q₂`, `Πⁱ = qᵢ(1 + v(qᵢᵉ) − c − q₁ − q₂)` | `claim_10_6_h` |
| p. 408, fn 49 | Consumers do not observe outputs; firms cannot influence beliefs; no updating on out-of-equilibrium prices; Katz-Shapiro also treat observed quantities | modelling assumption built into `KsNash` (expectations fixed); observed-quantity case verbal (citation) |
| p. 409, §10.6.2 | The network valuation is equivalent to a reduction in marginal cost or an increase in demand | `ne_ks_network_as_cost` |
| p. 409, §10.6.2 | Nash equilibrium in outputs given expectations | `KsNash`, `ne_ksNash_iff_isNashPair`, `ne_ks_br_iff`, `claim_10_6_i_given`, `claim_10_6_i_interior` |
| p. 409, §10.6.2 | Fulfilled expectations `qᵢᵉ = qᵢ`: unique equilibrium under assumptions on `v` | `KsFEE`, `claim_10_6_i_incompat` (linear `v`, `0 ≤ β < 1`); general `v`: OPEN (Katz-Shapiro's assumptions not stated in the text) |
| p. 409, §10.6.2 | Compatible case `v(q₁ᵉ + q₂ᵉ)`: Nash equilibrium in quantities | `KsFEECompat`, `claim_10_6_i_compat` (linear `v`, `0 ≤ β < 3/2`) |
| p. 409, §10.6.2 | Total output higher in the compatible case | `claim_10_6_i_total` (linear `v`, `0 < β < 1`); general `v`: OPEN (cited) |
| p. 409, §10.6.2 | Compatibility by agreement or adapter; smaller firm has more incentive; private incentive socially too low or too high | OPEN: cited (Katz-Shapiro 1985a), the compatibility-choice model is not specified in the text |
| p. 409, §10.6.2 | Penetration pricing (Katz-Shapiro 1986a,b): weak firm prefers compatibility, strong may not; "paradox": adoption biased toward the technology cheaper in the second period | OPEN: cited, two-period model not specified in the text |
| p. 409, fn 50 | Price competition gives multiplicity as in 10.6.1; consumers coordinate on the best equilibrium; multiplicity of expectational equilibria can also arise under Cournot; strong assumptions on `v` give uniqueness | `footnote_10_50` (multiplicity for linear `v`, `1 ≤ β < 2`); uniqueness side: `claim_10_6_i_incompat`; Bertrand part verbal (citation) |

## §10.7 Concluding Remarks (p. 409)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 409, §10.7 | Main effects (appropriability vs business stealing, spillovers vs patent protection, efficiency vs replacement effect) understood; little on optimal policy mix; successive and competing patents; agreements (licensing, RJVs) — see supplementary section | verbal |

## §10.8 Supplementary Section: Patent Licensing and Research Joint Ventures (pp. 410-414)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 410, §10.8 | Section scope: technology transfer under licensing; research joint ventures | verbal |

## §10.8.1 The Incentive to License (pp. 410-411)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 410, §10.8.1 | Independent inventor licenses (patent worthless otherwise); a producing patent holder licensing a rival lowers the rival's cost and may destroy industry profit (efficiency effect); licensing occurs only if it raises both firms' profits; Firestone 1971 evidence; possibly too little licensing socially | verbal (the industry-profit criterion is `claim_10_8_f`; too little licensing: `claim_10_8_g_converse`) |
| p. 410, fn 51 | Concomitant transfer of knowledge may let the rival invent around or develop a superior technology | verbal |
| p. 410, fn 52 | Licensing contracts facilitating horizontal collusion ignored (Scherer 1980, Vaughan 1956) | verbal (citation) |
| p. 410, §10.8.1 | Product-market incentives (Rey-Tirole, Ch 4; Farrell-Gallini 1986, Shepard 1986 cross-licensing) | verbal (citation) |
| p. 410, §10.8.1 | Soft product-market competition (differentiation, capacity, collusion): cost savings may dominate profit loss; nonoverlapping markets make licensing purely vertical | verbal |
| p. 411, §10.8.1 | Strategic (ex ante) licensing to lower the rival's incentive to invent around | verbal (made precise in `claim_10_8_i`) |

## §10.8.2 Ex Post Licensing and the Value of a Patent (pp. 411-413)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 411, §10.8.2 | Contract forms: two-part tariffs `A + Rq` (Kamien-Tauman), fixed fees (Gallini, Katz-Shapiro), royalties (Gallini-Winter); output may be unobservable; Calvert / Taylor-Silberston evidence (50/10/40 percent) | verbal (citation) |
| p. 411, §10.8.2 | Model: `n`-firm homogeneous industry, old cost `c̄` available to all; drastic iff `pᵐ(c̲)` below `c̄` | `IsDrastic` (Ch 10, `≤`), `claim_10_8_d`, `claim_10_8_e_linear` |
| p. 411, §10.8.2.1 | Model: R&D firm licenses to a monopoly manufacturer with `A + Rq`; licensee's marginal cost `c̲ + R`; `Πᵐ(c)` profit before the fee | `licEffCost`, `licLicensee`, `licLicensor`, `LicAccepts`, `LicOptimal` (Ch 10 `viMonoProfit`, `IsMonoPriceFn`) |
| p. 411, §10.8.2.1 | Optimal contract `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` (global over all `(A, R)` with the old-technology participation constraint) | `claim_10_8_a`, `lic_rev_le`, `lic_rev_le_new`, `lic_rev_le_old`, `lic_star` |
| p. 411, Exercise 10.9 | The optimal licensing contract includes `R = 0` (every optimal contract, under a unique monopoly price) | `exercise_10_9`, `exercise_10_9_instance` (linear demand) |
| p. 411, §10.8.2.1 | Bilateral monopoly: haggling over `A ∈ [0, Πᵐ(c̲) − Πᵐ(c̄)]`, not `R`; no royalties maximise total profit | `claim_10_8_b` |
| p. 412, §10.8.2.1 | Value of the patent `A` per unit time; full appropriation gives the merged firm's incentive `Vᵐ`; partial capture gives less; ex ante contract restores the incentive | `claim_10_8_c` (last sentence verbal) |
| p. 412, §10.8.2.1 | `n > 1` manufacturers: industry profit bounded by `Πᵐ(c̲)`; auction at `R = 0` extracts `Πᵐ(c̲)` (pre-auction profit `0`); exclusive transfer optimal; licensing many dissipates rent; a drastic innovation is exploited by a single firm | `claim_10_8_d`, `lic_industry_le`, `licIndustry` (Ch 5 `claim_5_1_c`, `exercise_5_1_iv_drastic`); auction mechanism verbal (willingness to pay) |
| p. 412, §10.8.2.2 | Model: nondrastic innovation, Cournot duopoly, patent holder one of the two firms; nonlicensed firm produces at `c̄` | `licRoyaltyPay`, `IsLicRoyaltyEqm` (Ch 5 `IsCourEqm`) |
| p. 412, §10.8.2.2 | Royalty `R = c̄ − c̲`: competition unaffected, industry profit rises by `(c̄ − c̲)q₂`, appropriated by the licensor; Pareto-dominates no licensing | `claim_10_8_e`, `claim_10_8_e_linear` |
| p. 412, fn 53 | Under price competition royalties soften the licensor's pricing; licensing even more desirable | verbal (informal, "a priori") |
| p. 412, fn 54 | Gallini-Winter: in the pure royalty case `R = c̄ − c̲` is the licensor's optimal contract under reasonable conditions | OPEN: cited result; the "reasonable conditions" are not stated in the text |
| p. 412, §10.8.2.2 | Fixed fee only: franchising occurs iff it raises industry profit | `claim_10_8_f` |
| p. 412, §10.8.2.2 | Drastic case: licensing reduces industry profit (not licensed) | `claim_10_8_f_drastic` (any demand, any post-licensing outcome), `claim_10_8_f_drastic_linear` (strict, linear Cournot) |
| p. 412, §10.8.2.2 | Also for almost-drastic innovations; Katz-Shapiro: licensing occurs for very similar costs | `claim_10_8_f_linear` (linear Cournot: occurs iff `0 < c̄ − c̲ < 2(a − c̲)/5`, falls for `2(a − c̲)/5 < c̄ − c̲ ≤ (a − c̲)/2`); general-demand continuity version `claim_10_8_f_almost_drastic` (continuity of the profits in `c̄` from the nondrastic side at the drastic boundary is a hypothesis), linear instance `claim_10_8_f_almost_drastic_linear` (explicit neighbourhood `(c̲ + 2(a − c̲)/5, (a + c̲)/2]`, agreeing with `claim_10_8_f_linear`); Katz-Shapiro sentence: `claim_10_8_f_linear`, `exercise_10_10` |
| p. 413, Exercise 10.10 | Symmetric Cournot, symmetric cost reduction raises industry profit, `c̲ = c̄ − ε`: licensing raises industry profit and occurs under fixed fees | `exercise_10_10`, `lic_clm_apply`, `exercise_10_10_instance`, `exercise_10_10_linear`, `licLinProf1`, `licLinProf2`; stability / downward-sloping industry marginal revenue sufficient condition: verbal |
| p. 413, §10.8.2.2 | Privately desirable licensing is socially desirable if industry output grows when one firm's cost falls (CS rises, industry profit rises) | `claim_10_8_g`, `licWelfare`, `licCS` |
| p. 413, §10.8.2.2 | The converse does not hold: socially desirable licensing may not occur | `claim_10_8_g_converse`, `claim_10_8_g_converse_instance`, `lic_lin_welfare` |
| p. 413, fn 55 | Licensing not always socially desirable: `∂W/∂c₂ = (∂q₁/∂c₂)[pᵐ(c₁) − c₁] > 0` at `c₂ = pᵐ(c₁)` | `footnote_10_55` (left derivative, and welfare strictly lower just below `pᵐ(c₁)`), `footnote_10_55_instance`, `licQ1`, `licQ2` |
| p. 413, §10.8.2.2 | Katz-Shapiro 1985b, 1986c: licensing raises both the reward for winning and for losing the race; incentive depends on bargaining power | verbal (citation) |

## §10.8.3 Ex Ante Licensing (p. 413)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 413, §10.8.3 | Gallini, Gallini-Winter: licensing may eliminate inefficient R&D; incumbent at `c̲`, entrant can spend `K` to invent around; if `Πᵈ > K` the entrant does R&D; both gain from licensing ex ante to save `K` | `claim_10_8_i` (present-value units) |
| p. 413, §10.8.3 | Gallini-Winter on Reinganum 1983b: licensing encourages research when initial costs are symmetric, eliminates it when far apart | OPEN: cited result; the cost distribution and race technology are not specified in the text |

## §10.8.4 Research Joint Ventures (pp. 413-414)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 413-414, §10.8.4 | RJVs share expenditures and benefits; affect R&D level and diffusion; ancillary restraints; Grossman-Shapiro 1986b, Ordover-Willig 1985 | verbal (citation) |
| p. 414, §10.8.4 | Coordination avoids duplication (cf. §10.2.2.1); spillovers internalised and fixed costs raise R&D; in concentrated industries an RJV may lower R&D | verbal (the redistribution case is `footnote_10_56`) |
| p. 414, fn 56 | Delayed joint adoption, Exercise 10.7: innovation transfers profit; with a patent race, an RJV would do no R&D | `footnote_10_56`, `licRJVJoint` (Exercise 10.7 itself: `exercise_10_7`, b4) |
| p. 414, §10.8.4 | Ancillary restraints (per-unit royalty to the venture raises marginal cost; market division) may facilitate collusion; usually undesirable | verbal |
| p. 414, §10.8.4 | Process innovation `c̲` to two Bertrand firms creates no profit; restraints needed for the RJV to do R&D | `claim_10_8_k` (Ch 5 `claim_5_1_c`; royalty restraint `ρ = pᵐ(c̲) − c̲` yields `Πᵐ(c̲)`) |
| p. 414, §10.8.4 | Further effects (exclusion, too much / too little R&D, public instruments) | verbal |

## Answers and Hints (p. 418)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 418, Answer 10.9 | With `R = 0` the two profits sum to `Πᵐ(c̲)`; the fee shares the vertically integrated profit | `claim_10_8_b`, `exercise_10_9` |
| p. 418, Answer 10.10 | `d/dc[Π¹(c,c) + Π²(c,c)] < 0`; by symmetry `∂/∂c₂[Π¹ + Π²]` at `c₂ = c` is half of it; industry profit rises when one firm's cost falls for almost equal costs | `exercise_10_10` (first two conjuncts) |

## References (pp. 419-422)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 419-421 | References | verbal (bibliographic) |
| p. 422 | End of the references | not in source copy (no mathematics) |

## Review Exercises — tags (pp. 460-471)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 460-471, Review Exercises | No Review Exercise has `[10]` as its first tag (34 is `[8, 10]`, owned by Ch 8; 40-43 untagged); no ReviewExercises module | verbal (none owned) |
