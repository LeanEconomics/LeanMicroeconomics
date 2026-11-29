# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 8, "Entry, Accommodation, and
Exit", pp. 305-360, with the chapter's Answers and Hints (pp. 352-355) and the Review Exercises
whose first tag is `[8]` (Exercises 28, 29, 30, 32, 33 and 34, pp. 468-469). Printed pages; Lean
names relative to `TIO.EntryAccommodationExit`. Covered: the chapter introduction; fixed versus
sunk costs, contestability (feasible and sustainable configurations, the unique sustainable
configuration, footnote 8) and Exercises 8.1-8.2(ii) (§8.1.1-§8.1.2); the war of attrition, the
Whinston exit-bias examples, Ghemawat-Nalebuff and Exercise 8.2(iii) (§8.1.3); the
Stackelberg-Spence-Dixit model with blockaded, deterred and accommodated entry, Dixit's capacity
model, the reduced-form welfare remarks and Exercises 8.3-8.4 (§8.2.1-§8.2.2.1); multiple
incumbents, Gilbert-Vives, buyout, learning by doing and Exercises 8.5-8.6 (§8.2.2.2-§8.2.3);
the taxonomy of business strategies (top dog, puppy dog, lean and hungry, fat cat; Figure 8.10)
and Exercise 8.7 (§8.3); the applications of the taxonomy, Examples 1-9, and Exercises 8.8-8.9
(§8.4); prices versus quantities (§8.5); capital accumulation, equations (8.1)-(8.13), and
long-term capital-accumulation games (§8.6.1); product proliferation, preemption, the
credibility of spatial preemption, the persistence of monopoly and Exercise 8.10 (§8.6.2).
Page images were read for every page except p. 304 (before the chapter) and p. 360 (the end of
the references), which are not in the source copy and carry no mathematics. Items marked verbal
are listed only (verbal, graphical, bibliographic or cited); OPEN items state what is missing;
departures and book errors are in [corrections](corrections.md).

## Chapter 8 introduction (pp. 305-307)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 305 | claim_8_0_a: fixed costs limit entry, but free-entry firms earn zero profit (up to the integer problem) | verbal (free-entry model is Ch 7) |
| p. 305 | claim_8_0_b: Bain's barrier to entry (supranormal profits without threat of entry); government restrictions not studied | verbal (definition in words) |
| p. 305, fn 1 | Stigler / von Weizsäcker definitions; surveys | verbal (citation) |
| p. 305, fn 2 | Taxi medallion price = PDV of profits | verbal |
| p. 305, fn 3 | Regulatory delays as barriers (MCI/AT&T; Noerr-Pennington) | verbal (citation) |
| p. 306 | claim_8_0_c: Bain's four elements (economies of scale, absolute cost advantages, product differentiation, capital requirements) | verbal |
| p. 306 | claim_8_0_d: blockaded, deterred, accommodated entry | verbal (formal taxonomy is §8.3) |
| p. 306 | claim_8_0_e: limit pricing; Spence-Dixit capacity and Milgrom-Roberts reinterpretations | verbal (Ch 9, §8.2) |
| p. 306, fn 4 | Sylos-Labini postulate; commitment value not examined | verbal |
| p. 307 | claim_8_0_f: plan of the chapter (strategic complements/substitutes taxonomy, applications) | verbal |
| p. 307, fn 5 | References on contestability | verbal (citation) |
| p. 307, §8.1 | Bain's natural-monopoly argument challenged by Baumol-Panzar-Willig | verbal |

## §8.1.1 Fixed costs versus sunk costs (pp. 307-308)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 307 | Fixed-cost technology `C(q) = f + cq` (`q > 0`), `C(0) = 0` | `fixedCost`, `fixedCost_zero`, `fixedCost_of_ne` |
| p. 307 | claim_8_1_a: fixed costs give increasing returns: decreasing average cost, strict subadditivity | `claim_8_1_a` |
| p. 307 | claim_8_1_b: Weitzman: bunching `2q` into one period saves `f` | `claim_8_1_b` |
| p. 307 | claim_8_1_b: printed "f + 2q" is a misprint for `f + 2cq` | `claim_8_1_b_printed` |
| p. 307 | claim_8_1_b: halving the period and doubling intensity saves fixed costs (n-fold version) | `claim_8_1_b_general` |
| p. 307 | Definition: fixed costs are scale-independent and sunk for "the period" | verbal (definition in words) |
| p. 308 | claim_8_1_c: discrete-time model, cost `f + cq` in each producing period | `claim_8_1_c`, `claim_8_1_c_bunching` |
| p. 308, fn 6 | Baumol et al. 1986, p. 363 | verbal (citation) |
| p. 308 | Fixed vs sunk is one of degree; idealisations of commitment | verbal |

## §8.1.2 Contestability (pp. 308-311)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 308 | claim_8_1_d: feasible industry configuration | `IsFeasibleConfig` |
| p. 308 | claim_8_1_e: sustainable industry configuration | `IsSustainableConfig` |
| p. 308 | claim_8_1_f: perfectly contestable market | `IsPerfectlyContestable`, `isPerfectlyContestable_sustainable`, `claim_8_1_f` |
| p. 308 | Multi-product extension | verbal (single-product case only, as in the text) |
| p. 308 | Fixed-cost example, `Π̃ᵐ > f`, contestable price `pᶜ` (least root of `(p − c)D(p) = f`) | `ContestSetting`, `claim_8_1_g_exists_root`, `claim_8_1_g_least_of_isLeast`, `claim_8_1_g_above_of_concaveOn` |
| pp. 308-309 | claim_8_1_g: one incumbent at `(pᶜ, qᶜ)` is sustainable | `claim_8_1_g_sustainable` |
| pp. 308-309 | claim_8_1_g: it is the unique sustainable configuration; conclusion (1) unique operating firm | `claim_8_1_g_unique`; without the setting's `above` condition uniqueness fails: `claim_8_1_g_unique_counterexample` |
| p. 309 | claim_8_1_g: `p < pᶜ` with positive output loses money | `claim_8_1_g_below` |
| p. 309 | claim_8_1_g: `pᶜ < pᵐ` | `claim_8_1_g_lt_monopoly` |
| p. 309 | claim_8_1_g: conclusion (2) zero profit | `claim_8_1_g_zero_profit` |
| p. 309 | claim_8_1_g: conclusion (3) average-cost pricing | `claim_8_1_g_avg_cost` |
| p. 309 | claim_8_1_g: constrained efficiency (best price without subsidy); first best `p = c` loses `f` | `claim_8_1_g_efficient`, `claim_8_1_g_first_best`, `contestWelfare` |
| p. 309 | Figure 8.1: AC curve `c + f/q` meets demand at `(qᶜ, pᶜ)` | `figure_8_1` |
| p. 309, fn 7 | Multiproduct sustainability conditions (a)-(e) (Baumol et al. 1982, 1977) | OPEN: cited only; multiproduct cost theory (cost minimisation, no cross-subsidy, Ramsey sustainability) not formalised |
| p. 309, fn 8 | Jensen: `E W(p) ≤ W(E p)`; `Π(E p) ≥ E Π(p) ≥ 0` | `footnote_8_8_jensen`, `footnote_8_8_profit` |
| p. 309, fn 8 | `Π'' = 2D' + (p − c)D'' < 0`, `W'' = D' + (p − c)D'' ≤ 0`, concavity | `footnote_8_8_concave`, `footnote_8_8_linear` |
| p. 309 | Policy discussion (nationalisation, regulation, airlines) | verbal |
| p. 310 | claim_8_1_h: natural monopolies may not be sustainable | `claim_8_1_h`, `ex81Cost` |
| p. 310 | claim_8_1_i: price-then-quantity game; all firms at `pᶜ`, one supplies `qᶜ`, zero profits | `claim_8_1_i` (payoff bounds; game form not formalised) |
| p. 310, fn 9 | Uniqueness of that equilibrium (mixed strategies) | OPEN: the text does not specify the quantity stage (how demand at a common price is shared among firms choosing positive outputs, payoffs of firms that are undercut); the footnote's argument is about mixed price strategies, so even a pure-strategy version would require choosing a rationing rule not in the book |
| p. 310 | Contestability generalises Bertrand to increasing returns | verbal |
| p. 310, fn 10 | Grossman 1981 supply-function approach | verbal (citation) |
| p. 310 | claim_8_1_j: hit-and-run entry; only `pᶜ` sustainable | `claim_8_1_j` |
| p. 310, fn 11 | Bailey-Panzar airline evidence | verbal (empirical) |
| pp. 310-311, fn 12 | Quantity sustainability of `(pᶜ, qᶜ)` in the fixed-cost case | `footnote_8_12` |
| pp. 310-311, fn 12 | Brock-Scheinkman: price ⇒ quantity sustainability; Perry 1984 price-quantity schedules | OPEN: cited only, assumptions not stated |
| p. 311 | Prices adjust fast: hit-and-run unprofitable | verbal |
| p. 311 | claim_8_1_k: short-run capacity commitments, incumbent renews capacity ≈ `qᶜ` with ≈ zero profit | verbal (developed in supplementary §8.6.1) |

## Exercise 8.1 and Exercise 8.2(i)-(ii) (pp. 310, 352-353)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 310, Exercise 8.1; p. 352, Fig. 8.21 | U-shaped AC, demand slightly right of MES: no sustainable allocation | `exercise_8_1` (instance in `claim_8_1_h`); without `D(p*) < 2q*`: `exercise_8_1_counterexample` |
| p. 352, Exercise 8.2(i) | Natural monopoly: one firm efficient; `Π̃ᵐ = 1/4`, with two firms one loses money | `exercise_8_2_i`, `ex82Demand` |
| p. 353, Exercise 8.2(ii) | Contestable price `1/4 = pᵐ/2`; `wᶜ = 9/32 < w* = 5/16` | `exercise_8_2_ii`, `ex82Setting` |
| p. 353, Exercise 8.2(ii) | Continuous time `Wᶜ = wᶜ/r` | `exercise_8_2_ii_continuous_time` |

## §8.1.3 War of attrition (pp. 311-314)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 311 | War of attrition introduced in biology (Maynard Smith); analogy animals/firms; outcome must be random for both to fight | verbal |
| p. 311 | Model: continuous time, rate r, C(q) = f + cq, Bertrand duopoly loses f per unit time, monopoly flow Π̃ᵐ − f > 0, exit costless and final | `woaLose`, `woaWin`, `woaPayoff`, `woaLose_eq_integral`, `woaWin_eq_integral`, `woaPayoff_never_never_eq_integral` |
| p. 312 | claim_8_1_l: the equilibrium survives costless reentry; the remaining firm stays forever | `claim_8_1_l` (survivor's exit strictly worse than staying); reentry part `claim_8_1_n` |
| p. 312 | claim_8_1_m: symmetric equilibrium, each firm exits at hazard x ≡ rf/(Π̃ᵐ − f), indifferent at every instant, continuation value 0 | `woaExpPayoff`, `woaExpPayoff_some`, `woaExpPayoff_never`, `woaMixedPayoff`, `woaMixedPayoff_eq`, `IsWoaSymmetricEqm`, `woaHazard`, `claim_8_1_m`, `claim_8_1_m_indifferent`, `claim_8_1_m_mixed_deviation`, `claim_8_1_m_memoryless` |
| p. 312 | Indifference equation 0 = −f dt + (x dt)[(Π̃ᵐ − f)/r] + 0 | `claim_8_1_m_indifference`, `claim_8_1_m_marginal`, `woa_indiff_iff` |
| p. 312 | Industry outcome stochastic: each firm drops out by a Poisson process with parameter x | `footnote_8_13`, `woa_expMeasure_Ioi` |
| p. 312, fn 13 | Cumulative probability of dropping out before t, conditional on the other staying, is 1 − e^{−xt} | `footnote_8_13` |
| p. 312 | claim_8_1_n: equilibrium consistent with free reentry (value of being in is 0) | `claim_8_1_n` |
| p. 312, fn 14 | Asymmetric equilibria (firm 1 stays, firm 2 exits; names switched): non-uniqueness | `IsWoaPureNash`, `footnote_8_14` |
| p. 312 | With uncertainty about the rival's fixed (opportunity) cost with large support, the symmetric equilibrium is the unique equilibrium (Ch 9) | OPEN: incomplete-information war of attrition is Chapter 9; not modelled here |
| p. 312 | Conclusion (1′): two firms for a random length of time, then one exits | `claim_8_1_n_conclusion_1` |
| p. 312 | Conclusion (2′): no ex ante rents, possibly ex post profits | `claim_8_1_n_conclusion_2` |
| p. 312 | Conclusion (3′): price first competitive then monopoly; allocation not constrained efficient; welfare lower than under contestability | `claim_8_1_n_conclusion_3`, `figure_8_2`; welfare part corrected: `claim_8_1_o_contest`, counterexample `claim_8_1_o_contest_counterexample`, `claim_8_1_o_contest_printed_false` |
| p. 312 | Second part of (3′) follows from optimality of the contestable allocation subject to no subsidy | verbal; see `claim_8_1_g_efficient` (Contestability) and the correction |
| p. 312 | Exercise 8.2(iii): symmetric war-of-attrition equilibrium, expected intertemporal welfare, comparison with (ii) | `exercise_8_2_iii` (see the Exercise 8.2(iii) block) |
| p. 312, Fig. 8.2 | Price dynamics: contestability flat at pᶜ; war of attrition at c, then pᵐ at a random date | `woaPrice`, `figure_8_2` |
| pp. 312-313 | Rent seeking (Posner, Ch 1): rent-dissipation and wastefulness postulates | verbal (definitions in words) |
| p. 313 | claim_8_1_o: contestable allocation and war of attrition both satisfy rent dissipation (zero industry profit) | `claim_8_1_o` |
| p. 313, fn 15 | Contestable: no expenditure; war of attrition: expenditure = duopoly losses before giving up or getting the monopoly | `footnote_8_15` |
| p. 313 | Wastefulness: the war of attrition comes closer to it than contestability; welfare higher than rent-seeking prediction, lower than contestable | `claim_8_1_o_posner` (strictly above Posner); "lower than contestable" corrected: `claim_8_1_o_contest`, `claim_8_1_o_contest_counterexample` |
| p. 313 | Whinston (1986): exit as reverse entry, subject to the free-entry biases of Ch 7 | verbal |
| p. 313 | Model: w(p) welfare per unit time gross of fixed cost; two consumers with unit demands, c = 0 | `whinstonBuyers`, `whinstonWelfare` |
| p. 313 | claim_8_1_p: equal valuations v: Π̃ᵐ = v, w(c) − w(pᵐ) = v − v = 0 < f; single firm socially optimal; too little exit | `claim_8_1_p`; printed Π̃ᵐ = v corrected to 2v: `claim_8_1_p_printed` |
| p. 313 | claim_8_1_q: v₁ < v₂, v₂ > 2v₁: monopolist charges v₂, w(c) − w(pᵐ) = v₁; if f < v₁ competition valuable, too much exit, second-best planner prevents exit | `claim_8_1_q` |
| p. 313, fn 16 | Π̃ᵐ = v₂ > 2v₁ > 2f; under Bertrand f > 0 suffices for natural monopoly | `footnote_8_16` |
| p. 313 | claim_8_1_r: tacit collusion: loss f − Π̃ᵐ/2 > 0, hazard x' from (f − Π̃ᵐ/2)dt = [x'(Π̃ᵐ − f)/r]dt, x' < x; too little exit | `claim_8_1_r`, `woa_duopoly_duration` |
| p. 313, fn 17 | Mankiw-Whinston 1986, review exercise 24 | verbal (citation) |
| p. 314 | claim_8_1_s: Ghemawat-Nalebuff (1985): in a declining industry the big firm exits first; no real war of attrition on the equilibrium path; Londregan (1986) life cycle | verbal (cited); the model of fn 18 is `GNSetting.claim_8_1_t` |
| p. 314, fn 18 | G-N model: flow profit [P(K₁+K₂,t) − c]Kᵢ, ∂P/∂K < 0, ∂P/∂t < 0, lumpy exit; P(Kᵢ,tᵢ*) = c; K₁ > K₂ ⇒ t₁* < t₂* | `GNSetting`, `gnExample`, `GNSetting.footnote_8_18_order` |
| p. 314, fn 18 | Backward induction: firm 1 exits at the first t < t₁* with P(K₁+K₂,t) = c, firm 2 stays until t₂* | `gnPayoff`, `GNSetting.claim_8_1_t` (Nash in exit dates), `footnote_8_18_exists`; full subgame perfection OPEN: the text's game is in continuous time with exit at any date; subgame perfection needs strategies over all continuous-time histories (who has exited when), which the book does not define; a discrete-time version would be a different game (see corrections) |
| p. 314, fn 18 | Hint: exit dominant for firm 1 at t₁*; firm 2 would not exit at t₁* − ε | `GNSetting.footnote_8_18_dominant`; the ε-argument is subsumed by `GNSetting.claim_8_1_t` |
| p. 314, fn 19 | Huang-Li 1986, Fine-Li 1986: stochastic profits | verbal (citation) |
| p. 314 | Whinston (1986): G-N depends on inability to "go on a diet"; plant scrapping; variety of outcomes; antiknock example | verbal (cited) |
| p. 314 | G-N (1987), Whinston (1986): with capacity reduction the bigger firm shrinks to the rival's size, then symmetric reduction | verbal (cited); OPEN with fn 20 |
| p. 314, fn 20 | Static reaction R(Kⱼ,t), static Nash K*(t) = R(K*(t),t), ∂R/∂t < 0 ⇒ dK*/dt < 0 | `footnote_8_20` (under strategic substitutes), `footnote_8_20_example` |
| p. 314, fn 20 | Heuristic equilibrium of the continuous capacity-reduction game: sequence of myopic Cournot outcomes | OPEN: Tirole gives a heuristic only; needs a continuous-time capacity game with irreversible reductions and unspecified "mild assumptions" |
| p. 314 | Chapter 9: incomplete-information war of attrition, Bayesian updating, Darwinian selection | verbal |

## Exercise 8.2(iii) (p. 312; answer pp. 352-353)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 353 | Indifference x(1/4 − 3/16)/r = 3/16, x = 3r; the symmetric equilibrium | `exercise_8_2_iii` (with `claim_8_1_m`) |
| p. 353 | w₂ = 1/2 − 2(3/16) = 1/8 (two firms, competitive price), w₁ = 1/8 + (1/4 − 3/16) = 3/16 | `exercise_8_2_iii` |
| p. 353 | Monopoly arrival is Poisson with parameter 2x; probability of two firms at t is e^{−2xt} | `claim_8_1_n_conclusion_1` |
| p. 353 | W = ∫₀^∞ [e^{−2xt}w₂ + (1 − e^{−2xt})w₁]e^{−rt}dt = (2x/(2x+r))w₁/r + (r/(2x+r))w₂/r | `woaWelfare`, `woaWelfare_eq`, `exercise_8_2_iii` |
| p. 353 | W = (5/28)/r < Wᶜ = (9/32)/r; trivially since w₁, w₂ < wᶜ | `exercise_8_2_iii` (also `woaSettingWelfare ex82Setting 1 r = (5/28)/r`) |
| p. 353 | "These inequalities hold more generally" | corrected: `claim_8_1_o_contest` (holds iff the deadweight loss of pᶜ is at most f), `claim_8_1_o_contest_counterexample` |

## §8.2 introduction and §8.2.1 Accommodated, deterred, and blockaded entry (pp. 314-317)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 314-315 | §8.2 intro: commitment value of sunk equipment; incumbents accumulate capital to limit entry | verbal |
| p. 315 | Model (Stackelberg 1934): firm 1 chooses `K₁`, firm 2 observes it and chooses `K₂`; `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`; perfect equilibrium of the two-period game | `SDCap`, `sdProfit`, `sdP₁`, `IsStackelbergSPE`, `isStackelbergSPE_iff_isTwoStageSPE` |
| p. 315 | `Πⁱⱼ < 0`, `Πⁱᵢⱼ < 0` (strategic substitutes) | `sd_model_properties` |
| p. 315 | claim_8_2_a: `R₂(K₁) = (1 − K₁)/2`; leader's objective; perfect equilibrium `K₁ = 1/2`, `K₂ = 1/4`, `Π¹ = 1/8`, `Π² = 1/16` | `claim_8_2_a`, `claim_8_2_a_unique` |
| p. 315 | claim_8_2_b: simultaneous moves `K₁ = K₂ = 1/3`, `Π = 1/9`; first-mover advantage | `claim_8_2_b` |
| pp. 315-316 | figure_8_3: reaction curves, isoprofit curves horizontal/vertical on `R₁`/`R₂`, `S` and `N`; both are perfect Nash equilibria of games differing in timing | `figure_8_3` (timing remark verbal) |
| p. 316 | claim_8_2_c: firm 1 not on its reaction curve ex post (`R₁(1/4) = 3/8 < 1/2`); if it could reduce `K₁`, firm 2 would choose `K₂ > 1/4`; firm 1 loses by being flexible | `claim_8_2_c` (flexibility modelled from `K̄ = 1/2`; departure) |
| p. 316 | Irreversibility, resale, depreciation; barrier to mobility (Caves-Porter); "accommodates" | verbal |
| p. 316 | figure_8_4: burning one's bridges (two armies, island) | verbal (no mathematics) |
| p. 316 | claim_8_2_d: firm 2 stays out only if `K₁ ≥ 1`, giving firm 1 "negative" profit; small-scale entry always profitable | `claim_8_2_d`, `claim_8_2_d_printed` (correction: zero at `K₁ = 1`) |
| p. 316 | Model: entry cost `f`, `Π² = K₂(1 − K₁ − K₂) − f` if `K₂ > 0`, `0` if `K₂ = 0`; with `f < 1/16`, `K₁ = 1/2` gives `K₂ = 1/4` and `1/16 − f > 0` | `sdEntrant`, `sdP₂`, `sd_entry_at_half` |
| p. 317 | claim_8_2_e: `K₁ᵇ` from `max_{K₂}[K₂(1 − K₂ − K₁ᵇ) − f] = 0`, `K₁ᵇ = 1 − 2√f > 1/2` | `sdKb`, `claim_8_2_e` |
| p. 317, fn 21 | superscript b for barrier | verbal |
| p. 317 | claim_8_2_f: firm 2's reaction curve coincides with figure 8.3's up to `K₁ᵇ`, then with the axis | `sdR2`, `sd_entrant_br`, `claim_8_2_f` |
| p. 317 | figure_8_5: `R₂` drops to the horizontal axis at `K₁ᵇ` | `figure_8_5` |
| p. 317 | claim_8_2_g: deterrence profit `2√f(1 − 2√f)`; exceeds `1/8` "if `f` is close to `1/16`"; firm 1 deters with exactly `K₁ᵇ` | `claim_8_2_g`, `claim_8_2_g_spe`, `sd_key`, `sdThr`, `claim_8_2_g_threshold`, `sd_spe_deter`, `sd_spe_deter_unique` (threshold pinned down; departure) |
| p. 317, fn 22 | `K₁ = 1/2` satisfies first- and second-order conditions locally but is not necessarily the maximum (objective not globally concave) | `footnote_8_22` |
| p. 317 | claim_8_2_h: Bain: deterred (`f` a bit below `1/16`), accommodated (`f` small), blockaded (`f > 1/16`, `K₁ᵐ = 1/2`) | `claim_8_2_h`, `sd_spe_accommodate`, `sd_spe_accommodate_unique`, `sd_spe_blockade`, `sd_spe_blockade_unique` |
| p. 317, fn 23 | monopoly level = accommodating capital is an artifact of the quadratic profits | `footnote_8_23` (linear case proved; "artifact" verbal) |

## Exercise 8.3 and its Answer (pp. 317, 353)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 317 | Exercise 8.3 model: integer plants, cost 3.5 each, `p = 6 − K` | `ex83Profit`, `ex83R` |
| p. 317, p. 353 | Exercise 8.3(i): a monopolist installs one plant (profit 1.5; 1 with two; losses with three or more) | `exercise_8_3_i` |
| p. 317, p. 353 | Exercise 8.3(ii): Cournot equilibrium, one plant each (profit 0.5; second plant drives price to 3 < 3.5) | `exercise_8_3_ii` (with uniqueness) |
| p. 317, p. 353 | Exercise 8.3(iii): leader builds two plants, follower stays out; leader appropriates Cournot industry profit 1 | `exercise_8_3_iii` (with uniqueness) |
| p. 317, p. 353 | Exercise 8.3(iii) comment / Answer: monopoly gives the same welfare as simultaneous duopoly, unlike the fixed-cost case; Gilbert-Harris | `exercise_8_3_iii` (welfare equality `ex83Welfare`); comparison and citation verbal |

## §8.2.2.1 Reduced-form profit functions (pp. 317-320)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 317 | Spence/Dixit interpretation: quantity as capacity, reduced forms, first-mover advantage, sunk commitment | verbal |
| pp. 317-318 | Remark 1: Ch 5 reduced forms from capacity-constrained price competition; Spence-Dixit use quantity competition and allow capacity expansion | verbal |
| p. 318 | Model (Dixit 1980): `K₁` at cost `c₀K₁`, expandable not reducible; period-2 outputs and capacities; unit cost `c`; `p = a − bq` | `dxCost1`, `dxPay1`, `dxPay2`, `dxTotal1`, `IsDixitStage2Eqm` |
| p. 318 | claim_8_2_i: firm 2 faces marginal cost `c₀ + c`, sets `K₂ = q₂`; firm 1's short-run marginal cost `c` up to `K₁`, `c₀ + c` beyond | `claim_8_2_i` |
| p. 318 | figure_8_6: short-run marginal cost | `figure_8_6` |
| p. 318 | claim_8_2_j: `Rᵢ(qⱼ) = (a − bqⱼ − c₀ − c)/2b`; `R₂` in Dixit's game; `R̃₁(q₂) = (a − bq₂ − c)/2b > R₁(q₂)` up to `K₁`, `= R₁` beyond | `dxR`, `dxRsr`, `dxSR`, `claim_8_2_j` (exact kinked best response incl. vertical segment; departure) |
| p. 318 | "no point in accumulating capacity not used" (simultaneous case) | `claim_8_2_i` (first conjunct) |
| p. 318 | claim_8_2_k: no incentive to hold unused capacity; investing beyond `K₁ᴺ` moves the equilibrium right of `N` along `R₂` and raises firm 1's profit | `claim_8_2_k`, `claim_8_2_k_gain` |
| p. 318, fn 24 | idle capacity if `R̃₁ ∩ R₂` at `q₁ < K₁`; same outcome with capacity `q₁`, saving `c₀(K₁ − q₁)` | `footnote_8_24`, `dx_pay1_mono` |
| p. 318-319 | claim_8_2_l: producing to capacity, `Πⁱ = Kᵢ(a − c₀ − c − b(Kᵢ + Kⱼ))`; previous form for `a − c₀ − c = 1`, `b = 1` | `claim_8_2_l` |
| p. 319 | figure_8_7: `R₁`, `R̃₁`, `R₂`, `N`, `K₁ᴺ`, `K₁`, second-period equilibrium | `figure_8_7` |
| p. 319 | auctioneer; double-capacity-constrained game (production and selling capacity, third price stage) | verbal |
| p. 319 | claim_8_2_m: Spence's idle capacity not a perfect equilibrium (Dixit); with concave demand deterring capacity is used; Bulow et al. 1985a (convex demand); Schmalensee 1981 minimum scale `K₀`, MES < 10% | OPEN: cited results beyond the linear model (Dixit's general concave-demand theorem, Bulow et al., Schmalensee); the linear case is `footnote_8_24`; empirical part verbal |
| p. 319, fn 25 | Game Theory User's Manual on perfect equilibrium | verbal (citation) |
| pp. 319-320 | Remark 2: welfare loss with `p = 1 − K` and zero marginal cost is `p²/2`; entry adds `f` | `sd_deadweight` |
| p. 320 | claim_8_2_n: `f = 0`: simultaneous `p = 1/3`, sequential `p = 1/4`; planner does not mind sequential entry | `claim_8_2_n` |
| p. 320 | claim_8_2_o: loss `f + 1/18` (simultaneous), `(2√f)²/2 = 2f` (deterrence); higher under sequential entry iff `f > 1/18` | `claim_8_2_o` |
| p. 320, fn 26 | Cournot `1/3` each, entrant profit `1/9 − f > 0`; only pure equilibrium for `f < 1/16`; for `f ≥ 1/16` another with `(1/2, 0)` | `footnote_8_26` (full characterisation) |
| p. 320, fn 27 | `2√f − 4f > 1/8` or `f ≥ 0.0054`; incumbent uses its entry-deterring capacity "`2√f`" | `footnote_8_27` (threshold exact; capacity misprint; correction) |
| p. 320 | ambiguity of entry-deterrence welfare analysis (Ch 7 entry biases); entrant's addition socially beneficial if privately beneficial; incumbent's capacity increase | verbal |

## Exercise 8.4 and its Answer (pp. 319, 353-354)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 319 | Exercise 8.4 model: perfect substitutes, `p = 4 − (q₁ + q₂)`, zero marginal cost to capacity, capacity cost 3 | `ex84Demand`, `ex84_capSales`, `ex84_capProfit`, `ex84_sales_le` (bridge to Ch 5 / MWG `capSales`, `capProfit`) |
| p. 319, p. 353 | Exercise 8.4(i): monopoly solution shows `Kᵢ ≤ 1`; then both quote `p = 4 − K₁ − K₂` (efficient or proportional rationing) | `exercise_8_4_i` (efficient rationing) |
| p. 319, pp. 353-354 | Exercise 8.4(ii): no protection: blockade, `K₁ = 1/2`, domestic firm out, `W₁ = 1/8`; limited protection `K₁ = K₂ = 1/3`, `W₂ ≈ 0.271 > W₁`; raises domestic profit at foreign expense | `exercise_8_4_ii`, `ex84Welfare`, `ex84_consumer_surplus`, `sdKb_sixteenth` |
| p. 353 | Answer 8.4(ii): knife-edge `f = 1/16`; multiplicity of the simultaneous game | `exercise_8_4_ii_multiplicity` (correction) |
| p. 354 | Answer 8.4(ii): full protection optimal here: domestic monopoly `K₂ = 1/2`, `W₃ = 0.3125` | `exercise_8_4_ii_full` ("optimal" = best of the three regimes) |
| p. 354 | Matsuyama-Itoh 1985, Matsuyama 1987 (temporary vs permanent protection) | verbal (citation) |

## §8.2.2.2 Multiple incumbents (pp. 320-321)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 320 | Literature on deterrence with several incumbents / sequential entry (Bernheim 1984, Gilbert-Vives 1986, McLean-Riordan 1985, Vives 1985, Waldman 1987) | verbal (citations) |
| p. 320 / fn 28 | Policy interventions against deterrence ambiguous (Bernheim: entry of a second firm makes deterrence harder for it, easier for the first) | verbal |
| p. 320 | Conjecture: with several incumbents entry deterrence is a public good, so incumbents underinvest | verbal (refuted precisely by `exercise_8_5`) |
| p. 320 | Subscription game (two members, project costs $1, worth $2/3 each, implemented iff ≥ $1 collected; excess not refunded) | `subPay`, `subU` |
| p. 320 | claim_8_2_p: pure-strategy NE: nobody contributes; continuum `a₁ + a₂ = 1`, `a₁ ∈ [1/3, 2/3]` "if the money is given back" | `claim_8_2_p` (with refund: no-project equilibria are all `aᵢ ≤ 1/3`; correction), `claim_8_2_p_norefund`, `claim_8_2_p_underprovision`, `sub_nec_gt`, `sub_nec_eq`, `sub_nec_lt_true`, `sub_nec_lt_false`, `sub_suff` |
| p. 320 / fn 29 | Game Theory User's Manual ex. 11.6: underinvestment with continuous project size | verbal (citation) |
| pp. 320-321 | Model: two incumbents choose `K₁, K₂` simultaneously; entrant stays out iff `K₁ + K₂ ≥ Kᵇ`; incumbent profit `Kᵢ(P(Kᵇ) − c₀ − c)` under deterrence | `miK3`, `miProfit`, `miPib`, `miU` |
| p. 321 | claim_8_2_q: conditional on deterrence each firm wants the highest `Kᵢ` (price exceeds unit cost); Gilbert-Vives: only overinvestment can occur | `claim_8_2_q` (precise version; departure) |
| p. 321 | More general models ambiguous (Waldman 1987, McLean-Riordan 1985) | OPEN: cited only, models not given in the text |
| p. 321, Exercise 8.5 | Entry-accommodating noncooperative equilibrium ⇒ `Π¹ + Π² ≥ Πᵇ` | `exercise_8_5` (hypotheses made explicit; departure), `exercise_8_5_example` |
| p. 354, Answer 8.5 | Deviation to `K₁ + Δ` (deters), and to `K₁ + R₃(K₁ + K₂)` gaining `Π³ + f > 0` | `exercise_8_5` (both deviations in the proof) |

## §8.2.2.3-§8.2.2.5 Buyout, uncertainty, capital accumulation (pp. 321-322)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 321 | Frictionless mergers (no legal prohibition, symmetric information, no transfer cost, commitment not to reinvest) | verbal (assumptions) |
| p. 321 | claim_8_2_r: a monopoly owning both firms' assets does at least as well as the duopolists | `claim_8_2_r`, `claim_8_2_r_example` (Cournot `2/9 < 1/4`), `lbd_cournot` |
| p. 321 | Entrant with bargaining power extracts part of the merger gain; prospect of buyout encourages entry | `claim_8_2_r_entrant` (share `θ` of the gain; departure) |
| p. 321 | Merger raises concentration; incumbent may buy and scrap the entrant's capacity (Rasmusen 1987) | verbal |
| p. 321, §8.2.2.4 | Maskin (1986): uncertainty about demand or cost forces a higher deterring capacity, making deterrence costlier and less likely | OPEN: cited only, Maskin's model not given in the text |
| pp. 321-322, §8.2.2.5 | Gradual and lumpy capacity accumulation, adjustment costs, demand growth; capital-accumulation games (§8.6.1) | verbal |
| p. 321 / fn 30 | Prescott-Visscher 1980: internal organisation explains adjustment costs | verbal (citation) |

## §8.2.3 Other forms of capital (pp. 322-323)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 322 | Other capital with commitment value (irreversible in the short run) | verbal |
| p. 322 / fn 31 | Conventional wisdom may oversimplify | verbal |
| p. 322 | Learning by doing as capital (Boston Consulting Group); less clear-cut (§8.4) | verbal |
| p. 322, Exercise 8.6(i) | Monopolist, demand `q = 1 − p`, cost `c` then `c − λqᴬ`, `δ = 1`: first-period output `d/(2 − λ)` | `lbdMono`, `exercise_8_6_i` (unique global optimum for `λ² < 4`), `exercise_8_6_i_printed` (no optimum for `λ ≥ 2`; correction), `lbd_form_nonneg`, `lbd_form_pos` |
| p. 354, Answer 8.6(i) | FOCs `(1 − c − 2qᴬ) + λqᴮ = 0`, `1 − c + λqᴬ − 2qᴮ = 0` | `exercise_8_6_i` (proof via the FOC `(2 − λ)q = d`) |
| p. 322, Exercise 8.6(ii) | Cournot: `Πᵢᴮ = (1 + cⱼᴮ − 2cᵢᴮ)²/9`, `qᵢᴮ = (1 + cⱼᴮ − 2cᵢᴮ)/3` | `exercise_8_6_ii` (via Ch 5 `claim_5_4_j`, unique), `lbd_cournot`, `lbd_cournot_mono` |
| p. 322, Exercise 8.6(ii)(a); p. 354 | `q₁ᴬ` unobserved: FOC `(1 − c − 2q₁ᴬ) + λq₁ᴮ = 0`, `q₁ᴮ = (1 − c + 2λq̄₁ᴬ)/3`, `q₁ᴬ = (3 + λ)d/(6 − 2λ²)` | `lbdTot`, `lbdUa1`, `lbdUa2`, `lbdQa`, `lbdQa_foc`, `exercise_8_6_ii_a` (Nash equilibrium, global best responses, `0 ≤ λ ≤ 1`) |
| p. 322, Exercise 8.6(ii)(b); p. 354 | `q₁ᴬ` observed: FOC with `(dΠ₁ᴮ/dc₁ᴮ)(dc₁ᴮ/dq₁ᴬ)`, `q₁ᴬ = (9 + 4λ)d/(18 − 8λ²)` | `lbdQb`, `lbdQb_foc`, `lbdV`, `lbdV_gap`, `lbdS1`, `lbdS2`, `lbd_subgame`, `exercise_8_6_ii_b` (subgame-perfect via Ch 5 `IsTwoStageSPE`, `λ ≥ 0`, `4λ² + 3λ ≤ 6`) |
| p. 322; p. 354 | Which output is higher: `(9 + 4λ)d/(18 − 8λ²) > (3 + λ)d/(6 − 2λ²)` | `exercise_8_6_ii_compare` (`λ > 0`, `4λ² + 3λ ≤ 6`, `d > 0`) |
| p. 355 | Firm 1 gains when firm 2 observes its first-period output | `exercise_8_6_ii_gain` |
| p. 355 | Intuition: second-order loss vs first-order gain (firm 2 curtails); business-strategy interpretation | verbal |
| p. 322; p. 355 | Fixed cost of entry: firm 1 may push output beyond `(9 + 4λ)d/(18 − 8λ²)` to deter | `exercise_8_6_ii_fixed_cost` (precise version; the choice to deter is verbal) |
| p. 355 | Capacity accumulation and cost-reducing investment (Brander-Spencer 1983) serve the same purpose independently of pricing | verbal |
| p. 322 | Developing a clientele (preempting demand; imperfect information, switching costs) | verbal |
| p. 322 / fn 32 | Fat-cat effect: captive clientele, no price discrimination ⇒ intermediate price, higher with a larger captive clientele; less aggressive after entry (Schmalensee 1983, Baldini 1983, Fudenberg-Tirole 1984) | verbal (no model given) |
| p. 322 / fn 33, fn 34 | Network of exclusive franchises raises entrant's distribution costs (Salop-Scheffman 1983 "raise rivals' costs"; §4.6.2) | verbal (citation, cross-reference) |
| pp. 322-323 | Strategic place (§8.6.2); new product preemption, patents; preemption race | verbal |
| p. 323 | Problem of "apparently innocent" behaviour for antitrust | verbal |
| p. 323 / fn 35 | Direct ("innocent") vs strategic effects (next section) | verbal |

## §8.3 A taxonomy of business strategies (pp. 323-324)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 323 | Over-/underinvestment to be defined; Fudenberg-Tirole (1984), Bulow-Geanakoplos-Klemperer (1985b) framework | verbal (citations) |
| p. 323 / fn 36 | Terminology: strategic complements/substitutes (Bulow et al.), "animal" terms (Fudenberg-Tirole) | verbal (Ch 5's `StrategicComplements`, `StrategicSubstitutes` used) |
| p. 323 | Model: incumbent chooses `K₁`; firm 2 observes and enters or not; monopoly profit `Π¹ᵐ(K₁, x₁ᵐ(K₁))`; post-entry profits `Π¹(K₁, x₁, x₂)`, `Π²(K₁, x₁, x₂)` (entry cost in `Π²`), differentiable; unique post-entry Nash equilibrium `x*(K₁)` | `taxEntrant`, `taxIncumbent`, `TaxSecondStageNash`, `TaxUniqueSecondStage`, `HasTaxPartials`, `taxLin`, `taxLin_apply`, `tax_chain`, `tax_partial₁`, `tax_partial₂`; instances `tsd_quantity_nash`, `tsd_price_nash` |
| pp. 323-324 | Stability: sequential myopic adjustment `x₁ → R₂(x₁) → R₁(R₂(x₁)) → …` converges from any initial position | `IsStableAdjustment`, `taxAffine`, `taxAffine_iterate`, `tax_affine_stable_iff`, `tsd_quantity_stable` |
| p. 324 / fn 37 | Local stability condition `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂` (compare slopes at the equilibrium); citations | `footnote_8_37` (condition iff `R₁'R₂' < 1`), `footnote_8_37_stable` (iff stability when slopes have the same sign), `footnote_8_37_counterexample` (correction) |
| p. 324, Figure 8.8 | Stable second-period equilibria, strategic substitutes and complements | `figure_8_8` |
| p. 324 | claim_8_3_a: entry deterred iff `Π²(K₁, x*(K₁)) ≤ 0` (blockade included), accommodated iff `> 0` | `IsEntryDeterred`, `IsEntryAccommodated`, `IsEntryBlockaded`, `claim_8_3_a` |
| p. 324 | Assumption: `Π¹(K₁, x*(K₁))` and `Π¹ᵐ(K₁, x₁ᵐ(K₁))` strictly concave in `K₁`, `x*ᵢ` differentiable | hypotheses of `claim_8_3_b`, `footnote_8_38`, `footnote_8_44`; instance `tsd_quantity_overinvest` (`tax_quad_strictConcave`) |

## §8.3.1 Deterrence of entry (pp. 324-326)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 324 | claim_8_3_b: ignoring blockade, incumbent just deters, `Π²(K₁, x*(K₁)) = 0` | `IsOptimalDeterrence`, `claim_8_3_b`, `claim_8_3_b_instance` |
| p. 324 / fn 38 | Continuity of `Π¹, Π²` and uniqueness of `x*` give continuity of `x*(K₁)` (theorem of the maximum), so `Π²` continuous in `K₁` | `footnote_8_38_continuous` (compact Hausdorff action space, closed graph; departure), `footnote_8_38_instance` |
| p. 324 / fn 38 | If `Π² < 0` at the optimum the constraint is not binding locally, hence (concavity) not globally: entry blockaded | `footnote_8_38` |
| p. 324 | claim_8_3_c: `∂Π²/∂x₂ = 0` (envelope), `dΠ²/dK₁ = ∂Π²/∂K₁` (direct) `+ (∂Π²/∂x₁)(dx₁*/dK₁)` (strategic); often `∂Π²/∂K₁ = 0` | `claim_8_3_c`, `claim_8_3_c_noDirect` |
| p. 324 / fn 39 | Exceptions to `∂Π²/∂K₁ = 0` (input-price bidding, spillovers) | verbal |
| p. 325 | claim_8_3_d: tough iff `dΠ²/dK₁ < 0`, soft iff `> 0`; top dog, puppy dog, lean and hungry, fat cat; tough ⇒ overinvest (top dog) to deter, soft ⇒ underinvest (lean and hungry) | `IsInvestmentTough`, `IsInvestmentSoft`, `TaxStrategy`, `taxTopDog`, `taxPuppyDog`, `taxLeanHungry`, `taxFatCat`, `claim_8_3_d` (precise version: deterring set is an upper/lower set) |
| p. 325 / fn 40 | Open-loop benchmark: tough ⇒ entry-deterring `K₁` exceeds the open-loop level; conversely if soft | `footnote_8_40`, `footnote_8_40_deriv` (pinned down; departure) |
| p. 325 | Example: modified Spence-Dixit, `c₁(K₁)` with `c₁' < 0`, second-period Cournot, firm 1 maximises `q₁(P(q₁ + q₂*) − c₁)` | `tsdQ₁`, `tsdQ₂`, `tsdq₁`, `tsdq₂`, `tsdR₁q`, `tsdR₂q`, `tsd_quantity_nash`, `tsd_quantity_partials₁`, `tsd_quantity_partials₂`, `tsdq₁_hasDerivAt`, `tsdq₂_hasDerivAt`, `tsd_quantity_entrant`, `tax_affine_hasDerivAt` |
| p. 325 / fn 41 | In §8.2 `K₁` was capacity; what matters is that investment reduces marginal cost | verbal |
| p. 325 / fn 42 | Higher `K₁` shifts firm 1's reaction curve right (proof as monopoly price rises with marginal cost) | `footnote_8_42` |
| p. 325 | claim_8_3_e: with strategic substitutes, new equilibrium has higher `q₁*`, lower `q₂*`; investment makes firm 1 tough; top dog to deter | `tax_eqm_shift`, `claim_8_3_e` (general sign form, stability explicit), `claim_8_3_e_instance` (linear) |
| p. 325, Figure 8.9 | Reaction curve moves outward with lower marginal cost | `claim_8_3_e_instance`, `tsd_quantity_stable` |
| p. 325, Exercise 8.7 | Modified Spence-Dixit with price competition, differentiated substitutes, prices strategic complements: firm 1 must overinvest to deter (not blockaded) | `exercise_8_7` (general sign form), `exercise_8_7_instance` (linear demand `a − pᵢ + d pⱼ`, `0 < d < 2`), `tsdP₁`, `tsdP₂`, `tsdp₁`, `tsdp₂`, `tax_linear_br`, `tsdp_foc`, `tsd_price_nash`, `tsd_price_partials₁`, `tsd_price_partials₂`, `tsdp₁_hasDerivAt`, `tsdp₂_hasDerivAt`, `tsd_price_entrant` |
| p. 355, Answer 8.7 / Figure 8.22 | Lower marginal cost shifts `R₁` left; `p₁*` falls, hurting firm 2; overinvest | `exercise_8_7`, `exercise_8_7_instance` |
| pp. 325-326 | Example: clientele; direct effect `∂Π²/∂K₁ < 0`, strategic effect opposite (fat cat without price discrimination); overall sign ambiguous | `tax_clientele` (tough iff strategic effect `< −∂Π²/∂K₁`); economic mechanism verbal |
| p. 326 / fn 43 | Switching-cost literature (Schmalensee, Klemperer, Farrell-Shapiro, von Weizsäcker, frequent-flyer) | verbal (citations) |

## §8.3.2 Accommodation of entry (pp. 326-328)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 326 | claim_8_3_f: `dΠ¹/dK₁ = ∂Π¹/∂K₁` (direct, cost-minimising) `+ (∂Π¹/∂x₂)(dx₂*/dK₁)` (strategic); overinvest iff strategic effect positive | `claim_8_3_f`, `footnote_8_44` |
| p. 326 / fn 44 | Open-loop `K̄₁` solves `∂Π¹/∂K₁ = 0`; given concavity, optimal `K₁ > K̄₁` iff strategic effect positive | `tax_concave_compare`, `footnote_8_44`, instance `tsd_quantity_overinvest` (`K̄ = (a−c)/(3g−2) < K* = 4(a−c)/(9g−8)`) |
| p. 326 / fn 44 | Characterisation does not generalise when both firms invest in period 1 | verbal |
| p. 326 | claim_8_3_g: same nature (`∂Π¹/∂x₂`, `∂Π²/∂x₁` same sign); `dx₂*/dK₁ = R₂'(x₁*) dx₁*/dK₁`; `sign((∂Π¹/∂x₂)(dx₂*/dK₁)) = sign((∂Π²/∂x₁)(dx₁*/dK₁)) × sign(R₂')` | `tax_x₂_eq_R₂`, `claim_8_3_g` (departure: `K₁` enters `Π²` additively), `tsd_quantity_signRule` |
| p. 327 / fn 45 | With `∂Π²/∂K₁ = 0` toughness = sign of the deterrence strategic effect; otherwise taxonomy relative to that sign | `footnote_8_45`; second sentence: `claim_8_3_g` is stated with the strategic effect, valid for `Π² = Q + h(K₁)` |
| p. 327 | claim_8_3_h: four cases (tough/R'<0 top dog; tough/R'>0 puppy dog; soft/R'<0 lean and hungry; soft/R'>0 fat cat); firm 1 induces softer behaviour | `claim_8_3_h` |
| p. 327, Figure 8.10 | Optimal business strategies table (A, D) | `taxTable`, `figure_8_10`, `figure_8_10_correct` (derived from the sign rule) |
| p. 327 | Example: modified Spence-Dixit; quantity game: top dog for A and D | `tsd_quantity_topDog`, `tsd_quantity_overinvest` |
| p. 327 | Example: price game: puppy dog to accommodate, top dog to deter | `tsd_price_puppyDog`, `exercise_8_7_instance` |
| pp. 327-328 | Ch 5 interpretation: strong strategic investment when it lowers the cost of accumulating capacity rather than of producing | verbal |

## §8.3.3 Inducement of exit (p. 328)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 328 | claim_8_3_i: exit induced iff `Π²(K₁, x*(K₁)) ≤ 0` (`Π²` includes exit costs); taxonomy identical, "D or E" in figure 8.10 | `claim_8_3_i`, `taxTable` (`deter = true` read as D or E) |

## §8.4 Applications of the taxonomy: introduction (p. 328)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 328 | Applications treated informally; references for formal analyses | verbal |
| p. 328 / fn 46 | Shapiro (1986) list of applications | verbal (citation) |
| p. 328 | `K₁` any pre-date-2 action observed by firm 2 (MFC clause, presence in another market, quota/tariff/subsidy); prescription "higher `K₁` benefits/hurts firm 1" | verbal |
| p. 328 | Assumption: prices strategic complements, quantities strategic substitutes (discussed in §8.5) | verbal (instances: `appR` slope `d/2 > 0`; §8.3's `tsdQ`) |
| pp. 328-336 | The linear differentiated price duopoly used for Examples 4, 6-8 and Exercises 8.8-8.9 (demand `a − pᵢ + d pⱼ`), bridged to §8.3's `tsdP₁`, `tsdP₂` | `appProfit`, `appR`, `appNash`, `app_bridge`, `app_br`, `app_R_nash`, `app_nash_q`, `app_nash_eq_tsdp`, `app_nash_isNash`, `app_hasFDerivAt`, `app_leader_eq` |

## §8.4 Examples 1-3: capacity, differentiation, learning by doing (pp. 328-330)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 328 | Example 1: Ch 5 capacity-then-price game; small capacity softens rivals' pricing (puppy dog) | verbal (Ch 5 capacity games) |
| p. 328 / fn 47 | Gelman-Salop game: entrant chooses `K₂`, `p₂`; incumbent undercuts or serves efficient residual demand `D(p₁) − K₂`; firm 2 never prices above `pᵐ`; no-undercutting constraint `max_{p₁}(p₁ − c)[D(p₁) − K₂] ≥ (p₂ − c)D(p₂)`; judo economics | `gsInc`, `gsEnt`, `gs_residual_le`, `footnote_8_47` (linear demand; departure) |
| p. 329 | Wilson (1984) hotel quotation | verbal (quotation) |
| p. 329 | Example 2: principle of differentiation; direct (toward centre) vs strategic effect; locate farther from the centre than with the rival's price fixed; maximal differentiation; puppy dog (claim_8_4_b) | `claim_8_4_b` (via Ch 7's `eq_7_10`, `claim_7_1_i`, `claim_7_1_h_deriv`, `claim_7_1_h`) |
| p. 329 / fn 48 | With `K₁ = a`: direct effect `∂Π²/∂K₁ < 0` and `(∂Π²/∂p₁)(∂p₁*/∂K₁) < 0` | `footnote_8_48` |
| p. 329 / fn 49 | Citations (Spence, Fudenberg-Tirole, Stokey, Mookherjee-Ray, Arrow) | verbal (citation) |
| p. 329 | Example 3, quantity competition: specific learning, top dog under accommodation and deterrence | `lbd_quantity` (via §8.3's `tsdq₁`, `tsdq₂`, `taxTable`) |
| pp. 329-330 | Example 3, price competition, one firm at date 1: top dog to deter, puppy dog (high first-period price) to accommodate | `lbd_price` (via §8.3's `tsdp₁`, `tsdp₂`, `exercise_8_7_instance`) |
| p. 330 | claim_8_4_c: both firms in at date 1 under price competition: two opposing strategic effects, ambiguous | verbal |
| p. 330 | Summary: top dog to deter/induce exit and under quantities; may or may not under prices | verbal (`lbd_quantity`, `lbd_price`) |
| p. 330 / fn 50 | Lieberman (1984) evidence on diffusion | verbal (citation) |
| p. 330 | Spillovers: learning a public good, undersupplied; runs counter to top dog | verbal |
| p. 330 / fn 51 | Linear demand, quantity competition: first-period output decreases with the degree of diffusion (Fudenberg-Tirole 1983a) | OPEN: result only cited; the spillover model is not specified in the text |

## §8.4 Example 4: most-favored-customer clause (pp. 330-332)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 330 | MFC/price protection as commitment to a high price (Hay, Salop, Cooper) | verbal |
| p. 330 / fn 52 | GE/Westinghouse price protection, ended by antitrust settlement | verbal |
| pp. 330-331 | Envelope argument: raising `p₁` above `p₁*` with firm 2 reacting: second-order direct loss, first-order gain | `app_leader_gain`, `app_leader_gain_instance` |
| pp. 330-331 | claim_8_4_d: Stackelberg price leader chooses a price exceeding `p₁*` | `claim_8_4_d` (general: `p₁*` not optimal), `figure_8_11` (linear: every optimum exceeds `p*`) |
| p. 330, Figure 8.11 | Reaction curves `R₁`, `R₂`, `p₁*`, `p̊₁` | `figure_8_11` |
| p. 331 / fn 53 | Leading may not be desirable: `R(p) < p` for `p > p*`; `Π(R(p̊), p̊) > Π(p̊, p̊) > Π(p̊, R(p̊))` (claim_8_4_e) | `claim_8_4_e`, `claim_8_4_e_instance` |
| p. 331 | Model: two-period price game, linear costs, no discounting, Nash `(p₁*, p₂*)` each period; myopic buyers; `q̊₁ = D₁(p̊₁, p₂*)`; `Π̊¹` | `mfcProfit`, `app_period_payoffs` |
| p. 331 | claim_8_4_f: with protection the old Nash equilibrium is no longer an equilibrium (unilateral protection pays) | `claim_8_4_f_deviation` |
| p. 331 | claim_8_4_f: marginal profit discontinuous at `p̊₁`; `Π¹₁(p̊₁, p̊₂) = 0` implies `Π¹₁(p̊₁, p̊₂) + q̊₁ > 0` | `claim_8_4_f` |
| p. 331 | `R̊₁ = R₁` when `R₁(p₂) ≥ p̊₁`; at `p̊₂ − ε` firm 1 reacts by `p̊₁`; firm 1 cuts only for very low `p₂`; "discontinuous reaction curve" | `figure_8_12` (continuous kinked curve; correction), `claim_8_4_g_reaction` |
| p. 331 / fn 54 | Very low price `p̊₂'`: `Π¹(p̊₁, p̊₂') = max_{p₁≤p̊₁}[Π¹(p₁, p̊₂') − (p̊₁ − p₁)q̊₁]` | `footnote_8_54` |
| p. 331, Figure 8.12 | Second-period reaction curves with price protection | `mfcR`, `figure_8_12` |
| p. 332 | claim_8_4_g: for `p₁ < p̊₁`, `Π̊¹ = (p₁ − c)[D₁ + q̊₁] − (p̊₁ − c)q̊₁`; reaction for `D₁ + q̊₁` below `p̊₁`, for `D₁` above | `claim_8_4_g`, `claim_8_4_g_reaction` |
| p. 332 | claim_8_4_h: with `p̊₁` just above `p₁*`, second-period equilibrium `(p̊₁, R₂(p̊₁))`; firm 1 a Stackelberg leader; first-order gain exceeds second-order loss; rival gains more | `claim_8_4_h`, `claim_8_4_f_deviation` |
| p. 332 / fn 55 | Reaction curves for `D₁` and `D₁ + q̊₁` stay apart as `p̊₁ → p₁*` | `footnote_8_55` |
| p. 332 | Cooper (1986): in equilibrium one or both firms offer protection | OPEN: full game only cited (equilibrium of the protection-choice game not derived in the text) |
| p. 332 | Remark 1: why MFC clauses are not widespread (secrecy, design changes, antitrust, entry, war of attrition) | verbal |
| p. 332 / fn 56 | GE/Westinghouse price books | verbal |
| p. 332 / fn 57 | Capacity competition reverses results; price protection does not help look tough; unsolved | OPEN: the capacity/price/protection game is stated as unsolved in the text |
| p. 332 | Remark 2: Klemperer (1984) repeat-purchase discounts | verbal |
| p. 332 / fn 58 | Cross-reference to note 43 | verbal (cross-reference) |

## §8.4 Examples 5-7: multimarket, quotas, vertical control; Exercises 8.8-8.9 (pp. 332-333)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 332 | Example 5: economies of scope/scale or interdependent demands link markets | verbal |
| p. 332 / fn 59 | Cross-reference §8.6.2 | verbal (cross-reference) |
| pp. 332-333 | claim_8_4_i: quantity competition, decreasing returns: higher market-2 demand raises firm 1's marginal cost, lowers its market-1 output, firm 2 expands; total profit may fall | `mmProfit₁`, `mmProfit₂`, `mmq₁`, `mmx`, `mmq₂`, `claim_8_4_i` |
| p. 333 / fn 60 | Cross-reference to Exercise 5.5 | verbal (cross-reference) |
| p. 333 | Price competition with increasing returns: similarly; quantities + economies of scale or prices + decreasing returns: profit rises unambiguously | `claim_8_4_i_general`, `claim_8_4_i_general_instance` (sign version); price/increasing-returns case verbal |
| p. 333 | Example 6: trade policy as `K₁` (Exercise 8.4; citations) | verbal (citations) |
| p. 333 / fn 61 | Itoh-Kiyono (1987) | verbal (citation) |
| p. 333 | claim_8_4_j: export subsidy in Cournot makes the domestic firm a top dog, to its advantage | `claim_8_4_j` |
| p. 333 / Exercise 8.8, Answer p. 355 | "A foreign firm competing in prices suffers from facing a quota": false (puppy dog) | `quotaProfit`, `exercise_8_8` |
| p. 333 / Exercise 8.9, Answer p. 355 | A price floor on firm 1 may increase its profit; new equilibrium `(p₁* + ε, R₂(p₁* + ε))` | `exercise_8_9` (linear, global), `exercise_8_9_general` |
| p. 355, Figure 8.23 | `R₁`, `R₂`, `p₁*`, `p₁* + ε` | `figure_8_23` |
| p. 333 | Example 7: vertical control (Rey-Stiglitz, Bonanno-Vickers, McGuire-Staelin, Moorthy, Fershtman-Judd, Katz) | verbal (citations) |
| p. 333 / fn 62 | Review Exercise 19; Brander-Lewis debt as top dog; Mathewson-Winter | verbal (citations) |

## §8.4 Examples 8-9: tying, compatibility (pp. 333-336)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 333-334 | Model (Whinston 1987): market A monopolised, value `v`, unit mass; market B differentiated, `D₁ ≤ 1`; costs `c`, `c₁`; pure bundling or separate sale | `tieBundle`, `tieSeparate` |
| p. 334 | claim_8_4_k: for given `p₂` firm 1 does not gain from tying; `(v − c) + [(P₁* − v) − c₁]D₁ ≥ (P₁* − c − c₁)D₁` | `claim_8_4_k`, `claim_8_4_k_counterexample` (needs `v ≥ c`; correction) |
| p. 334 | Ch 4 caveat (a monopolist may gain from tying), Review Exercise 27 | verbal (cross-reference) |
| p. 334 | claim_8_4_l: fictitious price `p̃₁ = P₁* − v < p₁` for any `p₂`; bundling shifts firm 1's reaction westward; acts as a cost reduction `v − c`; formally a fixed investment, unprofitable absent strategic effects since `D₁ < 1` | `claim_8_4_l`, `claim_8_4_l_monotone`, `claim_8_4_l_instance`, `claim_8_4_k` (strict part) |
| pp. 334-335 | claim_8_4_m: bundle-then-price game: bundling hurts both firms under accommodation; no bundling = puppy dog | `tie_eqm_val`, `tieU₁`, `tieU₂`, `tieS₁`, `tieS₂`, `claim_8_4_m`, `claim_8_4_m_instance` |
| p. 335 | claim_8_4_m: with deterrence/exit inducement bundling may be profitable (top dog); firm 1 cannot underinvest in bundling | `claim_8_4_m_deter` (bundling deters for a range of entry costs); profitability verbal |
| p. 335 / fn 63 | Cross-reference to Example 9 | verbal (cross-reference) |
| p. 335 | Whinston: technological precommitment to bundling can foreclose | verbal |
| p. 335 | Example 9 model (Matutes-Regibeau 1986): unit square, firms at `(0,0)` and `(1,1)`, generalised prices `p̃₁ = p₁ + t(x₁ + y₁)`, `p̃₂ = p₂ + t[(1 − x₁) + (1 − y₁)]`, mix-and-match under compatibility, demand `q = a − bp̃` | `mrDist`, `mrSysPrice`, `figure_8_13` |
| p. 335, Figure 8.13 | Unit square, locations, distances | `figure_8_13` |
| p. 335 / fn 64 | Downward-sloping demand at a location from heterogeneous tastes | verbal |
| p. 336, Figure 8.14 | Demand regions: diagonal split (incompatibility), four quadrants (compatibility), market covered | `figure_8_14`, `mr_component_cost` |
| p. 336 | claim_8_4_n (i): compatibility raises demand (NW and SE consumers better suited) | `claim_8_4_n` |
| p. 336 | claim_8_4_n (ii): compatibility softens price competition (cut in `p₁ˣ` benefits `X₁Y₂`, part accrues to firm 2); common interest in compatibility | `claim_8_4_n_spillover`; unit-demand equilibria `mrF` (derived from Lebesgue measure on the square: `mr_slice_volume`, `mr_integral_clamp`, `mrF_volume`, `mr_incompat_demand_volume`), `mrF_symm`, `mrIncProfit`, `mr_incompat_nash`, `mrCompProfit₁`, `mrCompProfit₂`, `claim_8_4_n_unitDemand` |
| p. 336 | Matutes-Regibeau equilibrium with downward-sloping demand `q = a − bp̃` | OPEN: equilibrium only cited, no derivation or closed form in the text; with `q = a − bp̃` firm demands are integrals of `a − bp̃` over price-dependent regions (piecewise cubic in prices) and the compatible game couples the `X` and `Y` markets through `p̃`; proved only for unit demand (`b = 0`) |
| p. 336 / fn 65 | Ch 4 complementary producers; incompatible systems substitutes | verbal (cross-reference) |
| p. 336 / fn 66 | Welfare ambiguous: `X₁Y₁`/`X₂Y₂` buyers pay more; mixers get a better system at a higher price | `footnote_8_66` (unit-demand equilibria) |
| p. 336 | Remark: with deterrence/exit, incompatibility may be used (Whinston) | verbal |
| p. 336 / fn 67, fn 68 | IBM allegation; Ordover-Willig (1981) | verbal (citations) |

## §8.5 Epilogue: prices versus quantities (pp. 336-337)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 336 | Examples 1-9 assume prices strategic complements, quantities substitutes; two-period price games more collusive, quantity games more competitive | verbal |
| p. 336 / fn 69 | Maskin-Tirole (1987, 1988b): cross-partial `Πⁱᵢⱼ`, collusive price outcome, more competitive than Cournot | verbal (citation) |
| pp. 336-337 | Deterrence/exit inducement differ less between price and quantity games: reducing costs hurts the rival in both | `claim_8_3_e_instance`, `exercise_8_7_instance` |
| p. 337 | claim_8_5_a: `Πⁱ = qᵢP(qᵢ + qⱼ) − Cᵢ(qᵢ)`, `Πⁱᵢⱼ = P' + qᵢP''`; `P' < 0` and `P'' ≤ 0` give strategic substitutes; may fail for convex `P` | `claim_8_5_a`, `claim_8_5_a_sign`; failure: `claim_8_5_b` |
| p. 337 / fn 70 | `P = (q₁ + q₂)^{−α}`, `0 < α < 1`: `Πⁱᵢⱼ ∝ α − qⱼ/qᵢ` | `footnote_8_70` |
| p. 337 / fn 70 | claim_8_5_b: big/small firm: complements for one, substitutes for the other; small firm's output raises big firm's reaction | `claim_8_5_b` (cross-partial signs; reaction slope via Ch 5's `claim_introII_e`) |
| p. 337 | claim_8_5_c: `Πⁱ = pᵢDᵢ − Cᵢ(Dᵢ)`, `Πⁱᵢⱼ = ∂Dᵢ/∂pⱼ + (pᵢ − Cᵢ')∂²Dᵢ/∂pᵢ∂pⱼ − Cᵢ''(∂Dᵢ/∂pᵢ)(∂Dᵢ/∂pⱼ)` | `claim_8_5_c` |
| p. 337 | claim_8_5_d: linear demand `a − bpᵢ + dpⱼ`, constant MC: `Πⁱᵢⱼ = d`; `d > 0` complements, `d < 0` substitutes | `claim_8_5_d` |
| p. 337 | claim_8_5_e: demand substitutes, `pᵢ − Cᵢ' > 0` from the FOC, `∂²Dᵢ/∂pᵢ∂pⱼ ≥ 0` suffice for strategic complements near a price equilibrium | `claim_8_5_e` (adds `Cᵢ'' ≥ 0`; correction), `claim_8_5_e_nhds`, `ceDemand`, `ceCost`, `ceProfit`, `claim_8_5_e_counterexample` |
| p. 337 / fn 71 | Goods not strategic complements over the whole range (Maskin-Tirole 1988b): `Πⁱⱼ` non-monotonic in `pᵢ`; reaction curves monotone in quantity games, nonmonotonic in price games | verbal (informal; no demand system specified) |

## §8.6 introduction and §8.6.1.1 Wasteful rent dissipation (pp. 338-340)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 338, §8.6 | Purposes of the supplementary section; §8.6.1 follows Fudenberg-Tirole 1986, 1987 | verbal |
| p. 338 / fn 72 | Readers may skip §8.6.1 on a first reading | verbal |
| p. 338, §8.6.1 | Commitment value of capital rises with lifetime and disposal cost; two polar cases | verbal |
| p. 338, §8.6.1.1 | Natural-monopoly models; very short commitments give almost no profit (Posner's rent dissipation); wastefulness depends on excess capacity | verbal (precise content: `eq_8_5`) |
| p. 338 | Eaton-Lipsey model: unit of capital, cost `f` per unit time, durability `H`, installation cost `∫₀ᴴ f e^{−rt}dt = f(1 − e^{−rH})/r` | `elUnitCost`, `elUnitCost_eq` |
| p. 338 / fn 73 | "One-horse shay" depreciation | verbal |
| p. 338 | `Π̃ᵐ = max_q[P(q)q − cq]`, `f < Π̃ᵐ < 2f`; Bertrand duopoly loses `f` each; `Π̃ᵐ < 2f` gives a negative net profit for some firm under any duopoly | verbal (assumption carried as hypotheses `f < Pm < 2f`) |
| p. 339 | Markov strategies (state = number and age of plants); incumbent buys a second unit `Δ (< H/2)` years before depreciation; entrant enters iff the single unit is older than `H − Δ` | verbal (`claim_8_6_b`, `figure_8_15`) |
| p. 339, Fig. 8.15 | Incumbent's investment path: units at `0, H − Δ, 2(H − Δ), …`, each lasting `H`; at most two units at a time, two during `[(n+1)(H − Δ), n(H − Δ) + H)` | `figure_8_15` |
| p. 339, (8.1) | `V = ∫₀^∞Π̃ᵐe^{−rt}dt − (∫₀ᴴfe^{−rt}dt)(1 + e^{−r(H−Δ)} + ⋯) = Π̃ᵐ/r − (f/r)(1 − e^{−rH})/(1 − e^{−r(H−Δ)})` | `elV`, `el_integral_Ioi`, `el_tsum`, `eq_8_1` |
| p. 339 | Entrant preempts just before the second unit; incumbent stays `Δ` more years; entrant's value `V − ∫₀^Δ Π̃ᵐe^{−rt}dt = V − Π̃ᵐ(1 − e^{−rΔ})/r` | `elEntrant`, `claim_8_6_a` |
| p. 339, (8.2) | Deterrence with `Δ` as small as possible: `V − Π̃ᵐ(1 − e^{−rΔ})/r = 0`; unique solution `Δ ∈ (0, H)` for `f < Π̃ᵐ` | `elDelta`, `el_exp_delta`, `eq_8_2`, `eq_8_2_unique` |
| p. 339, (8.3) | (8.2) ⟺ `Π̃ᵐ/f = (1 − e^{−rH})/(e^{−rΔ} − e^{−rH})` | `eq_8_3`, `el_exp_sub` |
| p. 339 | Under `f < Π̃ᵐ < 2f`, (8.3) implies `Δ < H/2` (and `Δ > 0`) | `claim_8_6_b` |
| p. 339 | First-order Taylor as `H → 0`: `Π̃ᵐ/f ≃ H/(H − Δ)` (as a limit) | `claim_8_6_c`, `el_hasDerivAt_log` |
| p. 340, (8.4) | `Δ/H ≃ 1 − f/Π̃ᵐ` (limit `H → 0⁺`) | `eq_8_4`, `el_tendsto_ratio` |
| p. 340 | Incumbent holds two units `Δ/(H − Δ) ≃ (Π̃ᵐ − f)/f` of the time | `claim_8_6_d`, `figure_8_15` |
| p. 340, (8.5) | `V ≃ 0` (limit `H → 0⁺`): monopoly rent dissipated | `eq_8_5`, `el_delta_tendsto_zero` |
| p. 340 | Posner's wasteful rent dissipation exactly: monopoly price, zero profit; welfare loss = consumer-surplus triangle + net monopoly profit `Π̃ᵐ − f`; rent dissipation through excess capital | verbal |

## §8.6.1.1 Contestability (pp. 340-341)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 340 | Maskin-Tirole (1988a) model: discrete time, capacities locked two periods, `Π̃(Kᵢ, Kⱼ)` decreasing in `Kⱼ` with negative cross-partial, `δ = e^{−rT}`, alternating moves, fixed cost `f(1 + δ)`, `Π̃ᵐ = max_K[P(K)K − (c + c₀)K]`, `f < Π̃ᵐ < 2f` | `mtProfit` (capacity-fully-used form; general `Π̃` abstract in `eq_8_6`, `claim_8_6_f`) |
| p. 340 / fn 74 | Poisson commitments: recursion `V¹ = max{(Π¹ − f)Δt + λΔtW¹e^{−rΔt} + (1 − λΔt)V¹e^{−rΔt}}` and its exact solution for each `Δt` | `pcRate`, `pcRate_pos`, `footnote_8_74` |
| p. 340 / fn 74 | Limit `V¹(K₂) = max_{K₁}((Π¹ − f)/(λ + r) + (λ/(λ + r))W¹(K₁))`; equivalent to the discrete model with `Π̂¹ = Π¹/(λ + r)`, `δ = λ/(λ + r)` | `footnote_8_74_limit`, `footnote_8_74_sup` |
| p. 340 / fn 75 | Endogenous timing with two-period lock-in gives the same symmetric equilibrium | OPEN: cited (no proof in the text); endogenous-timing game not modelled |
| p. 341 / fn 76 | Markov = no dependence on payoff-irrelevant history | verbal |
| p. 341 | Unique symmetric equilibrium; for `δ` large one firm at `K*`, entry iff rival's capacity `< K*`, entrant accumulates `K*` | OPEN: cited (Eaton-Lipsey 1980, Maskin-Tirole 1988a); equilibrium existence/uniqueness not proved |
| p. 341 | Entrant's first-period loss `Π̃(K*, K*) − f < 0` since `2Π̃(K, K) ≤ Π̃ᵐ < 2f` | `claim_8_6_e_loss` |
| p. 341, (8.6) | `[Π̃(K*, K*) − f] + (δ/(1 − δ))[Π̃(K*, 0) − f] = 0`; future profits `δ[Π̃(K*, 0) − f] + δ²[⋯] + ⋯ = δ[Π̃(K*, 0) − f]/(1 − δ)` | `mt_tsum`, `eq_8_6` |
| p. 341, Fig. 8.16 | Reaction `R(Kⱼ) = K*` for `Kⱼ < K*`, `0` for `Kⱼ ≥ K*` | `mtReaction`, `figure_8_16` |
| p. 341 | Incumbent just deters; `K* > Kᵐ`; limit pricing, price below monopoly price | verbal (`K* > Kᵐ` near `δ = 1` in `claim_8_6_f_instance`) |
| p. 341 / fn 77 | Two asymmetric Markov-perfect equilibria for short commitments (unconstrained monopolist reacting to entry as if the entrant will exit) | OPEN: cited, not proved |
| p. 341 | `δ → 1`: `Π̃(K*, 0) − f → 0`, `K*` exceeds `Kᵐ` | `claim_8_6_f`, `claim_8_6_f_instance`, `mtKst` |
| p. 341 | Rent dissipation not wasteful if `K*` used; contestable outcome; `K*` used if `c₀` large relative to `c` (Ch 5); smaller `δ`: entry blockaded | verbal |

## §8.6.1.1 No fixed cost: the dynamics of Cournot competition (pp. 341-343)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 342 | Maskin-Tirole (1987) / Cyert-DeGroot model, `f = 0`, alternating two-period commitments, `Σδˢ Πⁱ`, `Πⁱᵢᵢ < 0`, `Πⁱⱼ < 0`, `Πⁱᵢⱼ < 0`; Markov perfect equilibrium `(R₁, R₂)` | `IsCapMPE` |
| p. 342, (8.7) | `V¹(K₂) = max_K{Π¹(K, K₂) + δW¹(K)}` | `eq_8_7` |
| p. 342, (8.8) | `R₁(K₂)` maximises `Π¹(K, K₂) + δW¹(K)` | `eq_8_8` |
| p. 342, (8.9) | `W¹(K₁) = Π¹(K₁, R₂(K₁)) + δV¹(R₂(K₁))`, similarly for firm 2 | `eq_8_9` |
| p. 342 | Equilibrium conditions characterise optimality (unimprovability) | `capRival`, `capStage`, `capMPE_telescope`, `capMPE_optimal`, `capMPE_zero_instance`; with `V¹` only bounded below: `capMPE_optimal_of_bddBelow`, instance the quadratic linear equilibrium `claim_8_6_h_optimal` |
| p. 342, (8.10) | `R₁(K₂)` better response to `K₂` than `R₁(K̃₂)` | `eq_8_10` |
| p. 342, (8.11) | `R₁(K̃₂)` better response to `K̃₂` than `R₁(K₂)` | `eq_8_11` |
| p. 342, (8.12) | Sum of (8.10), (8.11): cross-difference `≥ 0` | `eq_8_12` |
| p. 342, (8.13) | `∫_{K̃₂}^{K₂}∫_{R₁(K̃₂)}^{R₁(K₂)} Π¹₁₂(x, y)dxdy ≥ 0` | `eq_8_13_identity`, `eq_8_13` |
| p. 342 | `Π¹₁₂ < 0` ⇒ `R₁(K₂) ≤ R₁(K̃₂)` if `K₂ > K̃₂`: Markov reaction curves downward sloping (same technique as incentive compatibility) | `claim_8_6_g`, `claim_8_6_g_crossDiff` |
| p. 342 / fn 78 | Differentiable solutions: difference-differential equations, hard in general, easy for quadratic profits | verbal |
| p. 342 | Quadratic `Πⁱ = Kᵢ(d − Kᵢ − Kⱼ)`: linear solution `R₁ = R₂ = R`, `R(K) = a − bK` | `cqProfit`, `cqQuartic`, `cqA`, `cqW1`, `cqW2`, `cqBeta`, `cqW0`, `cqV0`, `cqV`, `cqW`, `cq_isCapMPE`, `cqQuartic_strictAnti`, `cq_root`, `cq_den_pos`, `claim_8_6_h` |
| p. 342 | The linear solution is the limit of finite-horizon reaction functions as the horizon → ∞ | `IsCapFHEqm`, `CapFHState`, `capFH`, `capFHR`, `capFHV`, `capFHW`, `capFHg`, `capFH_tendsto_zero`, `claim_8_6_h_limit` |
| p. 342 / fn 79 | Finite-horizon solutions: linear, slopes in `[−1/2, 0]`, intercepts in `[0, d]`; backward induction a contraction; fixed point satisfies (8.7)-(8.9) | `capFHStep`, `capFH_bellman_V`, `capFH_bellman_W`, `CapFHBounds`, `capFH_bounds`, `footnote_8_79` (solution, unique maximisers, slopes in `[−1/2, 0)`, intercepts in `[0, d]`), `footnote_8_79_unique`, `footnote_8_79_contraction`, `claim_8_6_h_limit` (fixed point = `claim_8_6_h`'s MPE) |
| p. 343, Fig. 8.17 | Dynamic reaction functions vs static `Rˢ`; steady state `E` beyond Cournot `C`; adjustment path | `figure_8_17` |
| p. 343 | `δ = 0`: myopic, `R(K) = d/2 − K/2` maximises `K̃(d − K − K̃)`, `a = d/2`, `b = 1/2`; tâtonnement; steady state Cournot `C` | `claim_8_6_i`, `cq_iterate`, `cq_stable` |
| p. 343 | "It can be shown": as `δ` increases the steady state `K = a − bK = a/(1 + b)` increases away from Cournot; dynamically stable | `claim_8_6_j`, `cq_steady`, `claim_8_6_j_mono` |
| p. 343 | Moral: strategic substitutes ⇒ downward-sloping reaction curves ⇒ strategic overinvestment (symmetric Stackelberg leadership) | verbal (`claim_8_6_g`, `claim_8_6_j`) |

## §8.6.1.2 Long-term capital-accumulation games (pp. 343-346)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 343 | Spence (1979) / Fudenberg-Tirole (1983b) model: `Πⁱ(K₁, K₂)`, `K̇ᵢ = Iᵢ`, `0 ≤ Iᵢ ≤ Īᵢ`, irreversible, no depreciation, start at 0, objective `∫₀^∞[Πⁱ − Iᵢ]e^{−rt}dt` | `IsInvestPath`, `rampPath`, `rampPath_isInvestPath`, `investPath_ss_nonneg` |
| p. 344 | Limit `r → 0`: time-average payoffs, objective `Πⁱ(K₁ˢˢ, K₂ˢˢ)`, investment cost ignored | `claim_8_6_k` |
| p. 344 / fn 80 | Discounting case: Fudenberg-Tirole 1983b, Nguyen 1986 | verbal (citation) |
| p. 344 / fn 81 | The analysis follows Fudenberg-Tirole 1986, pp. 8-13 | verbal (citation) |
| p. 344 | Precommitment (open-loop) equilibria = static Cournot-Nash in steady-state capitals with larger strategy space; each invests until marginal productivity is zero; equilibrium at `C`; many paths are equilibria | `OLStrat`, `olSS`, `olRamp`, `claim_8_6_l`, `claim_8_6_l_cournot` |
| p. 344, Fig. 8.18 | Steady-state reaction curves `R₁`, `R₂`, `C`, IGP, Stackelberg points `S₁`, `S₂` | `figure_8_18` |
| p. 344 | Kreps-Spence (1984) quotation on precommitment | verbal (quotation) |
| p. 344 | Closed-loop Markov strategies `Iᵢ(K₁(t), K₂(t))`; Markov perfect equilibrium = closed-loop Nash from every initial state | OPEN: the closed-loop differential game (existence of state trajectories under discontinuous feedback strategies) is not formalised |
| pp. 344-345, Fig. 8.19 | A bang-bang Markov perfect equilibrium; firm 1 reaches `S₁` only with a head start, else firm 2 reaches `R₂` first; initial conditions have permanent impact | Partly: `claim_8_6_m_headstart` (head-start condition `K₁⁰ − K₂⁰ > 1/4` for equal maximal rates, `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`); OPEN: that the depicted strategies form a Markov perfect equilibrium |
| p. 345 | Non-uniqueness: stopping at `A` enforced by the threat of moving to `B`; Markov restriction does not greatly restrict equilibria | Partly: firm 1 prefers the status quo at `A` to any further investment (`claim_8_6_n_status_quo`, `claim_8_6_n_instance`); OPEN: the equilibrium supporting `A` |
| p. 345 / fn 82 | Fudenberg-Tirole (1983b) early-stopping equilibrium selected by eliminating Pareto-dominated equilibria; symmetric case = joint profit maximum; MacLeod (1985) | OPEN: cited |
| p. 345 | Hanig (1985), Reynolds (1987): `Πⁱ = Kᵢ(1 − Kᵢ − Kⱼ)`, `C(I) = cI²/2`, `K̇ᵢ = Iᵢ − μKᵢ`, linear Markov strategies `Iᵢ = −αKᵢ − βKⱼ + γ`; steady-state capital strictly exceeds Cournot | OPEN: cited; requires the closed-loop linear-quadratic differential game (existence of a stabilising solution of the coupled Riccati system for `α`, `β`, `γ`, and that linear feedback strategies are mutual best responses among all closed-loop strategies), none of which the text derives |
| p. 345 / fn 83 | Differential-games references (Starr-Ho 1969, Fudenberg-Tirole 1986); differentiability rules out early-stopping equilibria | verbal (citation) |
| pp. 345-346 | Markov dynamic competition: collusion under prices (Ch 6), competition under capacities | verbal |
| p. 345 / fn 84 | Multiplicity caveat; nondifferentiable collusive equilibria (note 82) | verbal |
| p. 346 | Stackelberg-Spence-Dixit: low fixed costs ⇒ limit expansion, large fixed costs/indivisibilities ⇒ deterrence; confirmed by the dynamic models | verbal |

## §8.6.2.1 Product proliferation and preemption (pp. 346-349)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 346, §8.6.2 | Stackelberg-Spence-Dixit recap: low fixed costs and no indivisibilities give limitation of entry, large fixed costs or indivisibilities give deterrence | verbal (see §8.2) |
| p. 346, §8.6.2 | Indivisibilities (plants, products, locations): first-mover advantage becomes preemption "with a vengeance"; a little delay may allow entry | verbal |
| p. 346 / fn 85 | A similar phenomenon occurs in an investment game with a fixed cost of entry | verbal |
| p. 346, §8.6.2 | Preemption here does not physically deter entry; exclusionary investments in Ch 10; foci: timing and persistence of monopoly | verbal |
| p. 346, §8.6.2.1 | Firms pack the product space; Scherer (GM 1921, Swedish Tobacco 1961), Schmalensee (1978) cereals (80 brands 1950-72, 85 percent) | verbal (empirical) |
| p. 346, §8.6.2.1 | Schmalensee (1978): in a circular location model a cartel crowds the product space to make entry unprofitable and it pays to do so (claim_8_6_p) | OPEN: cited result; the circular cartel product-choice model is not given in the book |
| p. 346, §8.6.2.1 | Schmalensee's model is static; later models make demand grow or costs fall and the introduction date a choice | verbal |
| p. 347 | Eaton-Lipsey (1979), Gilbert-Newberry (1982), Gilbert-Harris (1984) persistence results | verbal (citations) |
| p. 347 / fn 86 | Precursors (Hay, Prescott-Visscher, Rothschild; Gabszewicz-Thisse); Bonanno (1987): sequential entry with several stores, firm 1 deters entry, for some parameters by relocation rather than proliferation | OPEN: cited result (Bonanno 1987); the model is only sketched |
| p. 347 / fn 87 | Rao-Rutenberg (1979) on the timing of plant installation | verbal (citation) |
| p. 347 / fn 88 | Analysis follows Fudenberg-Tirole (1986), Eaton-Lipsey (1979) | verbal (citation) |
| p. 347 | Model: linear city of length 1, two store locations, continuous time, density 1 until `T` then 2, building cost `f`, no exit; flows `Π₀ᵐ`, `Π₁ᵐ`, `Πᵈ`, doubled after `T`; `Π₁ᵐ > Π₀ᵐ`, `Π₁ᵐ > 2Πᵈ` | `pvFlow`, `pvTail`, `ppL₁`, `ppF₁`, `ppL₂`, `ppF₂` (flows `P0`, `P1`, `Pd`) |
| p. 347 | Building where the rival already has a store gives zero profit (Bertrand) and is not considered | verbal (precise instance in §8.6.2.2: `mp_nash`) |
| p. 347 | Unit demands, `s̄ > 2t`, `c = 0`: `Π₀ᵐ = s̄ − t`, `Π₁ᵐ = s̄ − t/2`, `Πᵈ = t/2`; both inequalities hold (claim_8_6_q) | `claim_8_6_q` (`mono1Profit`, `mono2Profit`, `mono2Right`, `mono1_demand`, `mono2_bound`, `pp_vol_le_of_sub`) |
| p. 347 | `L_i(t₁)`, `F_i(t₁)` for `t₁ < T` as the displayed integrals | `ppL₁`, `ppF₁`, `ppL₂`, `ppF₂`; closed forms `pvFlow_eq`, `pvTail_eq`, `ppL₁_of_le`, `ppF₁_of_le`, `ppL₂_of_le` |
| p. 348 | For `t₁ > T`, `L_i`, `F_i` "in a similar way" | `ppL₁`, `ppF₁`, `ppL₂` (second branch); `ppL₁_of_ge`, `ppF₁_of_ge`, `ppL₂_of_ge` |
| p. 348 | Assumption `2Πᵈ/r > f > Πᵈ/r` and its interpretation | hypotheses of `claim_8_6_r` (`pp_rf`, `pp_rf2`); interpretation verbal |
| p. 348 | Absent a preemptive threat firm 2 invests exactly at `T` (`L₂` maximal at `T`) (claim_8_6_r) | `claim_8_6_r`, `ppL₂_pos_of_ge` |
| p. 348 | `T₂ < T` with `L₂(T₂) = F₂(T₂) = 0` | `ppT₂`, `ppT₂_spec`, `ppT₂_lt`, `ppT₂_pos`, `claim_8_6_T2` (under `f > Πᵈ(1 + e^{−rT})/r`), `claim_8_6_T2_necessary`, `claim_8_6_T2_printed_false` (correction) |
| p. 348 | `L₂(t₁) > F₂(t₁)` iff `t₁ > T₂`; `L₁(t₁) > F₁(t₁)` for `t₁ ≥ T₂` using `Π₁ᵐ − Πᵈ > Πᵈ` (claim_8_6_s) | `claim_8_6_s`, `ppL₂_eq_T₂`, `pp_L₂_lt_L₁_sub_F₁` |
| p. 348 | If `Π₁ᵐ − Π₀ᵐ < rf`, absent a threat firm 1 does not invest before `T`; `L₁` increasing before `T` (claim_8_6_t) | `claim_8_6_t` |
| p. 348 / fn 89 | Satisfied in the example: `Π₁ᵐ − Π₀ᵐ = t/2 = Πᵈ < rf` | `footnote_8_89` |
| p. 348, Figure 8.20 | `L₁`, `F₁`, `L₂`, `F₂` against `t₁`: `L₂` peaks at `T`, crosses `F₂ = 0` at `T₂`; `L₁ > F₁` after `T₂`; `L₁` rising to `T` | `figure_8_20` |
| p. 348 | Backward induction: preemptive spiral stops at `T₂`; firm 1 preempts just before `T₂` and keeps its monopoly; preemption before the population increase, at the first date the entrant would enter (claim_8_6_u) | `claim_8_6_u` (the leader/follower inequalities), `claim_8_6_u_instance`; the equilibrium itself: fn 90 |
| p. 348 / fn 90 | The reasoning is loose; correct formalisation with distributional strategies as limits of discrete time (Fudenberg-Tirole 1985, Simon-Stinchcombe 1986, Simon 1987) | OPEN: needs continuous-time timing games with distributional strategies (cited, not in the book) |
| pp. 348-349 | Efficiency effect `Π₁ᵐ ≥ 2Πᵈ` (a monopolist can replicate the duopolists); incumbent's loss `Π₁ᵐ − Πᵈ` exceeds entrant's gain `Πᵈ` (claim_8_6_v) | `claim_8_6_v` (`duoProfitL`, `duoProfitR`) |
| p. 349 | Rent dissipated, not fully, by investing early; socially wasteful (Eaton-Lipsey 1980); planner would eliminate the threat (claim_8_6_w) | `claim_8_6_w`, `ppWelfare` |
| p. 349 / fn 91 | Flow welfare gain of the store before `T` is `t/2 − t/4 = t/4`; flow store cost `rf > Πᵈ = t/2 > t/4` | `footnote_8_91` |
| p. 349 | Preemption and war of attrition as "games of timing" (Katz-Shapiro 1984) | verbal |

## §8.6.2.2 Is spatial preemption credible? (pp. 349-350)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 349 | Investment preempts only with commitment (Judd 1985); a multiproduct firm has more incentive to quit a market where a low price depresses demand for its other goods | verbal (precise instance: `claim_8_6_x`) |
| p. 349 | Model: incumbent with stores at both ends, entrant at the right end; Bertrand at the right end gives price `c`; firm 1 earns a positive profit at its left store; no recoup of `f`, no exit cost | `mpShare`, `mpLeft`, `mpLeft_eq`, `mpProfit₁`, `mpProfit₂`, `mp_share_term`, `mp_nash`; `exitPay₁`, `exitPay₂` |
| pp. 349-350 | Firm 2 has little incentive to exit; firm 1 gains by exiting (duopoly price `c + t > c`); exiting weakly dominated for firm 2; firm 1 exits immediately, firm 2 stays: duopoly (claim_8_6_x) | `claim_8_6_x`, `exit_game` |
| p. 350 / fn 92 | Weak dominance: by charging `c` firm 2 guarantees zero; trembling-hand perfection rules out weakly dominated strategies; with partial recoup exit is no longer weakly dominated but firm 1 still gains more by exiting | `footnote_8_92` |
| p. 350 / fn 92 | With reentry allowed a more sophisticated argument gives the same outcome | OPEN: the reentry game is not specified |
| p. 350 / fn 92 | With partial recoup the exit game is a war of attrition; in its mixed-strategy equilibrium firm 2's exit probability exceeds firm 1's | OPEN: the text does not specify the recoup share, the timing or firm 1's flow profit with two stores, so the war of attrition's payoffs (and the mixed-strategy hazard comparison) cannot be stated from the book |
| p. 350 | Overall game: firm 1 never enters the right end; firm 2 enters at `T`; no preemption (claim_8_6_y) | `claim_8_6_y`, `ppBuildExit` |
| p. 350 | Small exit costs and product substitution may prevent credible preemption through proliferation | verbal (precise instance: `exercise_8_10_iv_exit_cost`) |

## Exercise 8.10 (p. 350; Answer p. 355)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 350, Exercise 8.10 | Apples and oranges at the ends of `[0, 1]`, utility `s̄ − tx² − p₁` / `s̄ − t(1 − x)² − p₂`, unit cost `c` | Ch 7 `quadCost`, `coveredDemand`; `mpLeft_eq` |
| p. 350, Exercise 8.10 (i) | `D₁ = (p₂ − p₁ + t)/2t`, `D₂ = (p₁ − p₂ + t)/2t` for `|p₂ − p₁| ≤ t` | `exercise_8_10_i` (via `claim_7_1_a`) |
| p. 350, Exercise 8.10 (ii) | Bertrand equilibrium and profits (`c + t`, `t/2`) | `exercise_8_10_ii` (via `eq_7_1`, `eq_7_2`) |
| p. 350, Exercise 8.10 (iii) | Both sell oranges: orange price `c`, `p₁ = c + t/2`, `Π¹ = t/8`, a quarter of (ii) | `exercise_8_10_iii` |
| p. 350, Exercise 8.10 (iii) | "Explain" | `exercise_8_10_iii_explain`, `apple_value` (apple profit is the best-reply value `(q + t − c)²/8t` of the orange price `q`; orange price `c + t` → `c`; margin and apple sales each halve) |
| p. 350, Exercise 8.10 (iv) | Which firm exits the orange market: firm 1 gains `3t/8`, firm 2 nothing; firm 2 enters if its entry cost does not exceed `t/2` | `exercise_8_10_iv`, `exercise_8_10_iv_printed_false` (correction) |
| p. 350, Exercise 8.10 (iv) | Conclusion on sunk and exit costs and entry deterrence by proliferation | `exercise_8_10_iv_exit_cost` (threshold `3t/8r` on firm 1's exit cost: below it entry and exit, above it deterrence), `exercise_8_10_iv_zero_exit_cost`, `exercise_8_10_iv_blockaded`, `prolif_stay_dominant`, `IsProlifSPE` |

## §8.6.2.3 Do monopolies persist? (pp. 350-352)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 350 | Efficiency effect: an incumbent has more incentive to deter than an entrant to enter; not sufficient in general (few pure monopolies) | verbal (precise: `claim_8_6_v`) |
| p. 350 / fn 93 | Big firm need not have more incentive to preempt: Cournot duopoly, costs `1` and `3`, innovation with cost `2`; firm 2 may have more incentive; from an unconstrained monopoly the efficiency effect prevails | `footnote_8_93` (with `P = 10 − Q`), `pp_cournot_lin` |
| p. 350 / fn 93 | Leung (1984), Kamien-Tauman (1983) | verbal (citations) |
| p. 351 | Preemption must be effective (property right or commitment to fierce competition); Stackelberg without fixed costs: deterrence only by serving the market at marginal cost, so the leader does not deter | verbal (see §8.2, `claim_8_2_d`) |
| p. 351 | Investment without commitment value (product dropping, §8.6.2.2) | verbal (precise: `claim_8_6_x`) |
| p. 351 / fn 94 | Technology must be deterministic; Ch 10: random preemption date, replacement effect | verbal |
| p. 351 | (1) The incumbent may not possess the entrant's technology | verbal |
| p. 351 | (2) The incumbent may not have time to preempt | verbal |
| p. 351 | Linear city with two locations and simultaneous entry: two pure-strategy equilibria (incumbent alone builds; entrant alone builds) (claim_8_6_z) | `claim_8_6_z`, `entryPay`, `entry_pure` |
| p. 351 / fn 95 | A third, mixed-strategy equilibrium with both firms indifferent | `footnote_8_95`, `mixPay`, `entry_mixed` |
| p. 351 | Lack of time in one-plant/one-product investment models; simultaneous entry as long information lags | verbal |
| p. 351 / fn 96 | Announcements of investment decisions | verbal |
| p. 351 | Fudenberg et al. (1983): with information lags competition in R&D may arise | verbal (citation) |
| p. 352 | (3) Incomplete information about the entrant (entry cost high or low): if the high-cost probability is high enough the incumbent does not preempt the low-cost entrant; monopoly fails to persist with positive probability (claim_8_6_aa) | `claim_8_6_aa` (two-type version) |

## Answers and Hints, References (pp. 352-360)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 352-355 | Answers and Hints to Exercises 8.1-8.10 | rows under each exercise above |
| pp. 356-359 | References | verbal (bibliographic) |
| p. 360 | End of the references (not in the scan) | none (page not in source copy; no mathematics) |

## Review Exercises (pp. 468-469)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 468, Review Exercise 28 | Three firms, `C(qᵢ) = 5 + 2qᵢ`, `P(Q) = 18 − Q`, firm 1 then 2 then 3, each observing earlier outputs | `IsSeqSPE3`, `rxP₁`, `rxP₂`, `rxP₃`, `rxCostA` (unavoidable fixed cost), `rxCostB` (avoidable) |
| p. 468, Review Exercise 28 (a) | Equilibrium values of `q₁`, `q₂`, `q₃` | `review_exercise_28_a` (`(8, 4, 2)`, unique, unavoidable fixed cost; `rxs₂A`, `rxs₃A`), `review_exercise_28_a_avoidable` (`(16 − 2√5, 0, 0)`, avoidable fixed cost, indifferent followers stay out; `rxs₂B`, `rxs₃B`, `rxq₁B`) |
| p. 468, Review Exercise 28 (b) | The standard duopoly model extended (Stackelberg) | `review_exercise_28_b` (bridge to `IsStackelbergSPE`) |
| p. 468, Review Exercise 29 (i) | Describe strategic effects to deter or accommodate (puppy dogs and other animals) | verbal; formal core `review_exercise_29_i` (= `figure_8_10`) |
| p. 468, Review Exercise 29 (ii), item 1 | Foreign firm in price competition suffers from a quota: false | `review_exercise_29_ii_a` (= `exercise_8_8`) |
| p. 468, Review Exercise 29 (ii), item 2 | Unknown marginal cost: is price cutting good to drive firm 2 out / to accommodate it? | verbal (signalling, Ch 9) |
| p. 468, Review Exercise 29 (ii), item 3 | "Advertising is like capital; over-invest to deter entry": not in general | `review_exercise_29_ii_c` (= `tax_clientele`); argument verbal |
| p. 468, Review Exercise 29 (ii), item 4 | Principle of differentiation is a puppy-dog effect: true | `review_exercise_29_ii_d` (= `claim_8_4_b`) |
| p. 468, Review Exercise 30 | `Dᵢ = 1 − 2pᵢ + pⱼ`, entrant cost `0`, incumbent `1/2`, or `0` after investing `I = 0.205` | `rx30Profit`, `rx30_br`, `rx30_nash_iff`, `rx30Cost`, `rx30I` |
| p. 468, Review Exercise 30 (i) | Observed investment: in perfect equilibrium the incumbent does not invest | `review_exercise_30_i`, `IsRx30PerfectEqm` |
| p. 468, Review Exercise 30 (ii) | Unobserved investment: investing is an equilibrium; comment | `review_exercise_30_ii` (also: not investing is no equilibrium), `rx30U₁`, `rx30U₂`; comment verbal |
| p. 468, Review Exercise 30 (iii) | Fixed entry cost; timing of entry decision relative to investment (argument only) | `review_exercise_30_iii` (entrant profit `8/25` → `2/9`); `review_exercise_30_iii_entry_first`, `review_exercise_30_iii_invest_first`, `review_exercise_30_iii_timing` (`IsRx30EntryFirstSPE`, `IsRx30InvestFirstSPE`, `rx30Mono`, `rx30_mono_eq`, `rx30_mono_opt`, `rx30_duo_unique`, `rx30_values`) |
| p. 469, Review Exercise 32 | Firm 1 chooses technology A (`f_A`, `c_A`) or B (`f_B`, `c_B`); then firm 2 may enter with `f₂`, `c₂` | model chosen (no demand given): `IsRx32SPE`, `rx32c`, `rx32F`, `rx32V₁`, `rx32_values` (`P = 10 − Q`, Cournot) |
| p. 469, Review Exercise 32 (i) | Why `f₂` may determine firm 1's technology | `review_exercise_32_i` (B for `f₂ ≤ 4`, A for `4 < f₂ ≤ 64/9`, B for `f₂ > 64/9`) |
| p. 469, Review Exercise 32 (ii) | Different technology absent entry? | `review_exercise_32_ii` (yes: B without an entrant, A in the deterrence region) |
| p. 469, Review Exercise 32 (iii) | Relate to Spence and Dixit | `review_exercise_32_iii` (sunk outlay commits to low marginal cost and high output, lowers the entrant's profit; chosen only to deter) |
| p. 469, Review Exercise 33 (i) | Is predatory conduct always welfare-reducing? | `review_exercise_33_i` (no: an Areeda-Turner predatory price that drives out an inefficient rival raises total surplus, also after recoupment; `rx33W`), `review_exercise_33_i_efficient_rival` (with an equally efficient rival recoupment lowers it) |
| p. 469, Review Exercise 33 (ii) | Areeda-Turner: predatory iff price below short-run marginal cost; average variable cost as proxy | `IsPredatoryAT`, `review_exercise_33_ii` (proxy lenient under increasing marginal cost); evaluation verbal |
| p. 469, Review Exercise 33 (iii) | Guilty iff output increased on entry? | `review_exercise_33_iii` (no, both ways: Bertrand against a less efficient entrant raises output without predation; maintained output with price below marginal cost is predation without an output increase) |
| p. 469, Review Exercise 33 (iv) | Standards for courts; intent, structure, costs; welfare and feasibility | verbal |
| p. 469, Review Exercise 34 | Rationale for compulsory licensing of unused patents; enforcement problems | verbal |
