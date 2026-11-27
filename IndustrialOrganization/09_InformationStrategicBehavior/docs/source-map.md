# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 9, "Information and Strategic
Behavior: Reputation, Limit Pricing, and Predation", pp. 361-388, with the chapter's Answers and
Hints (pp. 384-385) and the Review Exercises whose first tag is `[9]` (Exercises 35, 36, 37 and
38, pp. 469-470). Printed pages; Lean names relative to `TIO.InformationStrategicBehavior`.
Covered: the chapter introduction; static price competition under asymmetric information,
equations (9.1)-(9.4), information exchange and unravelling, auctions and Exercise 9.1 (§9.1);
the heuristic dynamics, Ortega-Reichert's distributions and the Riordan-type signal-jamming
model, equations (9.5)-(9.7) (§9.2-§9.3); the Milgrom-Roberts limit-pricing model, equations
(9.8)-(9.13), separating and pooling equilibria and the least-cost refinement (§9.4.1); the
discussion of limit pricing, Saloner's predation for merger, equations (9.14)-(9.15), and
multimarket reputation with Selten's chain store (§9.4.2-§9.6); the long-purse story and the
debt model, equations (9.16)-(9.18) (§9.7-§9.8); Darwinian selection in a war of attrition,
equation (9.19), and Exercises 9.2-9.3 (§9.9). Page images were read for every page of the
chapter (p. 360, before the chapter, is not in the source copy and carries no mathematics).
Items marked verbal are listed only (verbal, graphical, bibliographic or cited); OPEN items state
what is missing; departures and book errors are in [corrections](corrections.md).

## Chapter introduction (pp. 361-362)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 361, intro | Oligopolists have private information about costs, demand, rivals' decisions: a game of asymmetric information | verbal |
| p. 361, intro | Static case: no use of revealed information, firms maximise static profit given private information (§9.1; one-shot auction a special case) | verbal (formalised in §9.1 below) |
| p. 361, intro | Dynamic case: history conveys information; "investments in disinformation"; Chapter 8 taxonomy applies; §9.3 accommodation raises prices | verbal |
| p. 362, intro | §§9.4-9.7, 9.9: limit pricing, predation, reputation, long purse, war of attrition (roadmap) | verbal |
| p. 362, fn 1 | Roberts 1987, Ordover-Saloner 1987 | verbal (citation) |
| p. 362, fn 2 | Strategic complements: see introduction to Part II | verbal (notion is Ch 5's `StrategicComplements`, used in `claim_9_1_d_strategic_complements`) |
| p. 362, fn 3 | The solution concept is Bayesian equilibrium | `IsSAIBayesEqm`, `saiBayesGame`, `isSAIBayesEqm_iff_isBNE` (bridge to MWG Definition 8.E.1), `saiBayesGame_isPrior` |

## §9.1.1 A Simple Model of Price Competition (pp. 362-363)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 362, §9.1.1 | Two-period motivation: static analysis gives second-period payoffs as functions of posterior beliefs | verbal |
| p. 362, model | Linear demand `a − b pᵢ + d pⱼ`, `0 < d < b`, private `c₁ ∈ {c₁ᴸ, c₁ᴴ}`, prior `x`, `c₁ᵉ`, ex post profits | `saiProfit`, `saiExpCost`, `saiExpProfit2`, `IsSAIBayesEqm` |
| p. 362, §9.1.1 | Firm 1's FOC `a − 2b p₁ + d p₂* + b c₁ = 0` | `claim_9_1_a`, `claim_9_1_a_foc`, `saiProfit_eq_sub_sq` (global concavity) |
| p. 362, (9.1) | `p₁ = (a + d p₂* + b c₁)/(2b)` is the (unique, global) best response | `eq_9_1` |
| p. 362, §9.1.1 | `p₁` is increasing in `c₁` whatever `p₂` | `eq_9_1_strictMono` |
| p. 362, (9.2) | `p₁ᵉ = (a + d p₂* + b c₁ᵉ)/(2b)` | `eq_9_2` |
| p. 362, §9.1.1 | `E Π² = (p₂ − c₂)(a − b p₂ + d p₁ᵉ)` | `claim_9_1_b` |
| p. 363, (9.3) | `p₂ = (a + d p₁ᵉ + b c₂)/(2b)` maximises expected profit | `eq_9_3` |
| p. 363, §9.1.1 | In Nash equilibrium `p₂ = p₂*`; (9.2), (9.3) give `p₁ᵉ`, `p₂*`; (9.1) gives `p₁ᴸ`, `p₁ᴴ` (existence and uniqueness) | `claim_9_1_c` |
| p. 363, (9.4) | `p₂* = (2ab + 2b²c₂ + ad + bd c₁ᵉ)/(4b² − d²)` characterises the Bayesian equilibrium | `eq_9_4`, `saiP2Star` |
| p. 363, §9.1.1 | `p₂*` increasing in `c₁ᵉ`, hence in `1 − x` | `claim_9_1_d`, `claim_9_1_d_prob` |
| p. 363, §9.1.1 | Substitutes are strategic complements (upward-sloping reaction curves) | `claim_9_1_d_strategic_complements` |
| p. 363, Figure 9.1 | Reaction curves `R₁ᴸ, R₁ᵉ, R₁ᴴ, R₂`; `A` = average-reaction-curve equilibrium; `B`, `C` symmetric-information equilibria; `p₁ᴸ < p₁ᵉ < p₁ᴴ` | `figure_9_1`, `figure_9_1_full_info` |
| p. 363, fn 4 | `p₂` depends only on firm 1's expected price (special to linearity) | `footnote_9_4` |

## §9.1.1.1 Information Exchange (p. 363)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 363, §9.1.1.1 | With costless verifiable reporting firm 1 reveals its cost: the high-cost type reveals, `p₂` is then as high as it can be; silence signals low cost | `claim_9_1_e` (with `IsDisclosureEqm`, `saiRevealPayoff`, `saiRevealPayoff_strictMonoOn`, `saiProfit_saiBR`); margin hypothesis example `sai_margin_instances` |
| p. 363, fn 5 | After revelation of `c₁ᴴ`: `p₂ = (2ab + 2b²c₂ + ad + bd c₁ᴴ)/(4b² − d²)` | `footnote_9_5` |
| p. 363, fn 6 | Unravelling (warranty analogy; three types: high and intermediate reveal) as a finite-type disclosure theorem | `footnote_9_6`, `footnote_9_6_card`, `footnote_9_6_exists`, `saiPostMean_le` |
| p. 363, §9.1.1.1 | Moral: firm 1 wants to prove high cost; later sections rule out direct exchange; signalling is costly | verbal |
| p. 363, fn 7 | In other instances firm 1 signals low cost | verbal |

## Exercise 9.1 (pp. 363-364; answer p. 384)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 363-364, Ex 9.1 model | Demand `1 − pᵢ + pⱼ`, independent costs with common mean `cᵉ`, variance `σ²`, sharing agreed ex ante | `Ex91Costs`, `ex91Interim`, `IsEx91BayesEqm`, `ex91Strat`, `ex91SharePrice`; nondegenerate example `ex91Costs_coin` |
| p. 364, Ex 9.1 (i) | No sharing: equilibrium, `pᵉ = 1 + cᵉ`, interim profit `(2 + cᵉ − c₁)²/4` (p. 384), `E E Πⁱ = 1 + σ²/4` | `exercise_9_1_i`, `exercise_9_1_i_unique` (uniqueness among integrable rules), `ex91Interim_eq`, `ex91_moments` |
| p. 364, Ex 9.1 (ii) | Sharing: full-information equilibrium, `E E Πⁱ = 1 + 2σ²/9` | `exercise_9_1_ii` |
| p. 364, Ex 9.1 (iii) | Firms do not agree to share | `exercise_9_1_iii` (weakly; strictly when `σ² > 0`) |
| p. 364, Ex 9.1 (iii) "Discuss"; p. 384 answer (iii) | Efficiency vs collusiveness effects; Clarke, Gal-Or, Vives, Shapiro results | verbal / citations (not formalised: results of the cited papers are outside the source) |
| p. 364, fn 8 | Information-sharing literature | verbal (citation) |

## §9.1.1.2 Auctions (p. 364)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 364, §9.1.1.2 | A first-price auction is price competition with perfect substitutes and a particular (unit) demand curve | `claim_9_1_f`, `fpaPayoff` |
| p. 364, fn 9 | Auction surveys; Maskin-Riley two types; equilibrium of a first-bid auction (Game Theory User's Manual) | OPEN: citation only; equilibrium of the first-price auction with private costs is not derived in the text (MWG's `FirstPriceUniform` covers a symmetric uniform case) |

## §9.1.2 Discussion (p. 364)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 364, §9.1.2 | Informal discussion of the assumptions (pre-competition incentives to reveal) | verbal |
| p. 364, §9.1.2 | Complements (`d < 0`): each firm wants to pretend its cost is high; public-good analogy | `claim_9_1_g` (precise linear version; analogy verbal) |
| p. 364, fn 10 | With complements, goods are strategic substitutes; firm 2's low price is softness | `footnote_9_10` |
| p. 364, fn 11 | Rest of the chapter: substitutes and strategic complements | verbal (assumption) |
| p. 364, §9.1.2 | Private demand information `aᵢ = a + εᵢ`: each firm wants to pretend demand is high, raising rivals' prices | `claim_9_1_h` (precise linear version with perceived intercepts) |
| p. 364, fn 12 | Uncertainty about `b`: pretend `b` low; about `d`: pretend `d` high (see (9.4)) | `footnote_9_12_b`, `footnote_9_12_d` (comparative statics of (9.4)) |
| p. 364, §9.1.2 | Quantity competition reverses results: a firm wants to demonstrate low cost | `claim_9_1_i` (linear Bayesian Cournot), `cqProfit`, `cqBR`, `IsCQBayesEqm`, `cq_bestResp_iff` |
| p. 364, fn 13 | As long as prices are strategic complements and quantities strategic substitutes | `footnote_9_13` |

## §9.2 Dynamics: A Heuristic Approach (pp. 364-365)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 364, §9.2 | Direct disclosure ruled out from now on; firms manipulate rivals' knowledge through market behaviour | verbal |
| p. 365, §9.2 | Two-period price competition with private cost: absent entry/exit, a firm charges a high first-period price to signal high cost ("puppy dog"); outcome more collusive than under symmetric information | verbal (formalised in §9.3, `rj_symmetric_eqm_iff`, `claim_9_3_j`) |
| p. 365, §9.2 | To deter entry / induce exit: "top dog", signal low cost by a low price (limit pricing §9.4; mergers §9.5; multimarket predation §9.6) | verbal |
| p. 365, fn 14 | Sorting condition `∂/∂cᵢ(∂/∂pᵢ[(pᵢ − cᵢ)Dᵢ]) > 0`: cross partial is `−∂Dᵢ/∂pᵢ`, positive iff residual demand falls in own price; raising price marginally less costly for a high-cost firm | `footnote_9_14`, `footnote_9_14_linear` (linear-demand instance) |
| p. 365, §9.2 | Signalling (price observed) vs signal jamming (price secret; rival's demand depends on unobserved price and demand state: signal-extraction problem, low price mistaken for low demand) | `claim_9_2_a` (observational equivalence of `(a − t, p₁)` and `(a, p₁ − t)`; `a` identified once `p₁` known); rest verbal |
| p. 365, fn 15 | Signal-jamming models tend to have fewer equilibria; Milgrom 1987b | verbal (citation) |

## §9.3 Accommodation and Tacit Collusion (pp. 365-367)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 365, fn 16 | Section is informal; Game Theory User's Manual §5 | verbal |
| pp. 365-366, model | Ortega-Reichert: two consecutive first-price procurement auctions, costs iid `F(c|λ)`, `λ ~ G`, firm `j` sees own cost and rival's first-period price | `IsFOSDParam`, `orExpCDF`, `orExpDens`, `orGammaDens` (distributional primitives only); game not built — see fn 18 row |
| p. 366, §9.3 | By raising its period-A price firm `i` signals high `cᵢᴬ`, hence `F` biased to high costs, softening `j` in period B; trade-off; nonaggressive stance in mature industry | verbal (equilibrium claim is Ortega-Reichert's cited result: OPEN, see fn 18) |
| p. 366, fn 17 | `λ` an FOSD parameter: `λ > λ'` ⇒ `F(c|λ) ≥ F(c|λ')` for all `c` | `IsFOSDParam` (definition) |
| p. 366, fn 17 | A low `pᵢᴬ` signals low `cᵢᴬ`, hence `λ` likely high | `footnote_9_17_mlrp` (exponential family has strict MLRP), `footnote_9_17_posterior` (gamma prior: posterior is `Gamma(r + 1, Δ + c)`, marginal `rΔʳ/(Δ + c)^{r+1}`, posterior mean `(r + 1)/(Δ + c)` strictly decreasing in `c`); the price-to-cost step needs the equilibrium bidding function: OPEN (cited) |
| p. 366, fn 18 | Exponential `f(c|λ) = λe^{−λc}`, gamma `g(λ) = Δʳλ^{r−1}e^{−Δλ}/Γ(r)` (`Δ > 0`, `r ≥ 2`) | `footnote_9_18_density`, `footnote_9_18_fosd` (exponential family FOSD-ordered, strictly for `c > 0`), `footnote_9_18_gamma` (gamma density integrates to 1, all `r > 0`), `orGammaDens_eq_gammaPDFReal` (bridge to Mathlib), `orExp_mul_gamma`, `orGamma_mean` |
| p. 366, fn 18 | Ortega-Reichert solves the PBE in closed form; each firm develops a reputation as a soft bidder | OPEN: cited result (Ortega-Reichert 1967 thesis, ch. 8); needs the two-period first-price auction PBE with learning about `λ`, not derived in the text |
| p. 366, fn 18 | More periods: `λ` learned, manipulation incentive falls, long run ≈ static auctions with known `λ`; AR(1) `λₜ = ρλₜ₋₁ + εₜ` keeps prices high forever (Holmström 1983) | verbal |
| p. 366, fn 19 | Ch 6 tacit collusion; Bikhchandani 1986 repeated common-value second-price auctions, reputation for tough bidding, winner's curse (Milgrom-Weber 1982), Wilson 1985 | verbal (citation) |
| p. 366, §9.3 | Mailath 1984, Riordan 1985: asymmetric information yields something like conjectural variations; in a static model only `γ = 0` is rational (§6.2); a dynamic model can induce a future price rise | verbal (dynamic `γ = 1`: `claim_9_3_g`) |
| p. 366, fn 20 | Bulow et al 1985, Fudenberg-Tirole 1986a, Mailath 1985a,b; Riordan phrased in quantities | verbal (citation) |
| p. 366, model | Riordan-type model: zero marginal cost, `qᵢ = a − pᵢ + pⱼ`, `a` unknown to both, distributed on the real line with mean `aᵉ` | `rjDemand`, `rjProfit_eq` (profit is §9.1's `saiProfit a 1 1 0`), `RjIntercept`, `rjIntercept_gaussian` (instance), `rjExpProfit` |
| p. 366, §9.3 | One period: `E(a − pᵢ + pⱼ)pᵢ = (aᵉ − pᵢ + pⱼ)pᵢ`, maximised at `pᵢ = (aᵉ + pⱼ)/2` | `claim_9_3_c` (global, unique best response) |
| p. 366, §9.3 | Static Bertrand equilibrium `p₁ = p₂ = aᵉ` | `claim_9_3_d` (exists, unique) |
| p. 367, model | Two periods, same `a`; each firm observes only its own demand, so the rival can secretly cut price (signal jamming); symmetric first-period price `α`; discount factor `δ` | `rjPerceived`, `rjBR2`, `rjValue2`, `rjPayoff`, `IsRjSymEqm` |
| p. 367, §9.3 | On path `Dᵢᴬ = a − α + α = a`: `a` learned perfectly; second period complete information, both charge `a` | `claim_9_3_e` |
| p. 367, fn 21 | Reaction curves `pᵢᴮ = (a + pⱼᴮ)/2`; by symmetry `pᵢᴮ = pⱼᴮ = a` | `rj_bestResp_iff`, `footnote_9_21` (unique equilibrium) |
| p. 367, §9.3 | Deviation `pᵢᴬ ≠ α`: `j` observes `a − α + pᵢᴬ`; perception `ã` solves `a − α + pᵢᴬ = ã − α + α`, erroneous | `claim_9_3_f` |
| p. 367, (9.5) | `ã(pᵢᴬ) = a + (pᵢᴬ − α)` | `eq_9_5` (unique solution) |
| p. 367, §9.3 | `j` plays complete information with intercept `ã`, charges `pⱼᴮ = ã(pᵢᴬ)`; `dpⱼᴮ/dpᵢᴬ = γ = 1` | `claim_9_3_g` |
| p. 367, §9.3 | Firm `i`, not fooled, maximises `[a − pᵢᴮ + ã]pᵢᴮ`: `pᵢᴮ = (a + ã)/2 = a + (pᵢᴬ − α)/2` | `claim_9_3_h` (global, unique) |
| p. 367, §9.3 | Envelope theorem: derivative of second-period profit in `pᵢᴬ` is `pᵢᴮ dã/dpᵢᴬ = pᵢᴮ`; its expectation is `aᵉ + (pᵢᴬ − α)/2` | `claim_9_3_i`, `rjValue2_eq`, `rjValue2_integrable` |
| p. 367, (9.6) | First-order condition `aᵉ − 2pᵢᴬ + α + δ(aᵉ + (pᵢᴬ − α)/2) = 0` | `eq_9_6` (derivative of the expected discounted payoff), `rjPayoff_sub` (closed form) |
| p. 367, (9.7) | In equilibrium `pᵢᴬ = α`, so `α = aᵉ(1 + δ)` | `eq_9_7` (FOC), `eq_9_7_eqm` (global optimality iff `α = aᵉ(1 + δ)`, deviations strictly unprofitable, for `δ < 4`), `rj_symmetric_eqm_iff` (unique symmetric equilibrium), `rj_plan_le` (any second-period plan no better), `rj_eqm_instance` |
| p. 367, §9.3 | Each firm charges `aᵉ(1 + δ)` rather than `aᵉ` (complete-information average and single-period incomplete-information price) | `claim_9_3_j` |
| p. 367, fn 22 | Second-order condition satisfied | `footnote_9_22` (slope `−2 + δ/2 < 0` iff `δ < 4`; holds for `δ ≤ 1`), `footnote_9_22_counter` (no symmetric equilibrium for `δ > 4`) |
| p. 367, fn 22 | With compact support for `a` the global SOC may be harder to satisfy | verbal |
| p. 367, §9.3 | Mailath's setup (observable prices, private cost; signalling) is closer to Milgrom-Roberts; similar conclusions; does not justify static conjectural variations but shows the positive effect of a firm's price on its rival's | verbal |
| p. 367, fn 23 | Quantity competition reverses conclusions: Mailath, higher quantity signals low cost, rival curtails; Riordan: negative conjectural variations | `footnote_9_23` (Riordan-type Cournot analogue: `dqⱼᴮ/dqᵢᴬ = −1/3`); Mailath part verbal |

## §9.4 The Milgrom-Roberts Model of Limit Pricing (pp. 367-371)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 367-368, §9.4 | Bain 1949: positive relation between pre-entry price and speed/degree of entry gives an incentive to cut price; low price must convey bad news; price has only short commitment value (Friedman 1979); capacity may have commitment value (Ch 8); here capacities have no commitment value (Milgrom-Roberts 1982a) | verbal |
| p. 368, fn 24 | Exogenous price-entry relation: Gaskins 1971 | verbal (citation) |
| p. 368, fn 25 | The analysis follows §6 of Fudenberg-Tirole 1986a | verbal (citation) |

## §9.4.1 A Model (pp. 368-370)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 368, §9.4.1 | Model: two periods, incumbent's first-period price `p₁`, entrant's entry decision, private cost (low w.p. `x`), `M_1^t(p₁)` strictly concave, `p_m^t`, `M_1^t`, duopoly profits `D_1^t`, `D_2^t`, discount factor `δ`; entrant learns the cost on entry | `LPModel`, `LPModel.Mm`, `LPModel.pay`, `LPModel.entProfit`, `LPModel.loss`, `LPModel.gain`, `LPModel.Hyp` (instance `lpEx_hyp`) |
| p. 368, fn 26 | `M_1^t(p₁) = (p₁ − c_1^t)Dᵐ(p₁)`; with it, `p_m^L < p_m^H` (Ch 1) | `footnote_9_26`; instance `lpExModel` |
| p. 368, (9.8) | `D_2^H > 0 > D_2^L`: under symmetric information firm 2 enters iff cost is high | `eq_9_8` (assumption fields `LPModel.Hyp.d2L`, `d2H`) |
| p. 368 | `M_1^t > D_1^t` (firm 1 prefers to be a monopoly) | assumption field `LPModel.Hyp.mono` |
| p. 368 | Low-cost firm wants to convey low cost, signals by a low price; high type may mimic; rational entrant need not infer low cost | verbal |
| p. 369 | Solution concept: perfect Bayesian equilibrium | `LPModel.IsLPPBE`; bridge to MWG Ch 13 App A `isLPPBE_iff_isPBE` (with `lpGame`, `lpPrior`, `lpBel`, `lp_nash_iff`) |
| p. 369 | Separating eqm: price fully reveals cost; pooling eqm: price independent of type, posterior = prior | `LPModel.IsSeparating`, `LPModel.IsPooling`, `claim_9_4_c` |
| p. 369, fn 27 | A third kind, with the incumbent mixing, may exist | verbal |
| p. 369, fn 28 | Bagwell 1985: wasteful advertising not used in equilibrium, since a price cut costing the high type $1 costs the low type less than $1, whereas advertising costs both $1; Bagwell-Ramey 1987 | `footnote_9_28` (price-cut cost comparison, single crossing); rest verbal (citation) |
| p. 369 | Separating eqm necessary conditions: high type charges `p_m^H` and induces entry; low type deters entry | `claim_9_4_d` |
| p. 369, (9.9) | `M^H − M^H(p₁ᴸ) ≥ δ(M^H − D^H)` | `eq_9_9` |
| p. 369, (9.10) | `M^L − M^L(p₁ᴸ) ≤ δ(M^L − D^L)` | `eq_9_10` |
| p. 369, (9.11) | `M^H − M^H(p_m^L) < δ(M^H − D^H)`: no separating eqm with full-information prices | `eq_9_11` (iff); assumption field `LPModel.Interval.eq911` |
| p. 369 | Under reasonable conditions (9.9)-(9.10) define an interval `[p̿₁, p̄₁]` with `p̄₁ < p_m^L` | `claim_9_4_e` (characterisation below `p_m^L`; instance `lpEx_interval`, `lpEx_sepSet`); correction: `lp_sep_above_counter` |

## §9.4.1.1 Derivation of the Interval of Separating Prices (pp. 369-370)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 369 | Sorting / single-crossing: `∂[M^H(p₁) − M^L(p₁)]/∂p₁ > 0`, since `∂²[(p₁ − c₁)Dᵐ(p₁)]/∂p₁∂c₁ = −dDᵐ/dp₁ > 0` | `claim_9_4_f`, `claim_9_4_f_strictMono` (field `LPModel.Hyp.sc`) |
| p. 369 | The curves `y = M^L − M^L(p₁ᴸ)` and `y = M^H − M^H(p₁ᴸ)` cross at most once | `claim_9_4_g` |
| pp. 369-370 | Envelope computation `d[M₁(c₁) − D₁(c₁)]/dc₁ = −Dᵐ(p₁ᵐ) + D₁(p₁ᵈ, p₂ᵈ) − (p₁ᵈ − c₁)(∂D₁/∂p₂)(∂p₂ᵈ/∂c₁)` | `claim_9_4_h` |
| p. 370 | Third term presumably negative; if monopoly demand exceeds duopoly demand, `M₁ − D₁` decreases in `c₁`, so `M^L − D^L > M^H − D^H` | `claim_9_4_i` (instance `claim_9_4_i_instance`); field `LPModel.Interval.gain_lt` |
| p. 370, fn 29 | `∂p₂ᵈ/∂c₁ > 0` under mild conditions: see Ch 8 | verbal (citation; taken as hypothesis `0 ≤ T` in `claim_9_4_i`) |
| p. 370 | True in the unit-demand location model of Ch 7 (monopoly demand = market size) | verbal |
| p. 370 | `p̄₁` satisfies (9.9) with equality; least-cost separating price, preferred by the low type among separating prices | `claim_9_4_j`, `lp_low_lt_pbar` |
| p. 370, Figure 9.2 | U-shaped loss curves with minima at `p_m^L`, `p_m^H`; lines `δ(M^L − D^L) > δ(M^H − D^H)`; `p̿₁ < p̄₁ < p_m^L < p_m^H` | `figure_9_2` |

## §9.4.1.2 Analysis of a Separating Equilibrium (pp. 370-371)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 370 | The necessary conditions are sufficient: `p_m^H`, `p₁ᴸ ∈ [p̿₁, p̄₁]`, off-path `x' = 0`; continuum of separating equilibria | `claim_9_4_k` (every price satisfying (9.9)-(9.10), all deviations checked) |
| p. 370, fn 30 | Whether these beliefs are reasonable is discussed below | verbal |
| p. 370, fn 31 | Continuum for any `x < 1`; for `x = 1` the low type plays `p_m^L`; information structure matters discontinuously | `footnote_9_31` (with `claim_9_4_o`); sensitivity remark verbal |
| p. 370 | Prices in `[p̿₁, p̄₁)` are dominated for the high type: `M^H + δD^H > M^H(p₁) + δM^H` | `claim_9_4_l` (also MWG (13.AA.1) domination; `lp_dominatedFor_iff`) |
| pp. 370-371 | Unique "reasonable" separating eqm: high type at `p_m^H`, low type at `p̄₁` | `claim_9_4_m` (uniqueness under MWG `ReasonableBeliefs`), `claim_9_4_m_exists`; instance `lpEx_reasonable` |
| p. 371, Conclusion 1 | Entrant not fooled; entry exactly as under symmetric information | `claim_9_4_n` |
| p. 371, Conclusion 2 | Limit pricing: the low type sacrifices short-run profit | `claim_9_4_o` |
| p. 371, Conclusion 3 | Welfare higher than under symmetric information: second period unaffected, first-period welfare generally increased | `claim_9_4_p`, `lp_welfare_strictAntiOn` (instance `lpEx_welfare`) |
| p. 371 | Premature to conclude limit pricing always increases welfare; illusion that low prices obviously reduce welfare shattered | verbal |

## §9.4.1.3 Pooling Equilibria (p. 371)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 371, (9.12) | `x D₂ᴸ + (1 − x)D₂ᴴ < 0` | `eq_9_12` (weak form necessary for every pooling PBE), `lp_pool_stay` |
| p. 371 | If (9.12) is violated strictly, no pooling equilibrium | `claim_9_4_q` |
| p. 371 | Necessary condition for a pooling price: (9.10) and (9.13) | `claim_9_4_r` |
| p. 371, (9.13) | `M^H − M^H(p₁) ≤ δ(M^H − D^H)` | `eq_9_13` |
| p. 371 | By (9.11) an interval of prices around `p_m^L` satisfies (9.10) and (9.13) | `claim_9_4_s` |
| p. 371 | Any such price is part of a pooling equilibrium (off-path `x' = 0`) | `claim_9_4_t` |
| p. 371, fn 32 | Restrictions on beliefs (Cho-Kreps criterion, §11.6.2; Cho 1986) can eliminate some or all of these equilibria | With MWG's intuitive criterion (13.AA.4) on `lpGame`: a pooling PBE violates it iff the pooling price exceeds `p_m^L`: `footnote_9_32` (with `lp_exists_lt_left`, `lp_noEntry_mem`, `lp_entry_mem`, `lp_eqResponses_low`, `lp_eqDominated_iff`, `lp_pool_deviation`); "some": `footnote_9_32_some` (in `lpEx`, pooling at `p_m^L` survives, pooling at `p_m^H` is eliminated); "possibly all": `footnote_9_32_all` (when (9.11) fails strictly), instance `footnote_9_32_all_instance` (`lpEx2`, `lpEx2_hyp`) |
| p. 371, Conclusions 1'-2' | Pooling at `p_m^L`: price reveals nothing; less entry than under symmetric information; low type at monopoly price, high type limit-prices | `claim_9_4_u` (instance `lpEx_pooling`) |
| p. 371, Conclusion 3' | Welfare ambiguous: first-period welfare in general increased (high type lowers price), less entry lowers second-period welfare in general | `claim_9_4_u_welfare` (first-period part, instance `lpEx_welfare`); second-period part verbal |

## §9.4.2 Discussion (pp. 372-374)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 372, §9.4.2 | Limit pricing occurs but is not necessarily harmful; conclusions sensitive to the data; (1) pooling vs separating differ in positive and normative consequences; (2) as in §9.3, an incumbent unsure whether it will deter or accommodate may charge more or less than the monopoly price | verbal |
| p. 372, §9.4.2 (3) | Harrington 1985: if `D₂` decreases in `c₁`, the incumbent signals a high cost by a price above its monopoly price | `claim_9_4_v` (Harrington's game as `hrModel`, assumptions `HarringtonHyp`, `hrModel_hyp`, `hr_strictConcave_neg`); instance `claim_9_4_v_instance` (`hrExBase`, `hrExBase_hyp`, `hrEx_interval`: price `7/10 > p_m^H = 3/5`) |
| p. 372, §9.4.2 | Predation (inducement of exit): Salop-Shapiro 1980, Scharfstein 1984, Roberts 1986 extend Milgrom-Roberts to post-entry predation; the limit-pricing model reinterpreted as predatory pricing | verbal |
| p. 372, fn 33 | Signal-jamming version (Fudenberg-Tirole 1986b; example 4 of §11.5) | verbal (citation) |
| p. 372, §9.4.2 | Predation version: in a separating equilibrium the entrant is not fooled and lower prices raise first-period welfare; with a period-0 entry decision the lower price reduces the entrant's expected profit, so entry is less likely; predation may be ex ante detrimental though ex post welfare-improving | `claim_9_4_x` (ex ante entry; ex post welfare is `LPModel.claim_9_4_p` / `claim_9_4_p`) |
| p. 372, fn 34 | The entrant stays out for a larger range of entry costs | `claim_9_4_x` (strict inclusion of the entry-cost sets) |
| p. 372, fn 35 | Ordover-Saloner 1987 on tests | verbal (citation) |
| pp. 372-373, §9.4.2 | Decomposition of a predator's action into direct and strategic effects (Ch 8 taxonomy); predation as the strategic effect; the semantic and operational issues | verbal |
| p. 373, §9.4.2 | Areeda-Turner test (price below SRMC, approximated by AVC), Posner 1976; Joskow-Klevorick quotation; in the Milgrom-Roberts model predatory prices can be above or below marginal cost | `claim_9_4_y` (uses Ch 8's `TIO.EntryAccommodationExit.IsPredatoryAT`); below cost needs `δ > 1` or `D_1^L < 0`: `claim_9_4_y_bound`; below cost at a nonnegative price with positive demand (reasonable separating PBE, `δ = 4`): `claim_9_4_y_below` (`lpBelow`, `lpBelowCost`, `lpBelow_loss`, `lpBelow_hyp`); the rest verbal |
| p. 373, §9.4.2 | Intertemporal price-path tests: type-I error (Williamson 1977), type-II error | verbal |
| p. 373, fn 36 | Milgrom-Roberts 1987 | verbal (citation) |
| p. 373, §9.4.2 | Multiplicity of PBE: after a zero-probability price any posterior is consistent; `x'(p₁) = 0` makes `p₁` trigger entry and then possibly no type wants `p₁` | `claim_9_4_z` |
| p. 373, fn 37 | Bayes' rule `x'[xαᴸ + (1 − x)αᴴ] = xαᴸ`; unique after a positive-probability event, arbitrary after a zero-probability one | `BayesRule`, `bayesRule_existsUnique`, `footnote_9_37`; correction `footnote_9_37_degenerate` |
| p. 374, §9.4.2 | Refinements (Game Theory User's Manual) | verbal (refinement of §9.4.1.2 is `claim_9_4_m`) |
| p. 374, §9.4.2 | Matthews-Mirman 1983, Saloner 1981: noisy observation `F(p̃₁ \| p₁)` with full support: no zero-probability events, Bayes' rule always applies | `claim_9_4_aa` |
| p. 374, §9.4.2 | Saloner: with output strictly decreasing in marginal cost, every type engages in limit pricing (noisy model) | OPEN: cited result; needs the noisy-signal signalling model with a continuum of signals and an equilibrium existence/characterisation argument not given in the book |
| p. 374, fn 38 | The cited authors use quantity rather than price | verbal |
| p. 374, §9.4.2 | Saloner's multi-period extension: entry iff price exceeds a history-dependent threshold; entry delayed; limit pricing does not bias the delay | OPEN: cited result; the multi-period noisy model is not specified in the book |

## §9.5 Predation for Merger (pp. 374-376)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 374-375, §9.5 | Chicago School (McGee, Telser, Bork): predation irrational since merger is superior; Yamey 1972's two objections; fn 39 quotation; merger wave 1887-1904; American Tobacco, Burns 1986; Standard Oil | verbal |
| p. 375, §9.5 | Model (Saloner 1987, bare-bones): limit-pricing structure plus a take-it-or-leave-it merger offer after entry; if refused, duopoly with the cost revealed; if accepted, firm 1 a monopoly with firm 2's assets | `MergerModel` (extends `LPModel`), `MergerModel.reserv`, `MergerModel.contVal`, `MergerModel.total`, `MergerModel.IsMPBE` (Bayes rule `BayesRule` at both stages, `bayesInd`), `MergerModel.Passive`, `MergerModel.Hyp` (instance `mgEx_hyp`) |
| p. 375, fn 40 | Saloner uses first-period competition between the two firms | verbal |
| p. 375, (9.14) | `D₂ᴴ > D₂ᴸ > 0`: firm 2 enters even if not bought out | `eq_9_14` (fields `MergerModel.Hyp.d2L`, `d2LH`) |
| p. 375, §9.5 | A monopoly makes more profit than a duopoly | `claim_9_5_a` (field `MergerModel.Hyp.fn41`) |
| p. 375, fn 41 | `M̃ᵗ ≥ Mᵗ`; with perfect substitutes and `c₂ ≥ c₁`, `M̃ᵗ = Mᵗ`; the assumption reads `D₁ᵗ + D₂ᵗ ≤ M̃ᵗ` | `footnote_9_41`, `claim_9_5_a` (fields `MergerModel.Hyp.mt_ge`, `fn41`) |
| p. 375, (9.15) | `p₁*` defined by `M^H − M^H(p₁*) = δ(D₂ᴴ − D₂ᴸ)`, `p₁* < p_m^L` | `eq_9_15` (existence and uniqueness below `p_m^L` under two added hypotheses), `MergerModel.gap` |
| p. 375, §9.5 | The separating equilibrium: high type `p_m^H`, low type `p₁*` | `claim_9_5_b` (with `MergerModel.mgOffer`, `MergerModel.mgAcc`, `MergerModel.mg_stage2`, `MergerModel.mgAcc_offer`) |
| p. 375, §9.5 | Acceptance iff merger price at least `D₂ᴴ` after `p_m^H`, at least `D₂ᴸ` after `p₁*`; offers `D₂ᴴ`, `D₂ᴸ`; (9.15): the high type has no incentive to masquerade | `claim_9_5_c`; necessary conditions in every separating PBE `claim_9_5_c_nec` (with `MergerModel.IsMPBE.cont_eq`, `MergerModel.IsMPBE.total_eq`, `MergerModel.IsMPBE.bel_sep`); least cost `claim_9_5_c_leastcost` |
| p. 375, §9.5 | The low type does not charge its monopoly price (a fortiori does not mimic the high type): first-period gain `M^L − M^L(p₁*) < M^H − M^H(p₁*)` but merger price up by `D₂ᴴ − D₂ᴸ`; under the assumption that it wants to merge when perceived as high-cost | `claim_9_5_d` (assumption field `MergerModel.Hyp.mergeL`, used in `MergerModel.Hyp.merge_ok`) |
| p. 375, fn 42 | `M^H > M^H(p_m^L)`, `p₁* < p_m^L`, `∂[M^H(p₁) − M^L(p₁)]/∂p₁ > 0` give the inequality | `footnote_9_42` |
| p. 375, §9.5 | Saloner: quantity competition, cost not revealed before period 2; under some conditions a merger is more valuable to the low-cost type | OPEN: cited result; the quantity-competition model is not specified in the book |
| p. 375, §9.5 | Pooling equilibria exist (as in limit pricing) | `claim_9_5_e` (sufficient condition); instance `mgEx_eqm` (pooling at `p_m^L = 1/2`, `x = 1/2`) |
| p. 375, §9.5 | Welfare: limit (predatory) pricing improves welfare relative to symmetric information; the merger occurs anyway, only the sell-out price differs; army/armistice analogy | `claim_9_5_f`; analogy verbal |
| p. 375, fn 43 | Whether mergers should be allowed is not clear cut (Saloner 1987) | verbal |
| pp. 375-376, §9.5 | In this model firms always merge | `claim_9_5_g`, `claim_9_5_g_every` |
| p. 376, §9.5 | Saloner's variant with a third firm: the merger may or may not occur | OPEN: cited result; the three-firm model is not specified in the book |
| p. 375, §9.5 | Instance | `mgEx`, `mgEx_loss`, `mgEx_hyp`, `mgEx_gap`, `mgEx_eqm` (`p₁* = 2/5 < p_m^L = 1/2`) |

## §9.6 Multimarket Reputation (pp. 376-377)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 376, §9.6 | A multimarket incumbent preys in one market to improve its position in another; requires costs strongly positively correlated across markets | verbal |
| p. 376, fn 44 | Posner 1979 following Yamey; Standard Oil | verbal (citation) |
| p. 376, §9.6 | Examples: American Tobacco (Burns 1986), General Foods / Maxwell House vs Folger's, Empire Gas | verbal |
| p. 376, fn 45 | Scherer 1980, Schmalensee 1979 | verbal (citation) |
| p. 376, fn 46 | Easterbrook 1981 | verbal (citation) |
| p. 376, §9.6 | Kreps-Wilson 1982, Milgrom-Roberts 1982b; earlier applications in §2.6 and §6.5 | verbal |
| p. 376, fn 47 | Easley et al. 1985; Selten's chain-store paradox: under symmetric information no predation occurs, however many markets | `ChainStore`, `ChainStore.incVal`, `ChainStore.postVal`, `ChainStore.entPay`, `ChainStore.IsSPE`, `ChainStore.incVal_congr`, `ChainStore.footnote_9_47` (every SPE: entry and acquiescence after every history), `ChainStore.footnote_9_47_exists` (with `ChainStore.incVal_le`, `ChainStore.incVal_acq`) |
| p. 376, fn 48 | Two-market version: example 1, §5 of the Game Theory User's Manual | verbal (citation) |
| pp. 376-377, §9.6 | Model: entry / predation or acquiescence; entrant's profit positive if acquiescence, negative if predation; strong incumbent always preys, weak finds preying costly; only the incumbent knows its type; two-market timing | `TwoMarket`, `TwoMarket.Hyp`, `TMProfile`, `IsBR`, `TwoMarket.ent2Profit`, `TwoMarket.weak2`, `TwoMarket.ent1Profit`, `TwoMarket.IsTMPBE` |
| p. 377, §9.6 | In market 2 the weak incumbent never preys (no future) | `TwoMarket.claim_9_6_a_market2` |
| p. 377, §9.6 | If the weak incumbent never preyed, predation would reveal a strong incumbent and deter entry into market 2 | `TwoMarket.claim_9_6_a_reveal`, `TwoMarket.tm_after_acq` |
| p. 377, §9.6 | If the gain from monopolising market 2 exceeds the predation cost, it cannot be an equilibrium for the weak incumbent not to prey in market 1 | `TwoMarket.claim_9_6_a`; existence `TwoMarket.claim_9_6_a_exists`; converse `TwoMarket.claim_9_6_a_converse` |
| p. 377, §9.6 | The `n`-market version is similar | verbal (the complete-information `T`-market game is `ChainStore`) |
| p. 377, §9.6 | `T`-market version: if the probability of the strong type is not too small, no entry in the first markets, a mistaken entrant is preyed on with probability 1, later entry and stochastic predation by the weak type; for `T` large a very small probability of strength suffices; cf. Exercise 2.9 | OPEN: cited (Kreps-Wilson 1982, Milgrom-Roberts 1982b); needs the full sequential-equilibrium characterisation of the `T`-stage chain-store game with incomplete information, not derived in the book |

## §9.7 The "Long Purse" Story (pp. 377-379)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 377, §9.7 | In §§9.4-9.6 predation changes only the perception of rivals' prospects; the "long purse"/"deep pocket" theory: a firm with large financial resources sustains losses longer and drives a weak firm out; predation then more often successful, surviving firm need not be the most efficient; the story fell from grace (Scherer 1980, p. 560) | verbal |
| p. 377, fn 49 | Edwards (1955, pp. 334-335) quotation; Scherer 1980 references | verbal (citation) |
| p. 377, §9.7 | Telser 1966: a financially constrained firm that will be preyed upon quits as early as possible (or does not enter), so predation does not occur in equilibrium | `claim_9_7_a` (`telserPayoff`; precise version with the predator's preying taken as given, see corrections) |
| p. 377, fn 50 | Benoit 1983, 1984: absence of predation due to complete information; with uncertainty about whether the rival is constrained, it may pay the latter to bluff (resembles KMRW) | OPEN: cited result; needs Benoit's incomplete-information finite-horizon predation game, not given in the book |
| p. 378, §9.7 | Why the prey faces a financial constraint; with an infinite credit line no predation; creditors want to avoid constraints; Fudenberg-Tirole 1985, 1986b: capital-market imperfections central | verbal |
| p. 378, §9.7 | Model: project `K`, equity `E`, debt `D = K − E`; profit `Π̃ ∈ [Π̲, Π̄]` with cdf `F`, density `f`; repay `D(1 + r)` if `Π̃ ≥ D(1 + r)`, else bankrupt, bankruptcy cost `B`, bank (priority) gets `Π̃ − B` | `DebtModel`, `DebtModel.U`, `DebtModel.V`, `DebtModel.EProfit` |
| p. 378, §9.7 | Entrepreneur's expected profit `U(D, r) = ∫_{D(1+r)}^{Π̄} [Π̃ − D(1 + r)] f dΠ̃` | `DebtModel.claim_9_7_b` (equals the expectation of `max(Π̃ − D(1 + r), 0)`) |
| p. 378, (9.16) | Bank's expected profit `V(D, r) = (1 + r)D(1 − F(D(1 + r))) + ∫_{Π̲}^{D(1+r)} (Π̃ − B) f dΠ̃` | `DebtModel.eq_9_16` (equals the expectation of the bank's payoff); identity `DebtModel.U_add_V`, `DebtModel.V_eq_sub` |
| p. 378, (9.17) | Competitive banks, cost of funds `1 + r₀`: zero profit `V(D, r) = (1 + r₀)D`; assume a unique `r(D)` with `dr/dD > 0` | `ZeroProfitRate` (assumption bundle, with footnote 51's range `1 − F − Bf > 0`); instance `uniformRate` (`uniformDebtModel`, `uniformRateFn`, `uniformRateDeriv`, `uniform_V`, `uniform_repay`); `eq_9_17` |
| p. 378, fn 51 | `r(D) > r₀`: bank gets `r` when `Π̃` high and less in bankruptcy | `DebtModel.footnote_9_51_rate` (`B > 0`, `F(D(1 + r)) > 0`), `DebtModel.footnote_9_51_rate_le` (weak, `B ≥ 0`) |
| p. 378, fn 51 | For given `D` there may be no zero-profit rate | `footnote_9_51_nonexistence` (uniform, `B = 1/2`, `r₀ = 0`, `D = 1/4`) |
| p. 378, fn 51 | `∂V/∂r ∝ 1 − F(D(1 + r)) − Bf(D(1 + r))` | `DebtModel.footnote_9_51_deriv` (`∂V/∂r = D[1 − F − Bf]`) |
| p. 378, fn 51 | Derivative of `V − (1 + r₀)D` w.r.t. `D` negative if `B` small | `DebtModel.footnote_9_51_derivD`, `DebtModel.footnote_9_51_derivD_zero_profit`, `DebtModel.footnote_9_51_derivD_neg` (at `B = 0`); along `r(D)`: `footnote_9_51_implicit`, `repay_deriv_pos` |
| p. 378, fn 51 | If `D(1 + r)` close to `Π̄`, profit decreases with `r` (f bounded away from zero) | `DebtModel.footnote_9_51_decreasing` |
| p. 378, fn 51 | Assume `1 − F − Bf > 0` in the relevant range and a zero-profit rate exists | fields `ZeroProfitRate.relevant`, `ZeroProfitRate.zeroProfit` (instance `uniformRate`) |
| p. 378, §9.7 | Entrepreneur invests iff `W = ∫_{(K−E)(1+r)}^{Π̄} [Π̃ − (1 + r)(K − E)] f dΠ̃ − (1 + r₀)E ≥ 0` | `DebtModel.W`, `DebtModel.claim_9_7_c` |
| p. 378, (9.18) | `W = [EΠ̃ − (1 + r₀)K] − [BF((1 + r)(K − E))]`: NPV in a perfect financial world minus expected bankruptcy cost; bankrupt iff `Π̃ < (1 + r)(K − E)` | `DebtModel.eq_9_18` (interpretation verbal) |
| p. 378, §9.7 | Higher equity lowers debt and the interest rate, so `dW/dE > 0` | `claim_9_7_d` (`dW/dE = Bf(x)[(1 + r) + D r'] ≥ 0`, `> 0` iff `Bf(x) > 0`), `claim_9_7_d_rate`, `claim_9_7_d_instance`; correction `claim_9_7_d_counterexample` |
| p. 378, §9.7 | Interpretation: lower bankruptcy probability, savings passed on to the entrepreneur | verbal |
| p. 378, fn 52 | The entrepreneur may find no bank willing to finance if no break-even rate exists | verbal (see `footnote_9_51_nonexistence`) |
| pp. 378-379, §9.7 | Optimality of debt contracts: Diamond 1984, Gale-Hellwig 1985, Townsend 1979 (costly state verification at cost `B`; inspect iff the firm cannot repay `D(1 + r)`) | OPEN (`claim_9_7_e`): cited result; needs the costly-state-verification contracting model and the optimality proof, not given in the book |
| p. 379, §9.7 | Two-period duopoly: firm 1 unconstrained, firm 2 must finance `K` from retained earnings and debt; predation lowers `E`; successful if it drives `E` down so that `W = 0`; worthwhile if first-period loss offset by second-period monopoly gain | `claim_9_7_f` (`ZeroProfitRate.Wfun`; `W` monotone in `E`, success region a lower set), `claim_9_7_f_worthwhile`; the duopoly competition itself is not modelled in the book |
| p. 379, §9.7 | Predation without asymmetric information between firms; firm 2 may stay in period 1 but cannot expand/modernise; exit voluntary or no financing at all | verbal |
| p. 379, fn 53 | A long-term financing contract is not credible: after predation firm 2 and the bank gain by renegotiating and not going through; Bolton-Scharfstein 1987 comparison | `DebtModel.footnote_9_53` (joint surplus `= W(E) < 0`); Bolton-Scharfstein verbal (citation) |
| p. 379, fn 54 | An equilibrium probability of bankruptcy could be introduced | verbal |
| p. 379, fn 55 | Or sell to a financially solid rival | verbal |
| p. 379, fn 56 | Holmström-Tirole 1987 §3 on debt vs equity | verbal (citation) |
| p. 379, §9.7 | Exit not the most common outcome (Scherer 1980, p. 214); prey can stop expanding or sell to the predator; failing-firm defence (Saloner 1987); treble damages; outside financing costlier than inside; venture capital (Roberts 1987) | verbal |

## §9.8 Concluding Remarks (p. 380)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 380, §9.8 | Game theory clarified the signalling properties of price and non-price competition; rejection of the Chicago view; low prices to deter entry or induce exit, high prices to promote collusion; welfare ambiguous; no operational criteria yet; long purse relies on capital-market imperfections; their welfare consequences may be serious | verbal |

## §9.9 Supplementary Section: Darwinian Selection in an Industry (pp. 380-383)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 380, §9.9 | War of attrition (Ch 8) as "bilateral predation": initial surplus of firms, passive predation (wait for the other to exit); asymmetric information about payoffs; selection of the healthiest/most motivated firms (Darwinian); positive expected profits possible; Maynard Smith 1974, Bishop et al. 1978, Riley 1980, Kreps-Wilson 1982; war of entrenchment vs extermination part of the same signalling methodology | verbal |
| p. 380, fn 57 | Competitive models of selection (Alchian 1950, Nelson-Winter 1982); learning models (Jovanovic 1982, Lippman-Rumelt 1982, Hopenhayn 1986) | verbal (citation) |
| p. 380, fn 58 | Recall Ch 8: under complete information, if the war of attrition occurs firms make no expected profit: each is indifferent between staying and exiting at each instant; Milgrom-Weber 1986 | `footnote_9_58` (Chapter 8's `claim_8_1_m_indifferent`); Milgrom-Weber verbal (citation) |
| p. 380, fn 59 | Under some conditions the equilibrium is unique; several equilibria under complete information | multiplicity under complete information: `footnote_9_59` (Chapter 8's `footnote_8_14`); uniqueness OPEN (see claim_9_9_l) |
| p. 380, fn 60 | Analogy: an acquiescing multimarket incumbent gives up future deterrence; an exiting firm abandons potential monopoly profit | verbal |
| pp. 380-381, §9.9 | Model: two firms, gross duopoly profit `Πᵈ > 0`, gross monopoly profit `Πᵐ > Πᵈ` forever after the rival leaves, private fixed costs `f_i > 0` incurred while in, density `g_i > 0` on `[0, ∞)`, cdf `G_i`, interest rate `r`, no reentry | `SelModel`, `selExample`; the rival's behaviour through the survival function of its stopping time `SelSurvival` (instances `selDirac`, `selInst`); fixed cost as operating plus opportunity cost: verbal |
| p. 381, §9.9 | The equilibrium remains an equilibrium if reentry is allowed | OPEN: asserted without argument; needs the game with reentry (strategies after exit), not specified in the book |
| p. 381, §9.9 (claim_9_9_a) | `V₁ = ∫₀ᵀ (Πᵈ − f₁)e^{−rt}dt`, `V₂ = ∫₀ᵀ (Πᵈ − f₂)e^{−rt}dt + ∫_T^∞ (Πᵐ − f₂)e^{−rt}dt` | `selV1`, `selV2`, `claim_9_9_a` |
| p. 381, §9.9 (claim_9_9_b) | A firm with `f > Πᵐ` never enters / never stays beyond date 0; a firm with `f < Πᵈ` enters and always stays | `claim_9_9_b` (staying weakly better, strictly when the rival may still be in) |
| p. 381, §9.9, fn 61 (claim_9_9_c) | Industry in mind: `G_i(Πᵈ)` close to 0, similar to a natural monopoly; the first to leave is the loser; `G_i(Πᵈ) > 0` realistic and yields uniqueness; multiplicity in the pure natural-monopoly case `G_i(Πᵈ) = 0` (Exercise 9.2) | verbal; uniqueness OPEN (claim_9_9_l); multiplicity: `exercise_9_2_ii_eqm`; the explicit equilibrium `eq_9_19_instance` is of the case `G(Πᵈ) = 0` |
| p. 381, §9.9 (claim_9_9_d) | Strategy = stopping time `T_i(f_i)`; firm 1's expected PDV `Prob[T₂ ≥ T]∫₀ᵀ(Πᵈ − f₁)e^{−rt}dt + ∫_{T₂<T}(…)g₂df₂`; `T₁(f₁)` maximises it; Nash = perfect Bayesian equilibrium | `selPayoff`, `selPayoffNever`, `selPay`, `SelIsBest` (expected payoff through the rival's survival function, tie convention as printed); checks against the printed integrand `selPayoff_dirac_win`, `selPayoff_dirac_lose` |
| p. 381, §9.9, fn 62 (claim_9_9_e) | If `f_i > f_i'` then `T_i(f_i) ≤ T_i(f_i')`; fn 62: add the two incentive-compatibility constraints | `footnote_9_62` (adding the ICs: `B(T(f)) ≤ B(T(f'))`, `selPay_affine`, `selB_mono`), `claim_9_9_e` (needs `S > 0`, `selB_strictMono`), counterexample without it `footnote_9_62_counterexample` |
| p. 382, §9.9 (claim_9_9_f) | The higher the cost the sooner the firm leaves (Darwinian); `T_i` strictly decreasing, hence differentiable a.e. | monotonicity `claim_9_9_e`; a.e. differentiability of a monotone `T_i` `claim_9_9_f`; strict decrease OPEN: only cited (fn 63, Fudenberg-Tirole 1986c), needs the existence/characterisation of equilibrium |
| p. 382, fn 63 | See Fudenberg-Tirole 1986c for a full characterisation of equilibrium | OPEN: cited result |
| p. 382, §9.9 (claim_9_9_g) | `F_i(t) ≡ T_i⁻¹(t)`, the cost level that exits at `t` | `claim_9_9_g` |
| p. 382, §9.9 (claim_9_9_h) | Conditional probability that `j` gives up in `[t, t + dt]`: `(g_j(F_j)/G_j(F_j))[−F_j'(t)dt]`; `i` loses `F_i(t) − Πᵈ` per unit of time | `claim_9_9_h`; marginal payoff `selPayoff_hasDerivAt` |
| p. 382, (9.19) | `F_i(t) − Πᵈ = (−(g_j(F_j)/G_j(F_j))F_j'(t))((Πᵐ − F_i(t))/r)`; otherwise the firm could gain by moving its departure date | `eq_9_19` (necessary first-order condition), `eq_9_19_foc`; sufficiency (global optimality over `[0, +∞]`) `eq_9_19_best_response`; explicit solution with equilibrium verification `eq_9_19_instance` |
| p. 382, §9.9 | (9.19) and its analogue for `j` form a system of differential equations | verbal (the system is the hypothesis of `eq_9_19_best_response`) |
| p. 382, §9.9 (claim_9_9_i) | Boundary conditions `F_i(0) = Πᵐ` (a firm enters only if it can survive as a monopoly, and waits to see whether the rival gives up immediately) and `lim F_i(t) = Πᵈ` (rival's instantaneous exit probability tends to 0; negligible duopoly losses) | `F_i(0) = Πᵐ`: `claim_9_9_i`, `claim_9_9_i_instance`; `lim F_i = Πᵈ`: heuristic, verbal (holds in `figure_9_3`) |
| p. 382, fn 64 | The rival gives up immediately with positive probability iff `G_j(Πᵐ) < 1` | `footnote_9_64` (with `claim_9_9_b`) |
| p. 382, §9.9 (claim_9_9_j) | Selection may take long: at any moment positive probability the industry is still shared and positive probability one has dropped out | `claim_9_9_j` |
| p. 382, Fig. 9.3 | (a) stationary payoffs: `F_i(t)` falls from `Πᵐ` toward `Πᵈ`, infinite selection; (b) growing profits: `F_i(t)` meets the increasing `(AΠ_i^d)(t)` at `t₀`, finite selection | (a) `figure_9_3` (explicit `F(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + √t)`); (b) graphical, its content `claim_9_9_k`, `footnote_9_65` |
| p. 382, §9.9 (claim_9_9_k) | Time-varying profits (Fudenberg-Tirole 1986c: learning by doing, growing/declining demand): selection may stop in finite time; both in at `t₀` ⇒ duopoly forever; at `t₀` indifference, boundary condition `F_i(t₀) = (AΠ_i^d)(t₀)`, `(AΠ_i^d)(t) ≡ ∫_t^∞ Π_i^d(s)re^{−r(s−t)}ds` | `selAvg`, `claim_9_9_k` (indifference iff `f = (AΠᵈ)(t₀)`), `selAvg_const`; that selection may stop in finite time in the generalised model: OPEN (the time-varying model is only sketched) |
| p. 383, fn 65 | If `Π_i^d(s)` is increasing, `(AΠ_i^d)(t)` is increasing | `footnote_9_65` (nondecreasing, bounded profits) |
| p. 383, §9.9 (claim_9_9_l) | Fudenberg-Tirole show that the perfect Bayesian equilibrium exists and is unique | OPEN: cited result; needs existence and uniqueness for the boundary-value problem (9.19) with `F_i(0) = Πᵐ`, `F_i(∞) = Πᵈ` |
| p. 383, §9.9, fn 66 (claim_9_9_m) | Symmetric case: a higher hazard `g/G` for all `f` makes selection take longer: `T_i(f_i)` increases for all `f_i ≤ Πᵐ`; fn 66: (9.19) suggests a lower slope `|F'(t)|` | `eq_9_19_exit_time` (9.19 in exit-time form), `claim_9_9_m`, `claim_9_9_m_instance`; time distribution of exit must also account for the changed cost distribution: verbal |
| p. 383, §9.9 (claim_9_9_n) | Welfare ambiguous: collusive duopoly ⇒ planner hastens exit (rent dissipated through duplicated fixed costs); competitive duopoly ⇒ firms exit too soon | verbal |
| p. 383, §9.9 (claim_9_9_o) | Two meanings of "selecting the fittest": a firm exits later when its cost is lower (always holds); the remaining firm is the more efficient one (only for symmetric profit functions and cost distributions); different distributions may select the wrong firm | first: `claim_9_9_e`; second (symmetric): `claim_9_9_o`; wrong firm: explicit asymmetric equilibria of (9.19) `claim_9_9_o_asym` (`selAsymF`, `selAsymT`, `selAsymG`, `selAsymF_props`, `selAsym_ode`, `selAsym_best`, `selAsymG_lt`), the higher-cost firm survives with positive probability `claim_9_9_o_wrong`, instance with different distributions `claim_9_9_o_wrong_instance` |
| p. 383, §9.9 | Fudenberg-Kreps 1987 model: firm 0 in `N` markets, common cost `f₀ ~ G₀`, rivals' costs `f_j ~ G` independent, markets identical | verbal (the single-market building block is `SelModel`) |
| p. 383, §9.9 (claim_9_9_p) | Behaviour in one market unobserved in the others: `N` independent identical wars of attrition obeying (9.19) | `claim_9_9_p` |
| p. 383, §9.9 (claim_9_9_q) | Informational leakage, simultaneous wars, prohibitive reentry: equilibrium unchanged; with `N − k` rivals in, cost `(N − k)(f₀ − Πᵈ)` and gain `(N − k)(−(g/G)F')(Πᵐ − f₀)/r`, so the incumbent's differential equation is unchanged | `claim_9_9_q` (the factor `N − k` cancels); the full equilibrium claim OPEN (cited Fudenberg-Kreps; needs the multimarket game) |
| p. 383, §9.9 (claim_9_9_r) | Role of the no-reentry condition; under some assumptions information leakage may benefit or hurt the multimarket firm | OPEN: cited result (Fudenberg-Kreps 1987), assumptions not stated |
| p. 383, §9.9 | The following exercises pertain to incomplete-information wars of attrition | verbal |

## Exercises 9.2-9.3 and Answers (pp. 384-385)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 384, Exercise 9.2 | Riley 1980: two animals, time cost, prize `v`, payoff `−t` (loser) or `v − t` (winner), private valuations `v_i ~ G`, `V_i(t)` the valuation dropping out at `t` | `rileyPayoff`, `rileyNever`, `rileyPayoff_hasDerivAt` |
| p. 384, Exercise 9.2(i) | Intuitive argument: equilibrium differential equations `V_j(t)V_i'(t)g(V_i(t)) = 1 − G(V_i(t))` | `exercise_9_2_i` (first-order condition of the expected payoff) |
| p. 384, Exercise 9.2(ii) | `G(v) = 1 − e^{−v}`: a continuum of equilibria indexed by `K ∈ [0, +∞)`, `V₁(t) = K√t`, `V₂(t) = (2/K)√t` | `exercise_9_2_ii` (ODE identities), `exercise_9_2_ii_eqm` (equilibrium for every `K > 0`, global optimality, via `riley_best_response`, `rileyExpS`, `rileyPhi`, `rileyExpS_integral`, `rileyExpS_integral_Ioi`); printed `K = 0` corrected: `exercise_9_2_ii_K_zero` |
| p. 384, Exercise 9.2(ii) | How does this differ from the war of attrition of the section? | `exercise_9_2_ii_difference` (side by side: with finite endpoint, i.e. `G_j(Πᵈ) > 0`, the conserved quantity of the hazard system is pinned, `woa_orbit_pinned`, `woa_orbit_same`, `woa_orbit_const`; without it the Riley family `K√t`, `(2/K)√t` are equilibria with pairwise distinct conserved quantities `log(2/K²)` and diverging hazards, `exercise_9_2_ii_orbit`, `exercise_9_2_ii_orbit_injective`); the section's model with `G_i(Πᵈ) = 0`: a continuum of equilibria for fixed distributions `exercise_9_2_ii_section_continuum`; uniqueness for `G_i(Πᵈ) > 0` itself remains OPEN (claim_9_9_l) |
| pp. 384-385, Answer 9.2(i) | Animal 1 loses `dt`, wins `v₁` with conditional probability `g(V₂)V₂'dt/(1 − G(V₂))`; loss = benefit for `v₁ = V₁(t)` | `exercise_9_2_i` |
| p. 385, Answer 9.2(ii) | Exponential: `g/(1 − G) = 1` (scan shows "1 + G": gutter artefact), so `V_jV_i' = 1`; economic difference: natural monopoly with probability 1 (`G_i(Πᵈ) = 0`); technical: `1 − G_j(V_j(t)) → 0`, a boundary condition at infinity is lost, hence multiplicity | `exercise_9_2_ii` (`g/(1 − G) = 1`, `V_jV_i' = 1`); differences: `exercise_9_2_ii_difference`, `exercise_9_2_ii_orbit` (survival `e^{−V_j} → 0`, every type leaves: natural monopoly with probability 1), `exercise_9_2_ii_section_continuum`, `woa_orbit_pinned` (the lost boundary condition) |
| p. 384, Exercise 9.3 | Kreps-Wilson 1982: time `[0, 1]`, strong types (prob. `p`, `q`) never concede; weak 1 loses 1 per unit of time, gains `a` after the rival concedes (`a(1 − t) − t` if it wins at `t`, `−t` if it concedes); weak 2 likewise with `b`; no discounting | verbal (payoffs enter `exercise_9_3_i_hazard`, `exercise_9_3_i_k`, `kwWeak2Payoff`) |
| p. 384, Exercise 9.3(i) | From `0⁺` on, posteriors `p_t`, `q_t` lie on `q = p^{b/a}` | `exercise_9_3_i_hazard`, `exercise_9_3_i` (`q_t = kp_t^{b/a}`), `exercise_9_3_i_k` (`k = 1`), `exercise_9_3_i_path` |
| p. 384, Exercise 9.3(ii) | One weak type exits with positive probability at date 0 exactly (an atom at `t = 0`); how are weak types' payoffs affected by `a`, `b`, `p`, `q`? | `exercise_9_3_ii_atom` (needs `q₀ ≠ p₀^{b/a}`), `kwBayes`, `kwBayes_zero`, `exercise_9_3_ii` (atom size, posterior jump); payoffs and comparative statics `kwWeak2Payoff`, `exercise_9_3_ii_payoff` |
| p. 385, Answer 9.3(i) | Weak types indifferent for `t > 0`; drop rates `π_t`, `ρ_t`; `1 = [(1 − q_t)ρ_t][a(1 − t)]`; Bayes `q̇ = q(1 − q)ρ`; `q̇ = q/a(1 − t)`, `ṗ = p/b(1 − t)`; `q_t = kp_t^{b/a}`; `k = 1` since otherwise a player is known strong at `t₀ < 1` while the other's weak type should wait at `t₀ − ε` | `exercise_9_3_i_hazard`, `exercise_9_3_i`, `exercise_9_3_i_k`, `exercise_9_3_i_path` (the `t₀ − ε` deviation argument verbal) |
| p. 385, fn 67 | Bayes' rule in discrete time `q(t + dt) = q/(q + (1 − q)(1 − ρ dt))` gives `q̇ = q(1 − q)ρ` | `footnote_9_67` |
| p. 385, Answer 9.3(ii) | At date 0 the players are not on the curve, so one must drop out with positive probability to reach it; Kreps-Wilson 1982 | `exercise_9_3_ii_atom`, `exercise_9_3_ii`; citation verbal |

## References (pp. 386-388)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 386-388 | References | verbal (bibliographic) |

## Review Exercises 35-38 (first tag [9], pp. 469-470)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 469, Review Exercise 35 [9]** (model) | Price duopoly `qᵢ = a − b pᵢ + d pⱼ`, `b > 0`, `−b ≤ d ≤ b`; costs `c_L`/`c_H` with equal probabilities (independent), each firm knows only its own | `re35Interim`, `IsRE35Eqm`, `re35Interim_eq`, `re35_bestResp_iff`; MWG Bayesian game `re35BayesGame`, `re35BayesGame_isPrior`, `re35BayesGame_expectedPayoff_zero`, `re35BayesGame_expectedPayoff_one` |
| p. 469, Review Exercise 35(i) | One-period price equilibrium: unique, symmetric, `pᵢ(c) = (a + d pᵉ + b c)/(2b)`, `pᵉ = (a + b cᵉ)/(2b − d)` (global best responses) | `review_exercise_35_i` (iff, so existence and uniqueness), `review_exercise_35_i_exists`, `re35Pe`, `re35Strat`; bridge to MWG's BNE `re35_isBNE_iff`; `re35Strat_d_zero` |
| p. 470, Review Exercise 35(ii) | Two periods: does the one-period equilibrium give the first-period prices? Does the sign of `d` matter? | `d = 0`: yes, every optimal plan charges the one-period price in both periods whatever the rival's reaction: `review_exercise_35_ii_d_zero` (with `saiProfit_d_zero`); `d ≠ 0`: no, against a rival pricing by (9.4) at a perceived cost increasing in the first-period price the one-period price is not optimal and raising it pays, for either sign of `d`: `review_exercise_35_ii_signal` (`re35Total`) |
| p. 470, Review Exercise 35(ii) | "If you are courageous, solve for the dynamic equilibrium" | Symmetric pure-strategy separating PBE with point beliefs `IsRE35SepPBE` (`re35P2`, `re35P2_fix`, `re35W`, `RE35NoMimic`, `re35Bel`, `re35W_le`); second-period continuation = unique Bayesian equilibrium of each subgame `review_exercise_35_ii_stage2`; sufficiency `review_exercise_35_ii_suff`; the one-period prices are first-period equilibrium prices iff no-mimicking holds at them `review_exercise_35_ii_one_period`; otherwise the low type is undistorted and the high type distorts in every separating PBE `review_exercise_35_ii_distort`; instances `review_exercise_35_ii_one_period_instance`, `review_exercise_35_ii_distort_instance` (both signs of `d`). All symmetric equilibria with finitely supported mixed first-period strategies `IsRE35MixPBE` (module `ReviewExercise35Dynamic`): second period after arbitrary beliefs `review_exercise_35_ii_stage2_beliefs`, `review_exercise_35_ii_stage2_payoff`; reduction to the signalling problem `re35R` (`re35MixCont_eq`, `re35MixPay_eq`, `isRE35MixPBE_iff`; `re35W_eq` links `re35W`). (a) Pooling: equilibrium for some beliefs iff for the pessimistic ones iff `RE35PoolCond` `review_exercise_35_ii_pool_iff`; existence iff `b(c_H − c_L) ≤ √(4bδΔ_L) + √(4bδΔ_H)` `review_exercise_35_ii_pool_exists_iff`; instances `review_exercise_35_ii_pool_instance`, `review_exercise_35_ii_no_pool_instance`. (b) Hybrid: supports sorted by the index `re35Psi` (`re35R_diff`, `review_exercise_35_ii_sorting`, `review_exercise_35_ii_shared_psi`), low-only price = one-period best response `review_exercise_35_ii_low_only`, high-only prices symmetric about the best response `review_exercise_35_ii_high_only`, interior posteriors at shared prices `re35Mix_shared_mu`; sufficient conditions `review_exercise_35_ii_hybrid_suff`, existence `review_exercise_35_ii_hybrid_instance`. (c) Intuitive criterion `RE35Intuitive` (local; `re35Intuitive_iff`): shared prices need `Y(c) ≤ 2x + κ(c)` `review_exercise_35_ii_shared_intuitive`, iff for pooling `review_exercise_35_ii_pool_intuitive_iff`; least-cost separating profile `re35LCL`, `re35LCH` is an equilibrium iff `RE35HIC` and then passes the criterion `review_exercise_35_ii_least_cost` (also an `IsRE35SepPBE`, `review_exercise_35_ii_least_cost_sep`); under single crossing `RE35SC` (sufficient condition `re35SC_of`) it is the unique outcome passing the criterion `review_exercise_35_ii_intuitive` (among separating outcomes without `RE35SC`: `review_exercise_35_ii_intuitive_sep`), instance `review_exercise_35_ii_intuitive_instance`; without `RE35SC` uniqueness fails `review_exercise_35_ii_intuitive_counter` (see corrections) |
| p. 470, Review Exercise 35(ii) (cont.) | Hybrid existence, asymmetric equilibria, infinite support | Support: `re35_three_shared`, `re35_three_equidist`, `review_exercise_35_ii_shared_le_two`, `review_exercise_35_ii_high_only_le_two`, `review_exercise_35_ii_support_card` (≤ 5 prices). Hybrid: `IsRE35Hybrid`, `RE35HybCond`, exact characterisation `review_exercise_35_ii_hybrid_iff` (`re35Hybrid_necessary`, `re35Hybrid_sufficient`, `re35_hyb3_pbe`, `re35_hyb_build`), nonexistence `review_exercise_35_ii_no_shared`, instances `review_exercise_35_ii_hybrid_exists_instance`, `review_exercise_35_ii_no_hybrid_instance`. Asymmetric: `IsRE35AsymPBE`, `RE35RedEq`, `isRE35AsymPBE_iff`, `isRE35MixPBE_iff_asym`, carry-over `re35RedEq_indiff`, `re35RedEq_dev_bound`, `re35RedEq_sorting`, `re35RedEq_low_only`, `re35RedEq_high_only`, `re35RedEq_shared_le_two`, `re35RedEq_pool_iff`, `re35RedEq_sep_iff`, characterisation `re35RedEq_shift`, `re35_asym_means`, new outcome `review_exercise_35_ii_asym_instance` (stage 2: `review_exercise_35_ii_stage2_beliefs` already asymmetric). Infinite support: `IsRE35MeasPBE`, `isRE35MeasPBE_iff`, `review_exercise_35_ii_measure_finite`, `review_exercise_35_ii_measure_to_finite`, `review_exercise_35_ii_finite_to_measure`. Selection in the asymmetric game: `RE35FirmIntuitive`, `RE35AsymIntuitive`, `RE35RedIntuitive`, `re35FirmIntuitive_iff`, `re35RedEq_shared_intuitive`, `re35RedEq_intuitive_sep`, `re35RedEq_intuitive`, `re35_asym_sym_means`, `review_exercise_35_ii_asym_intuitive`, `review_exercise_35_ii_asym_intuitive_sep`, `review_exercise_35_ii_asym_least_cost`, `review_exercise_35_ii_asym_instance_not_intuitive` |
| p. 470, Review Exercise 36 [9]* | Review and compare the theories linking predation and asymmetric information | verbal |
| p. 470, Review Exercise 37 [9]** (model, i) | Linear city of length 1, uniform consumers, transport cost `t`, unit demand valuation `v`, `3t/2 ≥ v ≥ t`; firm 1 at the left end, firm 2 possibly at the right end; zero costs | `re37MonoDemand`, `re37Mono`, `re37Profit1`, `re37Profit2`, `re37Q`, `re37Duo` (Chapter 7's `cityDemand`, `linCost`); closed forms `re37MonoDemand_eq`, `re37Demand1_eq`, `re37Demand2_eq`, `re37Mono_eq`, `re37Mono_mid`, `re37Mono_high`, `re37Mono_low`, `re37Mono_half`, `re37Mono_lt`, `re37Mono_le`, `re37_mul_clamp_le` |
| p. 470, Review Exercise 37(i) | Without entry firm 1's monopoly profit is `v²/4t` | `review_exercise_37_i_monopoly` (global maximum, unique optimal price `v/2`) |
| p. 470, Review Exercise 37(i) | With entry each firm's duopoly profit is `½(v − t/2)` and the duopoly price is `v − t/2` | `review_exercise_37_i_duopoly` (Nash, global best responses), `review_exercise_37_i_symm_unique` (only symmetric equilibrium); kink equilibria `re37_kink_br`, `re37_kink_nash`; asymmetric equilibria `review_exercise_37_i_asymm` (departure) |
| p. 470, Review Exercise 37(ii) (model) | Milgrom-Roberts on the line: firm 1 privately knows `v ∈ {v̲, v̄}`, `3t/2 ≥ v̄ ≥ v̲ ≥ t`; firm 2 observes the first-period price, enters, learns `v`; entry cost between `½(v̲ − t/2)` and `½(v̄ − t/2)`; discount `δ`; separating equilibrium | `re37Val`, `re37LP` (instance of §9.4's `LPModel`), `RE37Hyp`, `re37Hyp_instance`, `RE37Hyp.lt`, `RE37Hyp.val_ge`, `RE37Hyp.val_le`, `re37LP_Mm`, `re37LP_pay`, `re37LP_entProfit`, `re37_gap`, `re37_poly`, `re37_nec` |
| p. 470, Review Exercise 37(ii)(a) | Price of firm 1 when `v = v̄` | `review_exercise_37_ii_a` (`v̄/2`, entry follows; type `v̲`'s price deters entry) |
| p. 470, Review Exercise 37(ii)(b) | Conditions on `p₁` when `v = v̲` | `review_exercise_37_ii_b` (necessary: analogues of (9.9)-(9.10)), `review_exercise_37_ii_b_suff` (sufficient, every prior) |
| p. 470, Review Exercise 37(ii)(b) | How does `p₁` compare with `v̲/2`? | `review_exercise_37_ii_b_lt` (`p₁ < v̲/2` when `(v̄ − v̲)² < δ(v̄ − t)²`, `δ ≤ 1`), `review_exercise_37_ii_b_ge` (otherwise `v̲/2` separates) |
| p. 470, Review Exercise 37(ii)(c) | For `δ = 1`, `v̄ = 3t/2` the least-cost separating price is `p₁ = t/2 < v̲/2` | `review_exercise_37_ii_c` (`t/2` separates and is the only separating price; `t/2 ≤ v̲/2`, strict iff `v̲ > t`), `review_exercise_37_ii_c_counter` (correction at `v̲ = t`), MWG PBE bridge `review_exercise_37_ii_c_isPBE` |
| p. 470, Review Exercise 38 [9, 11]** (model) | Entrant E/N, incumbent P/A; payoffs (incumbent, entrant) N `(4, 0)`, E-P `(1, −1)`, E-A `(2, 1)` | `re38Chain` (§9.6's `ChainStore`) |
| p. 470, Review Exercise 38(i) | Perfect equilibrium of the one-shot game | `review_exercise_38_i` (unique SPE (E, A), payoffs `(2, 1)`) |
| p. 470, Review Exercise 38(ii) | Repeated twice, `δ = 1`: the equilibrium | `review_exercise_38_ii` (unique SPE: entry and acquiescence after every history) |
| p. 470, Review Exercise 38(iii) (model) | With probability `1 − α` the incumbent earns 3 after E-P ("enjoys preying"); private type | `re38TM` (§9.6's `TwoMarket`), `re38TM_hyp`; the enjoying type preys: `review_exercise_38_iii_strong` |
| p. 470, Review Exercise 38(iii) | Does the incumbent with the original payoffs play as in (ii)? Does the entrant learn the type in period 1? | `review_exercise_38_iii` (no: it preys with positive probability in every PBE); learning: `review_exercise_38_iv_le` (none), `review_exercise_38_iv_gt` (partial after P, full after A) |
| p. 470, Review Exercise 38(iv) | Solve (iii), cases `α ≤ 1/2` and `α > 1/2` | `review_exercise_38_iv_le`, `review_exercise_38_iv_gt` (incl. the further threshold `α = 3/4` for first-period entry), `review_exercise_38_iv_exists`; lemmas `re38_interior`, `re38_none` |
