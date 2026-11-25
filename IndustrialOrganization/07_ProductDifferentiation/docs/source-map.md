# Source map

Jean Tirole, *The Theory of Industrial Organization*, Chapter 7, "Product Differentiation: Price
Competition and Non-Price Competition", pp. 277-304, with the chapter's Answers and Hints
(pp. 300-301) and the Review Exercises whose first tag is `[7]` (Exercises 27 and 31,
pp. 467-469). Printed pages; Lean names relative to `TIO.ProductDifferentiation`. Covered: the
chapter introduction and free entry; the linear city with linear and quadratic transport costs,
the price equilibria (7.1)-(7.8), Bertrand at a common location and Exercise 7.1 (§7.1.1.1);
location choice and maximal differentiation (d'Aspremont-Gabszewicz-Thisse, (7.9)-(7.11)), the
social optimum and Exercise 7.2 (§7.1.1.2); Salop's circular city, free entry, welfare,
footnote 7 and Exercises 7.3-7.4 (§7.1.2); Hotelling's minimal differentiation, footnotes 12
and 18 (§7.1.3); Chamberlin's monopolistic competition, the perfect-symmetry axiom and excess
capacity (§7.2); Butters' informative advertising ((7.12)) and the Grossman-Shapiro oligopoly
((7.13)-(7.17), footnotes 27-29) (§7.3); vertical differentiation and maximal quality
differentiation (§7.5.1); and the Dixit-Stiglitz model ((7.18)-(7.21), footnote 40, §7.5.2).
Page images were read for every page except p. 300 (the end of §7.5.2 and the start of the
Answers and Hints) and p. 304 (blank), which are not in the source copy: their items are OPEN
("page not in source copy") and are not reconstructed. Items marked verbal are listed only
(verbal, graphical, bibliographic or cited); OPEN items state what is missing; departures and
book errors are in [corrections](corrections.md).

## Chapter 7 introduction (pp. 277-279)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 277 | Bertrand paradox rests on homogeneous products; differentiation sustains price above marginal cost in a nonrepeated relation | verbal (precise instances: `eq_7_1` vs `eq_7_3`) |
| p. 277 | Timing: products (locations) chosen first, prices second | verbal |
| p. 278 | Location / spatial-differentiation model (Hotelling 1929); taste interpretation | verbal (model: `linCost`, `quadCost`, `coveredDemand`) |
| p. 278 | Two-stage solution: price equilibrium given locations, then reduced-form entry/location | verbal |
| p. 278 | Principle of differentiation; fixed costs limit the spectrum of goods | verbal |
| p. 278 | Free entry: many potential firms, same technology, approximately zero profit (large market) | verbal |
| p. 278 | Noninteger zero-profit number: the actual number is the integer closest to but not exceeding it | `claim_7_0_a`, `claim_7_0_a_instance`, `IsFreeEntryNumber` |
| p. 278 | Roadmap (§7.1 line and circle; vertical differentiation; §7.2; §7.3) | verbal |
| p. 278, fn 1 | Horizontal differentiation in Ch 2 | verbal |
| p. 278, fn 2 | Applications (Baker-Bresnahan 1985, Bresnahan 1987) | verbal |
| p. 279 | Monopolistic competition defined; roadmap of §7.3 | verbal |

## §7.1.1 The linear city (p. 279)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 279 | Model: city `[0,1]`, uniform consumers, unit demands, surplus `s̄`, unit cost `c`, linear transport `tx` | `linCost`, `coveredDemand`, `cityDemand` |
| p. 279 | Variant: quadratic transport `tx²` | `quadCost` |

## §7.1.1.1 Price competition (pp. 279-281)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 279 | Assumptions: no firm without demand (holds in equilibrium), market covered (if `s̄` large) | verbal; precise: `lcg_eqm_br`, `claim_7_1_g_demands`, `claim_7_1_g_sbar` |
| p. 279, fn 3 | Linear-cost demand derivation in §2.1 | `footnote_7_3` |
| p. 279 | Quadratic, extremes: indifferent consumer `p₁ + tx² = p₂ + t(1 − x)²`, `D₁ = (p₂ − p₁ + t)/2t`, `D₂ = (p₁ − p₂ + t)/2t` | `claim_7_1_a` (global form: `lc_demand₁`, `lc_demand₂`) |
| p. 279 | At the extremes linear and quadratic costs give the same demands | `claim_7_1_a_remark` |
| pp. 279-280 | Not robust: fails away from the extremes (and if the market is not covered) | `claim_7_1_a_remark_not_robust` (locations); uncovered case verbal |
| p. 280 | Profit `Πⁱ = (pᵢ − c)(pⱼ − pᵢ + t)/2t` | `claim_7_1_b` |
| p. 280 | Strategic complements, `Πⁱᵢⱼ > 0` | `claim_7_1_b` |
| p. 280 | Strategic complementarity holds for all models in the chapter except monopolistic competition | verbal |
| p. 280 | FOC `pⱼ + c + t − 2pᵢ = 0`, SOC, best response | `claim_7_1_c` |
| p. 280 (7.1) | `p₁ᶜ = p₂ᶜ = c + t`, unique Nash equilibrium (linear and quadratic) | `eq_7_1`, `eq_7_1_mwg` |
| p. 280 (7.2) | `Π¹ = Π² = t/2` | `eq_7_2` |
| p. 280 | Higher `t` softens competition; `t = 0` gives Bertrand | verbal; `t = 0` cost comparison: `claim_7_1_d` |
| p. 280 | Same location: comparing generalized costs = comparing prices, Bertrand | `claim_7_1_d`, `claim_7_1_d_demand` |
| p. 280 (7.3) | `p₁ᶜ = p₂ᶜ = 0` (printed; true value `c`) | `eq_7_3` (corrected), `eq_7_3_printed_false`, `eq_7_3_printed_false_instance` |
| p. 280 (7.4) | `Π¹ = Π² = 0` | `eq_7_4` |
| p. 280 | General locations: firm 1 at `a ≥ 0`, firm 2 at `1 − b`, `1 − a − b ≥ 0` | `quadProfit₁`, `quadProfit₂` (quadratic); `linCost` (linear) |
| p. 280 | Linear costs, interior locations: demand and profits discontinuous, nonconcave | `claim_7_1_e`, `claim_7_1_e_nonconcave` |
| p. 280 | d'Aspremont-Gabszewicz-Thisse (1979): no pure-strategy price equilibrium for locations near the centre | OPEN: only cited; needs the full best-response analysis of the discontinuous linear-cost game |
| p. 280, fn 4 | Firm 2's turf compares `p₁` with `p₂ − t(1 − a − b)`, independent of `x`; whole turf switches | `footnote_7_4`, `claim_7_1_e` |
| p. 280, fn 5 | A mixed-strategy price equilibrium exists (Dasgupta-Maskin 1986) | OPEN: only cited; needs the Dasgupta-Maskin existence theorem for discontinuous games |
| p. 280 | Quadratic costs: demand and profit continuous and concave | `claim_7_1_f` |
| p. 280 (7.5) | `D₁ = a + (1 − a − b)/2 + (p₂ − p₁)/2t(1 − a − b)` | `eq_7_5` (global clamped form `lc_demand₁`) |
| p. 281 (7.6) | `D₂ = b + (1 − a − b)/2 + (p₁ − p₂)/2t(1 − a − b)` | `eq_7_6` (global clamped form `lc_demand₂`) |
| p. 281 | Interpretation: own turf `a` plus half of the in-between consumers, plus a price-sensitivity term | verbal |
| p. 281 | "The Nash equilibrium in prices, which always exists" | `claim_7_1_g`, `claim_7_1_g_demands`, `claim_7_1_g_sbar` |
| p. 281 (7.7) | `p₁ᶜ(a, b) = c + t(1 − a − b)(1 + (a − b)/3)` | `eq_7_7` |
| p. 281 (7.8) | `p₂ᶜ(a, b) = c + t(1 − a − b)(1 + (b − a)/3)` | `eq_7_8` |
| p. 281, Exercise 7.1* | Check (7.5)-(7.8) | `exercise_7_1` |
| p. 300, Answer 7.1 | Answer to Exercise 7.1 | OPEN: page not in source copy |

## §7.1.1.2 Product choice (pp. 281-282)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 281 | Model: two-stage game, (1) simultaneous location choice, (2) simultaneous price choice | `locPrice₁`, `locPrice₂`, `locProfit₁`, `locProfit₂`, `IsLocationEqm`, `fullLocPayoff` |
| p. 281 | Each firm anticipates that location affects both demand and the intensity of price competition | verbal (precise form: `claim_7_1_h_envelope`) |
| p. 281 (7.9) | Reduced form `Π¹(a, b) = [p₁ᶜ(a, b) − c] D₁[a, b, p₁ᶜ(a, b), p₂ᶜ(a, b)]`, `D₁` from (7.5) | `eq_7_9`, `redProfit₁`, `locR` |
| p. 281 | Location equilibrium: firm 1 maximises `Π¹(a, b)` in `a` given `b`, similarly firm 2; analogy with the capacity-then-price game of Ch 5 | `IsLocationEqm` (analogy verbal) |
| p. 281 | d'Aspremont et al. (1979): with quadratic costs the equilibrium has the firms at the two extremes (maximal differentiation) | `claim_7_1_h` (Tirole's ordered strategy space), `claim_7_1_h_full` (all of `[0, 1]²`) |
| p. 281 | Softened price competition ("to trigger a low price from the rival") | verbal (precise: `eq_7_11`, `claim_7_1_i`) |
| p. 281 | Envelope theorem: `∂Π¹/∂p₁ = 0`; `dΠ¹/da = (p₁ᶜ − c)(∂D₁/∂a + (∂D₁/∂p₂)(dp₂ᶜ/da))` (demand effect + strategic effect) | `claim_7_1_h_envelope` |
| p. 281 (7.10) | `∂D₁/∂a = 1/2 + (p₂ᶜ − p₁ᶜ)/2t(1 − a − b)² = (3 − 5a − b)/6(1 − a − b)` | `eq_7_10` |
| p. 281 (7.11) | `(∂D₁/∂p₂)(dp₂ᶜ/da) = (1/2t(1 − a − b))·t(−4/3 + 2a/3) = (−2 + a)/3(1 − a − b)` | `eq_7_11` |
| p. 281 | Mark-up positive, `dΠ¹/da < 0`: firm 1 wants to move leftward, similarly firm 2 | `claim_7_1_h_deriv`, `loc_locR_anti` |
| pp. 281-282 | Demand effect positive if `a ≤ 1/2` (using `1 − b ≥ a`): move toward the centre for given prices | `claim_7_1_i` |
| p. 282 | General result that for given prices firms want to locate at or near the centre (§7.1.3) | verbal (forward reference) |
| p. 282 | The strategic effect dominates the market-share effect | `claim_7_1_i`, `claim_7_1_h_deriv` |
| p. 282 | Planner minimises average transport cost; pricing does not affect total surplus for given locations and covered market (inelastic demand) | verbal |
| p. 282 | Socially optimal locations `1/4`, `3/4` (middle of each half); market outcome too differentiated | `claim_7_1_j` (quadratic), `claim_7_1_j_linear` (linear), `transportCost`, `linTransportCost` |

## §7.1.1.2 Exercise 7.2 (p. 282) and Answer (p. 301)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 282, Exercise 7.2** | Model: linear costs, firms at the extremes, marginal costs `c₁`, `c₂` not too different, positive market shares | `linProfit₁`, `linProfit₂` (own cost), hypothesis `|c₁ − c₂| < 3t`; shares: `exercise_7_2_i` |
| p. 282, Exercise 7.2 (i) | Reaction functions `pᵢ = Rᵢ(pⱼ)` | `exercise_7_2_i_reaction`, `ex72Reaction`, `ci_lcg_br_char` |
| p. 282, Exercise 7.2 (i) | Nash prices `pᵢ(cᵢ, cⱼ)` and reduced-form profits `Πⁱ(cᵢ, cⱼ)` | `exercise_7_2_i`, `ex72Price`, `ex72Profit` |
| p. 282, Exercise 7.2 (ii) | `∂²Πⁱ/∂cᵢ∂cⱼ < 0` | `exercise_7_2_ii` |
| p. 282, Exercise 7.2 (iii) | First-period cost choice with `φ' < 0`, `φ'' > 0`: direct effect and strategic effect, as in the location game | `exercise_7_2_iii` |
| p. 301, Answer 7.2 (i) | `Dᵢ = (pⱼ − pᵢ + t)/2t`; `Rᵢ(pⱼ) = (pⱼ + t + cᵢ)/2`; `pᵢ = Rᵢ[Rⱼ(pᵢ)]`; `pᵢ = t + (2cᵢ + cⱼ)/3`; `Πⁱ = (t + (cⱼ − cᵢ)/3)²/2t` | agrees: `exercise_7_2_i_reaction`, `exercise_7_2_i` |
| p. 301, Answer 7.2 (ii) | "This is straightforward." | hint only; the claim is `exercise_7_2_ii` (`−1/9t`) |
| p. 301, Answer 7.2 (iii) | Envelope theorem: terms `−Dᵢ` (direct) and `(pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t > 0` (strategic; reaction curves upward sloping), besides `φ'(cᵢ)` | agrees: `exercise_7_2_iii` (`∂pⱼ/∂cᵢ = 1/3`) |

## §7.1.2.1 The circular city: the model (pp. 282-283)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 282 | Motivation: entry with no barriers but fixed costs; circle makes product space homogeneous | verbal |
| p. 282 | Salop (1979) model: consumers uniform on circle of perimeter 1, unit demand, linear transport `t`, buy if generalized cost ≤ s̄; one location per firm; fixed cost `f`, marginal cost `c < s̄`; profit `(pᵢ − c)Dᵢ − f` | `arcDist`, `salopDemand`, `salopProfit`, `linT`, `salop_demand_le`, `salop_demand_ge`, `salop_demand_eq` |
| pp. 282-283 | Two-stage game: simultaneous entry, firms automatically equidistant (maximal differentiation imposed), then price competition | verbal (stage 2: `claim_7_1_k`; stage 1: `claim_7_1_l`) |
| p. 283 | Point of the model is the extent of entry, not product choice (cf. §7.2, §7.5.2) | verbal |
| p. 283 | Free entry: zero profit up to the integer problem | verbal (`n` real in `claim_7_1_l`; integer rule `claim_7_0_a`) |
| p. 283, Fig. 7.1 | `n` firms equally spaced, all charging `p` | `figure_7_1` |
| p. 283, Fig. 7.2 | Firm `i` between neighbours `i − 1`, `i + 1` at distance `1/n` charging `p` | `figure_7_2` |
| p. 283 | Enough firms (f not too high) that firms compete; only two real competitors | verbal (precise: `claim_7_1_p`) |
| p. 283, fn 6 | Archibald-Rosenbluth (1975): with four characteristics an average brand has `n/2` direct competitors | verbal (cited) |
| p. 283 | Indifferent consumer `pᵢ + tx = p + t(1/n − x)`; demand `Dᵢ = 2x = (p + t/n − pᵢ)/t` | `claim_7_1_k_demand`, `salop_lin_hup` |
| p. 283 | Symmetric equilibrium price `p = c + t/n` | `claim_7_1_k` (global best reply), `claim_7_1_k_unique`, `salop_lin_demand_self` |
| p. 283 | Analogous to the linear city; margin decreases with `n` | verbal (margin `t/n`: `claim_7_1_k`) |
| p. 283 | Zero profit `(p − c)/n − f = t/n² − f = 0`; `nᶜ = √(t/f)`, `pᶜ = c + √(tf)` | `claim_7_1_l`, `salopNc`, `salopPc`, `salop_t_div_nc` |

## §7.1.2.1 Free entry and welfare (pp. 284-285)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 284 | Price above marginal cost yet zero profit; economist's vs policy-maker's market power | verbal |
| p. 284 | `f` up ⇒ `nᶜ` down, margin up; `t` up ⇒ margin and `nᶜ` up; average transport cost `t/(4nᶜ) = √(tf)/4` grows less than `t`; `f → 0` ⇒ `nᶜ → ∞`, `pᶜ → c` | `claim_7_1_m` |
| p. 284 | Higher consumer density raises `n`, lowers price; low entry cost ⇒ approximately competitive; may fail in vertical differentiation | verbal |
| p. 284 | Price introduces no distortion (unit demands); markup is a transfer | verbal |
| p. 284 | Planner `min_n [nf + t(2n∫₀^{1/2n} x dx)] = min_n (nf + t/4n)`; `n* = ½√(t/f) = ½nᶜ`; too many firms | `claim_7_1_n`, `salopW`, `salop_transport_integral` |
| p. 284 | Conclusion unchanged if the planner can force marginal-cost pricing | verbal |
| p. 284, Exercise 7.3 | Quadratic costs `td²`: `p = c + t/n²` | `exercise_7_3`, `quadT`, `salop_quad_hup` |
| p. 284, Exercise 7.3 | Free entry `nᶜ = (t/f)^{1/3}` (and `pᶜ = c + f^{2/3}t^{1/3}`, Answer p. 301) | `exercise_7_3_free_entry` |
| p. 284, Exercise 7.3 | `nᶜ > n* = (t/(6f))^{1/3}`; planner `min(nf + t/(12n²))` (Answer p. 301) | `exercise_7_3_planner`, `salopWq`, `salop_quad_integral` |
| p. 284 | Under linear or quadratic costs, too many products | `claim_7_1_n`, `exercise_7_3_planner` (claim_7_1_o) |
| p. 284, fn 7 | Too many products for costs `tx^α`, any `α > 0` (R. Costrell) | `footnote_7_7` (with the first-order-condition markup `alphaMarkup`; `alpha_markup_one`, `alpha_markup_two`, `alphaNc`, `alphaNstar`, `alphaW`, `salop_amgm`, `alpha_gross`); `footnote_7_7_eqm` (corrected: the markup is a GLOBAL symmetric equilibrium for `1 ≤ α ≤ 5`, covered market; `powT`, `powT_mono`, `alpha_markup_half`, `alpha_key`, `alpha_key_of`, `alpha_poly_up_one`…`_four`, `alpha_poly_lo_one`…`_four`); `footnote_7_7_fails` (counterexample: not an equilibrium at `α = 7`); `α ∈ (0, 1)` and `α ∈ (5, 7)` OPEN: no proof that the first-order price is (or is not) a global best reply there (numerically it is up to `α ≈ 6.2`) |
| pp. 284-285 | Private vs social incentive to enter; business stealing ("trade-diversion effect") | verbal |
| p. 285, Remark | Implicit assumption `pᶜ + t/(2nᶜ) < s̄` ⇔ `(3/2)√(tf) < s̄ − c` ⇔ `f < f̄ = 4(s̄ − c)²/(9t)`; furthest consumer gets positive surplus | `claim_7_1_p` |
| p. 285, Remark | For `f > f̄` consumers halfway do not buy; Salop 1979 | `claim_7_1_p_uncovered` (precise part); rest verbal (cited) |
| p. 285, Exercise 7.4 | Residual demand `Dᵢ(pᵢ | p₋ᵢ)` when rivals charge `s̄ − t/(2n)` | `exercise_7_4_a`, `kinkPrice` |
| p. 285, Exercise 7.4 | Kink at `s̄ − t/(2n)` | `exercise_7_4_b` |
| p. 285, Exercise 7.4 | Isoprofit curve in `(Dᵢ, pᵢ)` space | graphical; precise content (best reply at the kink iff `t/(2n) ≤ p̄ − c ≤ t/n`): `exercise_7_4_c`, `kink_br_ineq` |
| p. 285, Exercise 7.4 | If `f ≥ f̄` but market covered, equilibrium with `p = s̄ − t/(2n)` | `exercise_7_4`, `exercise_7_4_instance` |
| p. 285, Exercise 7.4 | `nᶜ`, `pᶜ` as functions of `f`, `t` | `exercise_7_4_d`, `kinkNc`, `kinkPc` |
| p. 285, Exercise 7.4 | Results a priori counterintuitive; explain | `exercise_7_4_e` (signs: `pᶜ` falls with `f` and `t`, `nᶜ` falls with `t`); explanation verbal |
| p. 301, Answer 7.4 | "See Salop 1979" | verbal (citation) |

## §7.1.2.2 Discussion (pp. 285-286)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 285 | Three extensions: location choice, non-simultaneous entry, multi-location firms | verbal |
| p. 285 | Equal spacing appealing given d'Aspremont et al.; justified on the circle only for quadratic costs | verbal |
| p. 285 | Economides (1984): three-stage game (enter, locate, price) has a free-entry symmetric equilibrium for quadratic costs (claim_7_1_q) | OPEN: cited result; needs the location stage on the circle with quadratic costs (existence of a symmetric subgame-perfect equilibrium in locations and prices) |
| p. 285 | Sequential entry: equilibrium pattern of location (Prescott-Visscher 1977) and timing of entry | verbal |
| p. 285, fn 8 | Continuous-time entry often a better approximation | verbal |
| p. 285, fn 9 | Preemption (Ch 8, Ch 10) | verbal |
| pp. 285-286 | Brand proliferation; efficiency effect biases toward multibrand monopoly | verbal |
| p. 285, fn 10 | See Ch 8, Ch 10; offsetting effects | verbal |

## §7.1.3 Maximal or minimal differentiation? (pp. 286-287)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 286 | Spatial and vertical models are abstractions; principle of differentiation (firms differentiate to soften price competition), marketing segmentation | verbal |
| p. 286 | Three categories of forces opposing (maximal) differentiation | verbal |
| p. 286, fn 11 | Apple/IBM; Mercedes/Rolls-Royce niches | verbal |
| p. 286 | Be where the demand is: demand effect vs strategic effect conflict in d'Aspremont et al.; examples with partial differentiation can be constructed | verbal (the two effects: `eq_7_10`, `eq_7_11`, `claim_7_1_i`) |
| p. 286, fn 12(a) | City of d'Aspremont et al. extended to `[−1, 2]`, consumers uniform on `[0, 1]`: "analysis not affected", equilibrium locations `0` and `1` no longer extreme | `footnote_7_12_a` (corrected: equilibria exactly `−1/4, 5/4`), `footnote_7_12_a_not_extremes` (counterexample: `0, 1` not an equilibrium, deviation to `−1/3`), `footnote_7_12_a_price` (stage-2 prices (7.7)-(7.8) the UNIQUE equilibrium for `|a − b| < 3`; `lcg_eqm_u_pos_wide`, `lcg_eqm_br_wide`, `lcg_nash_iff_wide`), `ext_lt`, `ext_gt`, `ext_cubic`, `ext_value`, `ext_dev_vs_right`, `ext_dev_vs_left`, `ext_ordered` |
| p. 286, fn 12(b) | Economides (1986): transport cost `td^α`, `α ∈ [1, 2]`; pure-strategy price equilibrium exists for `α > 1.26`; differentiation not maximal for `α ∈ [1.26, 1.67]`, maximal for `α ∈ [1.67, 2]` | OPEN: cited result; numerical thresholds; needs the non-concave price game for general `α` |
| p. 286, fn 13 | Poles exogenous; may result from complements locating together (Stahl 1982a, Eaton 1982) | verbal |
| p. 286, fn 14 | De Palma et al. (1985): linear costs, product-specific surplus `s̄ + με_i`; for `μ` large enough an equilibrium with both firms at the centre exists | OPEN: cited result; distribution of `ε` unspecified in the text |
| p. 286 | Positive externalities between firms (harbours, raw materials, consumer search; Faubourg Saint Antoine) | verbal |
| p. 286, fn 15 | Au Printemps, Galeries Lafayette, Place Clichy; disappearance of districts | verbal |
| p. 286, fn 16 | Consumer search and firm location (Stahl 1982b) | verbal |
| pp. 286-287 | Absence of price competition: regulated airline fares, gas, books; resale price maintenance | verbal |
| p. 287, fn 17 | Non-price competition substitutes for price cuts; welfare losses | verbal |
| p. 287 | Hotelling's fixed-price model: common price `p > c`, uniform consumers on `[0, 1]`, nearest firm, equal split at a common location; payoff = demand | `nearShare`, `hotShare`, `ms_share_left`, `ms_share_right`, `ms_share_mid`, `ms_share_all`, `ms_hot_lt`, `ms_hot_gt`, `ms_hot_eq` |
| p. 287 | Step 1: for `a < 1 − b`, firm 1's demand `a + (1 − b − a)/2` increases with `a` ("move toward b", i.e. toward firm 2's location `1 − b`); so equilibrium locations coincide | `claim_7_1_r_demand` |
| p. 287 | Step 2: at `a = 1 − b < 1/2` each demand is `1/2`; firm 2 moving right by `ε` gets `(b − ε) + (1 − b + ε − a)/2 ≃ b > 1/2` | `claim_7_1_r_move` (exact value `b − ε/2`, `> 1/2` for `ε < 2b − 1`) |
| p. 287 | Step 3: at `a = 1 − b = 1/2` neither firm wants to move | `claim_7_1_r_centre` |
| p. 287 | Only equilibrium: both firms at the centre (minimal differentiation) | `claim_7_1_r` (over all of `[0, 1]²`) |
| p. 287 | Products socially too close; transport costs minimised at `1/4, 3/4` (§7.1.1) | `claim_7_1_r_social` (with `claim_7_1_j`, `claim_7_1_j_linear`) |
| p. 287 | Political platforms, TV shows | verbal |
| p. 287, fn 18 | Three firms with fixed prices: no pure-strategy location equilibrium (Eaton-Lipsey 1975); mixed strategies (Dasgupta-Maskin 1986) | `footnote_7_18` (with `ms_dev_left`, `ms_dev_right`, `ms_dev_all`, `ms_exists_ne_fin3`); mixed strategies: verbal (cited) |
| p. 287, fn 18 | Sequential entry (Prescott-Visscher 1977): first two firms at `1/4`, `3/4`, third locates between them | `footnote_7_18_third` (third firm's best replies are exactly `[1/4, 3/4]`, share `1/4`; `ms_card_two_third`); first two entrants' choices OPEN: needs the full sequential-entry subgame-perfect analysis |

## §7.2 Monopolistic competition (pp. 287-289)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 287 | Chamberlin (1933): single-product firms; (i) downward-sloping demand, (ii) no profit, (iii) negligible effect of one firm's price on any other firm's demand | `ChamberlinI`, `ChamberlinII`, `ChamberlinIII`, `IsChamberlin`, `chamberlin_instance` |
| p. 287 | (i) and (ii) satisfied by Salop's zero-profit equilibrium; (iii) not | `claim_7_2_a` (with `salopDemandVec`, `mc_salopDemandVec_zero`) |
| p. 287 | (iii) means no direct neighbour; absence of cross-effects criticised | verbal (Salop's neighbour effect: `claim_7_2_a`) |
| p. 287, fn 19 | Perfect-symmetry (absence-of-localization) axiom, weaker than (iii); Schmalensee (1985) test, cereal data reject it | `PerfectSymmetry`, `footnote_7_19_weaker`, `footnote_7_19` (logit instance, `logitDemand`), `footnote_7_19_logit_not_iii`; econometrics verbal |
| p. 288 | Monopolistic competition with direct competition violates (ii); its purpose is to study the number of products | verbal |
| p. 288 | Conventional wisdom: U-shaped AC, free entry, tangency of residual demand and AC at `(p^c, q^c)` with `q^c < q*` (excess capacity) | `figure_7_3`, `figure_7_3_instance` |
| p. 288, Fig. 7.3 | Residual demand tangent to `AC` left of its minimum | `figure_7_3` |
| p. 288 | Flaw: if no other firm produces the good, entry justified without exhausting scale economies; location example `AC = c + f/q`, `q* = +∞` | `claim_7_2_b_no_mes` |
| p. 288 | With a perfect substitute at `p_j` the residual demand is flat at `p_j` then decreasing; the only output giving `i` zero profit with `j` selling a positive quantity is `q*` (`p = p*`) | `claim_7_2_b`, `claim_7_2_b_converse`, `claim_7_2_b_instance` |
| p. 288, Fig. 7.4 | Demand curve for perfectly substitutable goods | `figure_7_4` |
| p. 288 | Dixit-Stiglitz (1977), Spence (1976): nonappropriability (too few products) vs business stealing (too many); free entry can give too few or too many | verbal |
| p. 289 | For the Dixit-Stiglitz-Spence model see §7.5.2 | verbal |

## §7.3 Advertising and Informational Product Differentiation (p. 289)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 289 | Advertising as informational differentiation; media; 2-3% of US GNP (1984); advertising may foster or reduce differentiation; roadmap (search goods §7.3.2, experience goods §7.3.3) | verbal |
| p. 289, fn 20 | Shares of US advertising expenditure by medium (1984) | verbal (data) |
| p. 289, fn 21 | FTC 1975 advertising-to-sales ratios | verbal (data) |
| p. 289, fn 22 | Section inspired by lectures of Joskow and Schmalensee | verbal |

## §7.3.1 Views on Advertising (pp. 289-290)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 289-290 | Partial (informative) view: Benham 1972, Cady 1976, Steiner 1973; legal restrictions by professions | verbal |
| p. 290, fn 23 | Benham: quality of services, 83.4% vs 53.2%; Kwoka 1984 | verbal (data) |
| p. 290 | Adverse (persuasive) view: Galbraith 1967, Solow 1967, Nichols 1951; relevance depends on product and medium | verbal |

## §7.3.2 Search Goods and Informative Advertising (pp. 290-294)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 290, fn 24 | Earlier literature (demand depends on price and advertising); Schmalensee 1986a | verbal |
| p. 290 | Two models: Butters (monopolistic competition), Grossman-Shapiro (oligopoly with location) | verbal |
| p. 290 | Butters' model: homogeneous good, unit cost `c`, unit demand, `U = s̄ − p`; `N` consumers, random ads reaching each with probability `1/N`, lowest price below `s̄` chosen | `buttersNoAdProb`, `buttersAdCost`, `buttersCostPerConsumer`, `buttersAccept`, `buttersPhiC`, `buttersWelfare` |
| p. 291 | `1 − Φ = (1 − 1/N)^s ≃ e^{−s/N}` for `N` large | `claim_7_3_a_prob` (product of independent probabilities), `claim_7_3_a_bound` (`≤ e^{−s/N}`), `claim_7_3_a_tendsto` (limit `e^{−κ}` with `s/N = κ`) |
| p. 291 | `A(Φ) = c's = c'N ln(1/(1 − Φ))`; cost per consumer `c' ln(1/(1 − Φ))` | `claim_7_3_a` (exponential model), `claim_7_3_a_exact` (exact model: `c's ≤ c'N ln(1/(1 − Φ))`), `claim_7_3_a_printed_approx` (the `=` is approximate) |
| p. 291 | Assumption `s̄ > c + c'`; ads below `c + c'` or above `s̄` not sent | `butters_no_ad_below`; above `s̄`: no demand by definition (verbal) |
| p. 291 | Butters: any price in `[c + c', s̄]` is advertised in equilibrium | OPEN: cited result (Butters 1977); existence of the equilibrium price distribution not proved |
| p. 291 | `x(p)` probability an ad at `p` is accepted, downward sloping; zero profit (7.12) `(p − c)x(p) − c' = 0` on `[c + c', s̄]`; `x(c + c') = 1` | `eq_7_12`, `claim_7_3_c` |
| p. 291 | "One can recover the distribution of ads from `x(p)`" | `claim_7_3_c_recover` (exponential model: `σ(p) = ln((p − c)/c')`) |
| p. 291 | `1 − Φ^c = x(s̄) = c'/(s̄ − c)` | `claim_7_3_d` |
| p. 291 | Planner maximises `Φ(s̄ − c) − c' ln(1/(1 − Φ))`; FOC; `Φ* = Φ^c`, "the monopolistically competitive level of advertising is socially optimal" | `claim_7_3_e_foc`, `claim_7_3_e` (unique global maximiser) |
| p. 291 | Private incentive `(p − c)x(p)` independent of `p`, equal to planner's gain `(s̄ − c)(1 − Φ)` | `claim_7_3_e_incentive` |
| p. 291, fn 25 | Nonappropriability (`p − c < s̄ − c`) and business stealing (`x(p) > 1 − Φ`) offset exactly | `footnote_7_25` |
| p. 292 | Optimality relies on special assumptions; Butters' variant with consumer search: too much advertising, not enough search | OPEN: cited result (Butters 1977); the search variant is not modelled in the text |
| p. 292 | Equilibrium price dispersion; Bénabou 1986a,b | verbal |
| p. 292, fn 26 | Bénabou (menu costs, inflation), Gertner 1987, Bénabou reputation | verbal |
| p. 292 | Grossman-Shapiro model on the linear city: ads not localized, `A(Φᵢ)`, `A' > 0`, `A'' > 0` (Butters `c' ln(1/(1 − Φᵢ))`), quadratic `aΦᵢ²/2` with maximal expenditure `a/2` | `gsTurf`, `gsCommon`, `gsDemand`, `gsProfit`, `gs_turf₁`, `gs_turf₂`, `gs_common₁`, `gs_common₂`, `gs_demand_eq`, `gs_technology` |
| p. 292, fn 27 | Competitive case if advertising costs not too high; in the quadratic example guaranteed if `a` does not exceed `t/2` too much; `a ≤ t/2` gives `Φ₁ = Φ₂ = 1` (full information) | `footnote_7_27` ((i) `a ≤ t/2`: `p = c + t`, `Φ = 1` is an equilibrium; (ii) (7.16) `> 1` for `a < t/2`; (iii) for `s̄ > c + 2t` the competitive equilibrium exists for all `a` near `t/2`), `footnote_7_27_large_sbar` (the competitive case also needs `s̄` not too large) |
| pp. 292-293 | Turf `1 − Φ₂`, common market `Φ₂`; `D₁ = Φ₁[(1 − Φ₂) + Φ₂(p₂ − p₁ + t)/2t]` | `claim_7_3_g` |
| p. 293 | Elasticity `ε₁ = Φp/((2 − Φ)t)`, increasing in `Φ` | `claim_7_3_h` |
| p. 293 | Simultaneous choice of `(pᵢ, Φᵢ)`; FOCs (7.13), (7.14); pricing independent of own advertising | `claim_7_3_i`, `eq_7_13`, `eq_7_14`, `gsDemandInt`, `gsProfitInt` |
| p. 293 | Interpretation of (7.13), (7.14) (full-information reaction plus turf mark-up; marginal cost = margin × probability of sale) | verbal (equations: `eq_7_13`, `eq_7_14`) |
| p. 293 | Symmetric equilibrium for `a ≥ t/2`: (7.15) `p^c = c + t(2 − Φ^c)/Φ^c = c + √(2at)`, (7.16) `Φ^c = 2/(1 + √(2a/t))`, (7.17) `Π = 2a/(1 + √(2a/t))²` | `eq_7_15`, `eq_7_16`, `eq_7_17`, `claim_7_3_j` (unique symmetric FOC solution), `claim_7_3_j_nash` (global Nash equilibrium given conditions on `s̄`), `claim_7_3_j_instance`, `gs_bestResp` |
| p. 293 | `p^c` exceeds full-information price `c + t`; increases with `t` "but not as rapidly"; increases with `a` | `claim_7_3_k_price`, `claim_7_3_k_not_as_rapidly` (proportional sense), `claim_7_3_k_absolute_false` |
| p. 293 | Lower advertising cost and higher differentiation raise advertising | `claim_7_3_k_adv` |
| p. 293 | Profits increase with `t` and with `a`; direct effect of `a` negative, strategic effect dominates | `claim_7_3_k_profit`, `claim_7_3_k_direct` |
| p. 293, fn 28 | Small limitation (tax) on advertising helps the firms; prohibition hurts them | `footnote_7_28` |
| pp. 293-294, fn 28 | Peters 1984: costless price advertising; restrictions help high-cost producers | OPEN: cited result (Peters 1984); model not given in the text |
| p. 294 | `Φ^c` can be greater or less than `Φ*` | `claim_7_3_l`, `claim_7_3_l_instances` |
| p. 294 | Nonappropriability (margin below social surplus) | verbal (Butters analogue `footnote_7_25`) |
| p. 294 | Business stealing: saves at most `t`, on average `3t/4 − t/4 = t/2`; markup exceeds `t` | `claim_7_3_l_stealing` |
| p. 294 | Model too crude for definite conclusions | verbal |
| p. 294, fn 29 | Welfare `Φ²(s̄ − c − t/4) + 2Φ(1 − Φ)(s̄ − c − t/2) − 2(aΦ²/2)`; `Φ* = [2(s̄ − c) − t]/[2(s̄ − c) − 3t/2 + 2a]`; `Φ* < 1`; `Φ^c > Φ*` for `a` near `t/2`; `Φ^c < Φ*` for small `(λa, λt)` | `gsWelfare`, `gsPhiStar`, `footnote_7_29_avg` (averages `t/4`, `t/2`), `footnote_7_29`, `claim_7_3_l` |
| p. 294 | Stylized fact (Schmalensee 1986b): advertising intensity positively related to profitability; in the model `t` gives a positive, `a` a negative relation; not causal | `claim_7_3_m`; interpretation verbal |
| p. 294, fn 30 | Empirical literature | verbal |
| p. 294, fn 31 | Stylized facts 5.7, 5.9; Grossman-Shapiro free entry | verbal |

## §7.3.3 Experience Goods: Informational Differentiation and Goodwill (pp. 294-295)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 294-295 | Experience goods; costly experimentation gives downward-sloping brand demand; market-dynamics questions | verbal |
| p. 295 | Bain 1956: informational differentiation as entry barrier | verbal |
| p. 295 | Schmalensee (1982): a high-quality incumbent earns supranormal profit without encouraging entry of a high-quality entrant | OPEN: cited result; model not given in the text |
| p. 295 | Bagwell (1985): with price signalling of quality even a low-quality incumbent may deter entry of a high-quality entrant | OPEN: cited result; model not given in the text |
| p. 295, fn 32 | Farrell 1984; Chapter 2 | verbal |
| p. 295, fn 33 | Formalization complex; see original papers | verbal |

## §7.4 Concluding Remarks (p. 295)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 295 | Limits to differentiation (fixed prices, concentrated demand, agglomeration) | verbal |
| p. 295 | Free entry yields too many or too few firms | verbal |
| p. 295 | Multidimensional differentiation; complementarity of characteristics | verbal |
| p. 295 | Simultaneous entry and single-product limitations; preemption and brand proliferation in next chapters | verbal |

## §7.5.1 Vertical Differentiation (pp. 296-298)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 296, §7.5.1 | Introduction: Chapter 2/3 background; price competition with given qualities, then ex ante quality choice | verbal |
| p. 296, fn 34 | Gabszewicz–Shaked–Sutton–Thisse 1981; follows Shaked–Sutton 1982; different representation of preferences | verbal |
| p. 296, fn 34 | Bonanno (1986), Gal-Or (1983): Cournot competition does not in general lead to less differentiation than price competition | OPEN: cited; the quantity-competition model of vertical differentiation is not given in the book |
| p. 296 | Model: `U = θs − p`, `θ` uniform with density 1 on `[θ_, θ̄]`, `θ̄ = θ_ + 1`; qualities `s₂ > s₁`; unit cost `c`; demands as measures of buyers (Ch 2's `demandLow`/`demandHigh`) | `vdMeasure`, `vdMeasure_univ`, `vdD₁`, `vdD₂`, `vdProfit₁`, `vdProfit₂`, `vd_buysHigh_iff`, `vd_buysLow_iff`, `vd_real_sandwich`, `vdD₁_eq`, `vdD₂_eq`, `vdD₁_nonneg`, `vdD₂_nonneg`, `vdD₁_le`, `vdD₂_le` |
| p. 296 | Assumption 1 `θ̄ ≥ 2θ_`; Assumption 2 `c + ((θ̄ − 2θ_)/3)(s₂ − s₁) ≤ θ_s₁` (market covered) | `VdAssumption1`, `VdAssumption2`, `vd_assumptions_instance` |
| p. 296 | Notation `Δs = s₂ − s₁`, `Δ̄ = θ̄Δs`, `Δ_ = θ_Δs` | `vdP_delta_forms` |
| p. 296 | Indifferent consumer `θs₁ − p₁ = θs₂ − p₂`; demands `D₁ = (p₂ − p₁)/Δs − θ_`, `D₂ = θ̄ − (p₂ − p₁)/Δs` | `claim_7_5_a` |
| p. 296 | Reaction functions `R₂(p₁) = (p₁ + c + Δ̄)/2`, `R₁(p₂) = (p₂ + c − Δ_)/2` | `claim_7_5_b_reaction` |
| p. 296 | `pᵢᶜ = Rᵢ(pⱼᶜ)` implies `p₁ᶜ = c + (Δ̄ − 2Δ_)/3`, `p₂ᶜ = c + (2Δ̄ − Δ_)/3` | `claim_7_5_b_unique`, `vdP₁`, `vdP₂`, `vdP_delta_forms`; `claim_7_5_b_unique_global` (the ONLY Nash equilibrium of the global game under Assumptions 1-2, boundary `θ̄ = 2θ_` included; `vd_foc`, `vd_D₂_exact`, `vd_D₁_exact_low`, `vd_D₁_exact_high`, `vd_eqm_cost`, `vd_guarantee`, `vd_eqm_boundary`, `vd_eqm_firm1_sells`, `vd_eqm_firm2_foc`, `vd_eqm_firm1_low`, `vd_eqm_firm1_high`) |
| pp. 296-297 | Nash price equilibrium with demands `(θ̄ − 2θ_)/3`, `(2θ̄ − θ_)/3` and profits `(θ̄ − 2θ_)²Δs/9`, `(2θ̄ − θ_)²Δs/9` (global demands, participation) | `claim_7_5_b` |
| p. 297 | The high-quality firm charges a higher price and makes a higher profit | `claim_7_5_b_ranking` |
| p. 297 | Undifferentiated firms (`Δs = 0`) charge marginal cost and make no profit | `claim_7_5_b_bertrand` |
| p. 297 | "We will thus obtain the principle of differentiation" | verbal |
| p. 297, fn 35 | `c + [(θ̄ − 2θ_)/3](s̄ − s_) ≤ θ_s_` implies Assumption 2 for any quality choices | `footnote_7_35` |
| p. 297 | Two-stage game, costless quality choice in `[s_, s̄]`, reduced-form profits `Πⁱ(s₁, s₂)` | `vdQualityProfit`, `vdQualityGame`, `vdQualityProfit_nonneg`, `vdQualityProfit_high_pos`, `claim_7_5_c_bridge` |
| p. 297 | Two pure-strategy equilibria `{s₁ᶜ = s_, s₂ᶜ = s̄}` and the reverse: maximal differentiation | `claim_7_5_c` (θ̄ > 2θ_), `claim_7_5_c_instance`, `claim_7_5_c_boundary` (θ̄ = 2θ_) |
| p. 297 | Sequential choice of quality: the first entrant picks `s̄`, the other `s_`; unique equilibrium | `claim_7_5_c_sequential` |
| p. 297 | Preemption game with time-decreasing cost of introducing a quality (Chapters 8, 10) | verbal |
| p. 297 | Maximal differentiation not robust: with a low enough lowest quality the low-quality firm faces no demand; principle of differentiation more robust | `claim_7_5_d` (precise part: no consumer values `s₁` above cost ⇒ no demand above cost, no profit); rest verbal |
| p. 297 | Assumption 1 violated (`θ̄ < 2θ_`): firm 1 charges `c` and has no demand, firm 2 charges `c + Δ̄/2`, profit `Δ̄/2` | `claim_7_5_e` (corrected: `c + Δ_`, profit `Δ_`), `claim_7_5_e_printed_false`, `claim_7_5_e_instance` |
| p. 297 | Contrast with the location model; intuition (low quality cannot compete, high quality triggers rough price competition) | verbal |
| pp. 297-298 | Shaked–Sutton (1983) finiteness result: if at marginal-cost prices all consumers buy the highest quality, at most finitely many firms have positive market share | OPEN: cited; the multi-firm model with quality-dependent unit cost `c(s)`, its entry structure and equilibrium notion are only sketched in the book |
| p. 297, fn 36 | Shaked–Sutton use different preferences and a three-stage game | verbal |
| p. 297, fn 37 | Consumer `θ` maximises `θs − c(s)`; with `c'' ≥ 0` the condition is `θ_ ≥ c'(s̄)`; satisfied when `c' ≡ 0` | `footnote_7_37`, `footnote_7_37_constant` |
| p. 297, fn 37 | "More generally, potential qualities are ranked in the same way by all consumers if sold at marginal cost" | verbal |
| p. 298 | Prices driven down leave no room for low quality; contrast with §7.1 (n → ∞); finiteness needs marginal cost of quality not rising too quickly; R&D/fixed costs | verbal / OPEN (cited, Shaked–Sutton) |

## §7.5.2 A Symmetric Model of Monopolistic Competition (pp. 298-300; p. 300 missing)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 298 | Introduction: Dixit–Stiglitz (1977), Spence (1976); no asymmetry in substitutability; representative consumer | verbal |
| p. 298 | Model `U = U(q₀, (Σ qᵢ^ρ)^{1/ρ})`, CES subutility (Ch 2's `cesIndex`), budget `q₀ + Σ pᵢqᵢ ≤ I` | `dsUtility`, `ds_L_apply` |
| p. 298 | `U` concave requires `ρ ≤ 1` | `ds_concave_rho_le_one` |
| p. 298, fn 38 | The unique good of sector 1 is the numéraire | verbal |
| p. 298, fn 39 | The consumer generates `I` units of the nondifferentiated good by his labor | verbal |
| p. 298 | Infinitely many potential producers, fixed cost `f`, marginal cost `c`; finite `n` (`nf < I`); `n` large; free entry; symmetric treatment of products | verbal (modelling assumptions) |
| p. 298 | (7.18) `U₁pᵢ = U₂(Σ qⱼ^ρ)^{1/ρ−1}qᵢ^{ρ−1}` | `eq_7_18` |
| p. 299 | Large `n`: demand approximately `qᵢ = k pᵢ^{−1/(1−ρ)}` | `claim_7_5_h` (exact with `U₁, U₂, Σ qⱼ^ρ` held fixed) |
| p. 299 | Elasticity `εᵢ = 1/(1 − ρ)` | `claim_7_5_h_elasticity` |
| p. 299 | `ρ = 1`: perfect substitutes | verbal |
| p. 299 | Entrant maximises `(pᵢ − c)qᵢ − f`; Lerner rule `pᵢ(1 − 1/εᵢ) = c` | `claim_7_5_i` |
| p. 299 | (7.19) `pᵢ = c/ρ` | `eq_7_19` |
| p. 299 | The less substitutable the products, the higher the price | `claim_7_5_i_substitutability` |
| p. 299 | (7.20) zero profit `(c/ρ − c)q = f` | `eq_7_20` |
| p. 299 | `U₁c/ρ = U₂q^{ρ−1}(nq^ρ)^{1/ρ−1}` and (7.21) `cU₁(I − ncq/ρ, n^{1/ρ}q) = n^{1/ρ−1}ρU₂(·)`; `q` from (7.20), then `n` from (7.21) | `ds_symmetric_point`, `eq_7_21` |
| p. 299 | Social planner benchmarks (von Weizsäcker 1980, Mankiw–Whinston 1986: entry only); first best | verbal |
| p. 299 | First best: `max U(I − nf − ncq, qn^{1/ρ})` over `q`, then `n`; two equations in `(q*, n*)` | `dsWelfare`, `claim_7_5_k`, `claim_7_5_k_quantity` |
| p. 299 | Rate of appropriability `μ(q) = pq/S(q) = S'(q)q/S(q)` | `dsAppropriability`, `claim_7_5_l` |
| p. 299 | In Dixit–Stiglitz's example `qᶜ` is larger or smaller than `q*` as `μ` increases or decreases with `q` | OPEN: cited (Dixit–Stiglitz's general `Σ v(qᵢ)` model is not given) and the sentence continues on p. 300 (page not in source copy) |
| p. 299, fn 40 | Dixit–Stiglitz use `Σ v(qᵢ)`; for the utility used above `μ(q) = ρ`, `μ' = 0`, `qᶜ = q*` | `footnote_7_40` |
| p. 300 | Rest of §7.5.2 (comparison of `nᶜ` and `n*`, any further equations and footnotes) | OPEN: page not in source copy |

## Review Exercises (pp. 467-469)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 467, Exercise 27 | Model: market A monopolised by firm 1 (types `v̄` w.p. `x`, `v_`), market B a linear city with firms 1, 2 at the extremes, cost `c_B`, independent markets | `re27DemandA`, `re27ProfitA`, `linProfit₁`, `linProfit₂` (reused) |
| p. 467, Exercise 27 (i) | Separate sales: `p_A = v_` (optimal, unique, by `x(v̄ − c_A) < v_ − c_A`); reaction curves `Rᵢ(pⱼ) = (pⱼ + c_B + t)/2` (global best responses); unique Nash equilibrium `p₁ = p₂ = c_B + t`, profits `t/2` | `review_exercise_27_i` |
| pp. 467-468, Exercise 27 (ii) | Bundling model: single bundle price `p̄`, effective B-price `p̄ − v` per A-type; firm 2's profit | `re27Ve`, `re27Cutoff`, `re27BundleDemand`, `re27BundleProfit₁`, `re27BundleProfit₂`, `re27_profit₁_eq`, `re27_profit₂_eq` |
| p. 468, Exercise 27 (ii) | Two cutoff locations on the line (one per A-type), high types' to the right | `review_exercise_27_ii_a` |
| p. 468, Exercise 27 (ii) | Firm 1's demand `[p₂ − (p̄ − vᵉ) + t]/2t`, `vᵉ = xv̄ + (1 − x)v_` (both cutoffs interior) | `review_exercise_27_ii_b` |
| p. 468, Exercise 27 (ii) | New reaction curve `R̃₁(p₂) < R₁(p₂) + v_`; `R̃₁(p₂)` a global best response (interior cutoffs, no gain from serving only high types) | `review_exercise_27_ii_c`, `re27BundleReaction`, `re_mix_br`, `re_two_br` |
| p. 468, Exercise 27 (ii) (derived) | Bundling equilibrium `p̄ = c_A + c_B + t + w/3`, `p₂ = c_B + t − w/3` (`w = vᵉ − c_A`), profits `(t ± w/3)²/2t`; concrete instance | `review_exercise_27_ii_c_eqm`, `review_exercise_27_ii_c_eqm_instance` |
| p. 468, Exercise 27 (ii) | "Informally determine whether bundling is good for entry deterrence and for entry accommodation": precise content — firm 2's post-entry profit falls (`(t − w/3)²/2t < t/2`), so entry costs `F` in `((t − w/3)²/2t, t/2]` are deterred by a credible bundling commitment; bundling lowers firm 1's accommodation profit (`(t + w/3)²/2t < (v_ − c_A) + t/2`) | `review_exercise_27_ii_d`; whether firm 1 then prefers to bundle and deter (needs its B-monopoly profit, not in the model) is verbal |
| pp. 468-469, Exercise 31 | Model: two linear-city markets of lengths `l₁ ≥ l₂`, unit mass each; firm 0 at one extremity of both, local firms 1, 2 at the other; cost `c`, linear transport `t`; a market of length `l` is the unit city with rate `tl` | `re31_rescale`, `re31Cutoff`, `re31_lcg`, `re31IsDiscNash`, `re31IsUnifNash` |
| p. 469, Exercise 31 (i) | Discriminatory Nash equilibria: exactly `p₀ᵢ = pᵢ = c + tlᵢ`; profits `tlᵢ/2`; market 1 more profitable (weakly; strictly iff `l₁ > l₂`) | `review_exercise_31_i`, `re31_eq_profit` |
| p. 469, Exercise 31 (ii) (derived) | Uniform-pricing (MFN) equilibrium `p₀ = c + tH`, `H = 2l₁l₂/(l₁ + l₂)`, `pᵢ = c + t(H + lᵢ)/2`, firm 0 profit `tH`, local profits `t(H + lᵢ)²/8lᵢ`, shares `(3lᵢ − H)/4lᵢ` (for `l₁ ≤ 4l₂`); fails for `l₁ = 10`, `l₂ = 1`; exact range: an equilibrium exists iff `9l₁² ≤ 34l₁l₂ + 39l₂²` (`l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`) and is then unique | `review_exercise_31_ii_eqm`, `review_exercise_31_ii_eqm_exact`, `re31_key`, `re31H`, `re31_H_facts`, `review_exercise_31_ii_eqm_fails`, `review_exercise_31_ii_unique` (every uniform-pricing equilibrium is this one, any `l₁ ≥ l₂`; `re31_foc`, `re31_local_br`), `review_exercise_31_ii_exists_iff` |
| p. 469, Exercise 31 (ii) | Nothing changes if `l₁ = l₂` | `review_exercise_31_ii_a` |
| p. 469, Exercise 31 (ii) | `l₁ > l₂`: uniform pricing lowers prices in market 1 and raises them in market 2 | `review_exercise_31_ii_b` |
| p. 469, Exercise 31 (ii) | Firm 0 loses from the price-protection policy (`tH < t(l₁ + l₂)/2`) | `review_exercise_31_ii_c` |
| p. 469, Exercise 31 (ii) | Intuition; hint: the uniform price falls when `l₁ + l₂` is fixed and `l₁ − l₂` rises (`H = (S² − d²)/2S`) | `review_exercise_31_ii_d` (the intuition itself is verbal) |
| p. 469, Exercise 31 (ii) | A planner preventing discrimination lowers welfare (welfare = −transport costs) | `review_exercise_31_ii_e`, `re31TransportCost`, `re31_transport_eq` |
| p. 469, Exercise 31 (ii) | Why the Robinson–Schmalensee result (Ch 3) does not apply although firm 0's residual demands are linear | verbal |
| p. 469, Exercise 31, remark | DeGraba (1987): quadratic transport costs, endogenous local-firm locations; uniform pricing changes competition even when `l₁ = l₂`; local firms do not maximally differentiate under uniform pricing; transport costs lower and welfare higher under uniform pricing | OPEN: cited result (DeGraba, Rand J. 1987); the endogenous-location model is not given in the book |

## Answers and Hints, References (pp. 300-304)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 300 | Start of the Answers and Hints (Answer to Exercise 7.1) | OPEN: page not in source copy |
| p. 301 | Answers 7.2-7.4 | rows under Exercises 7.2-7.4 above |
| pp. 302-303 | References | verbal (bibliographic) |
| p. 304 | Blank page (not in the scan) | none |
