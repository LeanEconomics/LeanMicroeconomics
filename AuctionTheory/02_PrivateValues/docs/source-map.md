# Source map: Private value auctions (Chapters 1-2)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapters 1-2 (pp. 1-26). Lean names are relative to `Krishna.PrivateValues`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 1: Introduction (pp. 1-10)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 1 | history and uses of auctions | not formalised (historical) |
| §1.1, p. 2 | English auction: rising price, ends when one bidder is left, who pays the price at which the second-last bidder dropped out | `ClockState`, `EnglishStrategy`, `englishRun`, `englishOutcome`, `englishPayoff` |
| §1.1, p. 2 | Dutch auction: falling price, sold to the first bidder to claim it at that price | `DutchPlan`, `dutchPrice`, `dutchClaimants`, `dutchPayoff` |
| §1.1, p. 2 | sealed-bid first-price auction | `Format`, `firstPrice`, `winners`, `winProb` |
| §1.1, p. 2 | sealed-bid second-price auction | `secondPrice`, `highestRival` |
| §1.2, pp. 2-3 | private values: each bidder knows his own value only | `Format.game` (any joint distribution of the values) |
| §1.2, p. 3 | interdependent and common values | values that are functions of all signals occur in `dutchGame` and `cappedFirstPriceGame`; the rest is verbal here, see Chapter 6 |
| Footnote 2, p. 4 | strategically equivalent games: same normal form except for duplicate strategies | `StrategicallyEquivalent`, `IsMatching`; equivalence relation: `StrategicallyEquivalent.refl`, `StrategicallyEquivalent.symm`, `StrategicallyEquivalent.trans` |
| §1.3, p. 4 | the Dutch auction is strategically equivalent to the first-price sealed-bid auction | `claim_1_a`; same winners and price: `dutchPayoff_eq` |
| §1.3, p. 4 | for every strategy in one of the two auctions there is an equivalent one in the other | `claim_1_b`; for any equivalent games: `StrategicallyEquivalent.isBNE_iff` |
| §1.3, p. 4 | English auction, private values: observing the others' exits is of no use, and staying in until one's value is optimal | `claim_1_c`, `english_payoff_truthful`, `english_isAlwaysOptimal`, `english_isExPost` |
| §1.3, p. 4 | staying in beyond one's value or leaving before it cannot be optimal | `claim_1_c_strict` |
| §1.3, p. 4 | with private values the English and second-price auctions are equivalent | `english_second_price_outcome`; with any fixed drop-out prices: `claim_1_d` |
| §1.3, p. 4 | the two auctions are not strategically equivalent | `claim_1_e` (three bidders); false with two bidders: `claim_1_f` |
| §1.3, p. 4 | the optimal strategies agree only if values are private | not formalised here: it needs the interdependent values model of Chapter 6 |
| Figure 1.1, p. 5 | the two equivalences | `claim_1_a`, `english_second_price_outcome` |
| §1.4, p. 5 | revenue: the expected selling price | `Format.expRevenue`, `Format.revenueAt`, `firstPrice_revenueAt`, `secondPrice_revenueAt`, `Format.expRevenue_eq_sum` |
| §1.4, p. 5 | efficiency: the object goes to the bidder who values it the most ex post | `Format.IsEfficient`, `IsEfficientAt`, `isEfficientAt_iff` |
| §1.4, p. 5 | resale, simplicity, collusion | not formalised (verbal; see Chapters 4 and 11) |
| §1.5, p. 6 | auctions are universal | not formalised (verbal; a `Format` does not refer to the object or to the values) |
| §1.5, p. 6 | auctions are anonymous | `Format.IsAnonymous`, `Format.IsAnonymous.outcome`, `winProb_comp_equiv`, `firstPrice_isAnonymous`, `secondPrice_isAnonymous` |
| §1.6, pp. 6-7 | outline | not formalised (verbal) |
| Notes, p. 8 | proxy bidding is effectively a second-price auction | `claim_1_d`; the rest of the notes is not formalised (references) |

## Sections 2.1-2.2: The symmetric model and second-price auctions (pp. 11-13)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.1, p. 12 | `N` bidders with independent draws from `F` on `[0, ω]`, `ω = ∞` allowed | `Format.game` with `iidSignals` |
| §2.1, p. 12 | strategies and symmetric equilibrium | `Format.IsSymmetricEq`, `Format.isSymmetricEq_iff`, `Format.interimPayoff`, `Format.interim_eq_interimPayoff`; dependence on `[0, ω]` only: `Format.IsSymmetricEq.congr` |
| §2.2, p. 13 | payoffs in a second-price auction, ties included | `claim_2_a` |
| Proposition 2.1, p. 13 | bidding one's value is weakly dominant | `proposition_2_1`; only such strategy: `proposition_2_1_unique`; with one bidder: `proposition_2_1_one_bidder` |
| Proposition 2.1, proof | payoffs from `x`, from lower and from higher bids | `secondPrice_payoff_self`, `secondPrice_payoff_le_self`, `secondPrice_payoff_lt_self` |
| p. 13 | neither independence nor identical distributions are needed | `proposition_2_1` (any joint distribution); ex post equilibrium, any reserve price: `proposition_2_1_exPost`, `proposition_2_1_reserve`; symmetric model: `proposition_2_1_symmetricEq` |
| p. 13 | `Y₁` has distribution function `G = F^{N-1}` | `highestDist`, `highestDist_F`, `highestDist_law`, `map_highestRival` |
| (2.1), p. 13 | `m^II(x) = G(x) E[Y₁ given Y₁ < x]` | `equation_2_1`, `equation_2_1_winChance`, `equation_2_1_bid` |

## Section 2.3: First-price auctions (pp. 13-17)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 13-14 | payoffs in a first-price auction, ties included | `claim_2_b` |
| p. 14 | bidding one's value gives a payoff of `0`, so nobody would do it | `claim_2_c`, `claim_2_c_strict` |
| p. 14 | a higher bid raises the probability of winning and lowers the gain | `winChance_mono`, `firstPrice_interimPayoff` |
| p. 14 | no bid above `β(ω)` is optimal | `claim_2_d` |
| p. 14 | `β(0) = 0` | `claim_2_e` |
| p. 14 | expected payoff `G(β⁻¹(b)) (x - b)` | `firstPrice_interimPayoff_symmetric`, `winChance_symmetric`; other strategies and laws: `winChance_eq_prod` |
| (2.2), p. 14 | first-order condition | `equation_2_2`; at the equilibrium: `equation_2_2_equilibrium` |
| (2.3), p. 14 | differential equation, both forms | `equation_2_3`, `firstPriceBid_hasDerivAt` |
| p. 15 | `β(x) = (1/G(x)) ∫₀ˣ y g(y) dy = E[Y₁ given Y₁ < x]` as a necessary condition | `proposition_2_2_unique`, `firstPriceBid_eq_integral` |
| Proposition 2.2 and (2.4), p. 15 | `β^I(x) = E[Y₁ given Y₁ < x]` is a symmetric equilibrium | `proposition_2_2`, `firstPriceBid`; equilibrium profit: `proposition_2_2_profit` |
| Proposition 2.2, proof | `β` is increasing and continuous | `firstPriceBid_strictMonoOn`, `firstPriceBid_continuous` |
| Proposition 2.2, proof | the bidder with the highest value wins | `firstPrice_isEfficient`; second-price auction: `secondPrice_isEfficient` |
| Proposition 2.2, proof | `Π(β(z), x) = G(z)(x - z) + ∫₀ᶻ G` and the loss from `β(z)` | `firstPrice_profit_eq`, `firstPrice_loss` |
| Figure 2.1, p. 16 | the loss is the area between `G` and the line at `G(z)` | `claim_2_g` |
| p. 16 | `β(x) = x - ∫₀ˣ G(y)/G(x) dy < x` | `firstPriceBid_eq_sub`, `firstPriceBid_mem_Ioo` |
| p. 16 | shading falls with `N`, and `β(x) → x` as `N → ∞` | `claim_2_h_mono`, `claim_2_h` |
| Example 2.1, pp. 16-17 | uniform values: `β(x) = (N-1)x/N` | `example_2_1`, `example_2_1_bid`, `example_2_1_F`; `F(x) = x^a`: `example_2_1_power`; unique in Tirole's model: `example_2_1_tirole` |
| Example 2.2, p. 17 | exponential values, `N = 2`: `β(x) = 1/λ - x exp(-λx)/(1 - exp(-λx))` | `example_2_2`, `example_2_2_bid` |
| Example 2.2, p. 17 | `λ = 2`: `E[X] = 1/2` and no bid above 50 cents | `example_2_2_lt`, `example_2_2_million` |
| Example 2.2, p. 17 | a bidder with value `10⁶` loses with probability below `10^(-400000)` | `example_2_2_lose` |
| p. 17 | `β(x) ≤ E[Y₁]`, which is `E[X]` with two bidders | `claim_2_i`, `claim_2_j`; limit for high values: `firstPriceBid_tendsto` |
| Figure 2.2, p. 17 | the two strategies with two bidders | `example_2_1_two`, `example_2_2_bid`; the plots are not formalised |

## Section 2.4: Revenue comparison (pp. 17-21)

| Source | Claim | Lean |
| --- | --- | --- |
| (2.5), p. 18 | `m^I(x) = G(x) E[Y₁ given Y₁ < x] = m^II(x)` | `equation_2_5` |
| Figure 2.3, p. 18 | payments and profits as areas beside and below the graph of `G` | `figure_2_3` |
| (2.6), p. 18 | `E[m^A(X)] = ∫ y (1 - F(y)) g(y) dy` | `equation_2_6`; the interchange of the integrals: `exAntePaymentENN_eq`; finiteness: `HasFiniteRevenue`, `hasFiniteRevenue_iff`, `hasFiniteRevenue_of_mean` |
| p. 18 | the expected revenue is `N` times the ex ante expected payment | `lintegral_revenue_reserve`, `equation_2_7` |
| (2.7), p. 19 | the expected revenue is the expectation of the second-highest value | `equation_2_7`; in `[0, ∞]`: `proposition_2_3_lintegral` |
| Proposition 2.3, p. 19 | the expected revenues of the two auctions are the same | `proposition_2_3` |
| p. 19 | each auction yields more than the other with positive probability | `claim_2_n_first`, `claim_2_n_second` (any distribution, any `N`); revenue at given values: `revenue_at_values` |
| p. 19 | two bidders, uniform values: `x₁/2 > x₂` and `x₁/2 < x₂ < x₁` | `claim_2_m` |
| p. 19 | prices range up to `E[Y₁]` in the first-price and up to `ω` in the second-price auction | `claim_2_x` |
| (2.8), p. 20 | `E[R^II given R^I = p] = p` | `equation_2_8` (regular conditional distribution), `map_prices_eq_compProd` |
| Proposition 2.4, p. 20 | `L^II` is a mean-preserving spread of `L^I` | `proposition_2_4`, `firstPriceLaw`, `secondPriceLaw`, `firstPriceLaw_eq`, `secondPriceLaw_eq` |
| p. 21 | `L^I` second-order stochastically dominates `L^II` | `proposition_2_4_dominance` |
| p. 21 | a risk-averse seller prefers the first-price auction | `claim_2_w` |
| Figure 2.4, p. 21 | the two distributions with uniform values and `N = 2`, equal areas | `figure_2_4`; in general: `priceLaw_cdf` |

## Section 2.5: Reserve prices (pp. 21-25)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 21 | no bidder with a value `x < r` can make a positive profit | `claim_2_k` |
| p. 21 | second-price auction: bidding one's value is still weakly dominant | `proposition_2_1_reserve` |
| (2.9), p. 21 | `m^II(x, r) = r G(r) + ∫_r^x y g(y) dy` | `equation_2_9` |
| p. 21 | first-price auction: `β(r) = r` | `claim_2_l`; as printed not necessary at `x = r` itself: `claim_2_l_printed_false` |
| p. 21 | `β^I(x) = E[max{Y₁, r} given Y₁ < x]` is a symmetric equilibrium | `firstPrice_reserve_eq`, `firstPrice_reserve_eq_general`, `reserveBid`, `reserveBid_eq`; only one: `firstPrice_reserve_unique` |
| (2.10), p. 22 | `m^I(x, r) = m^II(x, r)` | `equation_2_10` |
| p. 22 | Proposition 2.3 generalizes to reserve prices | `proposition_2_3_reserve`, `lintegral_revenue_reserve` |
| p. 22 | `E[m^A(X, r)] = r (1 - F(r)) G(r) + ∫_r^ω y (1 - F(y)) g(y) dy` | `equation_2_6_reserve`, `integral_thresholdPayment`, `exAntePayment` |
| p. 22 | the seller's payoff `Π₀ = N E[m^A(X, r)] + F(r)^N x₀` | `sellerPayoff_reserve`, `Format.sellerPayoff`, `sellerProfit` |
| p. 22 | the seller would not set `r < x₀` | `claim_2_p` |
| (2.11), p. 22 | derivative of the seller's payoff, both forms | `equation_2_11` |
| p. 22 | exclusion principle, `x₀ > 0`: the derivative at `x₀` is positive | `claim_2_q` |
| p. 22 | exclusion principle, `x₀ = 0`: derivative `0` and local minimum at `r = 0` | `claim_2_r_deriv`, `claim_2_r` (bounded hazard rate); without the bound: `claim_2_s` |
| p. 23 | two bidders: loss with probability `F(r)²`, gain with probability `2F(r)(1 - F(r))` | `claim_2_u`, `claim_2_u_prob` |
| (2.12), p. 23 | `r* - 1/λ(r*) = x₀` is necessary | `equation_2_12` |
| p. 23 | sufficient if the hazard rate is increasing | `equation_2_12_sufficient`; existence: `exists_optimal_reserve`; no optimum with an infinite mean: `optimal_reserve_needs_mean` |
| p. 23 | the optimal reserve price does not depend on the number of bidders | `claim_2_t` |
| p. 23 | the marginal effect is as with a single bidder | `claim_2_o` |
| Figure 2.5, pp. 23-24 | uniform values, `N = 2`: `r* = 1/2` and revenue `5/12` | `figure_2_5`, `figure_2_5_revenue`, `uniform_optimal_reserve` (any `N`) |
| p. 23 | an entry fee `e = r G(r)` excludes the same bidders | `secondPrice_entryFee_eq`, `firstPrice_entryFee_eq`, `claim_2_y`, `claim_2_y_loss` |
| p. 24 | the exclusion effects can be replicated in both directions | `claim_2_y`, `claim_2_z` |
| p. 24 | efficiency versus revenue: with a reserve price the object may remain unsold | `claim_2_v`, `claim_2_v_excluded` |
| pp. 24-25 | commitment, future sales, secret reserve prices | not formalised (verbal) |

## Problems 2.1-2.5 and notes (pp. 25-26)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 2.1, p. 25 | `F(x) = x^a`, `N = 2`: `β(x) = a x/(1 + a)` | `problem_2_1` |
| Problem 2.2, p. 25 | Pareto distribution, `N = 2`: `β(x) = x/(x + 2)` | `problem_2_2`, `paretoDist` |
| Problem 2.2, p. 25 | equal expected revenues by direct computation (both `1/3`) | `problem_2_2_revenue`, `pareto_integrals` |
| Problem 2.3a, p. 25 | reverse hazard rate dominance implies `β* ≥ β` | `problem_2_3_a`; the supports: `problem_2_3_a_support` |
| Problem 2.3b, p. 25 | first-order stochastic dominance is not sufficient | `problem_2_3_b` (`β* < β` at all positive values, for every `N`) |
| Problem 2.4, p. 25 | mixture of a first-price and a second-price auction | `problem_2_4`, `mixedAuction`, `mixedBid`, `mixedBid_eq` |
| Problem 2.5, pp. 25-26 | `β` remains an equilibrium with resale | `problem_2_5`, `resaleGame`; optimal play after the auction: `resaleOffer_optimal`, `accept_optimal`; other offers: `problem_2_5_general`, `problem_2_5_offers_matter` |
| Problem 2.5, p. 26 | a bid above `β(x)` does not gain | `problem_2_5` (all plans), `problem_2_5_overbid` (the payoff is exactly the same) |
| Notes, p. 26 | references | not formalised |
