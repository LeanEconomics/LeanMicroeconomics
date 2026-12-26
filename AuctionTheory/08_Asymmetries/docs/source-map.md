# Source map: Asymmetries and other complications (Chapter 8)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 8 (pp. 113-127). Lean names are relative to `Krishna.Asymmetries`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 8.1 Failures of the linkage principle: revenue rankings (pp. 113-116)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 113 | summary of the results for the symmetric model | not formalised here (verbal; see Chapters 6 and 7) |
| p. 113 | with asymmetric bidders a first-price auction may give more revenue than a second-price auction | `Krishna.Extensions.example_4_3` (Chapter 4) |
| p. 113 | English and second-price auctions are equivalent with two bidders | `Krishna.InterdependentValues.SymmetricModel.english_two_bidders`, `Krishna.EnglishEfficiency.twoBidder_payoff` |
| Example 8.1, p. 114 | the values and the independent uniform signals | `threeValue`, `threeAuction`, `threeValuations`, `cubeLaw` |
| Example 8.1, p. 114 | it is weakly dominant for bidder 3 to bid her value | `example_8_1_dominant` |
| Example 8.1, p. 114 | expected payoff of bidder 1 from a bid `b` | `example_8_1_payoff`; for all bids: `threeAuction_interim` |
| Example 8.1, p. 114 | the best reply to a linear strategy is linear | `example_8_1_best_reply` |
| Example 8.1, p. 114 | `k = 7/8`; the strategies form an equilibrium | `example_8_1_equilibrium` |
| Example 8.1, p. 114 | distribution of the price | `example_8_1_price_law` |
| Example 8.1, p. 114 | expected revenue `175/384` | `example_8_1_revenue` |
| Example 8.1, p. 115 | table of the strategies in the English auction | `tablePlan`, `example_8_1_table` |
| Example 8.1, p. 115 | the strategies form an ex post equilibrium | `example_8_1_english_equilibrium`, `example_8_1_english_noRegret` |
| Example 8.1, p. 115 | the exit prices are break-even prices | `claim_8_1_break_even` |
| Figure 8.1, pp. 115-116 | winners and prices | `english_outcome_common`, `english_outcome_private`, `example_8_1_english_outcome` |
| Example 8.1, p. 116 | expected payments `11/96`, `11/96`, `5/24` | `example_8_1_english_payments`; the iterated integrals: `example_8_1_english_integrals` |
| Example 8.1, p. 116 | expected revenue `7/16 < 175/384` | `example_8_1` |

## 8.1 Failures of the linkage principle: public information (pp. 116-118)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 8.2, p. 117 | equilibrium when `S` is not disclosed | `example_8_2_hidden` |
| Example 8.2, p. 117 | the condition `α < 2/3` | `claim_8_2_two_thirds` |
| Example 8.2, p. 117 | no regret for bidder 1 | `lt_cappedBid_iff`; fails at one point: `example_8_2_regret_printed_false` |
| Example 8.2, p. 117 | equilibrium when `S` is disclosed | `example_8_2_open` |
| Example 8.2, p. 117 | the equilibrium prices | `example_8_2_price` |
| Example 8.2, p. 117 | the conditional expected price is lower with disclosure | `example_8_2_conditional`; not strictly for all signals: `example_8_2_conditional_printed_false` |
| Example 8.2, p. 118 | disclosure lowers the expected revenue | `example_8_2` |

## 8.2 Asymmetric equilibria in symmetric second-price auctions (pp. 118-120)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 118 | with private values bidding the value is weakly dominant | `Krishna.PrivateValues.proposition_2_1` |
| p. 118 | two bidders with signals `x`, `y` and values `v₁(x, y)`, `v₂(x, y)`; any distribution of the signals | `duel`, `duel_noRegret` |
| p. 118 | the symmetric equilibrium `v(x, x)` | `claim_8_2_symmetric` |
| p. 118 | equilibrium in which bidder 1 never drops out | `claim_8_2_never_drops` |
| p. 118 | dropping out above `v₁(x, 1)` is dominated | `claim_8_2_dominated`, `claim_8_2_never_drops_dominated` |
| Example 8.3, pp. 118-119 | the strategies `u(x, φ(x))` and `u(φ⁻¹(y), y)` form an ex post equilibrium and are undominated | `example_8_3` |
| Example 8.3, p. 118 | the equilibria are asymmetric | `example_8_3_asymmetric` |
| Example 8.3, p. 119 | bounds of the bids | `example_8_3_bounds`; not strict at the ends: `example_8_3_bounds_printed_false` |
| Example 8.3, p. 119 | strategies within the bounds are undominated | `duel_undominated_iff`, `duel_undominated_iff_two` |
| Example 8.3, p. 119 | a continuum of equilibria | `example_8_3_continuum` |
| Example 8.4, pp. 119-120 | the strategies form an ex post equilibrium | `gapBids`, `example_8_4` |
| Example 8.4, p. 119 | bidder 1 wins if both signals are in the interval | `gapBids_inside` |
| Example 8.4, p. 119 | the strategies are discontinuous | `example_8_4_discontinuous` |
| Figure 8.2, p. 120 | the values `2x/3 + y/3` | `figureValue_symmetricValues` |
| Example 8.4, p. 120 | the equilibrium is inefficient | `example_8_4_inefficient` |
| Example 8.4, p. 120 | undominated if the two points are close | `example_8_4_undominated`; closeness is needed: `example_8_4_dominated`; strict bounds: `example_8_4_bounds_printed_false` |
| Example 8.4, p. 120 | a continuum of undominated ex post equilibria | `example_8_4_continuum` |

## 8.3 Asymmetrically informed bidders (pp. 120-122)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 120 | bidder 1 knows the common value, bidder 2 only its distribution | `informedProfit`, `uninformedProfit`, `IsInformedEq` |
| p. 120 | an independent signal of bidder 2 gives no information | `claim_8_3_signal` |
| p. 121 | the uninformed bidder does not use a pure strategy | `claim_8_3_no_pure`, `claim_8_3_pure_loss` |
| (8.1), p. 121 | the strategy of bidder 1 | `informedBid` |
| (8.2), p. 121 | the mixed strategy of bidder 2 | `uninformedLaw`, `equation_8_2` |
| Proposition 8.1, p. 121 | equilibrium with an informed and an uninformed bidder | `proposition_8_1` |
| p. 121 | bids above `E[X₁]` are not used | `claim_8_3_high_bids` |
| p. 121 | the profit `F(z) (x - β(z))` of bidder 1 | `claim_8_3_informed_profit` |
| (8.3), pp. 121-122 | its derivative `f(z) (x - z)` | `equation_8_3` |
| p. 122 | the profit of bidder 2 is zero for all bids up to `E[X₁]` | `uninformedProfit_informedBid`, `claim_8_3_winning` |
| p. 122 | first remark: same bids as with independent private values | `claim_8_3_same_as_private`, `informedBid_eq` |
| p. 122 | second remark: bidder 2 has the expected profit zero | `claim_8_3_zero_profit` |

## 8.4 Reserve prices and entry fees (pp. 122-125)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 122 | the exclusion principle with independent private values | `Krishna.PrivateValues.claim_2_q`, `Krishna.PrivateValues.claim_2_r`, `Krishna.PrivateValues.claim_2_s` |
| Example 8.5, p. 123 | the density, affiliation and the marginal density | `example_8_5_density`, `example_8_5_affiliated`, `example_8_5_marginal` |
| Example 8.5, p. 123 | the conditional distribution `G(y given x)` | `example_8_5_condCdf` |
| Example 8.5, p. 123 | bidders bid their values | `example_8_5_truthful` |
| Example 8.5, p. 123 | the expected payment `m(x, r)` and its two terms | `example_8_5_payment`, `example_8_5_payment_split` |
| Example 8.5, p. 123 | the ex ante expected payment | `example_8_5_exAnte` |
| Example 8.5, p. 123 | its derivative is negative | `example_8_5_derivative`; not for all `r > 0`: `example_8_5_derivative_printed_false` |
| Example 8.5, pp. 122-123 | the optimal reserve price is `0` | `example_8_5` |
| p. 124 | the two effects of a reserve price on the revenue | `Krishna.PrivateValues.secondPrice_revenueAt_reserve` |
| p. 124 | the event `Y₂ < r < Y₁` is rarer with affiliated values | `claim_8_4_rarer` (two bidders); false with three: `claim_8_4_rarer_printed_false` |
| p. 124 | a similar conclusion holds for entry fees | `claim_8_4_entry_fee`, `claim_8_4_entry_fee_equilibrium`; not in Example 8.5: `claim_8_4_small_fee`, `small_fee_entry` |
| p. 124 | monotonic equilibria | `IsMonotonic` |
| p. 124 | they exist with entry fees and independent private values | `Krishna.PrivateValues.secondPrice_entryFee_eq`, `Krishna.PrivateValues.firstPrice_entryFee_eq`, `Krishna.PrivateValues.claim_2_z` |
| Example 8.6, p. 124 | affiliation, and what a bidder knows about his rival | `example_8_6_affiliated`, `example_8_6_conditional` |
| Example 8.6, p. 125 | after entry it is optimal to bid the value | `claim_8_6_truthful` |
| Example 8.6, p. 125 | expected payoffs for the values `1 - ε` and `1 + ε` | `claim_8_6_payoffs` |
| Example 8.6, pp. 124-125 | there is no monotonic equilibrium | `example_8_6`; sharpness: `example_8_6_monotonic` |
| p. 124 | a bidder may enter although one with a higher value stays out | `example_8_6_equilibrium` |
| p. 125 | outlook on efficiency | not formalised (verbal; see Chapter 9) |

## Problems and chapter notes (pp. 125-127)

| Source | Claim | Lean |
| --- | --- | --- |
| (8.4), p. 125 | the strategy for a reserve price | `reserveStrategy`, `equation_8_4`, `reserveStrategy_strictMonoOn` |
| Problem 8.1, p. 125 | it is a symmetric equilibrium | `problem_8_1` |
| Problem 8.2, p. 125 | the model, affiliation, `L(y given x)` and the equilibrium | `expDist`, `numberModel`, `problem_8_2_affiliated`, `numberModel_lossCdf`, `problem_8_2_equilibrium`, `numberBid_eq` |
| Problem 8.2, p. 125 | bids may fall if the number of bidders rises | `problem_8_2` (for every number `n ≥ 2` of bidders) |
| Problem 8.3 (a), p. 126 | the signals are affiliated | `problem_8_3_affiliated`, `pairedPrior_singleton` |
| Problem 8.3 (b), p. 126 | no equilibrium with increasing undominated strategies | `problem_8_3`, `problem_8_3_undominated`, `problem_8_3_bids`; equilibria that are not increasing: `problem_8_3_equilibrium`; the bound `2/3` is sharp: `problem_8_3_sharp` |
| Notes, pp. 126-127 | history and references | not formalised |
| Notes, p. 127 | values that are independent given `Z` are affiliated under weak assumptions | `affiliated_mixture` (`Z` with two equally likely values and a nondecreasing likelihood ratio) |
