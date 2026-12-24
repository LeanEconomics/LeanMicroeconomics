# Source map: Packages and positions (Chapter 17)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Chapter 17 (pp. 239-249). Lean names are relative to `Krishna.PackagesPositions`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Introduction and 17.1 Package Auctions (pp. 239-244)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 239 | Overview of the chapter; both main results restrict the set of possible values | Discussion; see Propositions 17.1 and 17.2 |
| p. 240 | Values of packages with `x(∅) = 0`, allocations | `PackageValue`, `Allocation` and `IsPackageValue` of project 16 |
| p. 240 | Ascending auction: the seller selects bids that maximise the revenue, with a fixed tie-breaking rule | `IsSellerRule`, `exists_sellerRule`, `exists_priorityRule` |
| p. 240 | Provisional payoff | `proxyPayoff` |
| p. 240 | The auction ends when no bid is raised | `IsFinalRound`, `IsProxyRun.exists_finalRound` (it ends for all reports) |
| p. 241 | Minimum bids | `minBid` |
| p. 241 | Proxy bidding; most profitable packages at the minimum bids, ties broken in any way, one or several packages | `IsProxyRun`; the run that bids on all of them is `proxyBids`, `proxyBids_isRun` |
| p. 241 | Demand at item prices | `netProfit`, `IsDemand`, `exists_isDemand` |
| p. 242 | Gross substitutes condition | `GrossSubstitutes` (nonnegative prices), `GrossSubstitutesAll` (all prices), `grossSubstitutes_iff_all` |
| p. 242 | It holds for identical objects with declining marginal values | `claim_17_identical` (equivalence), `grossSubstitutes_of_exchange` |
| p. 242 | It is stronger than the substitutes condition (16.6) | `problem_17_2`, `claim_17_stronger` (a value vector with (16.6) but not gross substitutes) |
| p. 242 | Surplus function `w(I)` | `surplus`, `le_surplus`, `exists_surplus`, `surplus_mono` |
| Lemma 17.1, p. 242 | `w` is submodular; the book omits the proof | `lemma_17_1`, `lemma_17_1_lattice`; steps `indirectUtility_submodular`, `exists_near_equilibrium`, `surplus_le_dual`, `exists_dual_price` |
| p. 242 | `w(N) = W(x)`, `w(N \ i) = W(0, x⁻ⁱ)` | `surplus_univ`, `surplus_erase` |
| (17.1), p. 242 | The VCG payoff is the marginal contribution | `vcgPayoff`, `equation_17_1` |
| Proposition 17.1, p. 243 | Truthful reporting is an *ex post* equilibrium with the VCG outcome | `proposition_17_1` (for given `ε`), `proposition_17_1_limit`, `proposition_17_1_unique`; `proposition_17_1_printed_false` for `ε = 1` |
| p. 243 | A bidder below his VCG payoff is a provisional winner | `claim_17_provisional_winner` (with the profit level and `ε`), `claim_17_provisional_winner_printed_false` |
| p. 243 | Final payoffs are at least the VCG payoffs, up to `ε` | `proxyPayoff_ge` |
| (17.2), p. 243 | Step of the proof by contradiction | Contained in `proxyPayoff_le`, which is a direct proof |
| p. 244 | The proxy's bids are `max(x(S) - π, 0)` | `profitLevel`, `claim_17_proxy_bids` (up to `ε`) |
| (17.3), p. 244 | Lower bound for the revenue | `revenue_ge`, `equation_17_3` |
| p. 244 | No report gives more than the VCG payoff | `proxyPayoff_le` (up to `(N - 1) ε`, for all values and reports) |

## 17.2 Position Auctions (pp. 244-247)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 244 | Values `α₁ > … > α_K > 0` of positions, `α_{K+1} = 0`; position `k` is worth `α_k xⁱ` | `IsPositions`, `isPositions_example`, `posValue`, `posValue_singleton` |
| p. 244 | Renaming the bidders in decreasing order | `IsRanking`, `exists_ranking` |
| p. 244 | Values are independent on `[0, 1]` | Not needed; see Proposition 17.2 |
| p. 244 | Generalised second-price auction (GSP) | `IsRankingRule`, `exists_rankingRule`, `gspPayoff`, `gspPayment`, `gspPayoff_eq`, `gspGame` |
| p. 245 | Sale of advertising slots by search engines | Motivation, not formalised |
| p. 245 | The VCG mechanism for positions: truthful reports are weakly dominant | `claim_17_vcg_dominant` |
| p. 245 | The surplus is maximal if positions are allotted in the order of the values | `positions_efficient`, `positions_unique` |
| (17.4), p. 245 | VCG payments; a bidder without position pays nothing | `positionPay`, `equation_17_4`, `vcgPay_positions` (with ties), `vcgPayoff_positions`, `surplus_without_rank` |
| p. 245 | Generalised English auction; total payment `α_i b^{i+1}` | `positionStep`, `positionStage`, `positionWinner`, `unitPrice`, `clockPayoff`, `clockPayment`, `clockPayoff_eq`, `IsTieRule`, `exists_tieRule` |
| p. 246 | Strategies as functions of the number of active bidders and the drop-out prices | `EnglishStrategy` of project 02: functions of the whole history |
| (17.5), (17.6), p. 246 | The equilibrium strategy | `positionBid`, `positionStrategy` |
| p. 246 | Indifference between position `k` and `k - 1` | `equation_17_6_indifferent` |
| p. 246 | `β_k` increases with the value | `positionBid_strictMono`; bounds `positionBid_mem` |
| p. 246 | A deviating bidder faces a fixed list of positions and prices | `followers_state`, `rival_rank`, `deviation_payoff`, `menu_optimal` |
| Proposition 17.2, p. 245 | Symmetric *ex post* equilibrium with the VCG outcome | `proposition_17_2`, `proposition_17_2_equilibrium`, `proposition_17_2_outcome`, `proposition_17_2_noRegret` |
| p. 247 | `M^i = (α_i - α_{i+1}) x^{i+1} + M^{i+1}` | `positionBid_total`, `positionPay_eq_menu`, `menuPrice_step` |

## Problems (pp. 247-248)

| Source | Claim | Lean |
| --- | --- | --- |
| Problem 17.1 | Without package bids the auction cannot allocate efficiently | `IsItemOutcome`, `problem_17_1`, `problem_17_1_packages`, `problem_17_1_endpoint` |
| Problem 17.2 | Gross substitutes imply (16.6) and submodularity | `problem_17_2`, `problem_17_2_all` |
| Problem 17.3 a | The values violate the gross substitutes condition | `problem_17_3_a`, `not_grossSubstitutes_used` |
| Problem 17.3 b | Truthful reports are not an equilibrium of the proxy auction | `problem_17_3_b` (printed values, every run), `problem_17_3_b_monotone` (free disposal) |
| Problem 17.4 | Submodularity for identical objects and buyers | `identicalSurplus`, `identicalSurplus_eq`, `problem_17_4` |
| Problem 17.5 a | An equilibrium of the GSP | `problem_17_5_a`, `claim_17_gsp_vcg` (any `K < N`) |
| Problem 17.5 b | All equilibria of the GSP; they are not unique | `problem_17_5_b_iff`, `claim_17_gsp_nash_iff` (any `K < N`), `problem_17_5_b_top`, `problem_17_5_b_inefficient`, `problem_17_5_b_not_unique`, `isGSPEquilibrium_iff_isNash` |

## Chapter Notes (pp. 248-249)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 248 | The VCG payoff is the largest core payoff, for a bidder or the seller | `IsCore`, `claim_17_core_largest` (bidders); for the seller `claim_17_core_seller`, `claim_17_core_seller_printed_false` |
| p. 248 | With gross substitutes the VCG payoffs lie in the core | `claim_17_core_vcg` |
| p. 248 | Connection of the proxy auction and the core | `proxy_near_core` |
| pp. 248-249 | Literature, computational demands, low revenue of the VCG mechanism | Discussion, not formalised |
