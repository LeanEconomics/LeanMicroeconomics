# Source map: Existence of equilibrium in first-price auctions (Appendix G)

Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010), Appendix G. Lean names are relative to `Krishna.EquilibriumExistence`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Appendix G: Introduction (pp. 299-300)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 299 | With symmetric bidders there is an equilibrium in closed form (Proposition 2.2) | Proved with Chapter 2, in `02_PrivateValues` |
| p. 299 | Payoffs are discontinuous in the bids: with two bidders the payoff of bidder 1 is zero if `b₂ > b₁` and typically positive if `b₂ = b₁` | `claim_G_a` |
| p. 299 | Standard existence results assume continuous payoffs and usually give mixed strategies | Not formalised: remark about the literature |
| pp. 299-300 | An equilibrium exists for all distributions and any number of bidders; it is a limit of equilibria with discrete bids | `firstPrice_equilibrium_exists`, `firstPrice_equilibrium_exists_general`, `firstPrice_equilibrium_exists_two` |

## Appendix G: Equilibrium with discrete bids (pp. 300-303)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 300 | The allowed bids `B^T` and `b^t = (t / T) ω` | `bidLevel`, `gridBids`, `bidLevel_strictMono`, `exists_gridBid` |
| p. 300 | Equilibrium with discrete bids | `IsDiscreteEq`, `isDiscreteEq_univ` |
| (G.1), p. 300 | The probability `H_i(b^t)` of winning | `equation_G_1`; with a fixed number `k` it is false: `equation_G_1_printed_false` |
| p. 300 | `H_i` is nondecreasing | `claim_G_b` |
| (G.2), p. 300 | Best responses at `x_i` | `bestBids`, `isDiscreteEq_iff` |
| Lemma G.1, p. 301 | Higher values have higher best responses | `lemma_G_1`, if the bid `0` wins with positive probability; `lemma_G_1_printed_false` |
| (G.3), p. 301 | Rearranged optimality condition | `equation_G_3` |
| p. 301 | `H_i(b_i') - H_i(b) > 0` for `b < b_i'` | `claim_G_c`, with the condition of Lemma G.1 |
| p. 301 | A strategy that is a best response is nondecreasing | `claim_G_e`, with the condition of Lemma G.1; `claim_G_e_printed_false` |
| (G.4), p. 301 | A nondecreasing strategy is a step function with cutoffs `α_i` | `equation_G_4`, `exists_cutoffs`, `Represents` |
| p. 301 | At a cutoff the bid is one of the two neighbouring bids | `claim_G_cutoff`, if the cutoff differs from its neighbours; `claim_G_cutoff_printed_false` |
| p. 301 | The bids at the cutoffs do not affect expected payoffs | `claim_G_d` |
| pp. 301-302 | Strategies that are best responses are represented by their cutoffs, `α_i ↔ β_i` | `Represents.eq_stepBid`, `represents_stepBid`, `isCutoffReply_iff_bestBids` |
| Figure G.1, p. 302 | Two cutoffs coincide iff the bid between them is not made | `figure_G_1` |
| p. 302 | If a bid is a best response at two values, then also between them | `claim_G_f` |
| p. 302 | `Γ_i(α_{-i})` is convex | `claim_G_g`, `convex_isCutoffReply` |
| p. 302 | `H_i^n → H_i` at every bid | `tendsto_winChance_stepBid` |
| p. 302 | `Γ_i` has a closed graph | `claim_G_h`, `IsCutoffReply.of_tendsto` |
| pp. 302-303 | Kakutani's fixed point theorem | `kakutani_fixed_point`, from `LeanEconomics.FixedPoint.Kakutani` |
| p. 303 | A fixed point of the best-response correspondence | `exists_cutoff_equilibrium` |
| Proposition G.1, p. 303 | Equilibrium in nondecreasing strategies with discrete bids | `proposition_G_1`, `proposition_G_1_general`; every equilibrium is nondecreasing: `proposition_G_1_nondecreasing` |

## Appendix G: Taking limits (p. 303)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 303 | A subsequence of the equilibria `β*(T)` converges to a vector of strategies `β*` | `claim_G_i`, `helly_selection` |
| p. 303 | The convergence is uniform almost everywhere | `claim_G_j`: uniform outside of sets of arbitrarily small probability; `claim_G_j_two`: uniform everywhere with two bidders |
| p. 303 | The strategies in `β*` are nondecreasing | `IsGridLimit.monotoneOn` |
| p. 303 | If the limiting strategies are strictly increasing, they are an equilibrium | `claim_G_k` |
| p. 303 | The limiting strategies are strictly increasing | `claim_G_l`, `IsGridLimit.no_atoms` |
| p. 303 | `β*` is an equilibrium of the auction with unrestricted bids | `claim_G_m`, `firstPrice_equilibrium_exists` |

## Notes on Appendix G (pp. 303-304)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 303 | The argument for Proposition G.1 applies whenever the conclusion of Lemma G.1 holds (Athey, 2001) | `claim_G_n` |
| p. 304 | Equilibrium with risk aversion | `claim_G_o`, with discrete bids |
| p. 304 | Equilibrium with affiliated private values; interdependent values with two bidders (Athey, 2001) or more (Reny and Zamir, 2004) | Not formalised: results of the cited papers, stated without hypotheses |
| p. 304 | Existence results of Lebrun (1996), Maskin and Riley (2000b), Reny (1999), Jackson and Swinkels (2005) | Not formalised: descriptions of the literature |
| (G.5), p. 304 | Differential equations for the inverse bidding strategies | `equation_G_5` |
| p. 304 | At `b = 0` the right-hand side of (G.5) has the form `0 / 0` | `claim_G_p` |
| p. 304 | The fundamental theorem of differential equations cannot be directly applied | Not formalised: remark about a method |
| p. 304 | The difficulties can be overcome (Plum, 1992; Lebrun, 1999): existence of a solution of (G.5) with `φ_i(0) = 0` | `claim_G_q` |
| p. 304 | Uniqueness of the solution (Plum, 1992; Lebrun, 1999) | Not formalised: the book cites the papers and gives no hypotheses |
| Examples | Two bidders with values distributed as `x` and `x²`; three bidders with uniform values on different intervals | `firstPrice_example_power`, `firstPrice_example_uniform`, `isGridLimit_example` |
