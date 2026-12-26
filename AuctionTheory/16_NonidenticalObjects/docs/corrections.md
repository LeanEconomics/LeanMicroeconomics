# Corrections and departures: Nonidentical objects (Chapter 16)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **(16.5), p. 229.** The first term is printed as `W(zⁱ, x⁻ⁱ)`, the welfare at the reported
   values. Buyer `i`'s payoff has instead the welfare at the true values `x` of the allocation
   chosen for the reports `(zⁱ, x⁻ⁱ)`: `equation_16_5`. With the printed term the equation is false,
   and the argument that follows fails too, because `W(·, x⁻ⁱ)` is increasing and is not maximised
   at `zⁱ = xⁱ`: `equation_16_5_printed_false`. The conclusion, that truth-telling is weakly
   dominant, is right: `claim_16_dominant`.
2. **Proposition 16.2, p. 230.** "The VCG mechanism" depends on the selection of efficient
   allocations when there are ties. The proposition holds if the VCG mechanism uses the allocation
   rule of the mechanism that it is compared with (`proposition_16_2`), and for any selection if
   ties have probability zero (`proposition_16_2_noTies`). For a fixed selection and ties with
   positive probability it is false (`proposition_16_2_printed_false`). The statement on the
   seller's expected revenue holds for every selection, also with ties (`proposition_16_2_revenue`).
3. **Proposition 16.3, p. 232.** "Exceeds" has to be read as "is at least" (`proposition_16_3`). The
   strict inequality is false in general (`proposition_16_3_printed_false`), and it holds iff
   (16.10) is strict (`proposition_16_3_strict`).
4. **§16.5, p. 235, linearly ordered objects.** The book states that the solution of the linear
   program automatically satisfies `θⁱ(S) ∈ {0, 1}`. This is false if there are ties, even for
   solutions that are extreme points of the feasible set: `claim_16_linear_order_printed_false`,
   with three objects and three buyers who value each object at `1`. What is true: the linear
   program has the same value as the integer program and has an integral solution
   (`claim_16_linear_order`), and its solution is integral if it is unique
   (`claim_16_linear_order_unique`). The constraint (16.12) is not needed for the bound
   (`objective_le_maxWelfare`).
5. **§16.6, pp. 235-236, table.** The table has `x¹(ab) = 16`, but the text uses `x¹(b) = 3` as
   bidder 1's value of `b` after he has won `a`, which requires `x¹(ab) = 14 + 3 = 17`. With `16`
   his value of `b` is then `2`, and in every equilibrium the prices are `7` and `2` and the revenue
   is `9`, both without budgets (`claim_16_no_budgets_printed_false`) and with them
   (`claim_16_budgets_printed_false`); there is no overbidding and budgets do not raise the revenue.
   With `17` all the results of the book hold in every equilibrium: `claim_16_no_budgets` (prices
   `8` and `3`, revenue `11`) and `claim_16_budgets` (prices `11` and `2`, revenue `13`).
6. **§16.6, p. 236, bids in the second auction.** The price at which bidder `i` drops out is printed
   as the minimum of the residual budget and `xⁱ(b)`. For the winner of `a` the second term is
   `xⁱ(ab) - xⁱ(a)`: `claim_16_second_bid`.
7. **§16.6, p. 236, bidder 1 in the first auction.** The book says that for `p ≤ 11` bidder 1's
   profit from buying `a` exceeds the largest profit of `3` that he can make in the second auction.
   At `p = 11` the two are equal, so staying in is optimal but not strictly: `claim_16_stay_in`.
8. **Problem 16.1, p. 237.** The third row of the table is labelled `x²` and should be `x³`.
9. **Problem 16.2, p. 237.** All packages other than those listed are said to have the value zero.
   This conflicts with the monotonicity assumed in §16.1. `problem_16_2_a` uses free disposal, so
   that a package has the value of the listed package that it contains; `problem_16_2_a_literal`
   uses the printed values. The answers are the same.
10. **§16.2, added hypotheses.** Allocation rules are measurable, the conditional expected payments
   exist (`IsRegular`), and the laws are carried by the sets of value vectors (`IsCarried`). The
   sets have to be convex and contain `0`; that they are closed is not used. The laws are otherwise
   arbitrary, and no densities are needed. `proposition_16_2_revenue` also assumes that the expected
   values of the packages and the expected payments exist. `noTies_instance` satisfies the
   hypotheses.
11. **§16.2, p. 229, absent buyers.** That reporting `0` is equivalent to being absent "in many
   settings" is proved for monotone values and at least one other buyer: `claim_16_absent`.
12. **§16.5, p. 234, the integer program.** The constraints allow objects to remain unsold, whereas
   an allocation gives every object to some buyer. The values of the two problems agree because the
   values are monotone: `equation_16_11`.
13. **§16.6, the game.** The book does not define the auction game or the equilibrium. An English
   auction with two bidders is modelled by drop-out prices: the higher one wins at the lower one,
   and ties are broken by a fair coin. In an equilibrium (`IsSequentialEq`) the prices in the second
   auction are weakly dominant after every result of the first one, and the prices in the first
   auction are best responses to each other that are not weakly dominated. Neither bidder can pay
   more than his budget. The remark on a single object is proved for two bidders:
   `claim_16_single_object`.
