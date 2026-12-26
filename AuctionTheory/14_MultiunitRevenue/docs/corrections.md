# Corrections and departures: Revenue in multiunit auctions (Chapter 14)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **p. 204, the set of value vectors.** `𝒳` is printed with the condition `x_{k+1} ≥ x_k`. Marginal
   values are declining (as the text says two lines before), so the condition is `x_k ≥ x_{k+1}`.
   The formalisation uses `valueSet` of Chapter 13.
2. **p. 205, convex functions of one variable.** "A convex function of one variable is absolutely
   continuous." On a closed interval this needs continuity: a convex function can jump at an end
   point, and then (14.4) is false too: `claim_14_convex_line_printed_false`. The function `V^i` of
   the text is continuous: `claim_14_convex_line`, `equation_14_4`.
3. **p. 205, the supporting hyperplane.** The vector `q(x)` is said to be perpendicular to the
   hyperplane that supports `U` at `x`. The hyperplane in the space of the graph has the normal
   vector `(q(x), -1)`; `q(x)` is perpendicular to the level sets of the supporting affine function:
   `claim_14_normal`.
4. **Proposition 14.1, p. 206.** Densities are not needed: the value vectors are independent with
   arbitrary distributions on `𝒳`. No differentiability, monotonicity or continuity is assumed. It
   is assumed that the payments of each type are integrable (`AuctionForm.IsRegular`), as is
   implicit in the text; this holds in the auctions of Chapter 12 if the bids are bounded
   (`isRegular_of_bounded`). "The same allocation rule" means equal probabilities for all types:
   `proposition_14_1`. If they are equal for almost all types only, the payoffs still differ by a
   constant for all types, but the payments only for the types at which the probabilities are equal,
   and the distribution must have a density that is positive almost everywhere on `𝒳`:
   `proposition_14_1_ae`. The constant depends on the bidder. It is zero if the type `0` pays
   nothing: `proposition_14_1_zero`.
5. **p. 206, single-unit demand.** The equilibria of Chapter 13 are used: `K < N` units, bidders
   with a common atomless distribution, and a finite mean for the expected revenues:
   `claim_14_single_revenue`. With different distributions the discriminatory auction need not be
   efficient, as in Chapter 4.
6. **p. 206, no general ranking of the revenues.** The book states this without an example or a
   reference. `claim_14_no_ranking` proves it with three examples for two units and two bidders:
   Example 13.1, one with a strong and a weak bidder (`strong_revenue`: `4` in the discriminatory,
   `3` in the uniform-price, `2` in the Vickrey auction) and one with flat demands
   (`flat_example_revenue`: `14/15` in the discriminatory, `103/90` in the two others). In the last
   two the bidders have different distributions. In the last one, the equilibrium of the
   discriminatory auction is optimal for all types except one that has probability zero. The
   revenues are those of the stated equilibria; the uniform-price auction can have others.
7. **p. 203, Example 13.1.** No equilibrium of the discriminatory auction in Example 13.1 is known
   in closed form. `claim_14_example_13_1` proves that the revenue is positive in every equilibrium
   with bounded bids. Existence of an equilibrium is not proved, neither here nor in Chapter 13.
8. **p. 206, "in any standard auction each bidder is assured of winning at least one unit".** In the
   auctions of Chapter 12 a bidder submits three bids, and a first bid of `0` can be tied with the
   rival's bid `0` for the third unit. For positive first bids the statement is right:
   `twoBid_eq_format`. The equations (14.6)-(14.13) are proved for auctions in which each bidder
   submits two bids and always gets one unit (`twoBidForm`). In the auctions of Chapter 12, with
   three bids, the equilibria of the Vickrey and of the uniform-price auction hold for all types
   (`claim_14_vickrey_threeBids`, `claim_14_uniform_threeBids`). That of the discriminatory auction
   holds for the types with `x_2 > 0`, which have probability one
   (`claim_14_discriminatory_threeBids`); the types `(x_1, 0)` with `x_1 > 0` have no best reply:
   `claim_14_discriminatory_threeBids_printed_false`.
9. **§14.2, assumptions.** Only the distribution of `X_2` matters. It is assumed to have a density
   that is continuous and positive on `(0, ω)`, with `ω` finite (`IsSecondUnitLaw`). The book takes
   `ω = 1`.
10. **(14.9), p. 208, at the highest value.** The hazard rate `λ_2` does not exist at `z = ω`, where
   `F_2 = 1`. The differential equation holds for `0 < z < ω` and (14.10) for `z < ω`. The bid `β(ω)
   = ω` is the limit; the equilibrium conditions do not determine it, since that type has
   probability zero: `uniformBid`, `claim_14_uniform_unique`.
11. **(14.10), p. 208.** Printed is `β(z) = ∫₀ᶻ y λ_2(y) dL(y | z)`. Since `dL(y | z) = λ_2(y) L(y |
   z) dy`, this has the factor `λ_2(y)` twice. The solution is `β(z) = ∫₀ᶻ y dL(y | z)`:
   `equation_14_10`. In Example 14.1 the printed formula gives `5/6` at `z = 1/2`, and the bid is
   `1/4`: `equation_14_10_printed_false`.
12. **Uniqueness, pp. 208 and 210.** The text derives the bid functions from differentiable or
   increasing second bids. Here only strict monotonicity of the second bid in `x_2` is assumed:
   `claim_14_uniform_unique`, `equation_14_13`. In the uniform-price auction this is uniqueness in
   that class only.
13. **Example 14.1, p. 211.** Printed is `m^D = ∫₀¹ m^D(x) dx_2 = 1/10`. The density `f_2(x_2) = 2
   (1 - x_2)` is missing: the integral as printed is `1/6` (`example_14_1_exAnte_printed_false`),
   and with the density it is `1/10` (`example_14_1_exAnte`).
