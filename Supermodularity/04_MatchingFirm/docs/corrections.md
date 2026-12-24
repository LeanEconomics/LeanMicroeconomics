# Corrections and departures: Matching and the comparative statics of the firm (Sections 3.1-3.3)

Page and item numbers refer to Donald M. Topkis, *Supermodularity and Complementarity* (Princeton University Press,
1998).

1. **Page 96, increasing matchings in a tight labour market.** The book gives the `j`-th best worker
   of each type to firm `n - j + 1`. There are `m` firms (`n` is the number of types of workers), so
   the firm is `m - j + 1`: `claim_3_2_tight_jth_best`. The printed index is wrong already for one
   type and two firms: `claim_3_2_tight_jth_best_printed_false`.
2. **Page 102, before Theorem 3.2.6.** The book says that supermodularity of `g(z, x, j)` in
   `(z, x, j)` on the sublattice `S` is equivalent to complementarities between each pair of
   components of `(z, x, j)`. Corollary 2.6.1, which is cited, is for product sets. For `S` a product
   the equivalence holds: `claim_3_2_operational_complementarity_iff`. For a general sublattice it
   fails: `claim_3_2_operational_complementarity_printed_false`. The theorems are not affected.
3. **Theorem 3.2.2, page 99: sign of the wages.** The profit is printed as
   `f(x, j) = g(x, j) + ∑ᵢ wᵢ(xᵢ)` with `wᵢ` the wage that is paid. The theorem quantifies over all
   real wage functions, so the sign does not matter and `theorem_3_2_2` is as printed.
   `theorem_3_2_2_net` has the profit net of wages and assumes the condition only for nonnegative
   wages.
4. **Theorem 3.2.2: loose labour market.** This hypothesis is not used and is left out; it only gives
   the sets of optimal hiring decisions their interpretation (`claim_3_2_loose_optimal_iff`).
5. **At least `m` workers of each type.** This standing assumption of the section is an explicit
   hypothesis of Theorems 3.2.1, 3.2.3 and 3.2.6(b). A tight labour market satisfies it. The
   other theorems do not need it.
6. **Theorem 3.2.3, proof.** The exchange of workers between two firms is the one of the book. That
   finitely many exchanges are enough is shown by the increase of `∑ⱼ j ∑ᵢ xʲᵢ` instead of the
   lexicographic choice; the lexicographic step is proved in `claim_3_2_exchange_lexicographic`.
7. **Lin's and Kremer's results, page 98.** The tight, respectively loose, labour market is not needed
   for the statement that each optimal matching is ordered. For Kremer's profit function
   `c ∏ᵢ xᵢ - ∑ᵢ wᵢ(xᵢ)` all qualities are assumed positive, because with zero qualities the
   product need not be strictly supermodular.
8. **Section 3.3.2, conventions, p. 106.** The implicit assumptions are explicit hypotheses. A
   maximal profit is a function whose values are greatest elements (`IsGreatest`). Compactness is
   assumed only in part (e) of Theorem 3.3.2 and of Corollary 3.3.2. "Increasing in `(t, X)`" is the
   induced set order between the sets of optimal solutions for `t₁ ≤ t₂` and for feasible sets `X₁ ⊑
   X₂`. Parts (c) to (e) require the hypotheses for each chain of parameters (`ForChains`).
9. **Section 3.3.2, chains, p. 106.** A price or unit cost that is a variable parameter ranges over
   its whole set, and only `t` is restricted to chains. For the corollaries the restriction to
   chains is on all parameters together.
10. **Section 3.3.2, domains.** The variables are in lattices, of which `ℝⁿ` is a case. The levels of
   production are in an explicit set that contains all demands; it is convex where convexity or
   concavity in the level is used.
11. **Pages 104-105, three degrees of generality.** The book says that general conditions for
   supermodularity do not exist if all three are present. `claim_3_3_three_degrees` is one precise
   version of this, for a production cost that depends only on the level of production.
12. **Page 110.** The text says that in Theorem 3.3.1 the production cost is concave and
   "supermodular in all variables". Theorem 3.3.1 assumes that it is submodular.
13. **Theorem 3.3.2(b), p. 109.** For monotonicity in `-P`, each of the two sets of prices must
   contain a price above the unit cost; Example 3.3.3 assumes this only for the whole set `P`. It is
   needed: `claim_3_3_price_above_cost_needed`.
14. **Theorem 3.3.2(e), pp. 110-112.** The book claims only that the greatest and least joint optima
   increase, and explains this by the two-stage approach. The sets of joint optima themselves
   increase: `theorem_3_3_2_e_increasing_sets` and `theorem_3_3_2_e_cost_increasing_sets`. No
   compactness is needed for this.
15. **Page 112, example.** The optimal `x` at the price `p` is given as `p (100 - p) / 2`. This
   number is outside `X = [.5, 50]` for most prices; at `p = 50` it is `1250`. The optimum is the
   nearest point of `X` (`claim_3_3_price_parameter_optimum`,
   `claim_3_3_price_parameter_optimum_printed_false`). The conclusions drawn from the example hold:
   `claim_3_3_price_parameter`, `claim_3_3_not_monotone_in_prices`.
16. **Corollary 3.3.1, p. 108.** The signs `ρ ≥ 0`, `h ≥ 0` and `γ > 0` and nonnegative levels of
   production are explicit hypotheses. The book does not state them, but they are clear from the
   meaning of the variables. The set of delays is convex. The decision may be any set of variables,
   also the empty set or a set with the time `τ`.
17. **Corollary 3.3.2(a), p. 114.** By Example 3.3.3 the book requires a price above the production
   cost `c`. The proof applies Theorem 3.3.2 to the full unit cost `c + ρ r + h / γ`, so a price
   above this cost is needed. With the printed hypotheses the statement is false:
   `corollary_3_3_2_a_printed_false`. The corrected hypotheses are `PricingConditions`.
18. **Corollary 3.3.2, p. 114, existence.** The proof uses the maximal margin as a convex function
   of the full unit cost. So a price above the cost, and an optimal price, are assumed for each cost
   in a convex set that contains the full unit costs.
19. **Corollary 3.3.2(b), p. 114.** As in Theorem 3.3.2(b), each of the two sets of prices must
   contain a price above the full unit cost.
20. **Theorem 3.3.5, p. 119.** The convex set of levels of production, on which the operating profit
   increases, contains the demands at all prices and all `y`.
21. **Page 120, Milgrom and Shannon.** The hypotheses are not all stated in the book.
   `claim_3_3_milgrom_shannon` assumes that demand is positive, decreasing in the price, increasing
   in `y` and log-supermodular, and that the production cost `c(z)` is convex. That
   log-supermodularity is the weaker assumption is true for such demands with `y` in a chain
   (`claim_3_3_log_weaker`).
22. **Page 121, Example 3.3.10.** The text contrasts the increase of price with quality with
   "Example 3.3.2". The price is constant there; the example meant is Example 3.3.4.
23. **Theorem 3.3.6(a), (b), (e), p. 122.** These are proved as equivalences. The feasible sets are
   the sublattices of a given sublattice, and nothing is required if there is no optimal decision.
24. **Theorem 3.3.6(c), p. 122.** The conclusion that demand is increasing in `x` is false at the
   least price in `P`: `theorem_3_3_6_c_printed_false`. In the proof `c = p'` gives it only for the
   higher of two prices. The corrected `theorem_3_3_6_c` has it for each price that is not the least
   one, and increasing differences for all prices.
25. **Theorem 3.3.6(d), p. 122.** The same error, for the monotonicity of demand in `t`:
   `theorem_3_3_6_d_printed_false`. The corrected statement `theorem_3_3_6_d` is an equivalence.
26. **Theorem 3.3.6(f), p. 123.** The proof applies Lemma 2.6.2(c), which needs an increasing set of
   parameters. In the model `T` is any subset of `ℝᵐ`, and for a set of two parameters the statement
   is false: `theorem_3_3_6_f_printed_false`. It is proved for orthants (`theorem_3_3_6_f`) and for
   the whole space (`theorem_3_3_6_f_univ`).
27. **Theorem 3.3.7, p. 124.** The hypothesis is needed only for sets of prices with a price above
   the unit cost (`demand_log_necessary`). With this restriction there is an equivalence,
   `theorem_3_3_7_iff`.
