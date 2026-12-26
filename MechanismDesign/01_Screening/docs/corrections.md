# Corrections and departures: Screening (Chapter 2)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Lemma 2.2, p. 11.** Printed: `u'(θ) = q(θ)` for all `θ` for which `u` is differentiable. This
   holds for interior types (`lemma_2_2`). At the two ends of `[lo, hi]` only one-sided derivatives
   exist, and they are the one-sided limits of `q` (`lemma_2_2_lowest`, `lemma_2_2_highest`), which
   can differ from `q(lo)` and `q(hi)`: `lemma_2_2_printed_false`.
2. **p. 16, continuity of the objective.** Printed: expected revenue is a continuous linear function
   of `q` for the `L¹`-norm of Lebesgue measure. On the space of all bounded functions this fails if
   the density of types is unbounded (`claim_2_2_revenue_continuous_printed_false`). It is true on
   the set `M` (`claim_2_2_revenue_continuous`), and on the whole space if the density is bounded
   (`claim_2_2_revenue_bounded_density`). Proposition 2.5 is not affected: the proof here uses `L¹`
   of the sum of Lebesgue measure and the law of types, where the functional is continuous
   (`revenueFunctional`).
3. **Lemma 2.7, p. 17, and the norm on p. 16.** The space is introduced as a space of functions, on
   which the `L¹`-"norm" is only a seminorm. For functions the lemma is false: an increasing
   function with values in `{0, 1}` at almost all types need not be an extreme point
   (`lemma_2_7_printed_false`); the extreme points are those with values in `{0, 1}` at all types
   (`lemma_2_7_functions`). For classes of functions in `L¹` the lemma is correct (`lemma_2_7`).
   Endnotes 5 and 6 point to this reading.
4. **Proposition 2.4, p. 16.** The set `X` has to be nonempty, which is not printed. Convexity of
   `X` is not needed (`proposition_2_4_general`).
5. **Proposition 2.5, p. 17.** The printed mechanism is not defined at the type `p` itself. This
   type may get the good with any probability `x`, but he must pay `p x`: this is sufficient
   (`proposition_2_5`) and necessary (`proposition_2_5_boundary_type`).
6. **Hypotheses made explicit.** Incentive compatibility makes `q` and `t` monotone, so the
   measurability omitted in the book (endnote 2) is automatic for the competing mechanisms, and is
   not a hypothesis. Lemma 2.5, Lemma 2.6 and Proposition 2.5 are also proved for every law of
   types on `[lo, hi]`, with `1 - F(p)` replaced by the probability of a value of at least `p`.
7. **Problem (c), p. 30.** Proposition 2.5 holds for discrete distributions if indifferent types
   buy and `1 - F(p)` is replaced by the probability of a value of at least `p`. With the printed
   formula an optimal price need not exist (`problem_2_c_printed_price_fails`).
8. **Game forms, p. 8.** `SellingProcedure` records, for each strategy of the buyer, the probability
   of getting the good and the expected payment, and allows any set of strategies. The explicit game
   trees `DynamicProcedure` have finitely many stages.
9. **Example 2.1, p. 25, and Problem (d), p. 30.** Section 2.3 assumes that `ν` is twice
   differentiable at every `q ≥ 0`. The square root in Example 2.1 is not differentiable at zero
   (the book itself writes `ν'(0) = +∞`), so the example does not satisfy the assumptions of
   Proposition 2.6 (`example_2_1_outside_assumptions`). The results of the section hold when `ν` is
   only continuous on `[0, ∞)` and differentiable at positive quantities; they are proved in that
   form (`NonlinearUtility`, `proposition_2_6_general`), which covers the example and the powers
   `q^α` of Problem (d). With an infinite slope the condition `ν'(0) ψ(θ) ≤ c` becomes:
   `ψ(θ) ν'(q) ≤ c` at every `q > 0`.
10. **Note 7, p. 30.** Assumption 2.1 is not needed for the optimality of deterministic quantities.
   Replacing each lottery by its certainty equivalent keeps all incentives and lowers the expected
   cost (`claim_2_3_deterministic`).
11. **Objective of the seller, p. 20 and Problem (d), p. 30.** The text says that the seller
   maximises expected revenue; the objective in (2.22), and in the formalisation, is expected
   profit, revenue net of the cost `c q`.
12. **Hazard rate, p. 23.** The rate `f(θ) / (1 - F(θ))` is not defined at the highest type, where
   `F = 1`. The condition is imposed on `[lo, hi)` (`claim_2_3_hazard_rate`).
13. **Proposition 2.6, p. 24, integrability and uniqueness.** On `[lo, hi]` no condition of
   measurability, integrability or boundedness is needed: quantities of an incentive-compatible
   mechanism are increasing, hence bounded (`nonlinear_profit_integrable`). The proposition is
   strengthened: every optimal mechanism has the same quantity and transfer for almost every type.
   The lower end of the type interval may have any sign.
14. **Problem (d), p. 30, unbounded support.** The comparison is with all incentive-compatible and
   individually rational mechanisms whose expected profit exists. This excludes nothing of
   interest: the profit from each type is bounded above by a function with a finite expectation
   (`problem_2_d_profit_bound`), so for the excluded mechanisms expected profit is `-∞`.
15. **Section 2.4, pp. 27-28.** The book restricts the seller to three prices and gives no reason why
   this should be without loss. For the uniform distribution it is without loss: no
   incentive-compatible and individually rational direct mechanism, random or not, earns more than
   the prices (2.42) (`claim_2_4_optimal_all_mechanisms`), and all optimal mechanisms agree at
   almost every valuation (`claim_2_4_optimal_unique`). The allocation probabilities are assumed
   measurable, as in note 2 of the book.
16. **(2.42), p. 28.** Added: any real prices are allowed, the bundle costs the smaller of `pAB` and
   `pA + pB`, the buyer breaks ties in any measurable way (this does not affect revenue,
   `claim_2_4_ties`), and the maximiser is unique (`equation_2_42`).
17. **Efficiency, p. 28.** The precise statement is good by good: the surplus is largest exactly when
   each good with a positive value is transferred (`claim_2_4_efficiency`).
