# Corrections and departures: Foundations (Appendices A-D and F)

Page numbers refer to Vijay Krishna, *Auction Theory*, 2nd edition (Academic Press, 2010).

1. **Appendix A, p. 271, "as `x → ω`, `λ(x) → ∞`".** False in general. The exponential distribution,
   discussed on the same page, has a constant hazard rate
   (`ValueDist.hazardRate_tendsto_printed_false`). It also fails for `ω = 1` and a density that
   extends continuously to `[0, 1]`: the hazard rate `1 + u² (1 + sin u)`, `u = 1/(1 - x)`, equals
   `1` arbitrarily close to `1` (`hazardRate_tendsto_printed_false_finite`). What holds is (A.4),
   the divergence of the integral (`ValueDist.equation_A_4`); for finite `ω` the hazard rate is
   therefore unbounded near `ω` (`ValueDist.hazardRate_unbounded`), and it tends to infinity if the
   density is bounded away from zero near `ω` (`ValueDist.hazardRate_tendsto_atTop`).
2. **Appendix A, pp. 271-272, "any arbitrary function" is a (reverse) hazard rate.** For a
   nonnegative function with the stated integral conditions, (A.3) and (A.5) do define a probability
   density with that rate (`ValueDist.density_of_nonneg_hazardRate`,
   `ValueDist.density_of_nonneg_reverseHazardRate`). The result is a distribution in the book's own
   sense (`F` increasing, `f` continuous and positive on `(0, ω)`) when the function is continuous
   and positive on `(0, ω)` (`ValueDist.exists_dist_of_hazardRate`,
   `ValueDist.exists_dist_of_reverseHazardRate`).
3. **Appendix A, p. 272, conditioning on `X = x` "for any `x > 0`".** The marginal density
   `f_X(x) = ∫ f(x, y) dy` is an integral that is finite for almost every `x`, not necessarily for
   every `x`, when `f` is only assumed continuous on the open rectangle or `ω_Y = ∞`. Statements
   about a given `x` assume that `f(x, ·)` is integrable (`JointDist.margX_pos`,
   `JointDist.condDist`); it holds for almost every `x` (`JointDist.ae_margX_pos`). The law of
   iterated expectation needs only that `Y` has a finite mean.
4. **Appendix A, p. 269, the density at the endpoints.** The book takes `f` to be continuous on
   `[0, ω]`. Here `f` is continuous and positive on `(0, ω)` only, so that `F(x) = x ^ a` with
   `0 < a < 1` is included. `F` is then differentiable on the interior.
5. **Appendix B, pp. 276-278, the pointwise conditions.** Hazard rate, reverse hazard rate and
   likelihood ratio dominance are imposed on `(0, ω)`, not `[0, ω]`: at `ω` the hazard rate is `0/0`
   or undefined, and at `0` the reverse hazard rate is undefined. The common support is the
   hypothesis `D.ω = E.ω`. In the printed definition of reverse hazard rate dominance (p. 276) the
   last term `σ_G(x)` should be `σ_G(z)`.
6. **Appendix B, p. 275, monotone functions.** `E[γ(X)] ≥ E[γ(Y)]` is proved for every nondecreasing
   `γ` on `[0, ω]`, not only differentiable ones, assuming that `E[γ(X)]` is finite
   (`ValueDist.FirstOrderDominates.integral_mono`). The integration by parts assumes that both
   expectations are finite; an increasing differentiable `γ` has `γ' ≥ 0`, not `γ' > 0` as printed,
   which is enough (`ValueDist.integral_sub_integral_eq`).
7. **Appendix B, p. 279, second-order dominance.** Finite means are assumed, which the book leaves
   implicit and which matters only for `ω = ∞`. The expectation of a concave function may be `-∞`:
   the definition says that if `E[U(Y)]` is finite, then so is `E[U(X)]`, and `E[U(X)] ≥ E[U(Y)]`.
   For `ω = ∞` "equality when `x = ω`" is read as `∫₀ˣ G - ∫₀ˣ F → 0`, which is equality of the
   means (`ValueDist.tendsto_integral_gap`).
8. **Appendix F, Notes, p. 298 (interim dominance is weaker).** The notes call interim dominance a
   weaker notion than dominance. The weak inequalities do carry over, but the strict one need not:
   it may occur only at signals of probability zero, and then the interim payoffs are equal
   (`claim_F_h_printed_false`). The implication holds, with finitely many signals, if the strict
   inequality occurs at a profile that has positive probability given the player's own signal
   (`IncompleteGame.claim_F_f`).
9. **Appendix C, p. 282 (expectation of `Y₂`).** The formula `E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1)
   E[Y₁^{(n)}]` needs a finite mean, which can fail when `ω = ∞`. `claim_C_d` assumes it; it is
   automatic for finite `ω` (`orderStat_integrable_mean`). `lintegral_orderStat_two` is the version
   without subtraction, which needs no assumption.
10. **Appendix C, p. 283, (C.6).** The conditional law given `Y₁ = y` is defined up to a set of `y`
   of probability zero, so (C.6) is stated for almost every `y` in the law of `Y₁`. The printed
   ratio of densities needs `f₁(y) ≠ 0`, which holds for almost every such `y`.
11. **Appendix F, p. 296, (F.1).** The book requires (F.1) for all `x_i`, so it depends on the
   version of the conditional law at signals of probability zero. The version is part of
   `SignalStructure`. `IncompleteGame.IsBNEOn` restricts (F.1) to a set of signals, for models in
   which signals are real numbers and the book's signal space is `[0, ω]`.
12. **Appendix F, pp. 296-297 (existence of expected payoffs).** (F.1) implies (F.2), the robustness
   of ex post equilibria, and the inclusion of dominant strategy equilibria in ex post equilibria
   are proved when the expected payoffs involved exist. This is automatic with finitely many signals
   (`IncompleteGame.interimIntegrable_of_finite`) and for bounded measurable payoffs with measurable
   strategies (`IncompleteGame.interimIntegrable_of_bounded`).
13. **Appendix F, p. 296 ((F.2) implies (F.1) almost surely).** With uncountably many actions one
   exceptional set must serve all of them. `IncompleteGame.equation_F_1_ae` assumes that, at almost
   every signal, the interim payoff of every action is approximated by that of actions in a fixed
   countable set. Countably many actions, or interim payoffs that are continuous in the action,
   suffice.
14. **Appendix F, p. 296 (dominant strategies).** The book's dominant strategy must be strictly
   better than every other strategy somewhere. So a player has at most one, and none if he has a
   payoff equivalent alternative, even if his strategy is optimal whatever the others do
   (`IncompleteGame.IsDominant.unique`, `claim_F_g`). The strictness is not needed for the inclusion
   in ex post equilibria: `IncompleteGame.IsAlwaysOptimal` is enough.
15. **Appendix D, p. 286, density of the order statistics.** The formula `g(x₁, y₁, ..., yₙ₋₁) =
   (n-1)! f(x₁, y₁, ..., yₙ₋₁)` is said to follow from (D.1). It follows from the symmetry of `f`
   and does not use affiliation: `map_orderStat_withDensity` assumes only symmetry in the last `n -
   1` variables. Affiliation of `g` (`affiliated_orderStatDensity`) uses (D.1) and not symmetry.
16. **Appendix D, pp. 286-287, ratios.** (D.3), (D.4) and the hazard rates divide by densities and
   probabilities that may be zero. The ratio forms assume positive denominators (`F(y | x) < 1` for
   the hazard rate, `F(y | x') > 0` for the reverse hazard rate); the forms without division
   (`condDensity_cross_le`, `condDensity_mul_integral_Ioi_le`, `condDensity_mul_condCdf_le`) do not.
   The likelihood ratio, called increasing in the book, is nondecreasing.
17. **Appendix D, p. 288, last bullet.** Added hypotheses: `γ` is measurable and integrable on the
   boxes, and both boxes have positive probability. If `xᵢ' = xᵢ''` the event has probability zero;
   it is read as conditioning on the value of `Xᵢ` through the density (`sideMeasure`, `boxMean`),
   and the monotonicity then includes sides that shrink to a point or grow from one. Endpoints may
   be infinite.
18. **Appendix D, p. 285, (D.2).** Positivity and two continuous derivatives are assumed only in the
   interior of the product of intervals. (D.1) on the closed product then needs continuity of `f` up
   to the boundary (`equation_D_2_iff_closure`), where `f` may vanish.
19. **Appendix D, marginals.** A marginal density is affiliated where it is finite; the slices are
   assumed integrable (`Affiliated.integral_right`), or the statement is restricted to the set where
   they are (`AffiliatedOn.integral_right`).
