# Corrections and departures

Departures from Tirole, *The Theory of Industrial Organization*, "The Theory of the Firm"
(pp. 15-60) and Review Exercises 1-2 (p. 461). Lean names are relative to
`TIO.TheoryOfTheFirm`.

1. **Strict subadditivity (§1.2, pp. 19-20).** Both printed definitions ("for any `n`-tuple of
   outputs", and in the multiproduct case "for all `q` such that `∑ qⁱ ≠ 0`") admit one-element
   tuples, for which `C(q¹) > C(q¹)` is impossible: as printed no cost function is strictly
   subadditive (`printed_subadditivity_impossible`). We require at least two positive outputs
   (single product, `StrictSubadditive`) or at least two nonzero nonnegative plans
   (multiproduct, `StrictSubadditiveM`). With this reading footnote 16 (`footnote_16`), the
   single-product special case (`claim_1_2_d`) and economies of scope (`claim_1_2_e`) hold.

2. **Counterexample to the second converse (§1.2, p. 19).** Tirole cites Baumol et al. (1982,
   Proposition 2A1). We give our own twice-differentiable counterexample,
   `C(q) = 1 + q⁸/(1 + q⁸)` (`claim_1_2_b`).

3. **The cost function's integral form (§1.2, p. 19).** `C(q) = F + ∫₀^q C'` is encoded through
   the variable cost `V` (`V(0) = 0`, `V` continuous on `[0, ∞)`, `V' = C'` on `(0, ∞)`), which is
   the integral form by the fundamental theorem of calculus (`costOf`, `footnote_15`).

4. **Footnote 25 (p. 22) is false as printed.** "Using the first-order condition, … the local
   second-order condition is satisfied if and only if the hazard rate `f/(1 - F)` is increasing."
   Given (1), the second-order condition `-2f - (p - c)f' ≤ 0` holds iff `h'(p) ≥ -h(p)²`
   (`footnote_25`); an increasing hazard rate is sufficient (and gives the strict condition) but
   not necessary. Counterexample: `F(x) = 1 - (16/(1 + x)² - 1)/15` on `[0, 3]`, `c = 1/4`,
   `p = 1`: (1) holds, the second-order condition holds strictly, and `h'(1) = -2/9 < 0`
   (`footnote_25_counterexample`, with `fn25F_hasDerivAt`, `fn25f_hasDerivAt`,
   `hazard_hasDerivAt`).

5. **Footnote 26 (p. 23), "may or may not be efficient".** Made precise by two instances with
   uniform values (`footnote_26_efficient`, `footnote_26_inefficient`); the second also gives the
   precise content of "the rigid norm is generally strictly superior" on p. 24 (`claim_1_3_e`).

6. **"The investment increases with `λ` as long as the curvature … is not too high" (p. 25).**
   Stated precisely (`claim_1_3_m`): if `λ ↦ λc'(λI₁)` is lower at `λ₂` than at `λ₁` (its
   derivative is `c'(λI) + λI c''(λI)`, negative iff `λI c''(λI) < -c'(λI)`), then `I₁ < I₂`.
   Instance `claim_1_3_m_instance`. The hold-up comparisons (`claim_1_3_i`, `claim_1_3_l`,
   `claim_1_3_m`) are stated for investments in an arbitrary open (or arbitrary) set `D` on
   which `c' < 0` and `c'` increases, which covers Tirole's `[0, ∞)`.

7. **Exercise 1(iii) (pp. 26-27, answer p. 55).** The answer covers `p = 4` and `p < 4`. We
   prove the complete statement: the efficient investment is the supplier's optimal choice iff
   `p = v(2) = 4` (`exercise_1_iii`); for `p > 4`, `I = 2` is not optimal either. In
   Exercise 1(ii) the answer's "not investing is not profitable because `c < 1/2`" is read as
   "investing `I = 1` is profitable" (`exercise_1_ii`: profit `1/4 - c/2 > 0`).

8. **"Both constraints are binding" (Example 1, §2.1, p. 37) is false for general `u`.** Tirole's
   argument ("if the participation constraint is not binding, the shareholders could reduce `w₁`
   a bit; this would not impair incentives", p. 39) is not valid with the utility `u(w - Φ)` of
   Example 1: lowering `w₁` changes the incentive constraint by `-(1 - x)u'(w₁ - Φ) + (1 - y)u'(w₁)`,
   which can be negative. Counterexample under all the book's hypotheses (`u` increasing, concave,
   `lim_{w → -∞} u'(w) = +∞`, `Φ > 0`, `0 < y < x < 1`; `ex1u_book_hypotheses`):
   `u(w) = w + 3 min(0, 1 - e^{-w})`, `x = 3/4`, `y = 1/4`, `Φ = 2`, `w₀ = 0`. The wages
   `w₁ = 2`, `w₂ = 6` minimize the expected wage bill subject to (3) and (4), yet (4) is slack
   (the manager gets `3 > u(w₀) = 0`) (`claim_2_1_d_false`, via `ex1u_key`, `ex1u_cost_bound`).
   With merely concave `u` the incentive constraint need not bind either (same `u`, `w₀ = 10`,
   `w₁ = 6`, `w₂ = 14`: `claim_2_1_d_false_ic`). True statements: both constraints bind for
   constant absolute risk aversion `u(w) = -e^{-rw}` (`claim_2_1_d`, instance
   `claim_2_1_d_instance`), and (3) binds for every continuous, strictly increasing, strictly
   concave `u` (`claim_2_1_d_ic`, instance `claim_2_1_d_ic_instance`). The binding constraints are
   used elsewhere only under CARA.

9. **Jensen's inequality in Example 1 (p. 37, footnote 66, Figure 3).** "Equation 4' and the
   concavity of `u` imply that the expected wage bill strictly exceeds `w₀ + Φ`": strictness
   needs strict concavity (with `u` linear the bill equals `w₀ + Φ`). `footnote_66` proves the
   weak inequality for concave `u` and the strict one for strictly concave `u`.

10. **Limited punishment with CARA utility (p. 39).** "`w₁` is equal to `w₀`, and `w₂` is then
    given by equation 3'" is proved for CARA utility, together with the explicit wage gap and
    the infeasibility of incentives when `(1 - y) ≤ (1 - x)e^{rΦ}` (`claim_2_1_h`); the rent
    (`claim_2_1_g`) holds for every strictly increasing `u`.

11. **Example 2 (pp. 39-40).** (a) The noise `ε` is given bounded support `|ε| ≤ M`, to
    differentiate the expectation in (6) under the integral sign (`eq_7`); the distribution is
    otherwise arbitrary. (b) `b < 1` needs `ε` to be nondegenerate (`P(ε ≠ 0) > 0`): with
    `ε = 0`, (7) holds at `b = 1` (`claim_2_1_l`). (c) The text's "if `u'` is strictly concave"
    is read as "`u` strictly concave" (`u'` strictly decreasing).

12. **Exercise 2 (pp. 41-42).** Effort is real-valued: the answer's incentive constraint has the
    manager in state `β` mimic state `β̄` with effort `e(β̄) - (β̄ - β)`, which may be negative.
    The answer's inequality `w(β) + β - e(β) ≥ w(β̄) + β̄ - e(β̄)` also needs a single-crossing
    step (the cost in state `β` is at most the cost in state `β̄`), which we prove from the strict
    convexity of `Φ` (`Φ'' > 0`, `ex2s_four`, `exercise_2_ii`). The `-∞` utility below `w̄` is
    encoded by requiring `w ≥ w̄` in every state, and the max-min participation constraint as a
    constraint in every state.

13. **Supplementary section (pp. 51-55).** (a) Tirole's parametrized-distribution model is
    MWG's `HAModel` with an arbitrary reference measure. Tirole's strict first-order stochastic
    dominance (`F(Π; e₁) < F(Π; e₂)` on the interior) implies MWG's (`FOSD`: weak everywhere,
    strict somewhere), which is what `eq_12'` assumes. (b) `λ, η > 0` (`claim_3_e`) is proved
    when the induced effort has `Φ'(e) > 0` (for `e = 0`, `Φ'(0) = 0` and `η = 0` is possible).
    (c) The second-order conditions "left to the reader": the condition in `w(Π)` is proved
    (`claim_3_d`); the condition in `e` is not a precise statement and is listed only.
    (d) (12) is proved as a pointwise characterization of the maximizer of the Lagrangian
    integrand (`eq_12`); (10) assumes that the expected utility of income is differentiable in
    effort with derivative `∫ u(w) f_e` (`eq_10`). (e) The two-profit-level claim (p. 55) is
    proved for two efforts and separable utility, at a cost-minimizing scheme for high effort
    when inducing high effort is optimal (`claim_3_g`).

14. **Footnote 29 (p. 24).** The expected-externality mechanism is proved for arbitrary
    independent distributions with integrable values; for distributions with atoms the integral
    `∫_{v̲}^{c̃} b f(b) db` is read as `E_v[v 1{v < c̃}]` (`agvB`).

15. **Footnote 104 (p. 53).** Formalized for the infinitely risk-averse (lexicographic) manager
    of the same page; the version with an expected-utility maximizer and a "very large penalty"
    is listed only.

16. **Review Exercise 1(ii)-(iii) (p. 461).** "A simple two-period model" is taken to be ex post
    bargaining with share `α ∈ (0, 1)` of the gains from trade (Tirole's Nash bargaining is
    `α = 1/2`); underinvestment is weak in general and strict under differentiability
    (`review_exercise_1_ii`); with two-sided investment the surplus is separable
    (`review_exercise_1_iii`).

17. **Footnote 28 (p. 23), Myerson-Satterthwaite.** Proved in Tirole's setting (supplier's cost
    `c`, buyer's value `v`, trade probability `q`, payment `p`; `footnote_28`) by a bridge
    (`ms_bridge`, `ms_bridge_eff`) to MWG's `proposition_23_E_1_general`, for arbitrary independent
    distributions with positive mass on open subintervals of the supports (densities:
    `footnote_28_densities`). (a) Hypotheses: the Remark's "gains from trade do not arise with
    certainty (i.e., there is some probability that `v < c`)" and the footnote's "strictly exceeds
    `W` if `c̄ > v̲`" are not enough: gains from trade must also be possible (`v̄ > c̲`); if
    `v̄ ≤ c̲` the no-trade mechanism is efficient, incentive compatible and individually rational
    (`footnote_28_needs_gains`). With nondegenerate supports the two conditions are the overlap
    `(c̲, c̄) ∩ (v̲, v̄) ≠ ∅` (MWG's `footnote_23_41`). (b) Efficiency requires trade when `v > c`
    and no trade when `v < c`; ties are free (Tirole: trade iff `v ≥ c`). (c) The sketch: the
    envelope bounds are proved with the interim trade probabilities in place of `G` and `1 - F`
    (equal to them under efficiency with atomless distributions; `footnote_28_envelope`); the
    final integration by parts is replaced by MWG's comparison argument.

18. **Remark, p. 42 (many agents).** "An agent's optimal wage structure depends only on his
    performance if and only if performances are independent." Formalized with own performance
    `i`, the other agent's performance `j` whose distribution does not depend on this agent's
    effort, and finitely many outcomes. "If" holds (`claim_2_2_remark_if`). "Only if" holds with
    two own-performance levels and two efforts that change the distribution of own performance
    (`claim_2_2_remark_informative`, `claim_2_2_remark_only_if`) but is false in general: with
    three own-performance levels (`sigCex`) the performances are dependent while the other's
    performance is uninformative, so every optimal wage ignores it
    (`claim_2_2_remark_counterexample`).

19. **Validity of the first-order approach (p. 54).** Proved for finitely many profit levels and
    an interior induced effort `e*`, with MLRP at `e*` and CDFC on the effort interval, `u' > 0`
    strictly decreasing, `Φ` convex with `Φ'(e*) > 0` (as in `claim_3_e`) (`rogerson_foa`,
    alias `claim_3_i`): a scheme satisfying the conditions of the first-order approach ((10),
    participation, (12) with `λ ≥ 0` and complementary slackness) has `η > 0`, is monotone, makes
    the manager's first-order condition sufficient, and solves the true program. The existence of
    the multipliers at a solution of the relaxed program is not re-proved here (MWG's
    `foa_necessary` in the measure-theoretic model); the continuous-profit version is OPEN.

20. **Holmström-Shavell (p. 54).** Finite version. "Uses `s` only if informative" is proved for
    any set of efforts (`holmstrom_shavell_if`, `holmstrom_shavell_if_optimal`; strict
    concavity of `u` for the statement about every optimal scheme); "uses `s` if informative" is
    proved for two efforts with `Φ(low) < Φ(high)` (`holmstrom_shavell_only_if`,
    `holmstrom_shavell_only_if_optimal`): every feasible scheme ignoring an informative signal
    is strictly improved by a first-order perturbation. Informativeness is Tirole's: the
    likelihood ratio depends on the signal.

21. **Grossman-Hart (pp. 54-55).** "A `$1` increase in profit … need not" raise the wage by
    between `$0` and `$1`: an optimal contract with three profit levels `(0, 4, 8)`, separable
    CARA utility, and slope `(log 2 - log (5/2))/4 < 0` between the top two levels
    (`claim_3_h`; the likelihoods are MWG's Figure 14.B.1 example, `gh_costMin` bridges to
    `exA_optimal`; profit levels are rescaled so that inducing high effort is optimal for the
    shareholders). The positive part of Grossman-Hart's Proposition ("increasing at some level,
    slope `< 1` at some level") is OPEN.
