# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names. Page references are to
the printed book (Tirole, *The Theory of Industrial Organization*, MIT Press, 1988).

1. **Comparative statics in marginal cost, (1.2)-(1.5), pp. 66-67.** Tirole assumes the two cost
   functions differentiable with `C₂' > C₁'` for `q > 0`. The conclusion `q₁ᵐ ≥ q₂ᵐ` is proved for
   costs continuous on `[0, ∞)` and differentiable for `q > 0`, by strict monotonicity of
   `C₂ − C₁` rather than by the integral (`claim_1_1_1_1_f`); the price comparison uses that
   demand is strictly decreasing, as `D' < 0` gives (`claim_1_1_1_1_g`, `footnote_1_3`). The
   integral form (1.5) itself needs the marginal costs to be integrable, which differentiability
   alone does not give (`eq_1_5`).

2. **Exercise 1.1 (iii), p. 67: "WL is nonmonotonic in ε".** Whether `WL(ε)` is monotone depends
   on the marginal cost `c`. The precise statement proved: for `c = 3/5`, `WL(2) = 5/12`,
   `WL(3) = 175/486`, `WL(4) = 8375/20736`, so `WL` is neither increasing nor decreasing on
   `(1, ∞)` (`exercise_1_1_iii_nonmonotone`). The other two parts are proved as printed
   (`exercise_1_1_iii_ratio`, `exercise_1_1_iii_profit`).

3. **Substitutes and complements, §1.1.2.1, p. 70.** Tirole states that for substitutes the
   Lerner index of each good exceeds the inverse own elasticity, and for complements the
   reverse. From the formula, `Lᵢ − 1/εᵢᵢ` has the sign of `∑_{j≠i}(pⱼ − Cⱼ')∂Dⱼ/∂pᵢ`
   (`lerner_sub_inverse_elasticity`), so the comparison also depends on the signs of the other
   goods' margins, which the text does not state. Proved: with nonnegative margins on the other
   goods, one of them positive, substitutes give `Lᵢ > 1/εᵢᵢ` (`claim_1_1_2_1_b`, with an instance)
   and complements `Lᵢ < 1/εᵢᵢ` (`claim_1_1_2_1_c`).

4. **Exercise 1.8 (iv), p. 83: "the monopolist's profit tends to zero".** With valuations uniform
   on `[0, 1/(1 − δ)]`, the absolute profit in the linear equilibrium is `(1 − s)/(2δs)`,
   `s = √(1 − δ)`, which diverges as `δ → 1` because the valuations themselves grow. What tends to
   zero is `μ` (as the Answers note) and the profit as a fraction of the commitment (static
   monopoly) profit `1/(4(1 − δ))`, which equals `2μ` (`exercise_1_8_iv_limit`); with valuations
   fixed on `[0, 1]` (the appendix's normalisation) the profit is `μ/2 → 0` (`claim_1_app_e`).

5. **Appendix, pp. 91-92: setting and the final step.** The appendix takes cost `c = 0`, `F(0) = 0`
   and `F(b) > 0` for `b > 0`: the lowest valuation equals the cost (no gap). Its argument, made
   precise, proves that the profit from any real time `ε > 0` on vanishes as `Δ → 0`, uniformly
   over all stationary equilibria with bounded valuations (`claim_1_app_a`, `claim_1_app_b`);
   (A1) is made precise as a pigeonhole bound (`eq_A1`). The appendix's "routine" end (total
   profit and prices tend to marginal cost) is not derived by its argument in the no-gap case:
   it requires the Gul-Sonnenschein-Wilson theorem, which Tirole cites (footnote 48) — **OPEN**;
   the appendix's own assumptions do not suffice (correction 17). It is proved for the no-gap
   linear equilibrium (`claim_1_app_e`). In the gap case (lowest
   valuation `L > 0 = c`, density bounded below on `[L, B]`) the full conjecture is proved: all
   prices lie in `[L, L + η]` once `Δ` is small (`coase_conjecture` = `claim_1_app_c`,
   `claim_1_app_d`). The equilibrium notion `IsCoaseEquilibrium` writes out the appendix's
   assumptions: the seller's value satisfies the Bellman inequality against every price and is
   attained on the path; the marginal buyer is indifferent (A4); `V` is nondecreasing (stated in
   the text); `β(p) ≥ p` (the text's `β(p) > p`, weakly). The gap case (`IsGapCase`) adds that at
   the price `L` all remaining buyers buy, that no buyers left means no profit, and that `β` is
   nondecreasing. Both structures have proved instances (`coaseEq_linear`, `coaseEq_gap`).

6. **Review Exercise 5, p. 462: "Does output increase or decrease over time?"** The exercise
   gives no discount factor. With discount factor `δ`, `q₂ − q₁ = (1 − c)λ(1 − δ)/(4 − δλ²)`:
   output increases iff `δ < 1`, and is constant without discounting (`review_exercise_5`, for
   `δλ² < 4`, "λ small").

7. **The monopoly elasticity exceeds 1, p. 66.** True when marginal cost is positive; with
   `C' = 0` the elasticity equals 1 at the optimum. Proved: `ε ≥ 1` when `C' ≥ 0`, `ε > 1` when
   `C' > 0` (`claim_1_1_1_1_d`).

8. **First-period price below the static (myopic) monopoly price, pp. 71-72 (goodwill, learning
   by doing).** The first-order conditions give a positive derivative of the static profit at the
   optimal first-period price; that the price is below the static monopoly price needs the
   static profit to be strictly concave (its derivative strictly decreasing), which the text
   leaves implicit. Proved under that hypothesis (`claim_1_1_2_1_e`, `claim_1_1_2_2_c`).

9. **Exercise 1.6, p. 71.** "Off-peak demand small" is made precise as `D₁(p₁*) ≤ D₂(p₂*)` for the
   separate optima (with `D₁ = λD₂`: `λD₂(p₁*) ≤ D₂(p₂*)`), under which the separate optima are
   jointly optimal (`exercise_1_6_i`, `exercise_1_6_i_lambda`). For part (ii), equal outputs `q̂`
   with `R₁'(q̂) + R₂'(q̂) = 2c + γ` are optimal when the revenues are concave and both marginal
   revenues lie in `[c, c + γ]` (`exercise_1_6_ii`); the constant-elasticity solution is
   `exercise_1_6_ii_ce`.

10. **Exercise 1.7, p. 72.** The marginal condition `MR(q(t)) = c(ω(t)) + ∫_t^∞ c'(ω)qe^{−r(s−t)}`
    is shown equivalent to `MR = A(t)` by integration by parts (`exercise_1_7_i`); its derivation
    from the optimality of the path is proved without Pontryagin's theory (correction 15).
    Part (ii) assumes positive output and marginal revenue strictly decreasing on `(0, ∞)`
    (`exercise_1_7_ii`, with an instance).

11. **Informal thresholds.** Footnote 17, "if the discount factor is not too close to unity": some
    of the valuations `1, …, 7` accept the price 4 iff `δ ≤ 3/5` (`claim_1_1_3_c`). §1.5.2.2,
    "ε is small": the consumer `1/2 + ε` strictly prefers to wait iff `ε < δ/4`
    (`claim_1_5_2_2_b`).

12. **Exercise 1.9, p. 85.** Optimality of the constant price is proved directly for every
    bounded price path whose revenue series converges, by summation by parts
    (`exercise_1_9_iii`); the first-order conditions are stated as the derivatives of the revenue
    terms that involve `pₜ` (`exercise_1_9_ii`, `exercise_1_9_ii_first`), and the book's uniqueness
    argument is proved for nonincreasing nonnegative solutions (`exercise_1_9_ii_unique`). Dates
    are indexed from 0.

13. **Review Exercise 4 (i), pp. 461-462.** Proved without concavity (the general case, which
    contains the concave one), with positive sales at the monopoly price for the larger `d`; the
    derivative hypotheses are global (`review_exercise_4_i`, instance `D(p, d) = d − p`).

14. **Commodity taxation, p. 68.** Proved: if the monopolist's optimal producer price under the
    tax yields the competitive consumer price, then `t = D(pᶜ)/D'(pᶜ) < 0` (`claim_1_1_1_3_b`).
    That this tax actually induces `pᶜ` needs the second-order condition, which Tirole sets aside
    (footnote 9); an instance is `claim_1_1_1_3_b_instance`. With the second-order condition taken
    as concavity of the taxed profit `x ↦ xD(x + t) − C(D(x + t))` on `(0, ∞)`, the converse holds:
    `t = D(pᶜ)/D'(pᶜ)` makes `pᶜ − t > 0` optimal (`claim_1_1_1_3_b_suff`), so the tax induces `pᶜ`
    iff `t = D(pᶜ)/D'(pᶜ)` (`claim_1_1_1_3_b_iff`); with strict concavity every optimal producer
    price gives exactly `pᶜ` (`claim_1_1_1_3_b_unique`). Instance:
    `claim_1_1_1_3_b_suff_instance` (`D(p) = 1 − p`, `C(q) = q/2`, strictly concave).

15. **Exercise 1.7 (i), p. 72, and the Answers, p. 89: the derivation from optimality.** Tirole
    refers to Pontryagin's theory. Proved instead by a direct first-variation argument: for a
    continuous output path with `0 ≤ q ≤ Q` (bounded output: a departure, the admissible class),
    a positive nonincreasing continuous unit cost (the book's `c > 0`, `c' < 0` imply it), and a
    revenue `R` differentiable on `ℝ` with continuous `R'`, the derivative of `ε ↦ J(q + εh)` at
    `0` is `∫₀^∞ h(t)[e^{−rt}R'(q(t)) − e^{−rt}A(t)] dt` for every continuous compactly supported
    `h` (`learning_gateaux`); the future-cost effect of `h` is computed exactly by integrating by
    parts twice through a primitive of `c` (`learning_cost_ibp`, `learning_tail_ibp`). If no
    small smooth compactly supported variation on `(0, ∞)` improves `q`, then `R'(q(t)) = A(t)`
    for all `t > 0` (`exercise_1_7_i_necessity`), and the Answers' printed form follows
    (`exercise_1_7_i_derivation`). Optimality is used only against small variations, which is
    weaker than global optimality; the book's `lim c > 0` is not needed. All hypotheses,
    optimality included, hold in `exercise_1_7_i_necessity_instance` (constant `c`, which the
    general theorem allows; `exercise_1_7_i_derivation` keeps the book's `c' < 0`).

16. **Answers to Exercise 1.9, p. 90: "the no-haggling result … holds for any distribution of
    valuations".** Proved in the book's formulation of the commitment problem (cut-offs from
    `(bₜ₊₁ − pₜ) = δ(bₜ₊₁ − pₜ₊₁)`, as in Exercise 1.9 (ii)) for any bounded demand `D` (`D(b)` the
    mass of valuations above `b`, `D(V) = 0` at the top) that has a static monopoly price `pᵐ`:
    every bounded price path with convergent revenue earns at most `pᵐD(pᵐ)`, which the constant
    path earns (`exercise_1_9_no_haggling`, by summation by parts `commitPartialD_eq`). The
    existence of a static monopoly price is a hypothesis (it holds, e.g., for continuous `D` with
    bounded support); instance `exercise_1_9_no_haggling_instance`. The mechanism-design proof
    Tirole mentions is not given in the book and is not formalised.

17. **Appendix, p. 92, no-gap case: "The end of the 'proof' … is then routine. The profit can go
    to zero only if prices tend to zero."** The appendix's assumptions do not imply that the first
    price tends to 0. Counterexample (`coaseEq_nogap_slow`): for `K ≥ 2`, `δ = K/(K + 1)`, half the
    buyers uniform on `[0, 1]` and half with valuation 2 (so `F(0) = 0`, `F(b) > 0` for `b > 0`),
    a strictly increasing buyers' rule with `β(p) > p` for `p > 0`, and prices
    `max(0, (K − 1 − t)/K)` satisfy every condition of `IsCoaseEquilibrium` (seller optimality
    against all prices, the indifference (A4), `V` nondecreasing), yet `p₀ = 1 − 1/K ≥ 1/2`; since
    `exp(−rΔ) = K/(K + 1)` for `Δ = log((K + 1)/K)/r → 0`, the first price does not tend to 0
    (`claim_1_app_nogap_counterexample`). The low buyers refuse every positive price, which no
    buyer would do if buyers best-responded after every price (a buyer with `v > q/(1 − δ)` buys
    at `q`): the missing ingredient is buyers' optimality off the equilibrium path, used by
    Gul, Sonnenschein and Wilson (footnote 48); their no-gap theorem stays **OPEN**. What the
    appendix's assumptions do give: profits from real time `ε` vanish (`claim_1_app_b`), and along
    each equilibrium prices and cut-offs tend to 0 as `t → ∞` (`claim_1_app_prices_vanish`).

18. **p. 84 and footnote 38: "in the absence of buyer anonymity the monopolist does even worse when
    leasing than when selling: `Πˡ < Πˢ`".** In the simplest setting, §1.5.2.1's two-period model
    (per-period valuations uniform on `[0, 1]`), the inequality is not strict: the monopolist
    rents to past lessees at `max(v, 1/2)` and to newcomers at `v/2` (`naLease_lessee_opt`,
    `naLease_newcomer_opt`), the first-period rent `v(1 − δ/2)` makes exactly the consumers above
    `v` lease (`naLease_cutoff`), and the profit equals the selling profit for `v ≥ 1/2`
    (`naLeaseProfit_eq_sell`), so the best non-anonymous leasing profit is exactly `Πˢ`
    (`footnote_1_38`, for `0 < δ ≤ 1`). The strict inequality is Hart and Tirole's (1987) result
    for longer horizons (the ratchet effect), cited and **OPEN**, as is footnote 39's
    renegotiation result.
