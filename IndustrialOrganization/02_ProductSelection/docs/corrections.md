# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names. Page references are to
the printed book (Tirole, *The Theory of Industrial Organization*, MIT Press, 1988).

1. **Spence's proposition, §2.2.1, p. 101.** Tirole says that at a given output the monopolist
   "undersupplies quality relative to the optimum" when the average marginal valuation of quality
   exceeds the marginal consumer's, and conversely, comparing first-order conditions. A
   first-order comparison alone does not locate the planner's optimum. Proved: if the planner's
   welfare is concave in quality at that output, every planner's quality is strictly above
   (respectively below) the monopolist's (`claim_2_2_1_a`, `claim_2_2_1_b`), with a concrete
   instance (`claim_2_2_1_a_instance`).

2. **CES utility, §2.1.4, p. 99: "for `U` to be quasi-concave, `ρ` must be `≤ 1`".** Made precise:
   with at least two differentiated goods, `ρ > 1` and `U` strictly increasing in the CES index,
   `U(q₀, (Σ qᵢ^ρ)^{1/ρ})` is not quasi-concave on the nonnegative orthant (`claim_2_1_4_a`). The
   converse (quasi-concavity for `ρ ≤ 1`) is not claimed by the book and is not proved.

3. **"`W > Πᵐ`", §2.2.2.1, p. 104.** With a nonincreasing inverse demand the inequality holds
   weakly; it is strict when the inverse demand is strictly decreasing on `[0, qᵐ]` and `qᵐ > 0`
   (`claim_2_2_2_1_a`). The consequences (`claim_2_2_2_1_b`, `claim_2_2_2_1_c`) need only the
   weak form.

4. **Exercise 2.3, p. 105: "`s̄` sufficiently large".** Taken as `s̄ ≥ 2t`, under which one site
   covers the market at the monopoly price `s̄ − t` and two sites at `s̄ − t/2`
   (`exercise_2_3_monopoly`, `exercise_2_3_planner`).

5. **Exercise 2.4, p. 108.** The printed condition `αp < c₁ − (1 − α)c₀` is read at a price
   `c₁ < p < θ` (at `p ≤ c₁` the high quality is never chosen). The continuation equilibrium at
   that price is shown to be unique, with `γ = α(p − c₁)/((1 − α)(c₁ − c₀))` and `β = p/θ`
   (`exercise_2_4`); the Answers' "`γ` grows with `α`" is `exercise_2_4_mono`.

6. **Exercise 2.5 (i), p. 110.** The continuum economy (volume `N[1 − G(θ₀)]`) is formalised as a
   finite economy of `n` sellers and `n` buyers: every efficient assignment trades exactly with
   the buyers with `θ > θ₀` (when no buyer has `θ = θ₀` and all qualities are positive), and
   higher-`θ` buyers get weakly higher qualities (`exercise_2_5_i_volume`,
   `exercise_2_5_i_count`, `exercise_2_5_i_mix`).

7. **Answers to Exercise 2.5 (iv), p. 127.** The Answers conclude
   `θsᵃ(p₂) − p₂ > θsᵃ(p₁) − p₁` "for all `θ`". This is false for consumers who do not trade, e.g.
   `θ = 0` in the two-equilibrium example (`exercise_2_5_iv_counterexample`). What is true: every
   buyer who trades at the lower-price equilibrium is strictly better off at the higher one
   (`exercise_2_5_iv`), and multiple equilibria do occur (`exercise_2_5_iv_multiple`).

8. **Reaching new customers, §2.6.1.1, p. 117.** The strict domination of `p₂ ≤ xp̃₁` needs
   `x < 1`, `F(p̃₁) < 1` and `p̃₂ > c̃`; these are added as hypotheses (`claim_2_6_1_1_e`).

9. **Exercise 2.6, p. 118: "first- and second-period prices decrease with `δ`".** Monopoly prices
   need not be unique, so the result is proved as: for `δ < δ'` every optimal price at `δ'` is at
   most every optimal price at `δ` (`exercise_2_6`), via the reduction to the unit cost
   `c(δ) = (c̃ + δc)/(1 + δ)`, strictly decreasing (`exercise_2_6_reduction`,
   `gwCost_strictAnti`); `gwExpInstance` gives an instance with a unique price.

10. **Footnote 42, p. 119.** The Bayes'-rule argument is formalised for equilibria whose prices
    form a finite set charged with positive probabilities (`footnote_2_42`).

11. **Profitable low quality, §2.6.1.2, p. 120.** The printed "`p₁ = θ₀s₀`" uses `θ₀` in a model
    with a single taste `θ`; it reads `θs₀`. The claim that the price is uninformative is proved
    in reduced form: when the continuation value does not depend on the first-period price, each
    type charges the highest equilibrium price (`claim_2_6_1_2_f`).

12. **Exercise 2.7 (i), p. 121.** At the boundary values `q₁ = 1/3` and `q₁ = 1/2` (under `S₁`)
    and `q₁ = 1/3` (under `S₂`) the monopolist is indifferent between the two pricing options, so
    the strict comparisons are proved on the open ranges and the weak ones on the closed ranges
    (`exercise_2_7_i_S1`, `exercise_2_7_i_S2`).

13. **The quality premium, §2.6.2.1, p. 122.** With consumers' expectations `s_t = R_t`
    independent of the price, a prescribed premium price `p₁ < θ` is not an equilibrium: charging
    `θ` earns `θ − p₁` more (`claim_2_6_2_1_e`). The equilibrium and its necessary conditions are
    therefore proved at the premium price `p₁ = θ` (`claim_2_6_2_1_a`, `claim_2_6_2_1_c`,
    `claim_2_6_2_1_d`).

14. **Finite horizon, §2.6.2.1, p. 123.** The backward-induction claim is proved for Markov
    equilibria (consumers' expectations and the monopolist's choices depending on the number of
    periods left and the current reputation) with rational expectations (`claim_2_6_2_1_h`).

15. **Footnote 54, p. 125.** The borderline cases `c₁ − c₀ = δ(θ − c₀)` and
    `c₁ − c₀ = δ(θx₁ − c₀)`, ignored by the book, are excluded by strict hypotheses in
    `claim_2_6_2_2_a`-`claim_2_6_2_2_c`; `claim_2_6_2_2_d` states the unified formula off the
    borderline.

16. **Exercise 2.9, p. 126.** For `K ≤ 1` the revealing behaviour is proved for every equilibrium
    (`exercise_2_9_reveal`). For `K > 1` the Answers' backward-induction profile is proved to be
    an equilibrium (`exercise_2_9_pool`); uniqueness is not claimed by the book and not proved.

17. **Review Exercise 8, p. 462.** Modelling choices: consumers' expected period-2 quality of a
    firm is its posterior (period-2 prices are not used as signals); consumers who see an
    off-path period-1 price or a low quality expect low quality; in the duopoly, ties in
    quality-adjusted price go to the firm with the better reputation and are split when the
    reputations are equal. (i) is proved as optimality of the path for both types against every
    price-quality deviation (`review_exercise_8_i`) and needs `c ≤ v`, implicit in the welfare
    formula. In (ii) the impossibility is proved for a firm with positive period-1 sales
    (`review_exercise_8_ii`); the symmetric equilibrium is analysed for the quality decision at
    equal period-1 prices with the period-2 equilibria of `review_exercise_8_ii_bertrand` and
    `review_exercise_8_ii_separated` (`review_exercise_8_ii_low`); the period-1 price is not
    determined (the welfare does not depend on it, `review_exercise_8_ii_welfare`).

18. **Review Exercise 9 (i), p. 463: "are the goods differentiated?".** Made precise: a firm
    raising its price slightly above its rival's keeps positive demand (no Bertrand-like loss of
    the market), and the goods are substitutes for `d > 0`, complements for `d < 0`
    (`review_exercise_9_i`).
