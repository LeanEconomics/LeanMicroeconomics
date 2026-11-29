# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names (relative to
`TIO.InformationStrategicBehavior`). Page references are to the printed book (Tirole, *The
Theory of Industrial Organization*, MIT Press, 1988). Items marked "misprint", "book wrong" or
"false as printed" are errors in the printed text; the others are departures that make an
informal claim precise or state hypotheses explicitly.

## Chapter introduction and §9.1: static competition under asymmetric information, Exercise 9.1

1. **Demand linear everywhere (§9.1.1, p. 362).** Tirole: demand is linear "over the relevant
   range". The Lean model takes `Dᵢ = a − b pᵢ + d pⱼ` on all of `ℝ²` (prices unconstrained, demand
   may be negative), so equilibria and best responses are global over `ℝ`. Theorems: `saiProfit`,
   `eq_9_1`, `eq_9_4`, and all of §9.1.

2. **Weaker parameter condition for (9.1)-(9.4) (pp. 362-363).** Tirole assumes `0 < d < b`.
   `eq_9_1`-`eq_9_4`, `claim_9_1_c` need only `b > 0` and `d² < 4b²` (generalisation); the
   comparative statics `claim_9_1_d`, `figure_9_1`, `claim_9_1_e` add `d > 0`.

3. **Information exchange made precise (§9.1.1.1 and fn 6, p. 363).** Tirole argues informally
   that firm 1 reveals. Proved: a finite-type verifiable-disclosure theorem (`footnote_9_6`,
   `footnote_9_6_card`, `footnote_9_6_exists`): if each type's payoff is strictly increasing in the
   receiver's posterior mean, in every equilibrium every type except possibly the lowest reveals.
   Applied to the two-type model (`claim_9_1_e`) under the explicit positive-margin hypothesis
   `a + d p₂*(c₁ᴸ) − b c₁ᴴ > 0` (needed for firm 1's profit to rise with `p₂`; concrete example
   `sai_margin_instances`). Firm 2's response is the continuation Bayesian equilibrium price
   `p₂*(m)` of (9.4) at its posterior expected cost `m`.

4. **Exercise 9.1 distributional setting (pp. 363-364).** Tirole: costs drawn independently from a
   common distribution. Lean (`Ex91Costs`): independent square-integrable random variables with
   common mean `cᵉ` and common variance `σ²` (identical distribution is not needed). The Bayesian
   equilibrium requires best responses at every cost (not only almost every); uniqueness
   (`exercise_9_1_i_unique`) is proved among pricing rules whose prices are integrable. Tirole's
   iterated expectation `E_{c₁}E_{c₂}` is the joint expectation (equal under independence).

5. **Exercise 9.1 (iii) strictness.** "Firms do not agree to share" holds strictly only when
   `σ² > 0`; with `σ² = 0` the two ex-ante profits coincide. `exercise_9_1_iii`.

6. **Auction tie rule (§9.1.1.2, p. 364).** Tirole states no tie rule; `fpaPayoff` splits ties
   equally (Chapter 5's Bertrand convention), and the demand curve is the unit demand `D ≡ 1`.
   `claim_9_1_f`.

7. **§9.1.2 informal claims, precise versions (p. 364).** Tirole "considers informally":
   - complements (`claim_9_1_g`): for `d < 0`, `d² < 4b²`, `p₂*` decreases in `c₁ᵉ` and, under the
     positive-margin hypothesis, every type's profit strictly increases in firm 2's posterior
     expected cost;
   - demand information (`claim_9_1_h`): modelled by intercepts `a₁`, `a₂` known to firm 2 as
     perceived values; firm 2's equilibrium price increases in firm 1's (perceived) intercept,
     and firm 1's best-response profit increases in `p₂` at a positive margin;
   - footnote 12 (`footnote_9_12_b`, `footnote_9_12_d`): read as comparative statics of (9.4) in
     `b` and `d`, proved for `a > 0`, `c₂ ≥ 0`, `c₁ᵉ ≥ 0`, `0 < d < b`;
   - quantity competition (`claim_9_1_i`): a linear Bayesian Cournot model with inverse demand
     `A − q₁ − q₂` (not in the text); `q₂* = (A − 2c₂ + c₁ᵉ)/3` rises with `c₁ᵉ` and firm 1's
     profit falls in `q₂`, so firm 1 wants to appear low-cost.

## §9.2-§9.3: dynamics, accommodation and tacit collusion

8. **Riordan-type model: intercept on all of ℝ (§9.3, p. 366).** Tirole lets `a` be "distributed
   along the real line (for simplicity)". The Lean model (`RjIntercept`) takes any probability law
   on `ℝ` with finite second moment (instance: normal, `rjIntercept_gaussian`); demand
   `a − pᵢ + pⱼ` may be negative and prices are unconstrained, so all best responses are global
   over `ℝ`. Theorems: `claim_9_3_c` to `claim_9_3_j`.

9. **Equilibrium concept made explicit (§9.3, p. 367).** Tirole derives (9.6)-(9.7) informally.
   Lean defines the symmetric equilibrium `IsRjSymEqm` (no profitable first-period deviation given
   `j`'s point belief `ã(pᵢᴬ)`; `i` best-responds in period B; `j` charges its
   complete-information Bertrand price for intercept `ã`; on path both charge `a`) and proves that
   for `δ < 4` it holds iff `α = aᵉ(1 + δ)` (`rj_symmetric_eqm_iff`, `eq_9_7_eqm`), with any
   integrable second-period plan of `i` no better (`rj_plan_le`).

10. **Discount factor and footnote 22 (p. 367).** Tirole's `δ` is an (undefined) discount factor.
   Lean allows any real `δ < 4`, the exact condition for the global second-order condition
   (`footnote_9_22`); for `δ > 4` there is no symmetric equilibrium (`footnote_9_22_counter`); the
   compact-support caveat is listed as verbal.

11. **Footnote 17 inference made precise (p. 366).** "A low `pᵢᴬ` signals that `λ` is likely to be
   high" is proved in its cost-to-parameter part for the exponential-gamma family of footnote 18:
   strict MLRP (`footnote_9_17_mlrp`) and the posterior `Gamma(r + 1, Δ + c)` with mean
   `(r + 1)/(Δ + c)` decreasing in `c` (`footnote_9_17_posterior`). The price-to-cost step needs
   Ortega-Reichert's equilibrium bidding function (OPEN, cited).

12. **Gamma facts for all `r > 0` (fn 18, p. 366).** Tirole states `r ≥ 2`; the normalisation
   (`footnote_9_18_gamma`), the posterior and its mean hold for every `r > 0` (generalisation).

13. **Footnote 23 in a Cournot analogue (p. 367).** Riordan's quantity model is not stated in the
   text; `footnote_9_23` proves the negative conjectural variation `dqⱼᴮ/dqᵢᴬ = −1/3` in the linear
   analogue (zero cost, inverse demand `a − qᵢ − qⱼ`, §9.1's `cqProfit`). The Mailath half is
   verbal.

14. **Signal-extraction problem (§9.2, p. 365).** The verbal claim is pinned down as observational
   equivalence in the linear demand of §9.3 (`claim_9_2_a`).

## §9.4.1: the Milgrom-Roberts model of limit pricing

15. **Separating prices above `p_m^H` (§9.4.1, p. 369; §9.4.1.1, p. 370).** Tirole says that "under
   reasonable conditions" (9.9) and (9.10) define the interval `[p̿₁, p̄₁]`. What is true under his
   stated assumptions (strict concavity, single crossing, (9.8), (9.11), `M^L − D^L > M^H − D^H`):
   the prices `p₁ ≤ p_m^L` satisfying (9.9)-(9.10) are exactly `[p̿₁, p̄₁]` (`claim_9_4_e`), but
   (9.9)-(9.10) may also hold at prices above `p_m^H`, each supporting a separating PBE.
   Counterexample: linear demand `1 − p`, costs `0` and `1/5`, `δ = 1`, `D_1^L = 0`,
   `D_1^H = 3/25`: `[p̿₁, p̄₁] = [0, 2/5]`, yet `9/10 > p_m^H = 3/5` satisfies (9.9)-(9.10) and is
   a separating PBE price (`lp_sep_above_counter`). With `D_1^L = 3/16` the set is exactly
   `[1/4, 2/5]` (`lpEx_sepSet`). The refinement still selects `p̄₁` uniquely (`claim_9_4_m`
   covers all separating PBE, including those above `p_m^H`).

16. **Existence of `p̿₁` (§9.4.1.1, p. 370).** Strict concavity alone does not make the low type's
   loss reach `δ(M^L − D^L)`; the Lean statement assumes a price `p₀ ≤ p_m^L` where it does
   (`LPModel.Interval.low`), plus continuity of `M_1^t` (`LPModel.Hyp.cont`). Theorems
   `claim_9_4_e`, `figure_9_2`.

17. **(9.12) and the equality case (§9.4.1.3, p. 371).** Tirole excludes the case
   `x D₂ᴸ + (1 − x)D₂ᴴ = 0`. Proved: every pooling PBE deters entry and therefore has
   `x D₂ᴸ + (1 − x)D₂ᴴ ≤ 0` (`eq_9_12`); strict violation rules out pooling (`claim_9_4_q`); the
   sufficiency result `claim_9_4_t` holds under the weak inequality (entrant indifferent stays
   out).

18. **Reasonable beliefs made precise (§9.4.1.2, pp. 370-371).** "Reasonable" is formalised as
   MWG's reasonable beliefs relative to strict domination (13.AA.1) (`ReasonableBeliefs` with
   `typesUndominated`), and the high type's domination of prices below `p̄₁` is MWG's
   `DominatedFor` (`claim_9_4_l`, `lp_dominatedFor_iff`). Uniqueness `claim_9_4_m`, existence
   `claim_9_4_m_exists`.

19. **Envelope computation (pp. 369-370).** Proved at differentiable optimisers satisfying the
   first-order conditions, with `D₁` Fréchet differentiable (`claim_9_4_h`); the sign result
   takes the third term `≥ 0` and monopoly demand `≥` duopoly demand, one strict, on
   `[c^L, c^H]` (`claim_9_4_i`).

20. **Welfare (Conclusions 3 and 3', p. 371).** "First-period welfare is generally increased" is
   proved for `W(p) = CS(p) + (p − c)Dᵐ(p)` with `CS' = −Dᵐ`, `Dᵐ' < 0`, when the lower price
   is at least marginal cost (`claim_9_4_p`, `claim_9_4_u_welfare`, `lp_welfare_strictAntiOn`).

21. **Footnote 26 / Ch 1 (p. 368).** `p_m^L < p_m^H` is proved from `(p − c)Dᵐ(p)` with strictly
   decreasing demand differentiable with negative slope at `p_m^L` (`footnote_9_26`); the
   model bundle takes it as the field `LPModel.Hyp.pm_lt`.

22. **Footnote 31 (p. 370).** The `x = 1` case is formalised as the entrant knowing the cost is
   low: it never enters and `p_m^L` is the low type's unique optimal price (`footnote_9_31`).

23. **Footnote 32 (p. 371), made precise.** "Restrictions on beliefs can eliminate some (or,
   possibly, all) equilibria", with the Cho-Kreps criterion as MWG's intuitive criterion
   (13.AA.4) (`SignalingGame.ViolatesIC`) on the signalling game `lpGame`: a pooling PBE
   violates it iff its pooling price exceeds `p_m^L` (`footnote_9_32`). So pooling at or below
   `p_m^L` (in particular Tirole's pooling at `p_m^L`, Conclusions 1'-3') always survives: the
   low type already earns its maximal payoff there. "Some": in `lpEx` with `x = 3/4` pooling at
   `p_m^L = 1/2` survives while pooling at `p_m^H = 3/5` is eliminated (`footnote_9_32_some`).
   "Possibly all": exactly when no pooling price is `≤ p_m^L`, e.g. when (9.11) fails strictly
   (`footnote_9_32_all`; instance `lpEx2`, `D_1^H = 31/200`, with a pooling PBE at `3/5`:
   `footnote_9_32_all_instance`).

## §9.4.2, §9.5 and §9.6: discussion of limit pricing, predation for merger, multimarket reputation

24. **Footnote 37's uniqueness needs a nondegenerate prior (p. 373).** The book says that for a
   positive-probability event (`αᴸ + αᴴ > 0`) the posterior `x'` is uniquely defined. This holds
   for `0 < x < 1` (`footnote_9_37`). With `x = 0`, `αᴸ = 1`, `αᴴ = 0`, `αᴸ + αᴴ > 0` but the
   event has probability `0` and every `x'` solves Bayes' rule (`footnote_9_37_degenerate`).

25. **Existence of `p₁*` in (9.15) (p. 375).** The book defines `p₁* < p_m^L` by (9.15) without
   stating that it exists. Proved under two added hypotheses: the analogue of (9.11),
   `M^H − M^H(p_m^L) < δ(D₂ᴴ − D₂ᴸ)`, and a price `p₀ ≤ p_m^L` at which the high type's loss
   reaches `δ(D₂ᴴ − D₂ᴸ)`; then `p₁*` exists, is unique below `p_m^L`, and `p₁* < p_m^L`
   (`eq_9_15`; instance `mgEx_eqm`).

26. **The entrant's acceptance rule in §9.5 (p. 375).** Tirole describes acceptance as depending
   on `p₁` only ("after observing `p_m^H` the entrant accepts iff the merger price exceeds
   `D₂ᴴ`"). In the PBE of the three-stage game (`MergerModel.IsMPBE`) the offer itself is an
   information set; the book's rule is formalised as passive beliefs at the offer stage
   (`MergerModel.Passive`), assumed in the necessity results `claim_9_5_c_nec`,
   `claim_9_5_g_every`. "Exceeds" is read weakly: the entrant accepts at indifference
   (`MergerModel.mgAcc`); in a PBE the incumbent's value is the same either way
   (`MergerModel.IsMPBE.cont_eq`).

27. **"(9.15) says the high type has no incentive to masquerade": present value (p. 375).** The
   text says masquerading "saves `D₂ᴴ − D₂ᴸ` on the merger price"; the saving in the comparison
   is its present value `δ(D₂ᴴ − D₂ᴸ)`, as in (9.15) (`claim_9_5_c`, `claim_9_5_d`).

28. **Informal claims made precise (departures).** Harrington's variant (p. 372): the game with
   reflected price `hrModel` satisfies the limit-pricing assumptions, and every reasonable
   separating PBE has the high type pricing above `p_m^H` (`claim_9_4_v`,
   `claim_9_4_v_instance`). The ex ante effect of predation (p. 372, fn 34): an abstract
   statement with the entrant's period-1 profit increasing in the incumbent's price
   (`claim_9_4_x`). "Predatory prices above or below marginal cost" (p. 373): two instances of
   `LPModel` (`claim_9_4_y`; that below-cost instance has a negative price `−1/10` with linear
   demand `1 − p`). Below-cost separating prices need `δ > 1` or `D_1^L < 0`: by (9.10) the low
   type's first-period profit is at least `(1 − δ)M^L + δD^L ≥ 0` when `δ ≤ 1`, `D_1^L ≥ 0`
   (`claim_9_4_y_bound`). With `δ = 4` (a long post-entry period), costs `1/5`, `2/5`,
   `D_1^L = 1/25`, `D_1^H = 0`, the reasonable separating price is `p̄₁ = 1/10`: nonnegative,
   demand `9/10 > 0`, below `c^L = 1/5` (`claim_9_4_y_below`). "There exist pooling equilibria" in §9.5: a sufficient condition
   (`claim_9_5_e`). Welfare in §9.5: first-period welfare `CS + (p − cᴸ)Dᵐ` as in `claim_9_4_p`
   (`claim_9_5_f`). "Firms always merge": in the constructed equilibria after every price
   (`claim_9_5_g`), and in every passive PBE when the merger preference is strict
   (`claim_9_5_g_every`; with Tirole's weak inequalities the incumbent may be indifferent).

29. **§9.6 equilibrium concept.** `TwoMarket.IsTMPBE` uses behaviour strategies (the equilibrium
   may require the weak incumbent and the second entrant to mix, `claim_9_6_a_exists`); the
   strong type is committed to preying (as in the book); the second entrant's beliefs after
   market-1 entry follow Bayes' rule conditional on entry (the entrant's own move carries no
   information about the incumbent's type), so the claim holds also when entry into market 1
   has probability `0`. The book's claim is proved as: if `mon − duo > f`, every PBE has the
   weak incumbent preying with positive probability (`TwoMarket.claim_9_6_a`).

## §9.7-§9.8: the long-purse story

30. **Telser's argument is informal (p. 377).** The book argues that a financially constrained firm that will be preyed upon quits as early as possible (or does not enter), without a model. Formalised (departure) with the predator's preying strategy taken as given: staying `s` periods at a loss `ℓ > 0` per period (discount `δ > 0`) is strictly worse than exiting at once unless `s = 0`, and with an entry cost `e ≥ 0` not entering is weakly better, strictly unless `e = 0` and `s = 0` (`claim_9_7_a`). Benoit's equilibrium analysis (fn 50) is OPEN.

31. **`dW/dE > 0` needs `Bf > 0` (p. 378).** At the zero-profit rate, `dW/dE = Bf(x)[(1 + r(D)) + D r'(D)]` with `D = K − E`, `x = D(1 + r(D))`; it is `≥ 0`, and `> 0` iff `Bf(x) > 0` (`claim_9_7_d`). With `B = 0` (uniform profit on `[0, 1]`, `r₀ = 0`, `K = 1/4`, `E = 0`) the derivative is `0` (`claim_9_7_d_counterexample`). Strict instance: `claim_9_7_d_instance`. Positivity of `(1 + r) + D r'` follows from footnote 51's assumption `1 − F − Bf > 0` and `1 + r₀ > 0` (`footnote_9_51_implicit`, `repay_deriv_pos`), not from `dr/dD > 0` alone (which needs `1 + r > 0` in addition).

32. **Domain of (9.16)-(9.18) (p. 378).** The formulas presuppose `D(1 + r) ∈ [Π̲, Π̄]`; the expectation interpretations (`claim_9_7_b`, `eq_9_16`), the comparison `r(D) > r₀` and the assumption bundle `ZeroProfitRate` state this explicitly. The identity `U + V = EΠ̃ − BF(D(1 + r))` and (9.18) hold for all `D, r` (`DebtModel.U_add_V`, `DebtModel.eq_9_18`). `F` is modelled as a differentiable function on `ℝ` whose values outside `[Π̲, Π̄]` never enter.

33. **Footnote 51, `r(D) > r₀` (p. 378).** Strictness needs a bankruptcy cost or loss: proved for `B > 0`, `D > 0` and `F(D(1 + r)) > 0` (`footnote_9_51_rate`); with `B ≥ 0` only `r ≥ r₀` (`footnote_9_51_rate_le`).

34. **Footnote 51, "negative if `B` is small" and "close to `Π̄`" (pp. 378-379).** Made precise: at a zero-profit point `∂[V − (1 + r₀)D]/∂D = −[xBf(x) + ∫_{Π̲}^{x} (Π̃ − B) f]/D` (`footnote_9_51_derivD_zero_profit`), negative at `B = 0` when `Π̲ > 0` and `F(x) > 0` (`footnote_9_51_derivD_neg`); `∂V/∂r < 0` when `f(x) ≥ m > 0`, `f ≤ M̄` on `[x, Π̄]` and `M̄(Π̄ − x) < Bm` (`footnote_9_51_decreasing`).

35. **Uniqueness in (9.17) (p. 378).** With bankruptcy costs the zero-profit equation can have two roots (e.g. uniform profit: `(1 − B)x − x²/2 = (1 + r₀)D` is quadratic in `x`); uniqueness is assumed in footnote 51's relevant range `1 − F − Bf > 0` (`ZeroProfitRate.unique`), where it holds in the uniform instance (`uniformRate`).

36. **Predation threshold (p. 379).** "Predation is successful if it drives `E` down enough so that `W = 0`" is formalised as: `W` is monotone in `E` on the admissible range and the region `W < 0` (firm 2 does not continue) is a lower set (`claim_9_7_f`); "worthwhile if the first-period loss is offset by the second-period gain" as `π₁ᵃ + δπᵈ ≤ π₁ᵖ + δπᵐ ⇔ π₁ᵃ − π₁ᵖ ≤ δ(πᵐ − πᵈ)` (`claim_9_7_f_worthwhile`); the book gives no model of the duopoly competition.

37. **Footnote 53 (p. 379).** "The second-period project is no longer profitable (given the bank's zero-profit condition)" is read as: at the zero-profit terms the joint surplus of firm 2 and the bank from going through equals `W(E)`, so `W(E) < 0` makes not investing a joint improvement (`footnote_9_53`).

## §9.9: Darwinian selection in an industry, Exercises 9.2-9.3

38. **§9.9, p. 381, expected payoff (representation).** The book writes firm 1's expected
   profit as an integral over the rival's cost with density `g₂`. The formalisation writes it
   through the survival function `S(t) = Prob[T₂ ≥ t]` of the rival's stopping time (Fubini /
   integration by parts), which also covers atoms (types `f₂ > Πᵐ` leave at date 0) and the
   mass that never leaves (`f₂ < Πᵈ`). Checked against the printed integrand for a rival who
   leaves at a known date: `selPayoff_dirac_win`, `selPayoff_dirac_lose`. Departure of form.

39. **§9.9, p. 381, footnote 62 (`T_i(f_i) ≤ T_i(f_i')` for `f_i > f_i'`).** Adding the two
   incentive constraints only gives `B(T(f)) ≤ B(T(f'))` for the expected discounted time in the
   industry `B` (`footnote_9_62`). Concluding `T(f) ≤ T(f')` needs `B` strictly increasing,
   i.e. the rival is never surely gone (`S(t) > 0`), which holds in Tirole's model because the
   rival's types `f_j < Πᵈ` never leave (`claim_9_9_b`) and `G_j(Πᵈ) > 0`: `claim_9_9_e`.
   Without it the claim is false: `footnote_9_62_counterexample` (rival leaving at date 0 for
   sure; `T(f) = 2 > T(f') = 1` are best responses with `f' < f`).

40. **§9.9, p. 381, claim_9_9_b.** "A firm with `f < Πᵈ` will always stay": never leaving is
   weakly better than any `T`, strictly better whenever the rival may still be in at `T`
   (`S(T) > 0`); if the rival has surely left before `T` the two are equivalent.
   `claim_9_9_b`.

41. **§9.9, p. 382, (9.19).** The heuristic derivation is formalised as a necessary first-order
   condition (`eq_9_19`, `eq_9_19_foc`: local optimality of the exit date at `t > 0` with
   `G_j(F_j(t)) > 0`), and conversely as a sufficient condition: any solution of (9.19) with
   `F_i` nonincreasing and below `Πᵐ` makes `F_i⁻¹` globally optimal over `[0, +∞]`
   (`eq_9_19_best_response`). An explicit solution and full verification is
   `eq_9_19_instance` (cost distribution with `G(Πᵈ) = 0`).

42. **§9.9, p. 382, boundary conditions.** `F_i(0) = Πᵐ` is proved in the form "every type
   `f < Πᵐ` strictly prefers some positive date to leaving at once when the rival gives up at
   date 0 with positive probability" (`claim_9_9_i`); `lim F_i = Πᵈ` is left as the book's
   heuristic (verbal).

43. **§9.9, p. 383, comparative statics ("it can be shown", fn 66).** Proved in exit-time form:
   with `T'(f) = −h(f)(Πᵐ − f)/(r(f − Πᵈ))` (equivalent to the symmetric (9.19),
   `eq_9_19_exit_time`) and `T(Πᵐ) = 0`, a pointwise higher hazard `h = g/G` gives a larger
   `T(f)` on `(Πᵈ, Πᵐ]` (`claim_9_9_m`). The existence of the two equilibria compared is not
   proved (claim_9_9_l OPEN).

44. **§9.9, p. 383, footnote 65.** "Increasing" is proved as nondecreasing ⇒ nondecreasing, for
   bounded duopoly profit paths (so that `AΠᵈ` is defined): `footnote_9_65`.

45. **§9.9, p. 383, Fudenberg-Kreps.** Only the cancellation of the factor `N − k` in the
   incumbent's indifference condition is proved (`claim_9_9_q`); the equilibrium claim is cited.

46. **Exercise 9.2(ii), p. 384.** The book says the equilibria are indexed by `K ∈ [0, +∞)`; at
   `K = 0`, `V₂(t) = (2/K)√t` is undefined and the system fails: the range is `K ∈ (0, +∞)`.
   `exercise_9_2_ii_eqm` (equilibrium for every `K > 0`, with global optimality), counterexample
   `exercise_9_2_ii_K_zero`.
   The question "how does this differ from the section?" (and Answer 9.2(ii)) is made precise in
   `WarOfAttritionDifference`: both games reduce to `L₁' = α(L₂)`, `L₂' = β(L₁)` for the
   integrated exit hazards, which has a conserved quantity. A finite endpoint (in §9.9,
   `L_j(∞) = −log G_j(Πᵈ)`, finite iff `G_j(Πᵈ) > 0`) pins it (`woa_orbit_pinned`); in Riley's
   case the hazards diverge and the conserved quantity `log(2/K²)` indexes the continuum
   (`exercise_9_2_ii_difference`). The section's model with `G_i(Πᵈ) = 0` also has a continuum
   for fixed distributions (`exercise_9_2_ii_section_continuum`). Departure: the book's
   uniqueness for `G_i(Πᵈ) > 0` (Fudenberg-Tirole) is not proved (claim_9_9_l stays OPEN); only
   the pinning of the free constant by the boundary condition is.

47. **Exercise 9.3(ii), p. 384.** "One of the weak types exits with positive probability at
    date 0" holds only when the initial beliefs are off the curve, `q₀ ≠ p₀^{b/a}` (the Answer
    assumes this); on the curve no atom is needed. `exercise_9_3_ii_atom`, `exercise_9_3_ii`.
    The payoff question, not answered in the book, is answered by `exercise_9_3_ii_payoff`
    (weak player 1: 0; weak player 2: `b(1 − p₀q₀^{−a/b})`, decreasing in `p₀`, `a`, increasing
    in `q₀`, `b`, when `q₀ > p₀^{b/a}`; symmetric otherwise).

48. **Exercises 9.2(i), 9.3(i) "intuitive arguments".** Formalised as first-order conditions of
    the explicit expected payoffs (`exercise_9_2_i`) and as the hazard/Bayes ODE algebra
    (`exercise_9_3_i_hazard`, `footnote_9_67`); the `t₀ − ε` deviation argument for `k = 1` is
    reduced to the dominance fact used in it (`exercise_9_3_i_k`).

49. **§9.9, p. 383, "the wrong firm" ("easily seen"), made precise.** Proved by explicit
    asymmetric equilibria of the asymmetric system (9.19): exit functions
    `F_{cᵢ}(t) = Πᵈ + (Πᵐ − Πᵈ)/(1 + cᵢ√t)` and cost distributions
    `Gᵢ(x) = sᵢe^{−2r(Πᵐ − x)/(c₁c₂(x − Πᵈ))}` on `(Πᵈ, Πᵐ)` with atom `1 − sᵢ` above `Πᵐ`, with
    consistency `Sᵢ = Gᵢ ∘ F_{cᵢ}` and global optimality of every type's exit date
    (`claim_9_9_o_asym`). With `c₁ = 2`, `c₂ = 1` the event "`f₁ < f₂` and firm 1 exits first"
    contains a rectangle of positive probability (`claim_9_9_o_wrong`); instance with different
    distributions (`s₁ = 1/2`, `s₂ = 1`): `claim_9_9_o_wrong_instance`. Departure: the asymmetry
    comes from the equilibrium (`c₁ ≠ c₂`), not only from the distributions; with `s₁ = s₂` the
    distributions are identical and the same construction still selects the wrong firm, so the
    "fittest survives" statement for symmetric distributions (`claim_9_9_o`) needs a symmetric
    equilibrium (this does not contradict the cited Fudenberg-Tirole uniqueness, whose
    hypotheses are not formalised).

## Review Exercises 35, 36, 37 and 38

50. **Review Exercise 35(ii), p. 470 (precise version of a "discuss" question).** The book asks
   whether the one-period equilibrium gives the first-period prices and whether the sign of `d`
   matters, without a model of the second period. Proved: with `d = 0` the one-period price is
   the first-period (and second-period) price of every optimal plan whatever the rival does
   (`review_exercise_35_ii_d_zero`); with `d ≠ 0`, against a rival whose second-period price is
   its §9.1 equilibrium price (9.4) at a perceived cost increasing in the first-period price, the
   one-period price has a strictly positive marginal two-period payoff, so it is not optimal and
   the firm gains by raising it (to look high-cost), for either sign of `d` (the derivative
   involves `d²`) (`review_exercise_35_ii_signal`). The dynamic equilibrium is formalised as a
   symmetric pure-strategy separating PBE with point beliefs (`IsRE35SepPBE`), the second-period
   continuation being the unique Bayesian equilibrium of each subgame
   (`review_exercise_35_ii_stage2`). Answer: the one-period equilibrium gives the first-period
   prices iff the low type does not want to mimic the high type at them
   (`review_exercise_35_ii_one_period`; instance `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/2`,
   `δ = 1`); otherwise, in every separating PBE the low type charges its one-period best response
   to the mean price and the high type distorts (`review_exercise_35_ii_distort`; instances with
   `d = 1/2` and `d = −1/2`, `review_exercise_35_ii_distort_instance`): the sign of `d` makes no
   qualitative difference (being taken for high cost helps for either sign, `re35W_le`). Pooling,
   mixed-strategy equilibria and the selection are item 57.

51. **Review Exercise 37(i), p. 470 ("the duopoly price is `v − t/2`").** For `t ≤ v ≤ 3t/2`,
   `v − t/2` is the only SYMMETRIC equilibrium (`review_exercise_37_i_duopoly`,
   `review_exercise_37_i_symm_unique`), but the duopoly also has asymmetric equilibria on the
   kink `p + q = 2v − t` (`re37_kink_nash`); counterexample to uniqueness: `t = 4`, `v = 5`,
   prices `(14/5, 16/5)` (`review_exercise_37_i_asymm`). "The duopoly price" is read as the
   symmetric one.

52. **Review Exercise 37(ii), p. 470 (entry cost "between").** Read strictly:
   `½(v̲ − t/2) < f < ½(v̄ − t/2)` (`RE37Hyp`), which implies `v̲ < v̄` (`RE37Hyp.lt`); with
   equality the entrant is indifferent and separation need not determine entry. Also `δ > 0`.
   Departure of precision.

53. **Review Exercise 37(ii)(b), p. 470 (how `p₁` compares with `v̲/2`).** The book's question
   is answered precisely: if `(v̄ − v̲)² < δ(v̄ − t)²` (the analogue of (9.11)) and `δ ≤ 1`, every
   separating PBE has `p₁ < v̲/2` (`review_exercise_37_ii_b_lt`); if
   `δ(v̄ − t)² ≤ (v̄ − v̲)²`, `v̲/2` itself separates (`review_exercise_37_ii_b_ge`).

54. **Review Exercise 37(ii)(c), p. 470 (`p₁ = t/2 < v̲/2`).** For `δ = 1`, `v̄ = 3t/2` the
   price `t/2` separates and is the ONLY separating price of type `v̲` (so a fortiori the
   least-cost one), but only `t/2 ≤ v̲/2` holds in general: the strict inequality holds iff
   `v̲ > t` (`review_exercise_37_ii_c`). At the admissible boundary `v̲ = t` (book: `v̲ ≥ t`) it
   fails: `t = 2`, `v̲ = 2`, `v̄ = 3`, `f = 3/4`, `δ = 1` gives `p₁ = 1 = v̲/2`
   (`review_exercise_37_ii_c_counter`).

55. **Review Exercise 38(iii)-(iv), p. 470 (model choices).** The game is formalised as §9.6's
   two-market game (`re38TM`): the type that "enjoys preying" is assumed to prey whenever entry
   occurs (preying is strictly better in period 2 and weakly dominant in period 1:
   `review_exercise_38_iii_strong`); the two periods have two short-lived entrants (whether the
   period-2 entrant is the same player is unstated; the threshold for first-period entry is the
   same either way, not formalised); `δ = 1` (undiscounted sum).

56. **Review Exercise 38(iv), p. 470 (a third threshold and ties).** Besides the book's split at
   `α = 1/2` (weak incumbent preys for sure vs with probability `(1 − α)/α`), the first entrant's
   decision has its own threshold `α = 3/4`: its expected profit is `4α − 3`, so for
   `1/2 < α < 3/4` it stays out and for `α > 3/4` it enters (`review_exercise_38_iv_gt`). At the
   ties the indifferent entrant may mix: at `α = 1/2` the second entrant after no entry
   (`review_exercise_38_iv_le` asserts `e₂ = 0` only for `α < 1/2`), at `α = 3/4` the first
   entrant. Answer to (iii): the weak incumbent does NOT play as in (ii) (`review_exercise_38_iii`);
   for `α ≤ 1/2` there is no entry in period 1 and the entrant learns nothing; for `α > 1/2`
   predation leaves posterior `1/2` and acquiescence reveals weakness.

57. **Review Exercise 35(ii), p. 470 ("solve for the dynamic equilibrium"): the whole equilibrium
   set, and a failure of uniqueness under the intuitive criterion** (module
   `ReviewExercise35Dynamic`). Modelling choices (added hypotheses): equilibria are symmetric,
   first-period strategies have finite support (`IsRE35MixPBE`), posteriors are probabilities of
   low cost on `[0, 1]` (not only point beliefs), the second period is the (unique) continuation
   equilibrium after the public first-period prices (`review_exercise_35_ii_stage2_beliefs`), the
   two firms' types are independent with prior `1/2`, and the characterisations assume
   `−b ≤ d ≤ b`, `c_L < c_H` (or `≤`), `δ ≥ 0` and a nonnegative second-period margin of the high
   type when believed low (`0 ≤ re35X … c_L c_H`); the elimination results also use `δ > 0` and
   `d ≠ 0` (with `d = 0` reputation is worthless, `review_exercise_35_ii_d_zero`). Because posterior
   means average to the prior, the rival's continuation enters a firm's incentives only through
   the prior mean (`re35MixCont_eq`), so the game reduces to a two-type signalling problem
   (`isRE35MixPBE_iff`). The intuitive criterion is defined locally (`RE35Intuitive`, Cho-Kreps /
   MWG (13.AA.4) for two types, imposed at off-path prices; Chapter 11 is not imported).
   **Single crossing fails.** Being taken for high cost raises the rival's second-period price,
   which is worth MORE to the low type (larger margin); the difference of the two types' payoffs
   is affine in (price, reputation) (`re35R_diff`), so indifference curves can cross twice. The
   selection theorem therefore assumes the parameter condition `RE35SC` (sufficient condition
   `re35SC_of`); under it the least-cost separating equilibrium (`re35LCL`, `re35LCH`, gap
   `max((c_H − c_L)/2, √(δ(G_L(c_H) − G_L(c_L))/b))`) is the unique outcome passing the criterion
   (`review_exercise_35_ii_intuitive`). Counterexample without it: `a = b = 1`, `d = 1`,
   `c_L = 0`, `c_H = 1/2`, `δ = 16`: pooling at `3` and the least-cost separating equilibrium
   (gap `√3`) both pass the criterion (`review_exercise_35_ii_intuitive_counter`); the correct
   statement is that the criterion eliminates exactly the pooling prices with
   `2(p − BR_H(p)) + κ(c̄) < Y(c̄)` (`review_exercise_35_ii_pool_intuitive_iff`) and every
   equilibrium with a shared price violating `Y(c) ≤ 2x + κ(c)`
   (`review_exercise_35_ii_shared_intuitive`), while among separating outcomes it always selects
   the least-cost one, with no single-crossing condition (`review_exercise_35_ii_intuitive_sep`,
   `review_exercise_35_ii_least_cost`). The least-cost separating profile
   need not be an equilibrium: it is one iff the high type's constraint `RE35HIC` holds. Hybrid
   existence, asymmetric equilibria and infinite support are item 58.

58. **Review Exercise 35(ii), p. 470: hybrid existence, asymmetric equilibria, infinite support**
   (modules `ReviewExercise35Support`, `ReviewExercise35Hybrid`, `ReviewExercise35Asymmetric`,
   `ReviewExercise35Measure`). *Support.* Every equilibrium uses at most two shared prices
   (`re35_three_shared`: two indifferences force a common `ψ`, three force `δ = 1` and a low-type
   distortion equal to its margin, contradicting its no-deviation bound because its margin at the
   worst reputation is at least `b (c_H − c_L) > 0`), at most two revealed high-type prices and one
   revealed low-type price, so at most five prices (`review_exercise_35_ii_support_card`).
   *Hybrid existence.* A "hybrid" equilibrium is read as one with a shared price and a price
   played by only one type (`IsRE35Hybrid`). Exact characterisation for `δ > 0`, `d ≠ 0`
   (`review_exercise_35_ii_hybrid_iff`): existence iff `RE35HybCond`, an existential condition
   on a distortion `x` and an interior reputation `c` (the iff is in terms of these auxiliary
   numbers, not a closed form). The mean price is never an obstruction (`m = BR_H(m) + offset`
   always has a solution since `|d| ≤ b`). Nonexistence when
   `2δ (ΔG_L + ΔG_H) < b ((c_H − c_L)/2)²` (`review_exercise_35_ii_no_shared`; instance
   `review_exercise_35_ii_no_hybrid_instance`). *Asymmetric equilibria* (`IsRE35AsymPBE`, firms
   may use different finitely supported profiles): each firm's profile solves the reduced problem
   at the RIVAL's mean price (`isRE35AsymPBE_iff`); the reduced problem is translation invariant
   (`re35RedEq_shift`) and the two means are uniquely determined by the offsets
   (`re35_asym_means`), so asymmetric equilibria are exactly independent pairs of reduced
   equilibria. They are NOT outcome-equivalent to symmetric ones: one firm can separate while the
   other pools (`review_exercise_35_ii_asym_instance`). The intuitive-criterion selection in the
   asymmetric game is item 59. *Infinite support* (`IsRE35MeasPBE`: probability measures,
   integrable prices, measurable beliefs with Bayes' rule as a density, optimality a.e.): every
   such equilibrium is concentrated on at most five prices and its atoms form an `IsRE35MixPBE`
   with the same mean and payoffs (`review_exercise_35_ii_measure_to_finite`); conversely
   (`review_exercise_35_ii_finite_to_measure`) with off-support beliefs replaced by the
   pessimistic belief (the measure version needs a measurable belief; harmless by
   `re35R_mono`). So infinite support adds no equilibria.

59. **Review Exercise 35(ii), p. 470: the intuitive criterion in the asymmetric game** (module
   `ReviewExercise35AsymIntuitive`). The criterion is applied to each firm's off-path prices given
   the rival's strategy (`RE35FirmIntuitive`, `RE35AsymIntuitive`; equal to `RE35Intuitive` on
   symmetric profiles), and in reduced form is the criterion of the reduced problem at the
   rival's mean price (`re35FirmIntuitive_iff`). All selection steps hold at an arbitrary mean
   price (`re35RedEq_shared_intuitive`, `re35RedEq_intuitive_sep`, `re35RedEq_intuitive`). No
   shifted single-crossing condition is needed: `RE35SC`, `re35Gap` and `RE35HIC` depend only on
   distances to best responses and on reputations, which the translation `re35RedEq_shift` leaves
   unchanged, so selection cannot fail asymmetrically when it holds symmetrically (no
   counterexample exists). Under `RE35SC` every asymmetric equilibrium passing the criterion is the
   symmetric least-cost equilibrium (`review_exercise_35_ii_asym_intuitive`; the two mean prices
   are forced equal, `re35_asym_sym_means`); without `RE35SC`, the same holds when neither firm has
   a shared price (`review_exercise_35_ii_asym_intuitive_sep`). The one-firm-pools equilibrium of
   `review_exercise_35_ii_asym_instance` fails the criterion
   (`review_exercise_35_ii_asym_instance_not_intuitive`, where `RE35SC` holds).
