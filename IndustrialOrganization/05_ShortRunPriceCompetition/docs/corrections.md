# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names (relative to
`TIO.ShortRunPriceCompetition`). Page references are to the printed book (Tirole, *The Theory of
Industrial Organization*, MIT Press, 1988). Items marked "book wrong" or "typo" are errors in the
printed text or the Answers and Hints; the others are departures that make an informal claim
precise or state hypotheses explicitly.

## Introduction to Part II, §5.1-§5.2: strategic interaction and the Bertrand paradox

1. Introduction to Part II, pp. 207-208 (departure, hypotheses). The book assumes `Πⁱ` twice continuously differentiable. The Lean statements use exactly the derivative facts needed: `HasDerivAt` hypotheses for (2)-(4), and for (5) a joint (Fréchet) derivative of `Πⁱᵢ` at `(Rᵢ(aⱼ), aⱼ)` plus differentiability of `Rᵢ`. Footnote 2's existence assumption is genuinely needed: `footnote_introII_2` gives a strictly concave profit (`−e^{−a}`) with no best response. Theorems: `introII_eq_2`-`introII_eq_5`, `claim_introII_c`, `claim_introII_e`, `footnote_introII_4`, `footnote_introII_2`.

2. Introduction to Part II, p. 206 (departure, precise form). "Mixed strategies: every action in the support yields the same profit, optimal over feasible actions" is proved for an arbitrary probability measure as "σ-almost every action" (`claim_introII_a`), and for finite games for every action played with positive probability (`claim_introII_a_finite`). The informal SPE/backward-induction statement is proved for two-stage games with observed first-stage actions (`claim_introII_b`).

3. §5.1, p. 210 (departure, hypotheses). The Bertrand paradox needs demand hypotheses the text leaves implicit: `D` continuous, nonnegative, nonincreasing and `D(c) > 0` (`claim_5_1_c`). Without `D(c) > 0` the conclusion fails: with `D(p) = max{0, 1 − p}`, `c = 1`, `(2, 2)` is also an equilibrium (`claim_5_1_c_needs_demand`). The aggregate profit is printed as "min_{pᵢ}(pᵢ − c)D(pᵢ)"; it is the profit at the lower price `min(p₁, p₂)` (`claim_5_1_a`).

4. §5.1, p. 211 and Exercise 5.1 (book imprecise; Tirole flags "technical considerations"). Under the tie-splitting rule (5.1), when `c₂ < pᵐ(c₁)` (strict form: `(p − c₁)D(p)` strictly increasing on `[c₁, pᵐ]`, `pᵐ > c₂`) there is NO Nash equilibrium at all (`exercise_5_1_iii_no_eqm`; instance `exercise_5_1_iii_instance` with `D = max{0, 10 − p}`, `c₁ = 1`, `c₂ = 2`). Conclusions (iii)-(iv) hold in three precise forms: (a) with ties resolved in favour of the low-cost firm, `(c₂, c₂)` is an equilibrium with profits `(c₂ − c₁)D(c₂)`, `0`, and the unique one with `p₂ ≥ c₂` (`exercise_5_1_iii_tie`); (b) under (5.1), `(c₂ − δ, c₂)` is an `ε`-equilibrium for small `δ` (`exercise_5_1_iii_eps`); (c) the Answer's limit (`exercise_5_1_answer_d`). "`c₂ ≤ pᵐ(c₁)`" is read as "`c₂` maximises `(p − c₁)D(p)` over `p ≤ c₂`". In the "otherwise" case firm 1 charges `pᵐ(c₁)` in an exact equilibrium (`exercise_5_1_iv_drastic`, `exercise_5_1_answer_e`).

5. Answer to Exercise 5.1, fn 37, p. 234 (remark). Excluding weakly dominated strategies excludes not only `p₂ < c₂` (`footnote_5_37`) but also `p₂ = c₂`, which is weakly dominated by a price slightly above `c₂` when `D` is continuous with `D(c₂) > 0` (`footnote_5_37_c2`). Tirole uses the refinement only to exclude `p₂ < c₂`; the results proved use only that.

6. Answer to Exercise 5.1, fn 38, p. 234 (departure, model). "Free to supply whatever demand they face" is modelled as: a firm serves any quantity in `[0, Dᵢ]`, optimally all of it at a price ≥ its cost and none below, with no spill-over of unserved consumers to the rival (`freeProfit`, `freeProfit_isGreatest`). Then every `p₂ ≤ c₂` is weakly dominated, there is no equilibrium with `p₂ > c₂` when `c₂ < pᵐ(c₁)`, and firm 1's guarantee/upper bound are as before (`footnote_5_38`). Without the no-dominated-strategies assumption, `(c₁, c₁)` is an equilibrium (firm 2 posting `c₁` and supplying nothing), so the assumption is needed (`footnote_5_38`, part (d)).

7. §5.2.1, p. 211 (departure, precise form). The Edgeworth argument is proved for any rationing rule giving firm 2 at least `min{k₂, D(p) − k₁}` at `p > c` (efficient rationing gives exactly this; firm 2's capacity `k₂ > 0`, unspecified in the book), and in MWG's capacity game `IsCapNE` with arbitrary capacities `k₁ < D(c)`, `k₂ > 0` (`claim_5_2_a`).

## §5.3: rationing rules, capacity constraints and two-stage games

8. **Uniqueness in the capacity example** (p. 215). Book: for `q̄₁, q̄₂ ∈ [0, 1/3]` the equilibrium `p₁ = p₂ = p*` "is unique". True: unique for positive capacities (`claim_5_3_i_unique`, any `q̄₁ + q̄₂ < 1`). False with a zero capacity: `q̄₁ = 0`, `q̄₂ = 1/3` has the equilibrium `(0, 2/3)` besides `(2/3, 2/3)` (`claim_5_3_i_zero_capacity`); the equilibrium payoffs are nevertheless always (5.2) (`ce_eqm_payoff`).

9. **Boundary capacities** (p. 215). Book: the derivative `1 − 2q̄ᵢ − q̄ⱼ > 0` "because `q̄ᵢ` and `q̄ⱼ` are lower than 1/3", while the interval is `[0, 1/3]`. At `q̄ᵢ = q̄ⱼ = 1/3` it is `0`; the equilibrium claim still holds on the closed interval (`claim_5_3_i`, `claim_5_3_i_cournot` gives `≥ 0`, and `> 0` below `1/3`). Departure only.

10. **Net profit for `q̄ᵢ ≥ 1/3`** (p. 215). The printed bound `1/4 − c₀q̄ᵢ` only gives `≤ 0` at `c₀ = 3/4`, `q̄ᵢ = 1/3`; the strict claim is nevertheless true because a capacity-constrained firm earns less than `1/4`. Proved strictly for all prices (`claim_5_3_h`). Departure (precise version).

11. **"Generally not an equilibrium"** (p. 214) is proved as "never an equilibrium" when `q* = S(p*) > 0`, demand is differentiable at `p*` and `C'(q*) = p*` (`claim_5_3_f`). The price game's supply and tie rules (each firm serves at most its competitive supply; ties as MWG's `capSales`) are our modelling choice, the book leaves them open (`drSales`).

12. **Both prices exceed the competitive price** (p. 215). Proved for pure-strategy equilibria with positive competitive supplies at the equilibrium prices: both prices `≥ p*`, not both `= p*` (`claim_5_3_g`, from `footnote_5_7`). The mixed-strategy statement (the book's) is OPEN.

13. **Efficient rationing maximises consumer surplus / equals resale outcome** (p. 213): precise version with finitely many unit-demand consumers; "costless resale" is formalised as the absence of a served consumer valuing the good less than an unserved one (`IsEffAlloc`), `claim_5_3_b`, `claim_5_3_b_resid`.

14. **Identical consumers** (p. 213): each consumer's extra purchase `max{d(p₂) − q̄₁/n, 0}` at `p₂` is taken as given (no income effects); `claim_5_3_c` is the aggregation.

15. **Proportional rationing not efficient** (p. 214): stated as "proportional rationing sends strictly more of firm 1's units to consumers with valuation below `p₂`" (`claim_5_3_d`), under `0 < q̄₁ < D(p₁)`, `0 < D(p₂) < D(p₁)`.

16. **Exercise 5.2** (p. 216, Answer p. 234). Proved that `(p*, p*)` is an equilibrium (what the Answer shows), under `q̄₁ + q̄₂ ≤ 1/2` (so `p* ≥ 1/2`), which covers the book's `q̄ᵢ < 1/4` (`exercise_5_2_i`, `exercise_5_2_side`); the Answer's `p* ≥ 1/2` is in fact `> 1/2` under `q̄ᵢ < 1/4`. Uniqueness is not claimed. The small-capacity hypothesis is needed: at `q̄₁ = q̄₂ = 1/3` `(p*, p*)` is not an equilibrium under proportional rationing (`exercise_5_2_needs_small`).

17. **Two-stage game ≡ Cournot** (p. 216): capacities are restricted to `[0, 1/3]` (`CapSet`), justified by `claim_5_3_h` (any larger capacity is strictly dominated by `0` whatever the prices). The Cournot price `(1 + 2c₀)/3` is pinned down only for `c₀ < 1` (at `c₀ = 1` capacities are `0` and prices are arbitrary) (`claim_5_3_k`).

18. **Strategic substitutes** (p. 218): "for a concave demand function" is taken as `P' < 0`, `P'' ≤ 0` (concave inverse demand; concave decreasing demand gives a concave inverse demand, MWG `cap_P_concave`) and `q̄ᵢ ≥ 0` (`claim_5_3_n`).

19. **Hotelling reduced form** (p. 218): the model is MWG's linear city (linear transport cost `t`, firms at the ends, unit mass, nonpurchase ignored), with the interior condition `|c₂ − c₁| < 3t` that the book leaves implicit (`claim_5_3_o`).

## §5.4: traditional Cournot analysis

20. **(5.6), the elasticity (p. 219).** The book defines `ε ≡ −(P'/P)Q`, which is the inverse of
   the price elasticity of demand; with it (5.6) `Lᵢ = αᵢ/ε` is false. True: `Lᵢ = αᵢ/ε` with
   `ε = −P/(P'Q)` (TIOMonopoly's `elasticity` of the demand `P⁻¹`). Theorems: `eq_5_6`,
   `claim_5_4_n`; counterexample `eq_5_6_printed_false` (linear duopoly, zero cost: `L₁ = 1`,
   printed `α₁/ε = 1/4`).

21. **Italic claims of p. 219 made precise (departure).** "Market price lower than the monopoly
   price": proved for a common constant marginal cost with `P' < 0`, `P(0) > c` (`claim_5_4_c`,
   MWG's Proposition 12.C.2) and for the asymmetric linear model with both firms producing
   (`claim_5_4_c_linear`, monopoly = multi-plant optimum). "Aggregate profit lower than monopoly
   profit": at an equilibrium with both firms producing and `P'(Q) < 0`, strictly below every
   joint optimum (`claim_5_4_d`, `claim_5_4_d_symmetric`). "Output exceeds the industry-optimal
   output": industry profit has derivative `qⱼP'(Q) < 0` in `qᵢ` at the equilibrium
   (`claim_5_4_b`).

22. **Marginal costs / industry cost / efficiency (departure).** Stated for equilibria with both
   firms producing and `P'(Q) ≠ 0` (`claim_5_4_e`, `claim_5_4_f`: some same-output reallocation
   is strictly cheaper when `q₁ ≠ q₂`); "not socially efficient" = a small output increase
   strictly raises total surplus (`claim_5_4_g`).

23. **Comparative statics under (a), (b) (p. 220, departure).** Condition (b) ("slope of `R₂` in
   the `(q₁, q₂)` plane smaller in absolute value than that of `R₁`") is formalised as Lipschitz
   constants with `k₁k₂ < 1` on quantities `≥ 0`; unique crossing is then implied, and the
   conclusions are weak inequalities (`claim_5_4_l`, `figure_5_6`). Condition (a) is needed only
   for the rival's output. Footnote 15's `|Rᵢ'| < 1` gives (b) via the mean value theorem
   (`footnote_5_15`).

24. **(5.4) and concavity (departure).** Strict concavity is taken as `Πⁱᵢᵢ < 0` for all real
   `(qᵢ, qⱼ)`, and `eq_5_4` shows `Rᵢ(qⱼ)` is the unique maximiser over all reals, hence the unique
   nonnegative best response when `Rᵢ(qⱼ) ≥ 0`. "`P'' ≤ 0` suffices for strategic substitutes"
   needs `qᵢ ≥ 0` and `P' < 0` (`claim_5_4_h`).

25. **Exercise 5.5(iii) (departure).** Firm 1's equilibrium profit `V(a)` is `3/32` for
   `a ≤ 1/4` (equilibrium `(1/4, 0, 1/4)`, `exercise_5_5_ii_corner`) and
   `(171a² − 96a + 96)/882` on `[1/4, 2]`; it is not differentiable at `a = 1/4` (left derivative
   `0`, right derivative `−1/84`). "A small increase in `a` hurts firm 1" is proved as the right
   derivative `−q₁/21 < 0` and `V(a) < V(1/4)` for `1/4 < a < 71/228` (`exercise_5_5_iii`). The
   "relevant range" of 5.5(ii) is `1/4 ≤ a ≤ 2` (`exercise_5_5_ii`).

26. **Exercise 5.3(iv) (departure).** The verbal question is formalised by one instance
   (demands `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4`, zero cost): the two-firm merger is profitable and all
   prices rise (`exercise_5_3_iv`); no general theorem is claimed.

## §5.5-§5.6: concentration indices and industry profitability

27. **(5.14), Exercises 5.6 and 5.8: the elasticity (pp. 222-223, 235-236).** These use `ε` from
   (5.6), printed as `ε ≡ −(P'/P)Q`, the inverse of the price elasticity; with it (5.14) is false.
   True: with `ε = −P/(P'Q)` (TIOMonopoly's `elasticity` of `P⁻¹`, as in `eq_5_6`), (5.14),
   Exercise 5.6 (i)-(ii) and the bound `(p√k/ε)√R_H` of Exercise 5.8 hold. Theorems: `eq_5_14`,
   `eq_5_15`, `exercise_5_6_i`, `exercise_5_6_ii`, `exercise_5_8_ii`; counterexample
   `eq_5_14_printed_false` (linear duopoly, zero cost: `Π = 2/9`, printed `(pQ/ε)R_H = 1/18`).

28. **Concentration ratio `Rₘ` (p. 221, departure).** Defined without ordering as the largest total
   share of at most `m` firms (`concRatio`); for ordered nonnegative shares it is Tirole's
   `Σᵢ₌₁ᵐ αᵢ` (`concRatio_antitone`), and for `m ≥ n` it is `1` (Tirole restricts to `m < n`).

29. **Lorenz condition (p. 222, fn 17, departure).** Tirole's "a mean-preserving spread increases
   `R`" is formalised in footnote 17's form: majorization (`Rₘ ≥ R̃ₘ` for all `m`, equal total)
   implies `R` weakly higher (`EJLorenz`), together with the transfer principle (`EJTransfer`).
   For the family `Σ αᵢ h(αᵢ)` the majorization form, the transfer principle and the extreme
   values are proved (`claim_5_5_a`, `claim_5_5_a_extremes`; see items 62-63 for footnote 17's
   converse). "`h` nondecreasing" is read on `(0, 1]` and "`αh(α)` convex" on `[0, 1]`
   (so that `h = ln` qualifies).

30. **`Rₘ` not in the family (p. 222).** Proved in a stronger form: for `m ≥ 1` no function `h`
   (monotone or not) gives `Rₘ = Σ αᵢ h(αᵢ)` for all numbers of firms (`claim_5_5_d`). The claim
   needs varying `n`: for `n = 2`, `m = 1`, `R₁ = max(α₁, α₂) = Σ αᵢ h(αᵢ)` with the
   nondecreasing `h(α) = 1/2 + max(0, α − 1/2)/α` (and `α h(α)` convex) — noted, not formalised.

31. **Informal claims made precise (departures).** Bertrand "independent of the number of firms":
   for every `n ≥ 2` symmetric firms, price `c` and zero profit in every equilibrium
   (`claim_5_5_f`). Cournot "negative correlation": symmetric linear model (`claim_5_5_g`).
   Cournot welfare "positively related" to `n`: symmetric linear model, `W(n)` strictly
   increasing (`claim_5_5_i`). Demsetz's Bertrand argument: the non-drastic case of Exercise 5.1
   with ties to the low-cost firm (`claim_5_5_h`). Exercise 5.7: costs `c ∓ d`, both firms
   producing (`|d| < (1 − c)/3`); the Lorenz-index part with firm 1 the low-cost firm
   (`0 ≤ d ≤ d'`, as in the answer). Exercise 5.8 (i): `δW` is the derivative of
   `t ↦ W(q + t δq)` at `0` (`P` continuous); (ii) assumes every firm produces, `P' < 0`, `p > 0`
   (Tirole's `p − Cᵢ' = pαᵢ/ε` for all `i`), and is stated as the maximum (`IsGreatest`).
   (5.14) and Exercise 5.6 need differentiability of `P` only at the equilibrium output.

## §5.7.1: Cournot existence, uniqueness and limit behaviour

32. **Reaction functions and existence, first approach (pp. 224-225, departure).** Continuity of
   the reaction function from strict concavity (`claim_5_7_a`) needs compactness, which Tirole
   leaves implicit; it is supplied by `P(Q) ≤ 0` for `Q ≥ Q̄` and nondecreasing costs (these also
   bound best responses by `Q̄`). Existence (`figure_5_7`, `claim_5_7_c`) uses only one of the two
   conditions `Rⱼ⁻¹(0) > Rᵢ(0)` (stated as `R₂(a) = 0` for some `a > R₁(0)`); `P(0) > Cᵢ'(0)` is
   not needed for existence (it gives `Rᵢ(0) > 0`, `claim_5_7_b`).

33. **Footnote 21 (p. 225, departure).** The image reads `P'' < 0`, `Cᵢ'' > 0`; monotonicity of
   `qᵢ(Q)` is proved under `P'' ≤ 0` (`P'` nonincreasing), `P' ≤ 0` and `Cᵢ'` nondecreasing
   (`footnote_5_21_mono`), with "0 if this equation has no solution" read in Kuhn–Tucker form
   (`P(Q) − Cᵢ'(0) ≤ 0`, `IsAggResponse`). Continuity of `qᵢ(Q)` is a hypothesis of
   `footnote_5_21` (verified in `footnote_5_21_instance`), not proved in general (it needs an
   implicit-function/maximum-theorem argument). The one-dimensional fixed point uses the
   intermediate value theorem instead of Brouwer. Uniqueness needs only nonincreasing `qᵢ`.

34. **Large-`n` remark (p. 225, departure).** "Πⁱ is clearly strictly concave" is proved as: the
   second derivative is eventually negative at the relevant outputs, assuming `P''` bounded
   (`claim_5_7_e`); global concavity in own output is not claimed.

35. **Footnote 23 (p. 225): the argument as printed is incomplete.** Adding the two optimality
   inequalities and expanding to first order in `ε` gives `−q₂P'(q₁ + q₂) ≥ −q₂'P'(q₁ + q₂')`,
   which with `P'' ≥ 0` is no contradiction (for `P = 1 − Q` it reads `q₂ ≥ q₂'`:
   `footnote_5_23_gap`). The contradiction follows once the first-order conditions
   `P + qP' = 0` at `q₂` and `q₂'` (both optimal against `q₁` in the limit) are added; `P'' ≥ 0`
   is not used (`footnote_5_23`, assuming `q₂' > 0`). The general statement (convex costs, no
   `P''` assumption, any selection of best responses jumps only up) is `claim_5_7_f`, via the
   revealed-preference monotonicity of `q + R(q)` (MWG's Exercise 12.C.8(c)).

36. **Symmetric existence (p. 225, departure).** `claim_5_7_g` assumes `P` continuous, strictly
   decreasing, `P ≤ 0` beyond some `Q̄`, and `C` continuous, convex and nondecreasing; the
   proof uses no fixed-point theorem (MWG's supremum argument).

37. **"Steeper" (p. 226, departure).** "`R₁` steeper than `R₂` whenever they intersect" is
   formalised as `R₁'(q₂)R₂'(q₁) < 1` at every intersection (`claim_5_7_i`), which for
   downward-sloping curves is the comparison of slopes `1/R₁'` and `R₂'` in the `(q₁, q₂)` plane.

38. **Footnote 24 (p. 226): the printed condition is not sufficient without perfect
   substitutes.** Printed: `|Πⁱᵢᵢ| > |Σ_{j≠i} Πⁱᵢⱼ|` (where `pᵢ ≥ Cᵢ'`) is sufficient for
   uniqueness and does not require perfect substitutes. True: row diagonal dominance
   `Σ_{j≠i} |Πⁱᵢⱼ| < |Πⁱᵢᵢ|` gives at most one solution of the first-order conditions
   (`footnote_5_24`); with perfect substitutes (exact Cournot form) all `Πⁱᵢⱼ` are equal and the
   two conditions coincide (`footnote_5_24_cournot`). Counterexample to the printed form:
   three differentiated goods, zero costs, `p₀ = 1 − x₀/2 − x₁ + x₂`, `p₁ = 1 − x₀ − x₁/2 + x₂`,
   `p₂ = 1 − x₂/2`: `|Σ_{j≠i} Πⁱᵢⱼ| = 0 < 1 = |Πⁱᵢᵢ|` everywhere, yet `(1, 1, 1)` and
   `(3/2, 1/2, 1)` are both Nash equilibria with positive prices (`footnote_5_24_printed_false`).
   Also, `footnote_5_24` concerns solutions of the first-order system (interior equilibria).

39. **Hart's example (p. 227): "the monopolist will sell only the monopoly quantity 5" is
   imprecise.** Revenue from selling `q` units at the `q`-th highest valuation is `q(11 − q)`:
   `5·6 = 6·5 = 30`, so selling five units (price 6) and six units (price 5) are both optimal.
   True: maximal revenue `30`, attained exactly by selling 5 or 6 units (`claim_5_7_p`);
   counterexample to uniqueness `claim_5_7_p_printed`. Prices are real numbers (uniform price);
   with at least ten islands the monopolist sells all ten units at price 10 (`claim_5_7_q`).

40. **Convergence (p. 227, departure).** `claim_5_7_o` is stated for any total-output function
   with `Q(α) ∈ [Q* − α, Q*]` (which `claim_5_7_n` gives for every free-entry equilibrium);
   existence of equilibria for every `α` (Novshek–Sonnenschein) is OPEN (cited).

## §5.7.2.1-§5.7.2.2: the capacity-constrained price game and Kreps-Scheinkman

41. **Lemma 1, Lemma 2 and the "only if" (§5.7.2.1, p. 229).** Tirole: in any pure equilibrium `p₁ = p₂ = P(q̄₁ + q̄₂)`, and a pure equilibrium exists only if `q̄ᵢ ≤ Rᵢ(q̄ⱼ)`. True for positive capacities with `P(q̄₁ + q̄₂) > 0` (`claim_5_7_s`, `claim_5_7_u`, `claim_5_7_v`). False for very large capacities: with `D(p) = max{0, 1 − p}`, `q̄₁ = q̄₂ = 1`, `(0, 0)` is a pure equilibrium although `P(2) = −1` and `q̄₁ = 1 > R(1) = 0` (`claim_5_7_s_needs_positive_price`, `claim_5_7_v_printed_false`).

42. **Choice of capacities (§5.7.2.2, p. 232).** Tirole: a firm choosing `q > R(q**)` "gets exactly `Π^F(q**) = R(q**){P[R(q**) + q**] − c₀}`". True: its gross price-game profit is exactly `Π^F(q**) = R(q**)P(q** + R(q**))` (Lemma 3), so its net profit `Π^F(q**) − c₀q` is strictly less than the printed expression (and the printed `Π^F` is net, unlike the gross definition on p. 231): "exactly" should be "at most". The conclusion is unaffected (`claim_5_7_ab_printed`, `claim_5_7_ab`).

43. **Departure: model.** Demand assumptions are `KSDemand` (`D` continuous, nonnegative, strictly decreasing where positive, inverse `P`, choke price `P(0)`, `P` concave on `[0, ∞)`); the tie rule is MWG's `min{q̄ᵢ, max{D/2, D − q̄ⱼ}}` (Tirole leaves it open). A mixed equilibrium (`IsKSMixedEqm`) is defined as Tirole does on p. 230 (no price earns more than the value, almost every price charged earns it), with expected sales as the integral against the rival's measure (`ksExpSales_eq_integral`).

44. **Departure: Lemma 3's proof.** Proved by a different route from the sketch (no densities, no equalities `p̲₁ = p̲₂`, `V = p̲q̄ᵢ`): bounds at the bottom (`claim_5_7_z_step1`, `ks_link`) and top (`eq_5_16`, with step (3) `claim_5_7_z_step3`) of the supports, the guarantee `eq_5_17`, and `footnote_5_34`. (5.16) and (5.17) are proved as the inequalities the argument uses. The upper half (`ks_lemma3_le`) holds for any capacities `q̄ᵢ ≥ q̄ⱼ > 0`, inside or outside the mixed region.

45. **Departure: footnote 34.** Proved algebraically (no envelope integral) under `R(q̄ⱼ) ≤ q̄ᵢ`, the condition Tirole draws from footnote 32 (it is not implied by `q̄ᵢ < q̄ⱼ`, `q̄ⱼ > R(q̄ᵢ)` alone: in the linear case `q̄ᵢ = 0.1`, `q̄ⱼ = 0.5` give `Δ > 0`); weak form `footnote_5_34`, strict form `footnote_5_34_strict`.

46. **Departure: differentiability.** Footnote 33's strict inequality and Figure 5.13's `R(q**) > q**` need a differentiable `P` (`footnote_5_33_strict`, `claim_5_7_aa`); without it the weak forms hold (`footnote_5_33`, `figure_5_13`), which is all the Kreps–Scheinkman proof needs.

47. **Departure: two-stage equilibrium.** Existence of a (mixed) price equilibrium after every capacity pair (Dasgupta–Maskin) is cited, not formalised; the subgame-perfect conclusion is stated as `claim_5_7_ac`: for every selection of price equilibria, `(q**, q**)` is a Nash equilibrium of the reduced capacity game. The unconditional content (pure equilibrium at `(q**, q**)`, every equilibrium there pays `q**P(2q**)`, no deviation followed by any equilibrium pays more) is `claim_5_7_ab`.

48. **Departure: proportional rationing (p. 230).** "The monopoly price exceeds the Cournot price (§5.4)" enters `claim_5_7_y_not_eqm` as the hypothesis `pᵐD(pᵐ) > p*D(p*)`, `pᵐ > p*`; the linear instance is `claim_5_7_y_instance`.

## §5.7.2.3-§5.7.2.5: rationing rule, timing (Gertner) and Exercise 5.9

49. **No pure equilibrium in the quantity–price game (§5.7.2.4, p. 233).** Tirole: no pure-strategy equilibrium exists; at `(c, c)` "at least one firm would supply strictly less than `D(c)` (otherwise, the firms would lose money)". True for `c > 0` (with `D` continuous, nonnegative, `D(c) > 0`) and every rule in `GertnerRule` (`claim_5_7_al`). False for `c = 0`: with `D(p) = max{1 − p, 0}` and efficient rationing, both firms charging `0` and producing `D(0) = 1` is a pure equilibrium (`claim_5_7_al_c_zero`).

50. **Exercise 5.9 (ii) vs (iii) (p. 233).** Part (ii) supposes each firm plays a *continuous* distribution, but the equilibrium distribution of part (iii) has an atom `c/p̄ > 0` at `p̄` (`exercise_5_9_iii`, `gt_single_pb`), as the Answer (p. 236) says ("each firm plays an atom at `p̄`"). Harmless: (ii) is proved at every price where the rival has no atom (`exercise_5_9_ii`), and at `p̄` demand is zero, so output `D(p̄) = 0` is optimal there too (`gt_pay_le`).

51. **Departure: rationing rules in the quantity–price game.** "Arbitrary" rationing is formalised as the class `GertnerRule`: the residual demand at the higher price lies between the efficient one (Tirole's "lowest residual demand", p. 232) and the demand left unserved at the lower price; ties give each firm between `0` and its output, with total sales at most `D(p)`. Efficient and proportional rationing are in the class (`gertnerRule_eff`, `gertnerRule_prop`).

52. **Departure: Exercise 5.9 (i).** Proved for mixed strategies in which each firm draws its price from a probability measure and produces `D(p)` at the price `p` it charges (the class of parts (ii)-(iii)), against all pure deviations `(q, p)`, for `c > 0`, continuous nonincreasing `D ≥ 0` with `D(c) > 0` and a choke price `D(p̄) = 0` (`exercise_5_9_i`); the Answer's argument is followed via the tops (`g9_top`) and bottoms (`g9_bottom`) of the supports. For joint mixed strategies over `(q, p)` see item 66: the class above is the special case `gjLift` (`isGertnerJointEqm_lift_iff`), and `exercise_5_9_i_mixed_of_joint` re-derives `exercise_5_9_i` from the joint theorem without `D(c) > 0`.

53. **Departure: Davidson–Deneckere (§5.7.2.3, pp. 232-233).** "The Cournot outcome cannot be an equilibrium of the two-stage game" is proved as: at the Cournot capacities and price `p**`, firm 2 has a strictly profitable price increase (`claim_5_7_aj`, `dd_deviation`). The "small `c₀`, residual demand sufficiently above the efficient one" statement is proved as the exact condition `A > 0 ⟺ (p** − c)(D'(p**∣p**) − 1/P') > −c₀/P'` (`claim_5_7_ak`). "Efficient rationing yields the lowest residual-demand curve" is proved for unit-demand consumers and any allocation of firm 1's units (`claim_5_7_af`).

54. **Departure: Gertner's mixed equilibrium (p. 233).** Existence is shown by the explicit equilibrium of Exercise 5.9 (iii); uniqueness is cited, not formalised; "the expected price exceeds `c`" is proved for that equilibrium (`claim_5_7_am`); zero profit holds in every equilibrium of the class (`exercise_5_9_i`).

## Review Exercises 20-26

55. **Review Exercise 20** (p. 466). The book assumes a concave inverse demand and convex costs. We also assume `P` strictly decreasing on `[0, ∞)` (with a merely nonincreasing `P` best-response selections need not be monotone). "Slope between −1 and 0" is proved without differentiability as `−(q' − q) ≤ R(q') − R(q) ≤ 0` for `0 ≤ q ≤ q'`, and as `−1 ≤ R'(q) ≤ 0` wherever `R` is differentiable; it holds for every best-response selection. `review_exercise_20`, `re_br_antitone`.

56. **Review Exercise 22 (i)** (p. 466). Stated for `c > 0` and `n ≥ 1` (for `c = 0` the formula gives `P = 0`). The objective is checked to be maximised globally (mean value theorem, `re22_br`). We add that the equilibrium is the unique symmetric one. `review_exercise_22_i`.

57. **Review Exercise 22 (iii)** (p. 466). The book says `q₂` is a strategic complement for `q₁` "if `0 ≤ q₂ ≤ (1/ε)q₁`". In fact `Π¹₁₂ > 0` iff `q₂ < q₁/ε`, and `Π¹₁₂ = 0` at `q₂ = q₁/ε`. With the weak inequality the book's claim holds only in the weak sense `Π¹₁₂ ≥ 0`. `review_exercise_22_iii`, `review_exercise_22_iii_printed` (`ε = 2`, `q₁ = 2`, `q₂ = 1`).

58. **Review Exercise 24 (i)** (pp. 466-467). The free-entry and optimum conditions are stated for real `n ≥ 0`. `n*` is proved to be the global maximiser of `W` over `n ≥ 0` when `n* > 0`. The answer to "too little or too much?" is "too much" whenever `(a − c)²/(bf) > 1`, i.e. whenever any firm enters. `review_exercise_24_i_entry`, `review_exercise_24_i_optimum`, `review_exercise_24_i_excess`.

59. **Review Exercise 24 (ii)** (p. 467). Precise version: `P` differentiable with `P' ≤ 0`, `C` differentiable, `q(n) ≥ 0` differentiable, A1 as `Q'(n) > 0`, A2 as `q'(n) < 0`, A3 strict. "`n^c > n*`" is proved for every maximiser `n*` of `W` over `n > 0`. `review_exercise_24_ii`.

60. **Review Exercise 24 (iii)** (p. 467). `n^c ≥ n* − 1` is MWG's Proposition 12.E.1 (weak A3, convex `C`, continuous nonincreasing `P`). The example with `n^c < n*` (Bertrand competition after entry, `D(p) = 1 − p`, `c = 0`, `f = 1/16`: `n^c = 1`, `n* = 2`) is our own; the hint "Recall chapter 2" was not followed up. `review_exercise_24_iii`, `review_exercise_24_iii_example`.

61. **Review Exercise 25** (p. 467). The capacity cost is not specified. We take `c₀ ∈ (0, 1)`, production cost `0` (§5.7.2), efficient rationing and MWG's tie rule.
   - With this step demand the Cournot equilibria are all pairs with `q₁ + q₂ = 1` (`review_exercise_25_cournot`). The equilibria of the reduced-form capacity game are exactly those that also satisfy `(1 − c₀)q̄ⱼ ≤ q̄ᵢ` for both firms (`review_exercise_25_capacity`).
   - So the two-stage outcome is always a Cournot outcome (total capacity `1`, price `1`, the symmetric `(1/2, 1/2)` included), but not every Cournot equilibrium arises. For example, at `c₀ = 1/2` the pair `(1/10, 9/10)` is a Cournot equilibrium but not a capacity equilibrium (`review_exercise_25`): the small firm gains by expanding into the mixed-strategy region.
   - The reduced form is that of the explicitly constructed price equilibria, and every price equilibrium has these payoffs (`review_exercise_25_pure`, `review_exercise_25_unique`, `review_exercise_25_payoffs`; see item 65).

## Closer: OPEN items

62. **Footnote 17, "transfer principle ⇒ Lorenz criterion" (p. 222, correction).** Tirole says the Lorenz criterion "can be shown to be equivalent to the transfer principle". The converse direction holds for *symmetric* indices (property (a)): a symmetric index satisfying the transfer principle satisfies the Lorenz criterion (`footnote_5_17_c`, via Muirhead's lemma `ci_muirhead_sorted`: if sorted shares `α` majorize `β`, `α` is reached from `β` by finitely many transfers from a smaller to a bigger firm, each keeping the order and the majorization and making one more share agree). Without symmetry it is false: `ciAsymIndex` (`R₁` plus `1` when, with two firms, the first is strictly bigger) satisfies the transfer principle but not the Lorenz criterion, since `(0.6, 0.4)` and `(0.4, 0.6)` majorize each other (`footnote_5_17_c_needs_symmetry`).

63. **Lorenz condition (b) for the Encaoua–Jacquemin family (p. 222, departure in the proof).** The Hardy–Littlewood–Pólya–Karamata inequality `Σ αᵢ h(αᵢ) ≥ Σ α̃ᵢ h(α̃ᵢ)` when `α` majorizes `α̃` (equal `n`, `α h(α)` convex on `[0, 1]`) is proved by combining the transfer principle (two-point convexity) with item 62, not by Abel summation. `claim_5_5_a` now states (a), (b) in majorization form, the transfer principle and (c).

64. **"Both firms' prices exceed the competitive price", mixed strategies (p. 215, departure).** Precise version: with symmetric competitive supplies `S` (nondecreasing), nonincreasing demand and efficient rationing, a firm charging `a < p*` sells exactly `S(a)` whatever its rival does (`rr_sales_below`), so `a` is strictly dominated by `(a + p*)/2` whenever `S(a) > 0` (`rr_below_dominated`, against every rival mixed strategy), and a best-responding mixed strategy puts no mass on `{a < p* : S(a) > 0}` (`claim_5_3_g_mixed`). Prices *equal* to `p*` are not excluded by this argument; the existence of the mixed equilibrium is cited and not formalised.

65. **Review Exercise 25, uniqueness of the price-equilibrium payoffs (p. 467).** Proved for the step demand by a direct Lemma 3 analogue (Lemma 3 itself, `claim_5_7_z`, assumes a continuous demand): at the bottom of the supports each firm's payoff bounds the other's (`re25_bottom`), and at the top both firms cannot earn more than their residual profits (`re25_top`). Every price equilibrium pays `reKSGross` for all capacities (`review_exercise_25_unique` in the mixed region, `review_exercise_25_payoffs` in general, including monopoly `q̄₂ = 0` and Bertrand `q̄₁, q̄₂ ≥ 1`), so the capacity equilibria of `review_exercise_25_capacity` are those of the two-stage game for any selection of price equilibria (`review_exercise_25_capacity_all`).

66. **Exercise 5.9 (i) for joint mixed strategies over `(q, p)` (p. 233, Answer p. 236; departure, partly OPEN).** A mixed strategy is a probability measure `σᵢ` on pairs `(q, p)` with `q ≥ 0` almost surely (`IsGertnerBR`, `IsGertnerJointEqm`, payoff `gjProfit`). Departure in the definition: every pure deviation must have integrable expected sales against the rival's strategy (`IsGertnerBR.integrable`); `GertnerRule` puts no measurability on `res`, `tie`, and without this the expected payoff is not defined. It holds automatically for the strategies of item 52 (`gj_lift_sales`). Proved, for `c > 0`, continuous nonincreasing `D ≥ 0`, `D(p̄) = 0` and every rule in `GertnerRule`: (a) zero profit in every joint equilibrium in which neither firm produces less than the demand at its price with positive probability (`D(p) ≤ q` a.s.; output may be random and may exceed demand) (`exercise_5_9_i_joint`); the Answer's argument goes through unchanged, the common-atom case at the top now needing that each firm produces exactly `D(u)` there and would have to win every tie (`gj_atom_point`). Added hypothesis for (b)-(c): the residual demand at the higher price is at most the demand at that price, `res pₗ s pₕ ≤ D(pₕ)` (consumers do not buy above their valuation). `GertnerRule` allows up to `D(pₗ) − s`, which can exceed `D(pₕ)`; efficient and proportional rationing satisfy the bound (`gEffRes_le_D`, `propResid_le_D`). (b) In every joint equilibrium both firms earn the same payoff `V ≥ 0` (`gertnerJoint_values_eq`, the "lowest prices" step `gj_bottom`/`gj_le_of_pos`; no choke price or `D(c) > 0` needed). (c) Zero profit in every joint equilibrium whose two price distributions have no common atom (`exercise_5_9_i_joint_noCommonAtom`): at the lowest price `m` at which some firm under-produces, an under-producing pair at a price the rival charges with probability zero earns only from residual demand left by rival under-production at lower prices (`gj_under_point`: raising output to `D(p)` at the same price shows `p·Pr{pⱼ > p} ≤ c`), which is negligible just above `m`, so nobody under-produces (`gj_no_underproduction`) and (a) applies. Superseded in part by item 67. OPEN at the time of this item: equilibria with both under-production and a price charged with positive probability by both firms. A positive-profit equilibrium must have under-production (`gertnerJoint_pos_needs_underproduction`), and by (c) a common atom. At a common atom the tie rule can depend on both outputs in any way `GertnerRule` allows (for instance, favouring the smaller output), so the same-price argument fails there. Neither a proof nor a counterexample was found. The Answer's argument implicitly takes output to be `D(p)`.

67. **Exercise 5.9 (i), full generality under tie and residual restrictions (p. 233, Answer p. 236; added hypotheses, residual OPEN).** Zero profit is proved in every joint mixed equilibrium over `(q, p)`, with under-production and common price atoms allowed (`exercise_5_9_i_joint_general`), for rules in `GertnerRule` with three added hypotheses: (i) `res pₗ s pₕ ≤ D(pₕ)` (item 66); (ii) the residual demand does not fall as the higher price falls (`res pₗ s pₕ ≤ res pₗ s p'` for `pₗ < p' ≤ pₕ`); (iii) at a tie no firm sells more than half the demand (`tie(p, qᵢ, qⱼ) ≤ D(p)/2`). (iii) holds whenever a firm's tie sales do not depend on the rival's output (`gj_tie_half_of_indep`). Efficient and proportional rationing with equal sharing at ties (`gHalfTie`, the rules of `gertnerRule_eff` and `gertnerRule_prop`, used for Exercise 5.9 (ii)-(iii) and Gertner's model) satisfy all three (`gEffRes_le_D`, `propResid_le_D`, `gEffRes_mono`, `propResid_mono`, `gHalfTie_le_half`), giving `exercise_5_9_i_joint_eff` and `exercise_5_9_i_joint_prop`. The key step (`gj_under_point_tie`) is an under-producing pair at any price, atom or not. Undercutting its price slightly earns `(p·Pr{pⱼ ≥ p} − c)D(p)` plus at least the pair's residual sales (by (ii)). At a tie the pair sells at most `min(q, D(p)/2)` (by (iii)). So the pair earns only from residual demand left by rival under-production at lower prices (`gj_tie_arith`), and the descent of item 66 (`gj_no_underproduction`) rules out under-production. Restrictions (ii) and (iii) are removed in item 68. Route (1), a counterexample: none was constructed. For adversarial rules still in `GertnerRule` (tie sales above `D(p)/2`, for example serving the smaller output first, or residual demand that falls with the price), zero profit with under-production and a common atom remains OPEN. A positive-profit equilibrium must have under-production (`gertnerJoint_pos_needs_underproduction`), a common atom (item 66), and a rule violating (ii) or (iii).

68. **Exercise 5.9 (i) for every rule satisfying `res ≤ D(pₕ)` (p. 233, Answer p. 236; one added hypothesis, residual OPEN).** Zero profit holds in every joint mixed equilibrium over `(q, p)`, with under-production and common price atoms allowed, for every rule in `GertnerRule` with `res pₗ s pₕ ≤ D(pₕ)` (`exercise_5_9_i_joint_all_rules`). There is no restriction on the tie rule (a tie may favour the smaller output) and none on how the residual varies with the higher price. This supersedes the restrictions (ii)-(iii) of item 67. No counterexample exists in this class, so Tirole's claim is not false for any such rule. The proof replaces the descent on under-production *probability* (items 66-67) by a descent on *unserved demand*, `gjUnserved D σ p = E[max(D(pⱼ) − qⱼ, 0); pⱼ < p]`:
   - (a) Any pair `(q, p)` with `q < D(p)` earning `V` earns at most `(p·Pr{pⱼ ≥ p} − c)q + p·gjUnserved(p)`. This holds for every rule, because tie sales are at most `q` and an undercut firm sells at most the demand its rival leaves unserved (`gj_sales_le_unserved`, `gj_under_point_all`).
   - (b) Undercutting `p` slightly earns at least `(p·Pr{pⱼ ≥ p} − c)D(p)` (`gj_undercut_limit_Ici`).
   - (c) Hence, when the rival's unserved demand below `p` is at most `V/(2p̄)`, the shortfall `D(p) − q` is at most `2p̄D(c)/V` times it (`gj_all_arith`, `gj_under_bound_all`).
   - (d) Let `m` be the highest price below which nobody under-produces. Just above `m`, each firm's unserved demand is at most `2p̄D(c)/V · Pr{m < pᵢ < p} < 1` times the rival's, so both vanish, a contradiction (`gj_no_underproduction_all`). Then `exercise_5_9_i_joint` applies.

   The only added hypothesis is `res pₗ s pₕ ≤ D(pₕ)` (consumers do not buy above their valuation), which `GertnerRule` allows to fail (its upper bound is `D(pₗ) − s`). It is used for the equal-payoff step (`gertnerJoint_values_eq`: positive-profit prices lie in `(c, p̄)` and earn at most `(p − c)D(p)`). OPEN: rules in `GertnerRule` violating it, under which a firm can sell more than the demand at its own price.
