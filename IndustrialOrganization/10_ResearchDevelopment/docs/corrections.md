# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names (relative to
`TIO.ResearchDevelopment`). Page references are to the printed book (Tirole, *The
Theory of Industrial Organization*, MIT Press, 1988). Items marked "misprint", "book wrong" or
"false as printed" are errors in the printed text; the others are departures that make an
informal claim precise or state hypotheses explicitly.

## Chapter introduction and §10.1: the value of innovation, Exercises 10.1-10.4

1. **`Vᵐ < Vˢ` (p. 391).** The book derives it from `pᵐ(c) > c` alone. True with demand strictly decreasing on `[c̲, ∞)` (with `pᵐ(c) > c` on `(c̲, c̄)`, `c̲ < c̄`, and `c ↦ D(pᵐ(c))` continuous for the integral formula); with demand only nonincreasing, only `Vᵐ ≤ Vˢ`. `claim_10_1_e`, `claim_10_1_e_weak`; `pᵐ(c) > c` itself is derived from `Πᵐ(c) > 0` (`vi_pm_gt_cost`).

2. **Envelope theorem (p. 391).** Proved in Tirole's chain-rule form (`pᵐ`, `D` differentiable, first-order condition, which holds at any monopoly price: `vi_foc`) and also in Danskin form, needing only continuity of `c ↦ D(pᵐ(c))` (`claim_10_1_c`, `claim_10_1_c_danskin`).

3. **`Vᵐ < Vᶜ`, nondrastic (p. 392).** "`pᵐ(c̲) ≤ pᵐ(c)` by assumption" is replaced by revealed preference, `D(pᵐ(c))` nonincreasing in `c` (`vi_demand_pm_antitone`); strictness needs `D(pᵐ(c̲)) < D(c̄)` (demand strictly decreasing on `[c̄, pᵐ(c̲)]`). `claim_10_1_g`. `Vᶜ < Vˢ` needs demand strictly decreasing on `[c̲, c̄]` (`claim_10_1_h`).

4. **Exercise 10.1.** `Vᵐ < Vᶜ` holds iff `Πᵐ(c̄) > 0` (`Vᶜ − Vᵐ = Πᵐ(c̄)/r`); `Vᶜ < Vˢ` needs demand strictly decreasing and nonnegative on `[c̲, c̄]` and `pᵐ(c̲) > c̲`. `exercise_10_1`.

5. **Footnote 5.** Strict concavity is needed only on `[c̲, pᵐ]`; with ties split as in (5.1), against a rival at `c̄` the innovator has no exact best response (only `c̄ − ε`), so "charges `c̄`" is the supremum profit (Ch 5's openness problem). `footnote_10_5`, `claim_10_1_f`.

6. **Exercise 10.2(i).** `Wᵐ > Vᵐ` needs `pᵐ(c̲) < pᵐ(c̄)` strictly and positive demand between them; strictness of the price decrease is derived from the first-order conditions when `D(pᵐ(c̲)) > 0` (`vi_pm_strictMono`); `Wᶜ ≥ Vᶜ` needs nonnegative demand. `exercise_10_2_i`.

7. **Answer to Exercise 10.2(ii) (p. 415).** "`dWᵐ/dc̲ = −(3/2)(a − bc̄)` at the drastic boundary. This implies that `Wᵐ > Wᶜ`" is a non sequitur: a comparison of derivatives at one point does not give a comparison of levels. The levels (per unit of time; the Answer drops the factor `1/r`): with `A = a − bc̄ > 0`, `x = c̄ − c̲ ∈ (0, A/b)` (nondrastic), `rWᶜ = Ax`, `rWᵐ = (3/4)Ax + (3/8)bx²`, so `Wᵐ < Wᶜ` iff `x < 2A/(3b)` and `Wᵐ > Wᶜ` iff `x > 2A/(3b)`; at the boundary `x = A/b`, `rWᵐ = (9/8)A²/b > A²/b = rWᶜ`. `exercise_10_2_ii_linear`, `answer_10_2_linear`, `answer_10_2_deriv`.

8. **Drastic case of p. 393.** Tirole writes `pᵐ(c̲) < c̄`; drastic was defined on p. 391 as `pᵐ(c̲) ≤ c̄`, and (10.1) holds with equality in that whole case. `claim_10_1_k`.

9. **Gilbert-Newbery bidding (p. 393).** "The monopolist would bid `Πᵈ(c̲, c̄)`" is formalised as a second-price auction (ties to the incumbent, our choice): truthful bidding is weakly dominant, the monopolist wins and pays the entrant's value `Πᵈ(c̲, c̄)/r` (present value, not the flow). `claim_10_1_l`.

10. **Patent shelving (pp. 393-394).** Precise version: a technology with cost `c' ∈ [c̄, pᵐ(c̄))` is useless to the monopolist but, in the entrant's hands, forces the limit price `c'`; the value of the patent `[Πᵐ(c̄) − (c' − c̄)D(c')]/r` is positive when `pᵐ(c̄)` is the unique monopoly price. `claim_10_1_m`.

11. **Exercise 10.3.** The Answer's value is per unit of time; "how does it change with `n`": it strictly increases with `n` when `a > bc̄` (weakly otherwise). Drastic under Cournot is `(a + bc̲)/(2b) ≤ c̄`, under which the rivals' best response is zero output. `exercise_10_3`.

12. **Exercise 10.4.** The Answer is silent on `K`: `T*` strictly increases with `K`. `T*` does not depend on `c̄` (only `b`, `r`, `K`); `ζ* ∈ (2/3, 1)` so `T* > (ln 3)/r`; global (not just first-order) optimality over all `T ≥ 0` is proved via `W(ζ*) − W(ζ) = D²(ζ* − ζ)²(b(ζ + 2ζ* − 1) + rK)/(2r³K²)`. "K sufficiently large that the innovation remains nondrastic" is made precise as `K > b/r` (sufficient). "Lower elasticity" is read at the price `c̄` with `bc̄ < 1`: `bc̄/(1 − bc̄)` increases with `b`. `exercise_10_4`, `exercise_10_4_statics`, `exercise_10_4_model`.

## §10.2-§10.4: patent races, Exercises 10.5-10.6

13. **Stationary strategies (p. 395).** Tirole argues that, with no memory, "the equilibrium R&D strategies `x₁` and `x₂` will be independent of time". This is a restriction to stationary (Markov) strategies, not a theorem about all equilibria. Formalised: the race is played in constant intensities, and the continuation value at any date `s` conditional on no discovery equals the date-0 value (`claim_10_2_stationary`); footnote 19's "no firm ever drops out" is read through the same theorem. `prIsNash`, `claim_10_2_stationary`.

14. **Equilibrium as global best responses (p. 395).** Nash equilibrium is defined by global maximisation over `xᵢ ≥ 0` (bridged to Ch 5's `IsNashPair`, `claim_10_2_d`). At interior points the first-order conditions plus concavity of `h` (with `h ≥ 0`, `h'(xᵢ) > 0`) are necessary and sufficient (`claim_10_2_d_foc`, `pr_global_br`, `pr_foc_of_max`).

15. **Reinganum's result `x₁* < x₂*`, drastic case (pp. 395-396).** Tirole cites Reinganum (1983) "from the first-order conditions". Proved at EVERY Nash equilibrium with interior intensities, under explicit hypotheses: `h ≥ 0` concave on `[0, ∞)`, differentiable at `x₁*, x₂*` with `h'(x₁*) > 0`, `Πᵐ(c̄) > 0`, `r > 0`; no strict concavity, uniqueness or stability is needed. Existence is not proved in general; a concrete equilibrium (`h = √·`, `r = 1`, `Πᵐ(c̄) = 183/125`, `Πᵐ(c̲) = 78/25`, `(x₁*, x₂*) = (1, 36/25)`) is exhibited. `claim_10_2_g`, `claim_10_2_g_instance`.

16. **"Tendency toward entry" (p. 396)** is made precise as: the entrant is the first to innovate with probability `h(x₂*)/(h(x₁*) + h(x₂*)) > 1/2`; this needs `h` strictly increasing. `claim_10_2_h`.

17. **Efficiency effect "suggests" more R&D by the monopolist (p. 395)** is heuristic; what is proved is the comparison of the gains in the numerators, (10.1) ⇔ `Πᵈ(c̲,c̄) ≤ Πᵐ(c̲) − Πᵈ(c̄,c̲)`, with equality (no efficiency effect) in the drastic case. `claim_10_2_e`.

18. **Exercise 10.5, assumptions.** `h'' < 0` is used as "`h'` strictly decreasing and continuous on `(0, ∞)`" (both implied by the existence of `h'' < 0`); `h(0) = 0` and continuity of `h` at `0` are used. `Ex5Tech` (instance `ex5_sqrt_tech`).

19. **Exercise 10.5 (i), "upward sloping" (p. 396).** Proved as strict monotonicity of the (unique, global) best response in the rivals' intensity for `n ≥ 2` (for `n = 1` there are no rivals and `R` is constant); the Answer's `dR/dH > 0` is proved as strict monotonicity of the root of (10.4) in `H(x) + r`, without differentiating `R`. `exercise_10_5_i`, `exercise_10_5_i_slope`, `ex5_root_mono`, `answer_10_5_more_rivals`.

20. **Answer to Exercise 10.5 (p. 416): "(The objective function is strictly concave.)"** False in general. What is true is that the left-hand side of (10.4) is strictly decreasing in `y`, so the profit is strictly quasi-concave (derivative positive below `R(x)`, negative above) with a unique maximiser. Counterexample: `h = √·`, `V = 1`, `n = 2`, `r = 1/2`, `x = 1/4` (so `H(x) + r = 1`): the profit `(√y − y)/(√y + 1)` takes the values `0`, `−21/4` at `y = 1, 49` and `−10/3 < −21/8` at the midpoint `25`, so it is not concave. `ex5_phi_anti`, `answer_10_5_quasiconcave`, `answer_10_5_not_concave`.

21. **Exercise 10.5 (ii).** Existence of a symmetric equilibrium is proved without the stability condition (intermediate value theorem on (10.5)); uniqueness and `dx*/dn > 0` (as strict monotonicity in `n`) use the Answer's stability assumption (the left-hand side of (10.5) strictly decreasing), which is proved for `h = √·`. `exercise_10_5_ii_exists`, `exercise_10_5_ii_unique`, `exercise_10_5_ii_statics`, `exercise_10_5_ii_sqrt_stable`.

22. **"Socially too much R&D" (Exercise 10.5 (ii), Answer p. 416, stated there without derivation).** Precise version: the planner choosing a common intensity `x` for the `n ≥ 2` labs maximises `n(h(x)V − x)/(nh(x) + r)`; its optimum exists and is strictly below every symmetric equilibrium intensity `x*`. (The planner's problem is the private one with `H + r` replaced by `r/n < (n − 1)h(x*) + r`.) Asymmetric allocations or a different number of labs are not considered. `exercise_10_5_ii`, `ex5_welfare_eq`. The Answer's "basic externality" (p. 417) is proved as: the own-profit derivative vanishes at `x*` while a rival's intensity lowers the firm's profit with a strictly negative derivative. `answer_10_5_externality`.

23. **Exercise 10.6 (i) / Answer (p. 417), method.** The Answer's derivative identity `∂Π¹/∂ρ₂ = −∫ v(f − (T − t)f_t)(∫₀ᵗ F_ρ) dt` is proved in difference form, `Π¹(ρ₁,ρ₂') − Π¹(ρ₁,ρ₂) = −∫₀ᵀ v(f − (T − t)f_t) G(t) dt` with `G(t) = ∫₀ᵗ [F(s,ρ₂') − F(s,ρ₂)] ds`, so no differentiation under the integral sign is needed; the book's derivative condition `d/dρ ∫₀^τ F ≥ 0` is used through monotonicity. Mean preservation (`d/dρ ∫₀ᵀ F = 0`) is NOT needed for (i): the boundary term at `T` vanishes because of the factor `T − t`. Requires `f(·, ρ₁)` differentiable on `[0, T]` with continuous derivative and `F(·, ρ)` continuous. `rk_ibp`, `rk_G_nonneg`, `exercise_10_6_i`; strict version `exercise_10_6_i_strict`; a smooth family satisfying all assumptions, `exercise_10_6_i_instance`.

24. **Exercise 10.6 (i), "(as is the case for the uniform distribution)" (p. 397).** Valid for a uniform density whose lower endpoint is `0` (as in `exercise_10_6_i_instance`, uniform on `[0, 3]`), but FALSE for a uniform density with lower endpoint `a > 0`: such a density jumps up at `a`, the integration by parts acquires the boundary term `(T − a)G(a)/(b − a) ≥ 0`, and the conclusion can fail. Counterexample (`T = 4`): firm 1 uniform on `[1, 3]` (so `f − (T − t)f_t = f ≥ 0` wherever `f` is differentiable); rival family `F(t, ρ) = (1 − ρ)U[1,3] + ρ((1/5)U[0,1] + (4/5)U[7/4,3])`, with `F(0,ρ) = 0`, `F(4,ρ) = 1`, monotone for `ρ ∈ [0,1]`, `d/dρ ∫₀^τ F = G(τ) ≥ 0` on `[0, 4]` and `G(4) = 0` (a mean-preserving increase in risk); yet `Π¹(0, ρ₂) = v(7/6 + (19/240)ρ₂) − C(0)` is strictly INCREASING in `ρ₂`. `exercise_10_6_i_uniform_fails`, `rk_ce_payoff`, `rk_ceG_nonneg`. (The book's own safe/risky example is consistent: there the rival's spread is symmetric, `claim_10_2_k`.)

25. **Answer to Exercise 10.6 (ii) (p. 417).** Both steps need the STRICT version of (i): "`d/dρ*[Π¹(ρ*,ρ*)] = ∂Π¹/∂ρ₂(ρ*,ρ*) < 0` from (i)" needs `∂Π¹/∂ρ₂ < 0` (and joint differentiability), and "`Π¹(ρ̃,ρ̃) − Π¹(ρ̃,ρ*) ≥ 0`, which implies from (i) that `ρ̃ ≤ ρ*`" needs `Π¹(ρ̃, ·)` strictly decreasing; with the weak inequality of (i) the conclusion fails (a family not depending on `ρ`: every `ρ` is a symmetric equilibrium and a joint maximiser, e.g. `ρ* = 0 < 1 = ρ̃`). The revealed-preference argument needs no concavity. `exercise_10_6_ii_local`, `exercise_10_6_ii`, `exercise_10_6_ii_weak_fails`; concrete smooth instance with `ρ̃ = 14/307 < ρ* = 1/10`, `exercise_10_6_ii_instance`.

26. **Safe/risky example (p. 397).** The example computes as stated (monopolist `2.5v` either way; `SS = 4v/3`, `SR = 23v/18`, `RS = 29v/18`, `RR = 3v/2`): risky is strictly dominant and imposes a negative externality. It does not by itself show socially excessive risk in profit terms: both risky (`3v/2` each) is better for both firms than both safe (`4v/3`). The payoff is formalised as `∫ v(4 − t) f₁(t)(1 − F₂(t)) dt` (independent dates, ties of probability zero). `claim_10_2_k`, `claim_10_2_k_pareto`.

27. **Footnote 15 (p. 397)** is made precise as strict convexity of `t ↦ e^{−rt}` (every two-point mean-preserving spread strictly raises the expected discounted value) and, for the example's distributions with `r > 0`, `(1/3)∫₀³ e^{−rt} dt > ∫₁² e^{−rt} dt`. `footnote_10_15`.

28. **Footnote 13 (pp. 396-397)**: `λh(x/λ) → x h'(0)` as `λ → ∞` is proved for `h(0) = 0` and `h` differentiable at `0` with finite `h'(0)` (with Exercise 10.5's `h'(0) = +∞` the limit is infinite). The claims that this "leads to very fast innovation" and that monopoly then persists for nondrastic innovations (Fudenberg-Tirole 1986) are left OPEN. `footnote_10_13`.

29. **Footnote 24 (p. 400)** is informal; it is formalised in a bargaining model of our choice (symmetric Nash bargaining over the licensing surplus), where the licensor's payoff strictly decreases in the licensee's status-quo payoff. `footnote_10_24`.

30. **Experience model (p. 398)**: the survival probability with time-varying hazard `λ(t) = h(ω(t))` is proved to be `exp(−∫₀ᵗ λ)` (unique solution of the hazard equation) for continuous `λ`. **Information-lag race (p. 399)**: only the monopoly-pace claim ("absent impatience, one unit per period") is formalised, as `2k c₁ < k c₂`; the equilibrium description is OPEN. `claim_10_2_experience`, `claim_10_2_n_monopoly_pace`.

## §10.5: strategic adoption of new technologies, Exercises 10.7-10.8

31. **§10.5.1, p. 402: the value `V`.** Tirole sets `V = (c̄ − c̲)/r` and says the sole adopter makes "Bertrand profit `c̄ − c̲` per unit of time". With demand `D` the flow is `(c̄ − c̲)D(c̄)`, so the text normalises `D(c̄) = 1`; in general `V = (c̄ − c̲)D(c̄)/r` (§10.1's `Vᶜ`). The text's "nondrastic" here is `c̄ ≤ pᵐ(c̲)` (p. 391 uses the strict inequality); both give the same profit. Theorem: `claim_10_5_model`.

32. **§10.5.1, p. 402: existence of `t^c`.** "`V = C(t^c)`" needs `C(T) < V` at some date (the cost eventually low), which the text leaves implicit; uniqueness comes from `C` strictly decreasing. Theorem: `claim_10_5_a`. Figure 10.1's `L(t) → 0` uses `C ≥ 0` (`figure_10_1`).

33. **§10.5.1, p. 403: `t^m`.** The first-order condition characterises `t^m` as the unique global maximiser under `C' < 0` and `C'` strictly increasing (Tirole's `C'' > 0`, with `C'` continuous), imposed on the dates `t ≥ 0`; existence needs `|C'(T)| < r(V − C(T))` at some date `T`. Theorems: `claim_10_5_d`, `ta_max_of_root`, `figure_10_1_instance` (`C(t) = C₀e^{−at}`).

34. **§10.5.1, p. 403, fn 35: the continuous-time equilibrium.** Not formalised (OPEN): it needs Fudenberg-Tirole (1985) mixed strategies. The preemption argument is proved as the leader/follower inequalities (`claim_10_5_b`).

35. **§10.5.2, p. 403: modelling of perfect equilibria.** Subgame perfection is formalised for symmetric stationary Markov profiles (`TaSymSPE`); against a Markov rival play is deterministic, so a deviation (pure strategy) is summarised by the deviator's adoption date in each subgame. The game is stated with a general leader gain `a` and follower loss `b` (Tirole: `a = b = 1`); `Π > 1` is not needed. Theorems: `claim_10_5_f`, `claim_10_5_g`, `claim_10_5_h`, `footnote_10_36`, `claim_10_5_i`.

36. **Answer 10.7, p. 417: misprint.** The Answer prints `Π¹ + Π² = t + (Δs̄)²/3t`; the true sum is `t + (Δs̄)²/9t` (the conclusion "`≃ t` for small `Δs̄`" is unaffected). Theorems: `exercise_10_7`; counterexample `answer_10_7_printed_false` (`t = Δs̄ = 1`: `10/9`, not `4/3`).

37. **Answer 10.7, p. 417: the follower's incentive.** The exact gain from following is `((1 + r)/r)(Δs̄/3 − (Δs̄)²/18t) − C`; the exercise's `C < Δs̄(1 + r)/3r` makes it positive only to first order. Theorems: `answer_10_7_follow`; counterexample `answer_10_7_follow_printed_false` (`t = Δs̄ = r = 1`, `C = 3/5`: the follower never follows).

38. **Exercise 10.7, p. 404: "fits exactly the late-adoption paradigm".** The location model is §10.5.2's game with `Π = t/2`, leader gain `a = Δs̄/3 + (Δs̄)²/18t` and follower loss `b = Δs̄/3 − (Δs̄)²/18t`, so `a = b` only to first order. The delayed-adoption equilibrium needs `a < C < b(1 + r)/r`; the exercise omits `C > a` (the analogue of `C > 1`). Theorems: `exercise_10_7_flows`, `exercise_10_7_paradigm`; `exercise_10_7_paradigm_instance` (`C = 1/2` works; `C = 1/10` satisfies the exercise's assumptions but the delayed profile is not subgame perfect).

39. **Exercise 10.7: uniqueness region.** Ch 7's `lcg_nash_iff` needs both `K`'s positive (`Δs̄ < t`); the unique equilibrium is proved on the exercise's whole region `Δs̄/3 < t` (`ta_lcg_nash_iff`, `exercise_10_7_eqm`). The Answer does not treat the proprietary part; proved as `exercise_10_7_proprietary`.

40. **Answer 10.8 (ii), p. 418.** `T₁ᶠ > T₂ᶠ` needs `Π₁ᵈ > 0` ("the incumbent already makes a profit before adopting"); with `Π₁ᵈ = 0` the dates coincide. Theorems: `exercise_10_8_ii`, `exercise_10_8_ii_weak`.

41. **Exercise 10.8 (iv) and Answer 10.8 (iv).** False as printed under the exercise's stated assumptions; see the closing-pass item on Exercise 10.8 (iv) below (`exercise_10_8_iv_printed_false`, corrected `exercise_10_8_iv`).

42. **Answer 10.8 (v), p. 418: wording.** "The old technology enables the entrant to produce at cost `c̄`" is read as the incumbent's old technology; formalised as: the incumbent's flow profit does not depend on its own adoption, so it never adopts. Theorem: `exercise_10_8_v`.

## §10.6-§10.7: network externalities, standardization and compatibility

43. **§10.6.1, p. 406, footnote 44: scope.** The footnote's claim ("with immediate response to the other user's switch it is a weakly dominant strategy not to initiate the switching process") is made in the discussion of excess momentum; it holds when `u(2) > v(2)` (weak dominance of "do not initiate, follow", strict against a non-initiator) and fails when `v(2) > u(2)` (initiating against a follower is strictly better). The game with immediate response is modelled as a strategy `(initiate, follow)`. Theorems: `footnote_10_44`, `footnote_10_44_inertia`.

44. **§10.6.1, p. 407: "the fourth strategy is dominated".** Proved against every cutoff profile `θ* ≤ θ**` (weakly, strictly when `θ* < θ**` and `v_θ(1) < v_θ(2)`), not against arbitrary opponent strategies. The text omits a fifth pure strategy (wait; switch at date 2 iff the other did NOT switch at date 1); it is never better than both strategies 1 and 3 against cutoff profiles. The equilibrium notion `NeBWEqm` checks all five pure strategies. Theorems: `claim_10_6_c`, `claim_10_6_c_fifth`.

45. **§10.6.1, p. 407: incentive compatibility.** "An equilibrium behavior must take this form" is proved as monotonicity in `θ` of the gains of strategy 2 over 1 and of 3 over 2 against cutoff profiles; this needs, besides Tirole's `v_θ(2) − u_θ(1)` increasing, `v_θ(2) − u_θ(2)` and `v_θ(1) − u_θ(2)` nondecreasing. Theorem: `claim_10_6_d`.

46. **§10.6.1, p. 407: existence of the equilibrium of Figure 10.2.** Asserted in the text. Proved under `NeBWHyp`: Tirole's hypotheses plus continuity of `u_θ(q)`, `v_θ(q)` in `θ`, positive network externalities for every `θ`, and the two added monotonicity hypotheses of item 45; instance `u_θ(1) = 1 − θ`, `u_θ(2) = 2 − θ`, `v_θ(1) = 2θ − 1/2`, `v_θ(2) = 2θ + 1/2`. The solution concept is made explicit: interim optimality of every type among all pure strategies plus date-2 sequential rationality (`NeBWPBE`). (10.2) and (10.3) are also proved necessary in any equilibrium with interior cutoffs (continuity). Theorems: `claim_10_6_f`, `figure_10_2`, `ne_bw_pbe_of`, `ne_bw_instance`, `eq_10_2_eqm`, `eq_10_3_eqm`.

47. **§10.6.1, p. 407: consequences of (10.3).** `u_{θ**}(2) > v_{θ**}(1)` needs `θ** > θ*` and `v_{θ**}(2) > v_{θ**}(1)`; `v_{θ**}(2) > u_{θ**}(2)` needs in addition `θ* > 0` (with `θ* = 0` (10.3) gives equality). Theorem: `claim_10_6_e`.

48. **§10.6.1, p. 407: excess inertia.** "Both users just below `θ**`" made precise: there is `ε > 0` such that types in `(θ** − ε, θ**)` play the bandwagon strategy, neither switches, and each strictly prefers joint switching; uses continuity of `v_θ(2) − u_θ(2)`. Theorem: `claim_10_6_g`.

49. **§10.6.2, p. 409: Katz-Shapiro uniqueness and "total output higher in the compatible case".** Cited under unstated assumptions on `v`. Proved for linear `v(q) = v₀ + βq` with `1 + v₀ − c > 0`: unique incompatible fulfilled-expectations equilibrium for `0 ≤ β < 1`, unique compatible one for `0 ≤ β < 3/2`, compatible total strictly higher for `0 < β < 1`; for `1 ≤ β < 2` the incompatible equilibrium is not unique (footnote 50's Cournot multiplicity). General `v`: OPEN. Theorems: `claim_10_6_i_incompat`, `claim_10_6_i_compat`, `claim_10_6_i_total`, `footnote_10_50`.

## §10.8: patent licensing and research joint ventures, Exercises 10.9-10.10

50. **§10.8.2.1, p. 411, Exercise 10.9: participation constraint and uniqueness.** The book states the optimal contract `{A = Πᵐ(c̲) − Πᵐ(c̄), R = 0}` without writing the licensee's constraint. Formalised with the licensee's option to keep the old technology: effective cost `min(c̲ + R, c̄)`, accept iff `Πᵐ(min(c̲ + R, c̄)) − A ≥ Πᵐ(c̄)`; the contract is then globally optimal over all `(A, R)` (any sign of `R`), assuming only that `pᵐ` is a monopoly price function and `D(pᵐ(c̄)) ≥ 0`. "The optimal contract includes `R = 0`" in the sense that EVERY optimal contract has `R = 0` needs in addition a unique monopoly price at `c̲`, `pᵐ(c̲ + R) ≠ pᵐ(c̲)` for `R ≠ 0`, and `Πᵐ(c̄) < Πᵐ(c̲)` (linear-demand instance proved). The phrase "difference in profit between using the new and the old contract" is read as "technology" (wording slip). Theorems: `claim_10_8_a`, `exercise_10_9`, `exercise_10_9_instance`.

51. **§10.8.2, p. 411: drastic "below `c̄`".** p. 411 defines drastic by `pᵐ(c̲) < c̄`, p. 391 by `pᵐ(c̲) ≤ c̄`; the results use Ch 10's `IsDrastic` (`≤`), which covers both. Theorems: `claim_10_8_d`, `claim_10_8_f_drastic`.

52. **§10.8.2.1, p. 412: the auction.** The first-/second-bid auction is represented by each manufacturer's willingness to pay `Πᵐ(c̲) − 0` (profit as exclusive licensee in Ch 5's Bertrand equilibrium minus the Bertrand-paradox profit `0`); the auction game itself is not modelled. The Bertrand bridges are for two manufacturers (Ch 5's duopoly); the industry-profit bound holds for any finite set. Theorems: `claim_10_8_d`, `lic_industry_le`.

53. **§10.8.2.2, p. 412: royalty licensing "Pareto dominates".** Precisely: the Cournot equilibria with royalty `c̄ − c̲` coincide with those without; the licensee is indifferent and the licensor strictly gains `(c̄ − c̲)q₂` when `q₂ > 0`. Theorems: `claim_10_8_e`, `claim_10_8_e_linear`.

54. **§10.8.2.2, p. 412: "this must also be the case for almost-drastic innovations".** Informal (continuity). Proved precisely in linear Cournot `P = a − Q`: fixed-fee licensing changes industry profit by `(c̄ − c̲)(2(a − c̲) − 5(c̄ − c̲))/9`, so it lowers industry profit iff `c̄ − c̲ > 2(a − c̲)/5` (with nondrastic `c̄ − c̲ ≤ (a − c̲)/2`) and raises it iff `0 < c̄ − c̲ < 2(a − c̲)/5` (Katz-Shapiro's "very similar costs"). The general-demand continuity statement is proved in the closing pass (`claim_10_8_f_almost_drastic`). Theorem: `claim_10_8_f_linear`.

55. **Exercise 10.10, p. 413: hypotheses and "ε small".** Proved under Fréchet differentiability of industry profit `Π¹ + Π²` at `(c̄, c̄)`, the symmetry `Π²(c₁, c₂) = Π¹(c₂, c₁)` and the strict sign `d/dc[Π¹(c, c) + Π²(c, c)] < 0` (the exercise's assumption); "ε small" is "for all sufficiently small `ε > 0`". The stated sufficient condition (stable Cournot equilibrium, downward-sloping industry marginal revenue) is not formalised; linear Cournot is the instance. Theorems: `exercise_10_10`, `exercise_10_10_instance`, `exercise_10_10_linear`.

56. **p. 413: privately vs socially desirable licensing.** `claim_10_8_g` needs a nonincreasing inverse demand and nonnegative output; it is stated as "output does not fall and industry profit does not fall (rises) ⇒ welfare does not fall (rises)". The text's "the converse does not hold; socially desirable licensing may not occur" is not what footnote 55 shows (footnote 55 shows that licensing can be socially UNdesirable); the converse is proved separately: in linear Cournot with `2(a − c̲)/5 < c̄ − c̲ ≤ (a − c̲)/2` licensing lowers industry profit but raises welfare by `(c̄ − c̲)(8(a − c̲) − 11(c̄ − c̲))/18`. Theorems: `claim_10_8_g`, `claim_10_8_g_converse`, `claim_10_8_g_converse_instance`.

57. **Footnote 55, p. 413: one-sided derivative.** The derivative of welfare at `c₂ = pᵐ(c₁)` is the LEFT derivative (for `c₂ ≥ pᵐ(c₁)`, `q₂ ≡ 0` and welfare is constant); proved with continuous `P` and left derivatives of `q₁`, `q₂`, plus the consequence that welfare is strictly lower for `c₂` just below `pᵐ(c₁)`. Linear Cournot instance: `q₁' = 1/3`, `q₂' = −2/3`, derivative `(pᵐ(c₁) − c₁)/3 > 0`. Theorems: `footnote_10_55`, `footnote_10_55_instance`.

58. **§10.8.3, p. 413: units in "`Πᵈ > K`".** `Πᵈ` is a duopoly profit and `K` a lump-sum R&D cost; formalised in present-value units (`Πᵈ/r > K` with flow `Πᵈ`) and a per-period fee `f` worth `f/r`; both firms gain (weakly) iff `0 ≤ f/r ≤ K`, strictly for `0 < f/r < K`, joint gain exactly `K`. Theorem: `claim_10_8_i`.

59. **§10.8.4, p. 414: Bertrand RJV and footnote 56.** Made precise: the ancillary restraint is a per-unit royalty `ρ = pᵐ(c̲) − c̲` paid to the venture (needs `D(c̲) > 0`, `D(pᵐ(c̲)) > 0` and Ch 5's demand assumptions); footnote 56 as: if industry gross profit is the same `G` in every race outcome, the joint payoff `G − x₁ − x₂` is uniquely maximised at zero R&D. Theorems: `claim_10_8_k`, `footnote_10_56`.

## Closing pass: OPEN items resolved

60. **Exercise 10.8 (iv) and Answer 10.8 (iv)** (pp. 404, 418). The book says that under
   `Π₁ᵈ + Π₂ᵈ ≤ Π₁ᵐ`, `Π₁ᵈ < Πᵈ < Π₂ᵈ` (and `C` decreasing, convex, high at 0) the incumbent
   preempts the entrant, at the date `T₂` where `L₂(T₂) = F₂(T₂)`. With the leader/follower
   payoffs on `[0, T₂ᶠ]` (`ta8L₁`, `ta8F₁`, `ta8L₂`, `ta8F₂`; the follower adopts at its optimal
   following date of Exercise 10.8 (ii)), the gap between the incumbent's and the entrant's
   gains from leading is `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ`, where
   `Δ = [G₁(T₁ᶠ) − G₁(T₂ᶠ)] + (Π₂ᵈ − Πᵈ)(e^{−rT₂ᶠ} − e^{−rT₁ᶠ})/r ≥ 0`, strictly positive when
   `Π₁ᵈ > 0` (`exercise_10_8_iv_gap`). So the claim is false as printed: if `Π₁ᵈ > 0` and the
   efficiency effect binds (`Π₁ᵈ + Π₂ᵈ = Π₁ᵐ`), the entrant's gain from leading strictly
   exceeds the incumbent's at every date and the entrant reaches its indifference date first
   (`exercise_10_8_iv_entrant_first`; instance `r = 1`, `C = 4e^{−t}`, `Π₀ᵐ = 1`, `Π₁ᵐ = 4`,
   `Π₁ᵈ = 1`, `Πᵈ = 2`, `Π₂ᵈ = 3`: `exercise_10_8_iv_printed_false`). A sign condition on
   `Πᵈ − Π₁ᵈ − Π₂ᵈ` alone does not rescue it (`Δ` contains `G₁(T₁ᶠ) − G₁(T₂ᶠ) > 0` and the
   entrant's loss term). True statement: if `Π₁ᵈ = 0` (so `T₁ᶠ = T₂ᶠ`) and `Π₂ᵈ < Π₁ᵐ`, then at
   every date `t < T₂ᶠ` at which the entrant would be willing to lead the incumbent strictly
   gains from leading; at the entrant's indifference date `t₂` the incumbent strictly prefers
   to adopt, and (if no firm wants to adopt at date 0) the incumbent's indifference date lies in
   `(0, t₂)` (`exercise_10_8_iv`, instance `exercise_10_8_iv_instance`). In general the
   incumbent preempts iff the efficiency term exceeds `Δ` at the entrant's indifference date.
   Departure: "preempts" is formalised through the first indifference dates `Lᵢ = Fᵢ` on
   `[0, T₂ᶠ]`; the continuous-time equilibrium strategies (Fudenberg-Tirole) are not formalised.

61. **§10.8.2.2, p. 412, "also for almost-drastic innovations".** Made precise (departure) as a
   continuity statement for general demand: if the two firms' profits with and without
   licensing are continuous in the old cost `c̄` from the nondrastic side at the drastic
   boundary `c̄₀ = pᵐ(c̲)`, where licensing strictly lowers industry profit, then for all
   `c̄ ≤ c̄₀` near `c̄₀` licensing strictly lowers industry profit and no fixed fee makes both
   firms even weakly better off (`claim_10_8_f_almost_drastic`). The continuity of equilibrium
   profits is a hypothesis (Tirole does not state it); linear Cournot instance with the explicit
   neighbourhood `(c̲ + 2(a − c̲)/5, (a + c̲)/2]` (`claim_10_8_f_almost_drastic_linear`, agreeing
   with `claim_10_8_f_linear`).

62. **§10.2.1, p. 396, large-scale technologies `λh(x/λ)`.** "Preemption dominates: `x₁* > x₂*`"
   (cited from Fudenberg-Tirole 1986) is proved only for the concrete `h = √·`
   (`λh(x/λ) = √(λx)`, `prSqrtFamily`) and at interior equilibria (departure): with a strict
   efficiency effect `Πᵈ(c̄,c̲) + Πᵈ(c̲,c̄) < Πᵐ(c̲)` (our reading of "nondrastic") and
   `Πᵈ(c̲,c̄) > 0`, for every `λ > [2rβN + 3N²]/(β²Πᵈ(c̲,c̄))`, `β = (Πᵐ(c̲) − Πᵈ(c̄,c̲) −
   Πᵈ(c̲,c̄))/r`, `N = Πᵐ(c̄) + Πᵈ(c̲,c̄) − Πᵐ(c̲)`, every interior Nash equilibrium has
   `x₁* > x₂*` and the incumbent wins with probability above `1/2` (`claim_10_2_i`; an
   equilibrium instance `claim_10_2_i_instance`). Existence of equilibria for every large `λ`
   and general concave `h` are not proved.

63. **Footnote 13, p. 397, "very fast innovation".** Made precise (departure) for `h = √·`: for
   every level `M` and every `λ > (2rM + 2M²)/Πᵈ(c̲,c̄)`, at every equilibrium in which the
   entrant does research the total discovery hazard exceeds `M` (so the expected discovery date
   `1/(h₁ + h₂)` tends to 0 as `λ → ∞`) (`footnote_10_13_fast`).

64. **Exercise 10.8 (v), p. 404, open-ended part ("an alternative specification of payoffs that
   leads to adoption ... by the entrant first").** Made precise in the timing game of (iv)
   (module `AdoptionEntrantFirst`). Modelling choices: the gains from leading are
   `G₁ = L₁ − F₁`, `G₂ = L₂ − F₂` on `[0, T₂ᶠ]` with the followers adopting at their optimal
   following dates of (ii) (`ta8G₁`, `ta8G₂`); "firm i adopts first" (`Ta8First`) means that its
   first date of willingness to lead (`Gᵢ ≥ 0`) comes while the rival has never been willing to
   lead (Fudenberg-Tirole preemption; the continuous-time equilibrium strategies are still not
   formalised); "drastic" means `Π₁ᵈ = 0` (a preempted incumbent earns nothing), "nondrastic"
   `Π₁ᵈ > 0`. Results: `G₁ − G₂ = (Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(e^{−rt} − e^{−rT₂ᶠ})/r − Δ` with the
   faster-second handicap `Δ = 0` if drastic and `Δ > 0` if nondrastic (`exercise_10_8_v_gap`,
   `exercise_10_8_v_delta`). Drastic, no firm wanting to adopt at date 0, `T₂ᶠ > 0`: the entrant
   adopts first iff the efficiency effect fails (`Π₁ᵐ < Π₁ᵈ + Π₂ᵈ`), the incumbent iff it holds
   strictly, and the gains coincide if it binds (`exercise_10_8_v_entrant_first_iff`; the
   entrant's gain turns positive before `T₂ᶠ` because `G₂'(T₂ᶠ) = (Πᵈ − Π₂ᵈ)e^{−rT₂ᶠ} < 0`,
   `ta8_entrant_gain_pos_before`). Nondrastic: the entrant's gain exceeds the incumbent's at
   every date of `[0, T₂ᶠ]` iff `(Π₁ᵐ − Π₁ᵈ − Π₂ᵈ)(1 − e^{−rT₂ᶠ})/r < Δ`
   (`exercise_10_8_v_dominance_iff`), and then the entrant adopts first
   (`exercise_10_8_v_nondrastic`), in particular whenever the efficiency effect fails or binds
   (`exercise_10_8_v_no_efficiency`). This dominance condition is sufficient, not necessary, for
   entrant-first, and with `Π₁ᵈ > 0` no condition on the flow profits alone characterises who is
   first: under a strict efficiency effect the entrant is first in
   `exercise_10_8_v_handicap_instance` and the incumbent in
   `exercise_10_8_v_nondrastic_incumbent_instance` (the exact nondrastic criterion depends on the
   cost path through `T₁ᶠ`, `T₂ᶠ`, `Δ`; left as the gap identity). The Answer's `c̄` case, where
   the incumbent's own adoption gains nothing (`Π₁ᵐ = Π₀ᵐ`, `Π₁ᵈ = Πᵈ`, so (ii)'s following date
   does not exist), stays outside the `Ta8First` model and is covered by `exercise_10_8_v`
   (instance `exercise_10_8_v_cbar_instance`).
