# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names (relative to
`TIO.ProductDifferentiation`). Page references are to the printed book (Tirole, *The Theory of
Industrial Organization*, MIT Press, 1988). Items marked "misprint", "book wrong" or "false as
printed" are errors in the printed text; the others are departures that make an informal claim
precise or state hypotheses explicitly.

## Chapter introduction and §7.1.1.1: the linear city, price competition, Exercise 7.1

1. **Free entry (p. 278), departure.** The book says that when the zero-profit condition gives a noninteger number of firms, "the actual solution ... is the integer closest to but not exceeding the real number calculated". This is pinned down for a strictly decreasing per-firm profit `prof` with `prof(n*) = 0`, `n* ≥ 0`, and the free-entry condition "active firms make nonnegative profit, one more entrant would lose": the free-entry numbers are exactly `⌊n*⌋`. Theorems: `claim_7_0_a`, `claim_7_0_a_instance`.

2. **Equation (7.3) (p. 280), correction.** The book prints `p₁ᶜ = p₂ᶜ = 0` for identical locations. With unit cost `c` (not normalised; (7.1) reads `c + t`) the Bertrand price is `c`: `eq_7_3` proves `(c, c)` is the unique equilibrium (via `TIO.ShortRunPriceCompetition.claim_5_1_c`). As printed the claim is false whenever `c > 0` and `D(0) > 0`: `eq_7_3_printed_false`, `eq_7_3_printed_false_instance` (covered market `D ≡ 1`, `c = 1`).

3. **Covered market and ties, departure.** The price games are formalised with covered-market demands (Tirole's assumption that `s̄` is large): a firm's demand is the length of the set of consumers whose generalized cost is weakly lowest there (`coveredDemand`); the null set of indifferent consumers counts for both firms. For the general-location equilibrium the finite-`s̄` game is also treated: (7.7)-(7.8) is a Nash equilibrium whenever `s̄ ≥ c + 3t` (`claim_7_1_g_sbar`). At a common location the tie rule is Chapter 5's equal split (`claim_7_1_d_demand` matches off ties).

4. **"Which always exists" (p. 281), departure.** Pinned down as: quadratic costs, `t > 0`, `a, b ≥ 0`, `a + b < 1`; then (7.7)-(7.8) is the unique Nash equilibrium of the covered-market price game with global best responses (`claim_7_1_g`, `eq_7_7`, `eq_7_8`), with interior demands `(3 ± (a − b))/6` (`claim_7_1_g_demands`). At `a + b = 1` (common location) the game is Bertrand instead (`eq_7_3`).

5. **Quadratic profits "concave" (p. 280), departure.** Proved: demands are continuous in prices and the profit `(p₁ − c)D₁` with `D₁` from (7.5) (the interior region) is concave (`claim_7_1_f`); the global (clamped) profit is not claimed concave; global optimality of the equilibrium best responses is proved instead (`lcg_br_interior`, `claim_7_1_g`).

6. **Linear costs, interior locations (p. 280), departure.** Discontinuity is proved at `p̂ = p₂ − t(1 − a − b)` for `b > 0` (demand `1` below `p̂`, at most `1 − b` above), the profit is discontinuous when `p̂ ≠ c` and then not concave (`claim_7_1_e`, `claim_7_1_e_nonconcave`). The d'Aspremont-Gabszewicz-Thisse nonexistence result and footnote 5's mixed-strategy existence (Dasgupta-Maskin) are only cited: OPEN.

## §7.1.1.2: product choice, Exercise 7.2

7. **Location game strategy space (p. 281), departure.** Tirole supposes "without loss of generality" that `0 ≤ a ≤ 1 − b ≤ 1` and concludes from `dΠ¹/da < 0` that the equilibrium has maximal differentiation. Formalised twice: (i) Tirole's game, firm 1 choosing `a ∈ [0, 1 − b)` given `b` and firm 2 `b ∈ [0, 1 − a)` given `a`, each maximising its stage-2 equilibrium profit: among `a, b ≥ 0`, `a + b < 1`, `(a, b)` is an equilibrium iff `a = b = 0` (`claim_7_1_h`, `IsLocationEqm`); (ii) the game on all of `[0, 1]²`, with leapfrogging allowed and the Bertrand profit `0` (`eq_7_4`) at a common location: the equilibria are exactly the two extreme configurations, firm 1 at `0` and firm 2 at `1` or the reverse (`claim_7_1_h_full`, `fullLocPayoff`, `loc_fullPayoff_self`). The common-location payoff is a modelling choice: at a common location the covered-market demand of `LinearCity` counts all consumers for both firms at equal prices, so the stage-2 game there is taken to be Chapter 5's Bertrand game (equal split), as in `eq_7_3`.

8. **"`dΠ¹/da < 0`" (p. 281), pinned down.** For `t > 0`, `a, b ≥ 0`, `a + b < 1` the derivative of the reduced form (7.9), and of the true stage-2 equilibrium profit, is `−t(3 + a − b)(1 + 3a + b)/18 < 0` (`claim_7_1_h_deriv`); the envelope step is proved as `∂Π¹/∂p₁ = 0` at `p₁ᶜ` together with the full chain-rule value (`claim_7_1_h_envelope`).

9. **Demand effect "positive if `a ≤ 1/2`, using `1 − b ≥ a`" (p. 281), pinned down.** On the region `a + b < 1` where (7.10) is defined, `3 − 5a − b > 2 − 4a ≥ 0`, so (7.10) is strictly positive for every `a ≤ 1/2` (no `b ≥ 0` needed); (7.11) is negative for `b ≥ 0` and, for `a, b ≥ 0`, exceeds (7.10) in absolute value (`claim_7_1_i`).

10. **Social optimum (p. 282), pinned down.** Tirole argues by symmetry and "each firm serves half the market". Proved over all pairs of locations in `[0, 1]`, consumers going to the nearer firm: with quadratic costs the total transport cost is `≥ t/48` with equality exactly at `{1/4, 3/4}`, against `t/12` at the market locations `0, 1` (`claim_7_1_j`); with linear costs `≥ t/8`, equality exactly at `{1/4, 3/4}`, market `t/4` (`claim_7_1_j_linear`). The statement that pricing does not affect total surplus (covered market, inelastic demand) is left verbal.

11. **Exercise 7.2, "costs do not differ too much" (p. 282), pinned down** as `|c₁ − c₂| < 3t`; under it the Nash equilibrium of the covered-market game (global best responses) is unique and both market shares are in `(0, 1)` (`exercise_7_2_i`). Uniqueness covers the case `t ≤ |c₁ − c₂| < 3t`, which the common-cost `lcg_nash_iff` (positive `K`s) does not cover; it is proved from the full best-response correspondence `ci_lcg_br_char`.

12. **Exercise 7.2 (iii), departure.** The decomposition of the first-stage derivative into `0·∂pᵢ/∂cᵢ` (envelope), the direct effect `−Dᵢ < 0` and the strategic effect `(pᵢ − cᵢ)(∂pⱼ/∂cᵢ)/2t > 0` (`∂pⱼ/∂cᵢ = 1/3`) is proved for any investment cost `φ` differentiable at `cᵢ` (`exercise_7_2_iii`); Tirole's `φ' < 0`, `φ'' > 0` play no role in it and are not assumed.

## §7.1.2: the circular city, Exercises 7.3-7.4

13. **Salop demand and equilibrium (p. 283).** Tirole derives `Dᵢ = (p + t/n − pᵢ)/t` and `p = c + t/n` from the first-order condition. What is true: the formula is firm `i`'s global demand only for `p − t/n < pᵢ ≤ p + t/n` with `(pᵢ + p + t/n)/2 ≤ s̄` (`claim_7_1_k_demand`); below `p − t/n` demand jumps (firm `i` takes neighbours' whole turf). `c + t/n` is nevertheless a global best reply under `c + 3t/(2n) ≤ s̄` (`claim_7_1_k`), and it is the unique symmetric equilibrium price with `p + t/n ≤ s̄` (`claim_7_1_k_unique`). Departure in modelling: ties count for firm `i` (a null set); firm `i` is placed at `0` and rotation symmetry is used to reduce the symmetric equilibrium to one best-reply condition (`IsBestResp`).

14. **Free entry with real `n` (pp. 283-285).** As in the text, the zero-profit stage treats `n` as real (`claim_7_1_l`, `exercise_7_3_free_entry`, `exercise_7_4_d`, `footnote_7_7`); the price equilibria are proved for integer `n ≥ 2`.

15. **"Does not increase as rapidly as t" (p. 284).** Pinned down as: average transport cost `√(tf)/4 = t·√(f/t)/4` with `√(f/t)` strictly decreasing in `t` (`claim_7_1_m`).

16. **Footnote 7 (`tx^α`).** Pinned down as: with the symmetric first-order-condition markup `2αt/(2n)^α` (which is `t/n` at `α = 1` and `t/n²` at `α = 2`), the zero-profit number of firms `nᶜ` and the planner's optimum `n*` satisfy `(nᶜ)^{α+1} = 2(α + 1)(n*)^{α+1}`, so `nᶜ > n*` for every `α > 0`, with `n*` the global minimiser of the planner's cost (`footnote_7_7`). The markup is a GLOBAL symmetric price equilibrium (every deviation, covered market `c + 2αt/(2n)^α + t(1/2n)^α ≤ s̄`, `n ≥ 2`) for `1 ≤ α ≤ 5` (`footnote_7_7_eqm`; the key inequality `v(2α − v^α + |v − 2|^α) ≤ 2α`, `alpha_key`, is proved from Bernoulli's inequality on `[k, k + 1]`, `k = 1, …, 4`). It is NOT an equilibrium for every `α`: at `α = 7`, `n = 2`, `t = 1`, `c = f = 0`, `s̄ = 1`, raising the price by `1/500` and keeping the consumers within `1/12` pays (`footnote_7_7_fails`); for large `α` the market-stealing incentive vanishes and the raise-price deviation wins. So the footnote's "too many products for any `α > 0`" holds, as a statement about this equilibrium, for `α ∈ [1, 5]`; `α ∈ (0, 1)` and `α ∈ (5, 7)` remain OPEN.

17. **Exercise 7.4 "small enough that the market remains covered".** Pinned down as `f ≤ (s̄ − c)²/(2t)` (so a zero-profit `n` exists) together with the larger zero-profit root `n ≥ t/(s̄ − c)`; with `f ≥ f̄` these give the kinked equilibrium (`exercise_7_4`, `exercise_7_4_d`). The isoprofit-curve drawing is replaced by the best-reply characterisation `t/(2n) ≤ p̄ − c ≤ t/n` (`exercise_7_4_c`). The kink is stated as distinct one-sided derivatives `−1/t` and `−2/t` (`exercise_7_4_b`). The counterintuitive results are proved as signs: `pᶜ` strictly decreasing in `f` and in `t`, `nᶜ` strictly decreasing in `t` (`exercise_7_4_e`).

## §7.1.3 and §7.2: minimal differentiation, monopolistic competition

18. **Footnote 12(a), p. 286: the extended city changes the analysis.** Tirole says that if the
   city of d'Aspremont et al. is extended to `[−1, 2]` (consumers still uniform on `[0, 1]`)
   "the analysis ... is not affected", the equilibrium locations `x = 0, 1` just no longer being
   extreme. With quadratic costs and the stage-2 prices (7.7)-(7.8) (which form a price
   equilibrium for every pair of distinct locations in `[−1, 2]`, and the unique one:
   `footnote_7_12_a_price`, `lcg_nash_iff_wide`), and firms free to locate anywhere in `[−1, 2]`, the
   location equilibria are exactly the two configurations with the firms at `−1/4` and `5/4`
   (`footnote_7_12_a`). Counterexample to the printed claim: against a rival at `1`, firm 1
   earns `t/2` at `0` but `128t/243` at `−1/3`, so `(0, 1)` is not an equilibrium
   (`footnote_7_12_a_not_extremes`). The derivative `dΠ¹/da = −t(3 + a − b)(1 + 3a + b)/18`
   is negative only for `a > −(1 + b)/3`. The printed claim is true only if firms remain
   restricted to `[0, 1]` (`claim_7_1_h_full`). For location pairs with `1 ≤ |a − b| < 3`
   one firm's location advantage `t(1 − a − b)(1 ± (a − b))` is non-positive, but the
   (7.7)-(7.8) prices are still the unique covered-market equilibrium (`lcg_nash_iff_wide`,
   valid for advantages `K₁, K₂ > −2T`), so the location result rests on no choice of
   equilibrium.

19. **Hotelling's fixed-price model, p. 287 (departures).** "Firm 1 would like to move toward
   `b`" is read as toward firm 2's location `1 − b` (`b` is a distance), as the displayed demand
   shows. The step-2 value "`≃ b`" is exactly `b − ε/2` (`claim_7_1_r_move`). The uniqueness of
   the centre equilibrium is proved over all location pairs in `[0, 1]²`, not only ordered ones
   (`claim_7_1_r`). The demand with ties is pinned down as the nearest-firm set divided by the
   number of firms at the same location (`nearShare`).

20. **Footnote 18, p. 287 (departures).** The three-firm nonexistence result is proved with
   payoff = market share (`footnote_7_18`). The sequential-entry claim is proved for the third
   entrant only: given firms at `1/4` and `3/4`, its best replies are exactly `[1/4, 3/4]`
   (including the two endpoints, where it shares a location and gets `1/4` too)
   (`footnote_7_18_third`); the first two entrants' choices are OPEN.

21. **Chamberlin's property (iii), p. 287 (departure).** "Only a negligible effect" is
   formalised as "no effect" (`ChamberlinIII`), and properties (i)-(iii) are stated for
   symmetric configurations with firm `0` representative. Salop's model violates (iii) in the
   strong sense that a price cut of `t/n` by one firm strictly lowers its neighbour's demand
   (`claim_7_2_a`), an effect that does not vanish as `n` grows.

22. **Excess capacity, p. 288 (departure).** "The only output for firm `i` that can satisfy both
   conditions is `q*`" is proved under: firm `i` produces on the flat part of its residual
   demand at `p_j` with zero profit and no profitable output on the flat part, firm `j` keeps
   positive sales; then `qᵢ = q*` and `p_j = AC(q*)` (`claim_7_2_b`). Firm `j`'s own
   nonnegative profit, mentioned in the text, is not needed. Figure 7.3's `q^c < q*` is proved
   under differentiability with `P'(q^c) < 0` (`figure_7_3`).

## §7.3-§7.4: informative advertising (Butters, Grossman-Shapiro)

23. **§7.3.2.1, p. 291: Butters' cost formula is approximate.** Tirole writes
   `A(Φ) = c's = c'N ln(1/(1 − Φ))`. This holds exactly in the exponential approximation
   `1 − Φ = e^{−s/N}` (`claim_7_3_a`). With the exact probability `(1 − 1/N)^s = 1 − Φ` one has
   `c's ≤ c'N ln(1/(1 − Φ))` (`claim_7_3_a_exact`), and strictly in general: with `N = 2`, `s = 1`
   (`Φ = 1/2`) the cost is `c'`, while the formula gives `2c' ln 2 > c'`
   (`claim_7_3_a_printed_approx`). The approximation itself is pinned down as
   `(1 − 1/N)^s ≤ e^{−s/N}` (`claim_7_3_a_bound`) and `(1 − 1/N)^{κN} → e^{−κ}`
   (`claim_7_3_a_tendsto`).

24. **§7.3.2.1, p. 291: recovering the ad distribution (departure).** "One can recover the
   distribution of ads from `x(p)`" is proved in the exponential model `x(p) = e^{−σ(p)}`, `σ(p)` the
   expected number of lower-priced ads per consumer: `σ(p) = ln((p − c)/c')`
   (`claim_7_3_c_recover`). Butters' result that every price in `[c + c', s̄]` is advertised is
   cited, not proved (OPEN).

25. **§7.3.2.2, pp. 292-293: modelling choices (departure).** The two firms' ads reach consumers
   independently (implicit in the text: the common market has size `Φ₁Φ₂`); the demands are
   derived from the linear city of §7.1 with finite `s̄` (`gs_turf₁`, `gs_common₁`, ...), and
   the text's formula for `D₁` holds when `|p₂ − p₁| ≤ t` and the turf buys, `p₁ + t ≤ s̄`
   (`claim_7_3_g`).

26. **§7.3.2.2, p. 293, and footnote 27: the competitive equilibrium needs conditions on `s̄`.**
   Tirole solves the first-order conditions. The symmetric solution (7.15)-(7.16) is proved to be
   the unique symmetric FOC solution (`claim_7_3_j`) and a global Nash equilibrium of the game in
   `(pᵢ, Φᵢ) ∈ ℝ × [0, 1]` under `a ≥ t/2`, `c + √(2at) + t ≤ s̄` (the turf buys) and
   `(1 − Φ^c)(s̄ − c − t) ≤ aΦ^c` (serving the turf alone at a high price does not pay)
   (`claim_7_3_j_nash`; instance `claim_7_3_j_instance` with `t = 1`, `a = 2`, `c = 0`, `s̄ = 5`).
   Footnote 27's "guaranteed if `a` does not exceed `t/2` too much" is pinned down as: for every
   `s̄ > c + 2t` the conditions hold for all `a` in a neighbourhood of `t/2`
   (`footnote_7_27` (iii)). The threshold depends on `s̄`: with `t = 1`, `a = 2`, `c = 0`,
   `s̄ = 100` the profile `p = 2`, `Φ = 2/3` of (7.15)-(7.16) is not an equilibrium (charging
   `99` to the turf with `Φ₁ = 1` earns `32 > 4/9`; `footnote_7_27_large_sbar`). For `a ≤ t/2`,
   `p = c + t`, `Φ = 1` is an equilibrium when `s̄ ≥ c + 2t` (`footnote_7_27` (i)).

27. **§7.3.2.2, p. 293: "the price increases with `t` (but not as rapidly)".** True in
   proportional terms: multiplying `t` by `λ > 1` multiplies the margin `p^c − c = √(2at)` by
   `√λ < λ` (`claim_7_3_k_not_as_rapidly`). In absolute terms it fails when `a > 2t`
   (`dp^c/dt = √(a/2t)`): with `a = 8`, raising `t` from `1` to `4` raises the margin by `4`,
   more than the rise `3` of the full-information margin (`claim_7_3_k_absolute_false`).

28. **Footnote 28, p. 293 (departure).** "A small limitation on advertising (such as a small tax)"
   is formalised as a tax raising the cost parameter from `a` to `(1 + τ)a`, which raises the
   equilibrium profit for every `τ > 0` (`footnote_7_28`); the prohibition is `Φ₁ = Φ₂ = 0`.

29. **Footnote 29, p. 294 (departure).** The welfare function is as printed (consumers who buy
   are those reached, which requires `s̄` large); the claims are proved for `a ≥ t/2` and
   `s̄ − c > t/2` (`footnote_7_29`); "market level exceeds the social level for `a` close to
   `t/2`" is an eventually-in-a-neighbourhood statement and "too little advertising when `a` and
   `t` are small" a statement for all small `λ > 0` (`claim_7_3_l`).

## §7.5: vertical differentiation and Dixit-Stiglitz

30. **Assumption 1 violated (§7.5.1, p. 297; `claim_7_5_e`).** The book says that when
   `θ̄ < 2θ_`, firm 1 charges `c` and firm 2 charges `c + Δ̄/2` with profit `Δ̄/2`. This is false:
   given `p₁ = c`, firm 2's profit on prices `p₂ ≤ c + Δ_` is `p₂ − c` (it serves everyone), and
   the interior optimum `c + Δ̄/2` of the other branch lies below `c + Δ_` because `θ̄ < 2θ_`.
   The equilibrium has firm 2 charging the limit price `c + Δ_ = c + θ_Δs`, serving the whole
   market, with profit `Δ_ = θ_Δs`; firm 1 charges `c`, has no demand and zero profit. The
   proof also needs the lowest consumer to value the low quality at cost (`c ≤ θ_s₁`).
   Theorems: `claim_7_5_e` (corrected equilibrium), `claim_7_5_e_printed_false` (no
   `p₂ < c + Δ_`, in particular neither `c + Δ̄/2` nor `c + Δ_/2`, is an equilibrium price
   with `p₁ = c`), `claim_7_5_e_instance` (`θ_ = 2`, `s₁ = 1`, `s₂ = 2`, `c = 0`).

31. **Maximal differentiation at the boundary `θ̄ = 2θ_` (§7.5.1, p. 297; `claim_7_5_c`).**
   "Both firms make more profit when they are more differentiated" needs `Π¹ > 0`, i.e.
   `θ̄ > 2θ_` strictly. `claim_7_5_c` proves the book's characterisation under the strict
   inequality (with `θ_ ≥ 0`, `s_ < s̄`). When `θ̄ = 2θ_`, `Π¹ ≡ 0` and the pure equilibria are
   exactly the pairs in which at least one firm chooses `s̄` (including `(s̄, s̄)`):
   `claim_7_5_c_boundary`. The quality game uses the reduced-form profits; that these are the
   price-equilibrium profits (and zero for equal qualities) is `claim_7_5_c_bridge`.

32. **Domain of the vertical model.** Qualities are taken positive (`0 < s₁ < s₂`), as in
   Chapter 2, so that the participation thresholds `pᵢ/sᵢ` are defined; footnote 35's
   implication uses Assumption 1 and `θ_ ≥ 0` (`footnote_7_35`). Ties go to the high quality
   and to buying (Chapter 2's convention; measure zero).

33. **Uniqueness of the price equilibrium (§7.5.1, p. 296).** The book's derivation
   ("`pᵢᶜ = Rᵢ(pⱼᶜ)`, which implies ...") is formalised as: the interior reaction functions are
   global maximisers of the interior profits (`claim_7_5_b_reaction`) and intersect only at
   `(p₁ᶜ, p₂ᶜ)` (`claim_7_5_b_unique`); `(p₁ᶜ, p₂ᶜ)` is a Nash equilibrium for the global
   demands (`claim_7_5_b`), and under Assumptions 1-2 it is the ONLY one
   (`claim_7_5_b_unique_global`, including the boundary `θ̄ = 2θ_`, where firm 1 sells nothing:
   there firm 2 would raise any price `c + Δs` if `p₁ > c`). The proof shows `p₁ ≥ c`, that
   firm 2 can always earn `(θ_ + 2)(2θ_ + 1)Δs/9` at `p₂ᶜ`, that firm 1 then sells a positive
   amount, takes the first-order conditions from global optimality by one-sided perturbations
   (no differentiability assumed), and rules out equilibria in which the lowest consumers are
   priced out of the low quality via Assumption 2.
   For `Δs = 0` the zero-profit equilibrium `p₁ = p₂ = c` is proved (`claim_7_5_b_bertrand`).

34. **Non-robustness remark (§7.5.1, p. 297; `claim_7_5_d`).** Informal; the precise part proved
   is: if no consumer values the low quality above cost (`θ̄s₁ ≤ c`), the low-quality firm has
   no demand at any price above cost and no positive profit at any prices.

35. **Footnote 37 (`footnote_7_37`).** Consumers are `θ ∈ [θ_, θ̄]`; `c` is convex on
   `[s_, s̄]` and `c'(s̄)` is its left derivative at `s̄`; `c' ≥ 0` is not needed. "All consumers
   would buy the highest quality" is read as every consumer weakly preferring `s̄` at
   marginal-cost prices.

36. **Dixit–Stiglitz (§7.5.2).** (a) The large-`n` approximation is formalised by holding `U₁`,
   `U₂` and `Σ qⱼ^ρ` fixed; the demand `q = k p^{−1/(1−ρ)}` and its elasticity are then exact
   (`claim_7_5_h`, `claim_7_5_h_elasticity`). (b) `U` is defined on `ℝ × ℝ` and differentiable
   at the optimum; the consumer's optimum is over positive bundles after substituting the
   budget (the sign of `q₀` is not imposed) (`eq_7_18`, `eq_7_21`, `ρ ≠ 0`). (c) (7.19) and the
   Lerner rule need `0 < ρ < 1` (`ε > 1`) and `c > 0`; the book states only `ρ ≤ 1`. (d) In the
   planner's problem `n` is a positive real, and solving the two first-order conditions needs
   `U₁ ≠ 0` (`claim_7_5_k`, `claim_7_5_k_quantity`). (e) In the scan the signs in
   `pᵢ(1 − 1/εᵢ) = c` and in (7.20) `(c/ρ − c)q = f` are hidden by the binding line; the minus
   sign is used (the only reading consistent with (7.19)); this is a reading of the scan, not a
   correction of the book.

## Review Exercises 27 and 31

37. **Review Exercise 27 (ii), regions of validity (departure).** The book asks for firm 1's
   demand `[p₂ − (p̄ − vᵉ) + t]/2t` and reaction curve under bundling without stating where they
   hold. The demand is the population-weighted sum of the two A-types' clamped demands; the
   linear formula holds when both cutoffs lie in `[0, 1]` (`review_exercise_27_ii_b`). The
   interior reaction `R̃₁(p₂) = (p₂ + vᵉ + t + c_A + c_B)/2` is a GLOBAL best response only if
   in addition firm 1 does not gain by pricing the low types out and serving only the high types
   (`x(p₂ + t + v̄ − c_A − c_B)² ≤ (p₂ + t + vᵉ − c_A − c_B)²`, plus
   `p₂ + t + v̄ − c_A − c_B ≤ 4t`) (`review_exercise_27_ii_c`). The bundling equilibrium
   `p̄ = c_A + c_B + t + w/3`, `p₂ = c_B + t − w/3`, `w = vᵉ − c_A`, is proved under the
   analogous explicit conditions for both firms, with a concrete instance
   (`review_exercise_27_ii_c_eqm`, `review_exercise_27_ii_c_eqm_instance`). The inequality
   `R̃₁(p₂) < R₁(p₂) + v_` itself holds for every `p₂`.

38. **Review Exercise 27 (ii), "informally determine" (departure).** Pinned down as: bundling
   strictly lowers the entrant's post-entry profit (entry deterred for
   `F ∈ ((t − w/3)²/2t, t/2]`), and strictly lowers firm 1's profit if entry is accommodated
   (`(t + w/3)²/2t < (v_ − c_A) + t/2`, using `w < 3t` and `x(v̄ − c_A) < v_ − c_A`)
   (`review_exercise_27_ii_d`).

39. **Review Exercise 31 (i), "market 1 is more profitable than market 2" (departure).** With
   `l₁ ≥ l₂` as stated, market 1 is only weakly more profitable (`tl₁/2 ≥ tl₂/2`); strictly iff
   `l₁ > l₂` (`review_exercise_31_i`).

40. **Review Exercise 31 (ii), the uniform-pricing equilibrium (departure).** The book's claims
   (ii) presuppose an interior uniform-pricing equilibrium `p₀ = c + tH`,
   `H = 2l₁l₂/(l₁ + l₂)`, `pᵢ = c + t(H + lᵢ)/2`. It is a Nash equilibrium (global best
   responses) when `l₁ ≤ 4l₂` (`review_exercise_31_ii_eqm`), but not for very asymmetric
   markets: with `l₁ = 10`, `l₂ = 1`, `t = 1`, `c = 0` firm 0 gains by abandoning market 2
   (`review_exercise_31_ii_eqm_fails`). (The bound rules out the "abandon market 2" deviation via
   `(H + 3l₁)² ≤ 32Hl₁`, i.e. `9l₁² ≤ 34l₁l₂ + 39l₂²`, which `l₁ ≤ 4l₂` implies.) Parts (ii a)-(ii e) are proved at this
   equilibrium (`l₁ ≤ 4l₂`; (ii d) and the transport-cost comparison in (ii e) need no such
   bound). Exact range and uniqueness: the candidate is an equilibrium iff
   `9l₁² ≤ 34l₁l₂ + 39l₂²`, i.e. `l₁/l₂ ≤ (17 + 8√10)/9 ≈ 4.70`
   (`review_exercise_31_ii_eqm_exact`, `re31_key`); for every `l₁ ≥ l₂` it is the ONLY
   possible uniform-pricing equilibrium (`review_exercise_31_ii_unique`: firm 0 prices at or
   above cost, the local firms respond on their reaction functions or serve their whole market,
   and the first-order condition from one-sided perturbations forces `p₀ = c + tH`); hence a
   uniform-pricing equilibrium exists iff `l₁/l₂ ≤ (17 + 8√10)/9`, and none exists beyond
   (`review_exercise_31_ii_exists_iff`).
