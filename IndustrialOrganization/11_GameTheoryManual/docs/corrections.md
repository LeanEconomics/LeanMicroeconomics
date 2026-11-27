# Corrections and departures

Each item states what Tirole prints, what is proved, and the Lean names (relative to
`TIO.GameTheoryManual`). Page references are to the printed book (Tirole, *The
Theory of Industrial Organization*, MIT Press, 1988). Items marked "misprint", "book wrong" or
"false as printed" are errors in the printed text; the others are departures that make an
informal claim precise or state hypotheses explicitly.

## Chapter introduction, §11.1-§11.2: games, strategies, Nash equilibrium, Exercises 11.1-11.6

1. **First-order conditions (§11.2, p. 428).** The book says the n first-order conditions
   `Π^i_i = 0`, "if solutions exist and the second-order condition for each player holds", yield
   the pure-strategy Nash equilibria. With only the local second-order condition `Π^i_ii ≤ 0`
   this is false: in the two-player game `Π^i(a) = a_i³ − a_i²`, `a* = (0, 0)` satisfies every
   FOC and `Π^i_ii = −2 ≤ 0` but is not an equilibrium (`claim_11_2_i_counterexample`). True
   version: with payoffs concave and differentiable in own action, a profile is a Nash
   equilibrium iff it solves all FOCs (`claim_11_2_i`).

2. **Differentiated Bertrand (§11.2, p. 428).** The book assumes `0 ≤ d ≤ b`; the unique
   equilibrium `p* = (1 + bc)/(2b − d)` needs `b > 0` (implicit). With `b = d = 0` there is no
   pure-strategy equilibrium (`claim_11_2_l_b_zero`); `claim_11_2_l` assumes `b > 0`. Demand is
   used as printed (not truncated at zero).

3. **Exercise 11.2 (p. 426).** The tie-breaking rule is unspecified; the results are proved for
   every rule awarding the object to a highest bidder (`IsHighestBidderRule`). "Dominant
   strategy" is weak dominance (MWG Definition 8.B.3, `exercise_11_2_i_weaklyDominant`). In (ii)
   the winner's surplus is always `v_n − v_{n−1}`, but "bidder n wins" needs `v_{n−1} < v_n`
   (with `v_{n−1} = v_n` another bidder valued at `v_n` may win, with surplus `0`)
   (`exercise_11_2_ii`). (iii) is formalised as: truthful bidding maximises expected payoff under
   any finite-support belief about the others' bids (`exercise_11_2_iii`).

4. **Exercise 11.3 (pp. 426-427) and Answer.** (i) uses the Answer's government budget
   constraint `∑ t_i = T − C(a)` (`exercise_11_3_i`). "Implement the first-best" is proved as:
   truth-telling is a dominant-strategy equilibrium and the implemented decision maximises
   `∑ g_i − C` (`exercise_11_3_ii_firstBest`); budget balance is not claimed, and an instance
   with an unbalanced budget for all constants `K_i` is given
   (`exercise_11_3_budget_not_balanced`). The Groves results are proved directly; the two
   results the Answer cites are bridged to MWG Ch 23 (`MechanismDesignBridge`). Encoding: MWG's
   valuation is `v_i(a, θ_i) = g_i(a, θ_i) − C(a)/n` and its net transfer
   `τ_i = t_i + (C(a) − T)/n` (equal shares of the cost and of `T`), so MWG utility is Tirole's,
   MWG efficiency is `max ∑ g_i − C` and MWG budget balance `∑ τ_i = 0` is `∑ t_i = T − C(a)`;
   Tirole's Groves transfers are MWG's (23.C.8) with `h_i = K_i − T/n`. **Green-Laffont**
   (`answer_11_3_green_laffont`, MWG Proposition 23.C.6): "in general" is made precise as MWG's
   rich class, every valuation function `a ↦ g_i(a, θ_i)` possible for each consumer, with at
   least two consumers and two decisions (hypotheses not in Tirole's text; without them the
   result fails, MWG `proposition_23_C_6_false_one_agent`, `_false_one_project`); in that class
   it fails for every environment, not merely for some. The differentiable form
   (`answer_11_3_green_laffont_differentiable`, MWG p. 882) is for two consumers, `a ∈ ℝ`,
   types in nondegenerate intervals, `∂²g_i/∂a² < 0`, `C'' ≥ 0`, `∂²g_i/∂a∂θ_i ≠ 0`, with
   continuous partials, and assumes the transfers `t_i` and the rule `a*` differentiable (MWG
   need the net transfers `τ_i`, which involve `C(a*)`, to be differentiable). **AGV**
   (`answer_11_3_agv`, MWG `agv_exPostEfficient_bic`): independent types (product prior), at
   least two consumers, and MWG's integrability hypotheses (the expectations defining the
   mechanism exist), which hold automatically with finitely many types
   (`answer_11_3_agv_finite`); the budget `∑ t_i = T − C(a*)` holds for every `T`.

5. **Exercise 11.6 and Answer (pp. 428, 454).** Contributions are nonnegative (implicit). The
   Answer's FOC `g'(P_{−i} + p_i) = 1` ignores the corner: the best reply is
   `max(X* − P_{−i}, 0)` (`PGHyp.bestReply_iff`); the equilibria are exactly the NONNEGATIVE
   profiles with total `X*` (`exercise_11_6`). The optimum `P*` with `g'(P*) = 1/n` need not
   exist under the stated hypotheses (`lim g' < 1` allows `lim g' ≥ 1/n`):
   `answer_11_6_no_optimum` (`g(x) = x/2 + 1 − e^{−x}`, `n = 2`). "Too little expenditure" is
   proved as: welfare `n g(P) − P` rises above `X*`, and every welfare maximiser exceeds `X*`
   (`exercise_11_6_too_little`); when `P*` exists it maximises welfare and `P* > X*`
   (`answer_11_6_optimum`).

6. **Footnote 39 (p. 454).** (i) The fixed-point characterisation (`footnote_11_39_i`) and
   uniqueness of the equilibrium (`footnote_11_39_i_unique`) use only `C_i'` continuous and
   strictly increasing and `g'` continuous and strictly decreasing; the hypotheses
   `C_i' > 0`, `C_i'(0) ≤ 1`, `C_i'(+∞) ≥ 1` would serve existence, which is not formalised
   (OPEN). (ii) With different `g_i` and linear costs: equilibrium total `max_i X_i`, only
   consumers with the largest `X_i` contribute (`footnote_11_39_ii`, `footnote_11_39_ii_total`).

7. **Successive elimination in Game 1 (pp. 425-426).** Tirole's example uses WEAK dominance;
   it is formalised with MWG's iterated weak-dominance step `WDStep2` (MWG's `SDStep` is for
   strict dominance) (`claim_11_2_b`).

8. **"Mixed-strategy equilibria always do [exist]" (p. 427)** holds for finite games (finitely
   many players, finite nonempty action sets): `claim_11_2_g` (MWG Proposition 8.D.2).

9. **Battle of the sexes (p. 427).** "No equilibrium is superior to the others for both players"
   is proved as: player 1 strictly prefers {M,M}, player 2 strictly prefers {P,P}, and the mixed
   equilibrium (payoffs 5/3, 5/3) is Pareto-dominated by both pure ones
   (`claim_11_2_h_no_superior`); the three equilibria are all the equilibria
   (`claim_11_2_h_all`). Matching pennies' mixed equilibrium is also unique
   (`claim_11_2_f_unique`).

10. **Exercise 11.5 (p. 428).** Market share is formalised as the length of the interval of
    consumers for whom the firm is (weakly) nearest, divided among co-located firms (`hotShare`,
    justified by `hotShare_area`); boundary consumers are a null set.

## §11.3: perfect equilibrium, Exercises 11.7-11.9

11. **Agent normal form (§11.3.1, p. 430).** The book says "the iterated elimination of strongly
   dominated strategies on the 'agent normal form' yields exactly the set of perfect equilibria".
   False: in the agent normal form of Game 1 (agents: player 1 at the root, player 2 after L,
   player 2 after R, each with its owner's payoff) no strategy of any agent is strictly
   dominated, because an agent whose information set is not reached gets the same payoff from
   both actions (e.g. against L, agent "2 after R" is indifferent). The elimination removes
   nothing, so every profile survives, including (L, ℓ, ℓ), which is not perfect; the unique
   pure perfect equilibrium is (R, ℓ, r). `claim_11_3_f` (with `g1AgentPay`, `g1AgentNF`). The
   agent normal form is built directly for Game 1, not bridged to MWG's `agentNF`.

12. **Weak dominance and perfection (§11.3.1, p. 430).** "Iterated elimination of weakly
   dominated strategies on the normal form yields perfect equilibria (at least for finite
   games)" is imprecise (the order of elimination matters, and ties break it, as Tirole's own
   example shows). Proved in MWG's precise form (Exercise 9.D.1): with perfect information, no
   moves of nature and no player indifferent between two terminal nodes, elimination in the
   backward-induction order leaves a perfect equilibrium and only profiles with its outcome and
   payoffs (`claim_11_3_d`); Game 1, which has a tie for player 2, is treated concretely
   (`claim_11_3_d_game1`). The modified game is proved with simultaneous elimination of all
   weakly dominated strategies (`claim_11_3_e`).

13. **Sequential vs simultaneous prices (§11.3.1, Example 1, p. 431).** "The prices are higher in
   the sequential game than in the simultaneous game" holds iff `d > 0` and the simultaneous
   margin is positive, `(b − d)c < 1` (i.e. `pᴺ > c`): `p₁* − pᴺ = d²[1 − (b − d)c] /
   [2(2b² − d²)(2b − d)]`, `p₂* − pᴺ = (d/2b)(p₁* − pᴺ)` (`st_price_gaps`). Under the printed
   assumption `0 ≤ d ≤ b`, the prices coincide at `d = 0`, and both sequential prices are lower
   when `(b − d)c > 1` (`claim_11_3_i`). As in batch 1, `b > 0` is assumed.

14. **Bargaining normalisation (§11.3.1, Example 2, p. 430).** Tirole discounts an agreement at
   date `t ≥ 1` by `δ^t`; MWG's `BargainingGame` (used via `tirBargain`) by `δ^(t−1)`. All
   payoffs differ by the positive factor `δ`, which changes no equilibrium; Tirole's player 1's
   share `x_t` is MWG's `share 0 t y` of the offer `y` to the responder. The finite-horizon
   claim at `T − 1` is proved in the precise form "the proposer offers `δ`" (`claim_11_3_j`).

15. **Grim trigger (§11.3.2, p. 432).** Tirole's condition `δ > 1/5` is sufficient; the exact
   condition is `δ ≥ 1/5` (at `δ = 1/5` deviating is not profitable, by indifference)
   (`tGrim_spe_iff`, `claim_11_3_q_b`). Consistent with the book, which states only the
   sufficient condition.

16. **Folk theorem in the prisoner's dilemma (footnote 13, p. 432).** "The set of equilibrium
   payoffs in the infinitely repeated game is thus the set of convex combinations of the four
   payoff couples of figure 11.4": misprint, the prisoner's dilemma is Figure 11.5 (Figure 11.4
   is Game 3); and the set must be restricted to individually rational payoffs (each `≥ −2`) and
   understood as the limit for `δ → 1`. `(3, −3)` is such a convex combination but is not a
   perfect-equilibrium average payoff for any `δ ∈ [0, 1)` (`footnote_11_13_counterexample`).
   Proved: every convex combination with positive weights and both components `> −2` is an
   equilibrium average payoff for all `δ` close to 1 (`footnote_11_13_pd`), and every
   equilibrium average payoff is `≥ −2` (`footnote_11_13_pd_ir`). Not formalised: that every
   equilibrium average payoff is feasible (in the convex hull), and the `δ = 1` version.

17. **Finite repetition (§11.3.2, p. 432).** Tirole's discounting is modelled by period-`t` stage
   games `δ^t Π` in MWG's history model of Proposition 9.B.4 (`scaleNF`); uniqueness of the
   one-period equilibrium is uniqueness among mixed equilibria (MWG's hypothesis), which holds
   for the prisoner's dilemma (`tpd_unique_mixed_nash`).

18. **Stackelberg perfect equilibrium (Example 1).** With a continuum of prices the perfect
   equilibrium is stated directly (`IsStackelbergPE`: firm 2 optimal after every `p₁`, firm 1
   optimal given firm 2's strategy), not as an MWG `ExtensiveForm` (which has finitely many
   actions).

## §11.4: Bayesian equilibrium, Exercises 11.10-11.11

19. **One-type player (§11.4.2, Examples 1-2, p. 434).** Player 1's single type is modelled by
   the one-point type set `Fin 1` in MWG's `BayesianGame` (`T4`, `game4`, `cournot2`). Departure
   of form only.

20. **Output domain in Example 2 (p. 434).** Tirole does not state the domain of outputs;
   `cournot2` uses nonnegative outputs, best responses are `max(0, ·)` (`claim_11_4_c`), and the
   printed equilibrium is the unique one on that domain (`claim_11_4_d`).

21. **Uniqueness in the first-bid auction (Example 3 and footnote 18, p. 435).** "This
   differential equation has the obvious solution Φ(b) = 2b" is proved (`claim_11_4_g`), with
   global optimality of `t/2` against every real bid (footnote 18's second-order condition), but
   the ODE has other solutions and uniqueness of the symmetric equilibrium needs a boundary
   condition (Maskin-Riley 1983, cited). Proved only among linear bid functions:
   `claim_11_4_g_linear_unique` (`b = kt` an equilibrium ⇒ `k = ½`); general uniqueness OPEN.

22. **Exercise 11.10 (p. 435).** "Show that, in equilibrium, the bid function is linear" is
   proved as: the linear function `b(t) = (n−1)αt/((n−1)α+1)` is a symmetric Bayesian
   equilibrium, globally (`exercise_11_10`); that every equilibrium is linear is OPEN (same
   uniqueness issue). The n-bidder winning probability is `fbBelow^(n−1)` (independence),
   with ties omitted because they have probability zero (`fbTie_eq_zero`); `α > 0`, `n ≥ 2`.

23. **Exercise 11.11 (i) (p. 435).** "Bidder i's payoff, if he wins, is necessarily smaller than
   x_i + ½ − b_i" holds only weakly: the winner's expected payoff is
   `x_i + E[x_j | x_j ≤ Φ(b_i)] − b_i ≤ x_i + ½ − b_i`, strictly iff `Φ(b_i) < 1`
   (`exercise_11_11_i`); at `Φ(b_i) = 1` (e.g. the highest type, who wins against every rival
   type) it is an equality (`exercise_11_11_i_not_strict`). Answer 11.11 itself states `≤`.

24. **Footnote 40 (p. 456).** "Φ(·) is a nondecreasing function" is proved in the form the
   incentive-compatibility argument delivers: the winning probability of the optimal bid is
   nondecreasing in the bidder's estimate, against any nondecreasing rival strategy
   (`footnote_11_40`, `footnote_11_40_auction`).

25. **Example 4, convergence (p. 436).** "When ε converges to zero, the pure-strategy Bayesian
   equilibrium converges to the mixed-strategy Nash equilibrium" is made precise as: for every
   ε > 0 the induced probability of investing is exactly ½ (the mixed equilibrium's), hence
   converges trivially, and every type's equilibrium payoff is within ε/2 of the mixed
   equilibrium payoff 0 (`claim_11_4_j`). Harsanyi's general purification theorem and footnote
   19 (Milgrom-Weber 1986) are cited only (OPEN).

26. **Answer 11.11 (iii) (p. 456).** The printed `k = 2 − 1/k` is consistent (equivalent to
   `k = 1` for `k ≠ 0`); the derivative of the objective `(x + kb/2 − b)kb` is `k(x + (k − 2)b)`,
   zero at `b = x/k` iff `k = 1` (`answer_11_11_iii`). No misprint.

## §11.5 introduction, §11.5.1-§11.5.2: perfect Bayesian equilibrium, reputation, Exercise 11.12, bargaining

27. **Footnote 21 (p. 437), `μ₃` from `μ₂`.** The book says (as read on the scan; the fractions are
   small): "if `μ₂ = 1/2` and player 2 plays `L₂` with probability 1/3, then `μ₃ = 1/3`". Bayes'
   rule gives `μ₃ = Pr(n₄)/(Pr(n₄) + Pr(n₅)) = μ₂(1 − β)/(μ₂(1 − β) + (1 − μ₂)β)` with
   `β = Pr(L₂)`, which is `2/3` for `μ₂ = 1/2`, `β = 1/3`; the printed `1/3` holds exactly when
   `Pr(L₂) = 2/3` (or for `Pr(n₅)`). Theorems: `footnote_11_21`, `footnote_11_21_printed_false`.

28. **Answer 11.12 (p. 456), the general threshold.** The book says: "More generally, entrant 1
   stays out if `x > 1/2^(n−1)` and enters if `x < 1/2^(n−1)`." This is true for `n = 2` and
   `n = 3` only. Because the out-payoff `3/4` is below the cost `1` of predation, one period of
   deterrence never repays predation, so a reputation is worth building only every other date:
   the true threshold with `n` markets is `1/2^⌈n/2⌉` (sequence `1/2, 1/2, 1/4, 1/4, 1/8, …`;
   `exercise_11_12_ii`). For `n ≥ 4` and `1/2^(n−1) < x < 1/2^⌈n/2⌉` entrant 1 enters in every
   equilibrium (`answer_11_12_false`); concretely `n = 4`, `x = 3/16 > 1/8`, where an
   equilibrium exists (`csStage4`, `answer_11_12_counterexample`). For `n = 1` the formula gives
   `1` instead of the Answer's own `1/2` (`answer_11_12_false_one`, `x = 3/4`). The Answer's
   computations for dates `n − 1` and `n − 2` are correct (`answer_11_12_soft_acquiesce`,
   `answer_11_12_date_n_minus_2`, `answer_11_12_algebra`).

29. **Exercise 11.12, modelling (departure).** The chain store is formalised by backward
   induction over the posterior: `csVals k x` is the set of the soft incumbent's equilibrium
   payoffs with `k` markets left and posterior `x`; `CSStage` imposes Bayes' rule after
   predation (given entry, also when entry has probability 0), the posterior `0` after
   acquiescence, an unchanged posterior after no entry, and optimality of the entrant's and the
   soft type's mixed moves. The tough type is committed to preying (the Answer's "tough
   incumbent who enjoys preying and always preys"). Continuations may differ across histories
   with the same posterior; this is necessary: with continuations depending on the posterior
   only, no equilibrium exists at four markets for `0 < x < 1/2` (informal argument, not
   formalised: the soft type's value jumps
   from `3/4` to at least `7/4` at posterior `1/2` with three markets left), whereas
   `cs_mem_3_half` uses different continuations after predation and after no entry at the same
   posterior `1/2`. Existence for every `n` and `x` (Kreps-Wilson's existence of sequential
   equilibrium) is not formalised; equilibria are exhibited where needed (`exercise_11_12_i`
   for `x = 0`, `csStage4`, `csStage1`, `cs_mem_*`). Part (i) for general `n` is proved in this
   recursion at `x = 0`, not on an MWG game tree.

30. **§11.5.2, "the game has a unique perfect Bayesian equilibrium" (p. 441).** Precise version
   proved: if `b̲ ≠ (b̃ + δ_s b̲)/2` all PBE share the first offer, the second offer `b̲` after every
   first offer above `b̲`, and the payoff of every first offer (`claim_11_5_l`); a PBE exists
   (`claim_11_5_l_exists`). The full assessment is not unique: after a first offer `p₁ ≤ b̲`
   (accepted by both types) the posterior is unrestricted, and with posterior `1` the second
   offer is `b̄` (`claim_11_5_l_not_unique`); the book's "we may assume that `p₁` was refused"
   (step 2) glosses over this. At `b̲ = (b̃ + δ_s b̲)/2` both first offers `b̲` and `b̃` are
   equilibria (`claim_11_5_l_tie`, instance `bargTie`). Modelling departures: the buyer's ties
   are resolved towards acceptance, as in Tirole's "buys if and only if `p₂ ≤ b`" and (11.5)
   with `≥`; the seller uses pure strategies; the assumptions `b̲ > 0`, `δ_s ≤ 1`, `δ_b < 1` are
   added (needed for `δ_s b̲ < b̲` and `b̃ > b̲`); step (2) is proved for refusals with positive
   probability (`claim_11_5_i`).

31. **§11.5.1, pooling (p. 440, departure).** "If condition 11.3 is violated, the proposed
   strategies and beliefs form a pooling PBE" is proved under the weaker
   `δ(M₁ − D₁) ≥ D₁ − P₁` (`claim_11_5_d`), and pooling PBE exist iff (11.4) holds and
   `δ(M₁ − D₁) ≥ D₁ − P₁` (`eq_11_4_iff`). The reputation game is modelled directly (not on an
   MWG tree): the crazy type is committed to preying, the entrant's period-1 profit is omitted
   (it does not affect decisions), and the belief after accommodation is free when accommodation
   has probability 0.

32. **Footnote 22 (p. 438)** (perfect and sequential equilibria coincide for almost all games) is
   a cited genericity theorem, not formalised (OPEN).

## §11.5.3-§11.5.4: warranty as a signal of quality, signal jamming

33. **§11.5.3 (pp. 442-443), supporting beliefs of the warranty PBE.** The book says that it
   suffices that the buyer attributes every contract `c ≠ c₀` to the "worst" seller `Π̲`, and
   that "it is clear from this inequality that the seller's expected profit is less than if he
   had proposed `c₀`" (fn 25). This is false for over-insurance contracts `g > g₀`: an accepted
   `c` with belief `Π̲` satisfies `p − p₀ < (1 − Π̲)(g − g₀)`, so type `Π` gains
   `< (g − g₀)(Π − Π̲)`, which can be positive when `g > g₀`, `Π > Π̲`. Counterexample
   (`claim_11_5_q_printed_false`): `u(x) = −e^{−x}`, `I₁ = 2`, `I₂ = 1`, `p₀ = 2`, types
   `[1/2, 4/5]`; the contract `(2 + log(4/3), 2)` is accepted at belief `1/2` and gives type
   `4/5` profit `8/5 + log(4/3) > 9/5` (the profit of `c₀`). The printed claim holds for
   `g ≤ g₀` (`footnote_11_25`, strict). Corrected PBE: belief `Π̲` after `g < g₀`, `Π̄` after
   `g > g₀`, anything after `(p, g₀)`, `p ≠ p₀` (`claim_11_5_q`, `warrBeliefs`).

34. **§11.5.3 (p. 442), assumptions (departure).** `u` is assumed strictly increasing (implicit
   in the book) and the types interior, `0 < Π̲ ≤ Π̄ < 1`. The interiority is needed: at
   `Π = 1` (and posterior `1`) every `(p₀, g)` gives the same profit and buyer utility as
   `c₀` (`warr_type_one`), so the equilibrium offer is not unique.

35. **§11.5.3 (p. 442), Bayes consistency (departure).** For a general prior over the
   continuum of types, "μ(c) is consistent with c(·) in the Bayesian sense" is formalised as:
   posterior means lie in `[Π̲, Π̄]`; after an equilibrium contract the posterior mean lies
   between two types who offer it (Tirole's "weighted average of these values"); under pooling
   it equals the prior mean (`WarrBayes`). Every finite-support Bayes posterior satisfies it
   (`warrBayes_of_weights`), and the buyer's expected utility depends on beliefs only through
   the mean (`warrEU_mean`). The book's "Since `d(c₀) = 1`" is derived, not assumed: in every
   PBE the buyer accepts `c₀` (`claim_11_5_p_pbe`, via the always-accepted offers
   `(p₀ − ε, g₀)`, `warrPBE_accept`).

36. **§11.5.3 (p. 442), (11.10).** Jensen's strict inequality requires `g ≠ g₀` (and
   `μ(c) ∈ (0, 1)`); the book omits the case `c = (p, g₀)`, `p ≠ p₀`, where (11.8)-(11.9)
   give `p = p₀` directly. Theorems: `eq_11_10` (with `g ≠ g₀`), `claim_11_5_p` and
   `claim_11_5_o_negative` (both cases).

37. **§11.5.4 (p. 443), (11.12) and the no-pure-equilibrium claim.** The book says: "If
   condition 11.12 is satisfied, `T` cannot be an equilibrium action" and "`T` is an
   equilibrium action if and only if both 11.11 and 11.12 are violated". True: `T` is an
   equilibrium action iff `c ≤ αg` and `αH + (1 − α)L ≤ 0` (`eq_11_12`); the printed version
   fails on the boundaries: with `αH + (1 − α)L = 0` firm 2 is indifferent and may exit, and
   with `c = αg` firm 1 is indifferent (`eq_11_12_printed_false`: `sjEx1` = `H = 1`, `L = −1`,
   `α = 1/2`, `c = 1/4`, `g = 1`; `sjEx2` = `H = 1`, `L = −2`, `α = 1/2`, `c = 1/2`, `g = 1`).
   Likewise "when 11.11 is violated and 11.12 is satisfied, no pure-strategy equilibrium
   exists" needs (11.12) strict (`claim_11_5_r`); at equality `(T, exit)` is a pure
   equilibrium (`claim_11_5_r_boundary`).

38. **§11.5.4 / p. 444, uniqueness.** "There exists a unique equilibrium in this game" holds
   off the boundaries `c = αg` and `αH + (1 − α)L = 0` (`claim_11_5_t`); at `c = αg` there are
   at least two equilibria (`claim_11_5_t_not_unique_c`), at `αH + (1 − α)L = 0`, `c < αg` a
   continuum (`T` with any `z ∈ [c/(αg), 1]`, `claim_11_5_t_not_unique_num`). Existence holds
   for all parameters (`sj_exists`). "Each of these four games has a unique equilibrium" is
   likewise imprecise: warranty — unique outcome (`claim_11_5_u`) but not unique off-path
   beliefs (`claim_11_5_u_beliefs`); reputation — a continuum at equality in (11.4)
   (`claim_11_5_e`); bargaining — unique outcome off the tie (`claim_11_5_l_not_unique`,
   `claim_11_5_l_tie`).

39. **Footnote 27 (p. 444), predation game (imprecise).** "Accommodating always signals the
   sane type. Thus, the leeway does not exist." Predation indeed always has positive
   probability (`footnote_11_27_predation`), but in a pooling equilibrium accommodation has
   probability zero and Bayes' rule leaves the belief after it free: in `repPool`
   (`D₁ = 1`, `P₁ = 0`, `M₁ = 3`, `D₂ = 1`, `P₂ = −1`, `δ = 1`, `p₁ = 1/2`) every
   `μ_A ∈ [1/2, 1]` gives a pooling PBE (`footnote_11_27_predation_leeway`). `μ_A = 1` follows
   from the crazy type's commitment (a consistency argument), not from Bayes' rule; the
   equilibrium outcome is unaffected.

## §11.6.1-§11.6.2.1: existence of equilibrium, refinements, the signalling game

40. **§11.6.1 (p. 444), Debreu's theorem: nonempty action sets.** The book assumes each `A_i` is a
   compact convex subset of a Euclidean space. The empty set is compact and convex, and then no
   action vector exists. True statement: with `A_i` nonempty (`claim_11_6_a`, MWG Proposition
   8.D.3); counterexample `claim_11_6_a_needs_nonempty`.

41. **§11.6.1.3 (p. 445), definition of `Ã_i⁰` (misprint).** Printed `σ_1 ∈ R^{|A_i|}`; it should be
   `σ_i` (checked on the page image). `tTotallyMixed`.

42. **§11.6.1.3 (p. 445), (11.15) and "for given `{ε(a_i)}` such a Nash equilibrium exists".**
   With `0 < ε(a_i) < ε` only, the constraint set `{σ_i : σ_i(a_i) ≥ ε(a_i)}` of mixed strategies
   is empty when `∑_{a_i} ε(a_i) > 1` (`claim_11_6_e_needs_sum`). Existence holds when
   `∑_{a_i} ε(a_i) < 1` (`claim_11_6_e`; automatic once `ε ≤ 1/|A_i|`, and the case of sum
   exactly 1 is trivial). The THP limit is unaffected (`isTTHP_iff_isTHP` drops the finitely many
   initial terms).

43. **§11.6.2.1 (p. 448), the stronger restriction "increases the number of weakly dominated
   strategies".** Replacing "all `a₂, a₂'`" by best responses keeps the weak inequalities but
   can lose Definition 1's strict inequality. Counterexample (`claim_11_6_stronger_printed_false`,
   game `exSig`: one type, `Π¹ = 1` at `(true, true)` and `0` otherwise, receiver strictly
   prefers `false`): `false` is weakly dominated by `true`, but the only best reaction is `false`
   and `Π¹(·, false) = 0`, so `false` is not dominated in the restricted sense. True statement:
   `claim_11_6_stronger` (weak inequalities always carry over; dominance with all inequalities
   strict carries over when both best-response sets are nonempty).

44. **§11.6.2.1 (p. 448), "a weakly dominated strategy is automatically an equilibrium weakly
   dominated strategy".** The weak inequalities hold in every PBE (`claim_11_6_h`), but the
   strict inequality required by Definition 2 can fail: in `exSig` with the PBE "send `true`,
   respond `false`" (payoff `0`), the off-path `false` is weakly dominated but
   `Π¹(false, false) = 0 = Π^{1*}`, the only best reaction being `false`
   (`claim_11_6_h_printed_false`). It holds for dominance with all inequalities strict
   (`claim_11_6_h_strict`, through MWG's `eqDominated_of_dominated`).

45. **§11.6.2.1 (p. 448), the intuitive criterion when `T₁ − J = ∅`.** As printed, the criterion
   quantifies over all subsets `J`; for `J = T₁`, `BR(∅, a₁) = ∅` and (11.17) holds vacuously
   (`eq_11_17_vacuous`). Then any PBE with an off-path action that is equilibrium weakly
   dominated for every type fails the criterion: in the trivial one-type game `exTriv` (message
   `true` gives `0`, `false` gives `−1`) every PBE fails it, contradicting the existence claim
   (Kohlberg-Mertens) on the same page (`claim_11_6_ic_printed_false`). True statement: require
   `T₁ − J ≠ ∅`, as in Cho-Kreps (`TSigGame.FailsIC`); the PBE of `exTriv` then passes.

46. **§11.6.2.1 (p. 448), reading of the criterion (departure).** The text says "`a₁` is weakly
   dominated for all types in `J`"; in context (Definition 2, (11.17)) this is read as
   equilibrium weakly dominated (`TSigGame.FailsIC`, `TSigGame.FailsICPrinted`).

47. **§11.6.1.1 (p. 445), incarnation game (departure).** "Equilibrium strategies in the
   transformed game are equilibrium strategies of the original game" is proved for pure
   strategies as an equivalence (`claim_11_4_a` with a prior); the mixed equilibrium of the
   incarnation game (type-by-type mixing) is stated as such (`claim_11_6_c`), together with
   MWG's mixed Bayesian Nash equilibrium (mixing over decision rules); the equivalence of the
   two mixed notions is not formalised.

48. **§11.6.2.1 (p. 447) and Remark 3, settings (departure).** The signalling game's PBE is
   stated with pure strategies (`TSigGame.IsSigPBE`) and, for mixed sender strategies, with
   finitely supported mixing and a pure receiver (`TSigGame.IsSigHybridPBE`); it is bridged to
   MWG's Chapter 13 Appendix A PBE (`isSigPBE_iff_mwg`), not to MWG's extensive-form weak PBE.
   Remark 3's consistency is stated on the signalling game directly (`IsSigConsistent`, finitely
   many messages, positive prior), not via MWG's `IsConsistent` on an extensive form.
   Existence of THP-type equilibria in extensive forms uses MWG's hypotheses (perfect recall,
   nature with full support), which Tirole leaves implicit.

## §11.6.2.2: Spence and Gal-Or examples, Exercises 11.13-11.14

49. **Example 1 (p. 449), the worker's payoff when refused.** Tirole gives only `Π¹ = w − e/t₁`
   (employed). We take `−e/t₁` (no wage, education cost sunk) when the firm refuses (`spence`).
   Departure (unstated by the book); every result uses only that a refused worker earns at most
   `0 < L` (`spence_pay1_false_nonpos`).

50. **Example 1 (p. 449), "any `w ≤ L` is always accepted".** At `w = L` and beliefs concentrated
   on `L` the firm is indifferent. Precise statement: accepting is a best response for every
   belief when `w ≤ L`, the only one when `w < L`; refusing is the only one when `w > H`
   (`claim_11_6_k`). In every PBE `w < L` is accepted (`spence_pbe_accept`). Departure
   (precision).

51. **Example 1 (p. 449), "a separating PBE has education level `e` in `[s, r]`".** This uses
   Tirole's stipulation that type `t₁` receives wage `t₁`. In general a separating PBE gives
   `w(L) = L`, `e(L) = 0` (`claim_11_6_l`) and `L(w(H) − L) ≤ e(H) ≤ H(w(H) − L)`, `w(H) ≤ H`
   (`claim_11_6_m_IC`); `e(H) ∈ [s, r]` when `w(H) = H` (`claim_11_6_m`). Departure (precision);
   footnote 31's PBE with `w < E` fail the intuitive criterion (`footnote_11_31`, `claim_11_6_s`).

52. **Example 1 (p. 450), "only one separating equilibrium survives once we eliminate weakly
   dominated strategies".** Definition 1 (11.16) read literally quantifies over all
   `a₂, a₂' ∈ {yes, no}`; since a refused demand gives `−e'/t₁ ≤ 0`, `(e, w)` is weakly
   dominated for `t₁` iff `w ≤ e/t₁` (`spence_weakDom_iff`), so `e > s` is NOT dominated by
   education `0` in that sense. Read literally, the separating outcomes surviving are exactly
   `e ∈ [s, min(r, LH)]` (`claim_11_6_n_literal`): with `L = 3`, `H = 4` both `e = s = 3` and
   `e = r = 4` survive (`claim_11_6_n_printed_false`). Tirole's argument is correct for the
   best-response restriction of p. 448 (`TSigGame.WeakDomBR`): then exactly `e = s` survives
   (`claim_11_6_n`; at `e = s` type `L` is indifferent, not dominated, and the equilibrium is
   supported with `η(s) = 0`).

53. **Example 1 (p. 450), "the simple elimination of weakly dominated strategies does not reduce
   the set of pooling equilibria".** With the best-response reading (the one under which the
   separating claim of item 4 holds) it is false: a pooling outcome `(e, w)` survives iff
   `H − s/H ≤ w − e/H` (`claim_11_6_p_BR`); with `w = M` iff `e ≤ (H − L)(L − αH)`
   (`claim_11_6_p_BR_M`), a strict subset of `[0, v]` for every `0 < α < 1`; pooling at
   `(v, M)` is a PBE that does not survive (`claim_11_6_p_printed_false`). With the literal
   reading a pooling outcome survives iff `H − L ≤ w − e/H` (`claim_11_6_p_literal`): the claim
   holds when `H ≤ 2L` (`claim_11_6_p`) but fails in general (`L = 1`, `H = 10`, `α = 1/2`,
   pooling at `(0, M)`: `claim_11_6_p_literal_false`). So the two p. 450 claims about weak
   dominance cannot both hold under one reading of Definition 1.

54. **Example 1 (p. 450), pooling.** Tirole fixes the pooling wage at `M`; we characterise pooling
   at any demand `(e, w)`: a PBE outcome iff `w ≤ M` and `w − e/L ≥ L` (`claim_11_6_o_iff`), and
   prove Tirole's `[0, v]`, `0 < v < s` for `w = M` (`claim_11_6_o`). The intuitive criterion
   eliminates every pooling PBE whatever the pooled wage (`claim_11_6_q`). Departure
   (generalisation).

55. **Footnote 34 (p. 450).** "`α = 0`" is formalised as common knowledge of type `H` (the firm
   believes `H` after every action): pooling at `(0, H)` is then a PBE and `(0, H)` is `H`'s
   unique best action, while for every `0 < α < 1` the criterion selects `e(H) = s`
   (`footnote_11_34`). Departure (precision).

56. **Example 2 (pp. 450-452), real quantities and `H ≤ 2L`.** Quantities are real numbers and the
   printed payoff formulas are used on all of `ℝ`, so `max_x` in (11.20)-(11.22) is over `ℝ`
   (`eq_11_20_max`). The necessity of (11.20) and (11.21) uses a deviation to the maximiser
   `x = L − H/2`, a nonnegative output only when `H ≤ 2L` (true in the numerical example); we
   assume `H ≤ 2L` there (`eq_11_20`, `eq_11_21_22`, `claim_11_6_z`, `claim_11_6_cc`).
   Departure (precision).

57. **Example 2 (p. 452), "(11.19) is satisfied if `L` is sufficiently close to `H`".** Precise
   form: (11.19) holds iff `L > H/3`, since `(L/2)(H − 3L/4) − H²/8 = (3L − H)(H − L)/8`
   (`claim_11_6_x`). Departure (precision).

58. **Example 2 (p. 452), "the elimination of weakly dominated strategies leaves us with a unique
    separating equilibrium".** Read literally, Definition 1 has no bite here: firm 2's quantity
    ranges over all of `ℝ`, so no quantity is weakly dominated (`galOr_not_weakDom`), and every
    separating outcome `q₁ ∈ [r, s]` survives (`claim_11_6_bb_literal`); for `H = 4`, `L = 3`
    both `r` and `s = 1` survive (`claim_11_6_bb_printed_false`). With the best-response
    restriction of p. 448 the claim holds: exactly `q₁ = s` survives (`claim_11_6_bb`, under
    (11.19) and `0 < α < 1`).

59. **Exercise 11.14 (p. 453).** The retailer's pricing stage (after it learns `t₁`) is solved
    first (`exercise_11_14_retail`) and the signalling game is played in reduced form (`exFr`);
    `c < L` is assumed (the low-demand type must be able to earn a positive profit). The
    exercise's claim is proved as: in every separating PBE `p_w(L) = c`, `A = (L − c)²/4` and
    `p_w(H) > c` (`exercise_11_14_ii_sep`); every pooling PBE fails the intuitive criterion
    (`exercise_11_14_ii_pool`); the least-cost separating PBE (`p_w(H) = c + x*`,
    `x* = √(2(H − c)(H − L)) − (H − L)`) satisfies it (`exercise_11_14_ii`). Departure (model
    reduction).

60. **Exercise 11.13 (iii) (p. 453).** The Answer (p. 457) only checks `H = 4`, `L = 3`; we prove
    `T(s) > L` for all `0 < L < H` (`exercise_11_13_iii`, via `ln k ≥ 2(k − 1)/(k + 1)`), and the
    Answer's second-order condition (`answer_11_13_soc`). Not a correction; recorded as an own
    proof.

## Review Exercise 39

61. **Review Exercise 39 (ii) (p. 471), "in equilibrium, `A₂ = A₁/δ` if the first loan was
   reimbursed".** After a first loan `A₁`, the second loan after reimbursement is
   `min(max(A₁/δ, A**), A*)` in every continuation equilibrium (`review_exercise_39_ii`): it is
   `A**` for `A₁ ≤ δA**` (`review_exercise_39_ii_low`), `A*` for `A₁ ≥ δA*`
   (`review_exercise_39_ii_high`), and `A₁/δ` exactly when `δA** ≤ A₁ ≤ δA*`
   (`review_exercise_39_ii_iff`). The printed claim also fails on the equilibrium path: with
   `C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10` (`lendExample`) a PBE exists and every PBE has
   `A₁ = 1/2 > δA*`, reimbursed only by the honest type, and `A₂ = A* = 1 ≠ A₁/δ = 5`
   (`review_exercise_39_ii_false`; also `review_exercise_39_ii_false_subgame`, `A₁ = 0`,
   `A₂ = 1/2 ≠ 0`). `A₂ = 0` after a default is correct. Modelling choices: `C` differentiable on
   all of `ℝ` (only `A ≥ 0` matters), `0 < x₁ < 1`, the belief after a default is `0` (only the
   dishonest type defaults), the lender's first loan is pure, the PBE is stated directly
   (`LastLoan`, `LoanCont`, `LoanPBE`) since loans form a continuum.

62. **Review Exercise 39 (iii) (p. 471), the two-market chain store.** The book does not spell out
   the timing. We take: each market's Figure 11.12 game is played once, in the period the entrant
   chooses it; in period 1 the entrant enters the big market, the small one, or neither (then
   picks one market in period 2); the belief after acquiescence is `0`; the incumbent's
   no-entry payoff `3/4` (doubled in the big market) is the Figure 11.12 value used by
   `csVals` (`csLast_bridge`). Departure (unstated by the book).

63. **Review Exercise 39 (iii) (p. 471), `x₁ < 1/2`.** At `x₁ = 0` both orders give the entrant
   `3`, and entering the small market first is also an equilibrium
   (`review_exercise_39_iii_zero`). The claim holds for `0 < x₁ < 1/2` in every PBE
   (`review_exercise_39_iii`).

## Closing pass: OPEN items resolved

64. **Footnote 39 (i) existence (p. 454).** The book asks to show how `P` is computed as a fixed
   point under `C_i' > 0`, `C_i'' > 0`, `C_i'(0) ≤ 1`, `C_i'(+∞) ≥ 1` (with `g` as in
   Exercise 11.6). Existence is proved by maximising the potential `g(∑ p_j) − ∑ C_j(p_j)` on a
   box `[0, R]^n` with `g'(R) < C_i'(R)` for all `i`, rather than by a fixed-point argument; only
   `g'` strictly decreasing and eventually `< 1`, and `C_i'` strictly increasing and eventually
   above every `m < 1`, are used (`C_i' > 0` and `C_i'(0) ≤ 1` are not needed; the latter only
   matters for whether every consumer contributes). `C_i'(+∞) ≥ 1` is read as
   `∀ m < 1, ∃ x, m < C_i'(x)`. Theorems `footnote_11_39_i_exists`,
   `footnote_11_39_i_exists_instance`.

65. **First-bid auction uniqueness (fn 18, p. 435; Exercise 11.10 "the bid function is
   linear").** Proved in a regularity class: symmetric Bayesian equilibria `b` that are strictly
   increasing on ℝ, differentiable on `(0, 1)` and satisfy `b(0) = 0` are `t/2` (uniform, two
   bidders; `footnote_11_18_unique`) and `(n − 1)αt/((n − 1)α + 1)` (`F(t) = t^α`, `n` bidders;
   `exercise_11_10_unique`). The first-order condition is taken in the mimicked type `y` (so no
   inverse bid function is needed) and gives `(F^{n−1} b)' = t (F^{n−1})'` on `(0, 1)`; the
   constant of integration vanishes because the monotone `b` is bounded near `0`
   (`fb_ode_unique`), the top type `t = 1` is handled by continuity, and `b(0) = 0` is used only
   at `t = 0` (type 0 is indifferent among all bids `b(0) ≤ 0`). The fully general uniqueness is
   item 68.

66. **Footnote 12 (p. 432), "only some of many equilibria".** Formalised by one instance, not
   Benoit-Krishna's general theorem: the prisoner's dilemma of Figure 11.5 extended by a third
   action "punish" (payoff 0 when both punish, −3 against any other action), repeated twice with
   payoffs discounted by `δ ∈ [1/2, 1)` in MWG's multi-stage model (`seqU` with zero payoffs
   from date 2). The stage game has two pure equilibria (`footnote_11_12_stage`); "cooperate at
   date 0, then punish after mutual cooperation and fink otherwise" is perfect, by MWG's
   one-shot deviation principle, although mutual cooperation is not a one-period equilibrium
   (`footnote_11_12_many`). The extra action is ours (the text gives no example).

67. **Footnote 35 / p. 450, hybrid equilibria (departure).** "The intuitive criterion also
   disposes of the mixed-strategy (hybrid, semi-separating) equilibria" is proved for every
   hybrid PBE (finitely supported sender mixing, pure firm response) in which some action is
   sent with positive probability by both types (`0 < α < 1`), with the criterion extended to
   mixed sender strategies (`TSigGame.FailsICHybrid`: the deviation must be sent by no type;
   it reduces to `TSigGame.FailsIC` for pure strategies, `failsICHybrid_pure_iff`)
   (`footnote_11_35`). Hybrid PBE in which no action is shared (only `H` mixing along its own
   indifference curve) are separating and are not covered by this theorem. The deviation is
   the `B` of `claim_11_6_q`; that `B` is sent by no type follows from equilibrium optimality.
   A genuinely semi-separating PBE (`L = 1`, `H = 2`, `α = 1/2`; `L` mixes ½-½ between `(0, 1)`
   and `(2/3, 5/3)`, `H` sends `(2/3, 5/3)`) shows the hypotheses are met
   (`footnote_11_35_instance`, in `SignalingExamplesThree`, for module size).

68. **First-bid auction uniqueness in full generality (fn 18, Maskin-Riley; Exercise 11.10,
   p. 435).** Module `AuctionUniqueness`. No monotonicity, continuity, differentiability or
   boundary condition is assumed; the bid function is required to be measurable (otherwise
   the expected payoff, an integral over the rival's type, is not defined; in Lean it would be
   the junk value `0`). Three departures from the printed claims:
   (a) **Tie rule (false as formalised with ties lost).** `fbPayN` counts ties as losses. With
   that rule "every equilibrium is linear" is false: everybody bidding `1` is a symmetric
   equilibrium (every type wins with probability `0`; any winning bid exceeds his valuation)
   (`exercise_11_10_ties_lose_pooling`). Uniqueness is proved for Tirole's rule, ties broken
   uniformly at random among the highest bidders (`fbPayNR`, winning probability
   `∑_k C(m, k) L^{m−k} T^k/(k + 1)`, `fbWinN`); the linear bid is an equilibrium of it
   (`exercise_11_10_random_ties`), and Tirole's two-bidder `fbPay` (fair coin) is its case
   `n = 2`, `α = 1` (`fbPay_eq_fbPayNR`).
   (b) **Type 0 (book imprecise).** `b(0) = 0` is not forced: every symmetric equilibrium bids
   `(n − 1)αt/((n − 1)α + 1)` (`t/2` in fn 18) at every type `t ∈ (0, 1]` and has `b(0) ≤ 0`
   (`exercise_11_10_unique_general`, `footnote_11_18_unique_general`), and every such `b` is an
   equilibrium (`exercise_11_10_unique_general_iff`, `footnote_11_18_unique_general_iff`); e.g.
   `b(0) = −1` (`exercise_11_10_bottom_type`, `footnote_11_18_bottom_type`). The statement holds
   at every positive type, not merely almost everywhere, because each type's own optimality is
   required.
   (c) **Type 0's optimality is used.** The equilibrium condition is imposed at every type in
   `[0, 1]`, including `t = 0`; this is what excludes the other solutions
   `b(t) = βt − K t^{−(n−1)α}`, `K > 0`, of the differential equation (informal remark, not
   formalised: against them type 0 has no best bid).
   Proof (`fb_unique_core`): no atoms in the bid distribution (a type above an atom gains by
   overbidding it, one below it loses money); the probability `q(t)` of outbidding a rival is
   nondecreasing (revealed preference), has no flat at a positive level (that would be an
   atom) and is positive for `t > 0` (otherwise the types in `(0, t)` all bid the essential
   infimum of the bids); so `b` is strictly increasing on `(0, 1]` and `q(t) = t^α`; the
   envelope lemma (`fb_envelope`, no differentiability) gives `U(t) = U(0) + ∫₀ᵗ s^γ ds`, and
   type 0's optimality gives `U(0) = 0`. Asymmetric and mixed equilibria: item 69.

69. **First-bid auction uniqueness: mixed strategies and asymmetric equilibria (fn 18, Exercise
   11.10, p. 435).** Modules `AuctionMixed`, `AuctionAsymmetric`; same model as item 68 (ties
   broken at random, `F(t) = t^α`). A mixed strategy is a Markov kernel `κ` from types to bids,
   and a mixed equilibrium requires, for every type, that almost every bid of `κ t` be a best
   reply (`IsTSymMixedEq`, `IsTAsymMixedEq2`); pure strategies are measurable bid functions
   (deterministic kernels). Results: every symmetric mixed equilibrium (any `n ≥ 2`) is pure and
   linear, `κ t` being the Dirac mass at the linear bid for every `t ∈ (0, 1]`
   (`exercise_11_10_mixed`, `footnote_11_18_mixed`); with two bidders every asymmetric
   equilibrium, pure (`exercise_11_10_asym_two`, `footnote_11_18_asym`) or mixed
   (`exercise_11_10_mixed_asym_two`, `footnote_11_18_mixed_asym`), is the symmetric linear one on
   `(0, 1]`. As in item 68 the statements hold at every positive type (not only almost every
   one), and type `0` only satisfies `b(0) ≤ 0` (each bidder separately; mixed: `κ 0` is
   concentrated on `(−∞, 0]`). The mixed and asymmetric proofs are run on an abstract
   description of a bid distribution (`BidDist`) with a "type `x` may bid `c`" relation, so that
   every bid in the support is pinned down (`fb_unique_core_rel`, `fb_asym_core`); the route for
   asymmetric equilibria is no atoms, strict monotonicity, a common top bid, no gaps, and then
   the Maskin-Riley/Lebrun comparison for identical priors (`fb_asym_compare`): at a common bid
   where bidder 1's type is the higher one, the ratio of bid distribution functions `G₁/G₂` is
   nondecreasing, contradicting `G₁ = G₂ = 1` at the common top bid. Asymmetric equilibria
   with `n ≥ 3` bidders: item 70.

70. **Asymmetric equilibria with `n` bidders (Exercise 11.10, p. 435).** Module
   `AuctionAsymmetricN`. Model: bidder `j` uses a measurable bid function or a Markov kernel;
   against rivals bidding below `c` with probabilities `G_j(c)` and exactly `c` with
   probabilities `T_j(c)` (independent), the probability of winning at `c` is
   `∑_{S} ∏_{j ∈ S} T_j(c) ∏_{j ∉ S} G_j(c) / (|S| + 1)` over the sets `S` of tied rivals
   (`fbWinAsym`; ties broken uniformly at random; with identical rivals this is `fbWinN`,
   `fbWinAsym_const`, so `fbPayAsym` extends `fbPayNR`, `fbPayAsym_const`). Nothing breaks for
   `n ≥ 3`: every (possibly asymmetric) pure or mixed equilibrium is symmetric and linear,
   `b_i(t) = (n − 1)αt/((n − 1)α + 1)` for every bidder and every `t ∈ (0, 1]`, `b_i(0) ≤ 0`
   (`exercise_11_10_asym`, `exercise_11_10_mixed_asym`; the `n = 2` results of item 69 are the
   case `n = 2`). Departures from the two-bidder route: (a) positivity is proved first and
   with atoms allowed (`fb_asymN_pos`): if a type `t > 0` won with probability zero, some rival
   would bid at least `t` almost surely; among such rivals one with the largest essential
   infimum `e` of bids leads to a contradiction, since a type below `t` bidding above `e` wins
   only if some bidder bids above his bid almost surely; (b) no atoms (`fb_asymN_noatom`): a
   shared atom is overbid; at a solo atom every other bidder leaves a gap just below it (the
   other rivals' distributions being a common positive factor), so the atom types lower their
   bid; (c) the "no gaps" lemma of the two-bidder proof does not generalise (a third bidder may
   bid inside a gap of the first), and it is not needed: the ratio propagation
   (`fb_asymN_prop`) treats gaps of either bidder at the supremum, by the pairwise comparison
   with the common factor `∏_{j ∉ {i, k}} G_j` (`fb_asymN_cmp`); (d) the comparison makes all
   bid distributions equal (`fb_asymN_equal`), after which each bidder faces `G^{n−1}` with his
   own `G` and the symmetric relational argument applies (`fb_asymN_core`).
