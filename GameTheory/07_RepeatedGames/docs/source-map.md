# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 8,
"Repeated Games", pp. 133-161 (chapter body pp. 133-160, Notes pp. 160-161, footnotes 1 and 2 on
pp. 143 and 147). Printed pages; book period `t = 1, 2, …` is Lean index `t = 0, 1, …`. Lean
names relative to `OR.RepeatedGames` (names from project 01, `OR.StrategicGames`, project 05,
`OR.PerfectInformation`, MWG Chapter 9, `MWG.DynamicGames`, and MWG Chapter 12,
`MWG.MarketPower`, are marked as such where they appear).
Covered: the three criteria on payoff streams (discounting, limit of means, overtaking) and the
infinitely repeated game of Definition 137.1 as a game of project 05, with Nash and subgame
perfect equilibria for each criterion and bridges to project 05 and to MWG's repeated games
(§8.1-§8.3); machines (generic Moore machines, reused by Chapter 9), Examples 141.1-141.3 and
Exercise 143.1 (§8.4); minmax payoffs, enforceability, feasibility by cycles and the Nash folk
theorems for the limit of means and discounting (Propositions 144.1, 144.3, 145.2) (§8.5); the
perfect folk theorems for the limit of means (Proposition 146.2), overtaking (Proposition 149.1)
and discounting (Proposition 151.1), with full proofs of the two the book leaves to the reader
(§8.6-§8.8); the one-deviation property for discounting (Lemma 153.1), closedness of the subgame
perfect equilibrium payoff set (Lemma 153.3) and Abreu's simple strategies (Proposition 154.1)
(§8.9); and finitely repeated games: Propositions 155.1, 156.1, 157.2 and Benoît and Krishna's
perfect folk theorem, Proposition 160.1, proved in full (§8.10). Every numbered item
(1 definition, 11 propositions, 2 lemmas, 3 examples, 9 exercises) and every exercise part
(12 units; Exercise 148.1 has parts [a], [b] and Exercise 152.1 parts [a]-[c]) is formalised.
Unnumbered definitions and claims are named `def_8_<section>_<letter>` and
`claim_8_<section>_<letter>` in order of appearance (126 rows in all, 8 of them verbal only and
15 more with a verbal remainder or illustrated by a theorem). Items marked **listed (verbal)**
have no mathematical content. Nothing is OPEN. Departures from the printed text are in
[corrections](corrections.md).

## §8.1 The basic idea (pp. 133-134)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.1.a, p. 133 | The Prisoner's Dilemma (Fig 134.1) has a unique Nash equilibrium `(D, D)`; `D` strictly dominates `C` for each player; both players prefer `(C, C)` to `(D, D)` | `claim_8_1_a` (via project 01 `example_16_2`, `example_16_2_dominance`, `claim_2_3_c`); payoffs `pdU`, `figure_134_1` |
| Claim 8.1.b, p. 133 | (C,C) in every period is stable if a defection ends cooperation (kernel: grim in the δ-discounted PD is an SPE iff δ ≥ 1/3) | `claim_8_1_b`; `grimProfile`, `PDCoop`, `pdCoop_append`, `pdCoop_nil`, `play_grimProfile_coop`, `play_grimProfile_not_coop`, `pathFrom_grimProfile_coop`, `pathFrom_grimProfile_not_coop`, `tsum_grimProfile_coop`, `tsum_grimProfile_not_coop`, `pdU_cc`, `pdU_dd`, `pdU_update_cc`, `pdU_update_dd_le`, `tsum_disc_const` |
| Claim 8.1.c, pp. 133-134 | Social norms, punishment, credible threats, rewards for punishers; the two sides of the folk theorems | listed (verbal) |
| Figure 134.1, p. 134 | The Prisoner's Dilemma `(C,C)=(3,3)`, `(C,D)=(0,4)`, `(D,C)=(4,0)`, `(D,D)=(1,1)` | `pdU`, `figure_134_1` (equals project 01's `prisonersDilemma`) |

## §8.2 Infinitely repeated games vs. finitely repeated games (pp. 134-136)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.2.a, p. 134 | In every finite repetition of the PD the only NE outcome is (D,D) in every period | `claim_8_2_a`, `pd_isStageNash_iff` |
| Claim 8.2.b (limit of means), pp. 134-135 | In the infinitely repeated PD the set of SPE payoff profiles is huge | `claim_8_2_b` (LoM kernel: every feasible w with w₁, w₂ > 1, in particular (3,3), via Prop 146.2); discounting kernel is `claim_8_1_b` (grim, δ ≥ 1/3; batch with Lemma 153.1) |
| Claim 8.2.b (discounting), pp. 134-135 | SPE payoff set of the infinitely repeated PD is huge (discounting half: (3,3) is an SPE payoff for δ ≥ 1/3; LoM half `claim_8_2_b`, batch 5) | `claim_8_2_b_disc` |
| Claim 8.2.c, p. 135 | The finitely repeated PD has a unique SPE | `claim_8_2_c`; MWG cross-check `claim_8_2_c_mwg` (= `MWG.DynamicGames.proposition_9_B_4_instance`) |
| Claim 8.2.d, pp. 135-136 | Modelling discussion: perceived vs physical horizon, laboratory PD, the "ar"/"mjo" comments, declining discount factors, continuity between finite and infinite horizons | listed (verbal) |

## §8.3 Infinitely repeated games: definitions (pp. 136-139)

| Source | Claim | Lean |
|---|---|---|
| Definition 8.3.a, pp. 136-137 | Standing assumption: compact action sets, continuous preferences; simultaneous moves with perfect monitoring | `def_8_3_a` (compact `Aᵢ`, continuous `uᵢ`, finite `N` give bounded payoffs), `def_8_3_a_finite`; perfect monitoring = strategies of whole histories (`RStrategy`) |
| Definition 137.1, p. 137 | Infinitely repeated game of `G`: extensive game with perfect information and simultaneous moves, `H = {∅} ∪ ⋃ Aᵗ ∪ A^∞`, `P(h) = N`, `≿*ᵢ` a weakly separable preference relation on `A^∞` | `RepeatedGameData`, `RepeatedGameData.toSimultaneousGame`, `definition_137_1`; game form `repeatedForm` (project 05 `SimultaneousGameForm`), `infTerminal`, `termSeq` |
| Claim 8.3.b, p. 137 | A history is terminal iff infinite; after every nonterminal history every player chooses in `Aᵢ`; a strategy is a function from finite outcome sequences to `Aᵢ` | `claim_8_3_b`, `strategyEquiv`, `ofR`, `toR`, `toR_ofR`, `ofR_toR`, `repeatedForm_isNonterminal`, `repeatedForm_mem_actionSetOf`, `repeatedForm_isInfiniteHistory` |
| Model, pp. 137-139 | Histories, strategies, outcome path, payoff streams | `RHist`, `RStrategy`, `RProfile`, `play`, `histFrom`, `pathFrom`, `outcome`, `stream`, `histFrom_succ'`, `histFrom_eq`, `length_histFrom`, `pathFrom_congr`; project 05 bridge `jointAct_ofR`, `playFrom_ofR`, `outcomeFrom_ofR`, `outcome_ofR` |
| Definition 8.3.c, p. 137 | Payoff-based preferences: whether `(aᵗ) ≿*ᵢ (bᵗ)` depends only on the streams `(uᵢ(aᵗ))`, `(uᵢ(bᵗ))` | `streamRel`, `PayoffBased`, `def_8_3_c`; weak separability of Def 137.1 on streams and on paths: `WeaklySeparable`, `streamRel_weaklySeparable` |
| Definition 8.3.d, p. 137 | Discounting: `(vᵗ) ≿ (wᵗ)` iff `∑ δᵗ⁻¹(vᵗ − wᵗ) ≥ 0`, `δ ∈ (0,1)` | `discWeakPref`, `discPrefers`, `def_8_3_d`, `disc_tsum_swap`, `disc_tsum_sub`, `discPrefers_iff_discPayoff_lt`, `discWeakPref_iff_discPayoff_le` |
| Claim 8.3.e, p. 137 | The discounted sum is well defined since payoffs lie in a bounded set | `claim_8_3_e` (bounded streams, `BoundedStream`, `summable_disc`); premise needed: `claim_8_3_e_unbounded` (correction 5) |
| Definition 8.3.f, p. 138 | Discounted payoff profile `((1 − δ)∑_{t=1}^{∞} δᵗ⁻¹vᵢᵗ)ᵢ` (printed to `T`) | `discPayoff`, `discPayoffProfile`, `def_8_3_f`, `discPayoff_const` (correction 6) |
| Definition 8.3.f, p. 138 (game form) | Payoff profile of a strategy profile under discounting (sum to `∞`) / limit of means | `discValue`, `HasLoMValue`, `isNE_disc_iff_discValue`, `boundedStream_stream` |
| Claim 8.3.g, p. 138 | The limit of averages `lim_T ∑ vᵗ/T` need not exist (averages may oscillate) | `claim_8_3_g` (bounded ±1 stream `oscStream`; `oscStream_sum_pow`, `oscStream_sum_even`, `oscStream_sum_odd`) |
| Definition 8.3.h, p. 138 | Limit of means: `(vᵗ) ≻ (wᵗ)` iff `liminf ∑_{t≤T}(vᵗ − wᵗ)/T > 0` | `lomPrefers` (ε-form), `def_8_3_h` (book's liminf form, in `EReal`), `lomWeakPref` |
| Claim 8.3.i, p. 138 | "i.e.": liminf > 0 iff ∃ ε > 0 with average > ε for all but finitely many T | `claim_8_3_i` (real liminf, bounded streams), `def_8_3_h` / `eps_iff_liminf_ereal` (general, EReal), `eps_iff_liminf_real` |
| Definition 8.3.j, p. 138 | LoM payoff profile `lim_T (∑_{t≤T} vᵢᵗ/T)ᵢ` if it exists | `HasLoMPayoff`, `IsLoMPayoffProfile`, `def_8_3_j`, `hasLoMPayoff_unique`, `hasLoMPayoff_const`, `lomPrefers_of_hasLoMPayoff`, `hasLoMPayoff_le_of_lomPrefers` |
| Claim 8.3.k, p. 138 | LoM-preferred ⇒ discount-preferred for δ close enough to 1 | `claim_8_3_k` (bounded streams; strong form: all `δ ∈ (δ₀, 1)`), via `abel_partial`, `disc_pos_of_partial_sums` |
| Claim 8.3.l, p. 138 | A single-period change can matter under discounting; finitely many periods do not matter under LoM | `claim_8_3_l_disc` (single-period update, any stream), `claim_8_3_l_disc_of_le` (pointwise ≥, one strict, bounded); `claim_8_3_l_lom` (eventually equal streams: indifferent, and compare identically with every third stream on either side), `claim_8_3_l_lom_update` |
| Claim 8.3.m, p. 138 | `(0,…,0,2,2,…)` is LoM-preferred to `(1,1,…)` for any number of initial zeros | `claim_8_3_m` (via `lomPrefers_of_eventually_ge`) |
| Claim 8.3.n, p. 138 | Decision makers may put overwhelming emphasis on the long run (nationalist struggles) | listed (verbal) |
| Definition 8.3.o, p. 139 | Overtaking: `(vᵗ) ≻ (wᵗ)` iff `liminf ∑_{t≤T}(vᵗ − wᵗ) > 0` | `overtakes` (ε-form), `def_8_3_o` (book's liminf form in `EReal`, possibly `+∞`), `overtakesWeak`, `overtakes_of_lomPrefers` |
| Claim 8.3.p, pp. 138-139 | Overtaking treats periods symmetrically, emphasises the long run, and is sensitive to a single-period change | `claim_8_3_p` (`vᵗ ≥ wᵗ` ∀t, one strict ⇒ v overtakes w); rest listed (verbal) |
| Claim 8.3.q, p. 139 | `(1,−1,0,…)` is discount-preferred to `(0,0,…)` for every δ ∈ (0,1), indifferent under LoM and overtaking | `claim_8_3_q` (`exQ`, `exQ_sum`) |
| Claim 8.3.r, p. 139 | `(−1,2,0,…)` overtakes `(0,0,…)`; LoM-indifferent | `claim_8_3_r` (`exR`, `exR_sum`) |
| Claim 8.3.s, p. 139 | `(0^M,1,1,…)` LoM-preferred to `(1,0,0,…)` for every M; for every δ there is M* with the latter discount-preferred for all M > M* | `claim_8_3_s` (`exLate`, `exFirst`, `tsum_exLate`, `tsum_exFirst`) |
| Definition 8.3.t, p. 139 | The δ-discounted, limit of means and overtaking infinitely repeated games of `⟨N,(Aᵢ),(uᵢ)⟩`; their Nash and subgame perfect equilibria | `discountedGame`, `def_8_3_t`, `IsNE`, `IsSPE` (one definition for all criteria `R`), `IsSPE.isNE`, `discWeakPref_iff_not_discPrefers`, `discWeakPref_prependSeq`; bridges `isNE_disc_iff_isNashEquilibrium`, `isSPE_disc_iff_isSubgamePerfect` (project 05) |
| Claim 8.3.u, p. 139 (implicit) | The three repeated games are infinitely repeated games in the sense of Def 137.1 (weakly separable preference relations) | Discounting: `claim_8_3_u_disc_separable`, `claim_8_3_u_disc_total`, `claim_8_3_u_disc_trans` (bounded), `discPrefers_irrefl`, `discPrefers_trans`. LoM/overtaking: `claim_8_3_u_lom_separable`, `claim_8_3_u_overtakes_separable`, `lomPrefers_irrefl`, `lomPrefers_trans`, `overtakes_irrefl`, `overtakes_trans`, `lomWeakPref_total`, `overtakesWeak_total`; NOT preference relations: `claim_8_3_u_lom_counterexample`, `claim_8_3_u_lom_not_transitive`, `claim_8_3_u_overtakes_counterexample`, `claim_8_3_u_overtakes_not_transitive` (correction 8) |
| Definition 8.3.v, p. 139 | `u(a)`; payoff profile; feasible payoff profile (rational convex combination) | `payoffVec`, `IsPayoffProfile`, `IsFeasible`, `def_8_3_v` (every payoff profile is feasible) |
| Claim 8.3.w, p. 139 | Real coefficients in the literature complicate the argument while adding little | listed (verbal) |
| Claim 8.3.x, p. 139 | A feasible payoff profile need not be a payoff profile (PD: `(2,2) = ½u(C,C) + ½u(D,D)`) | `claim_8_3_x` |
| Exercise 139.1, p. 139 | With different discount factors a repeated-game payoff profile need not be feasible | `exercise_139_1` (`u(a) = (1,0)`, `u(b) = (0,1)`, `a` for `T ≥ 1` periods then `b`, `δ₁ < δ₂`: payoffs `(1 − δ₁ᵀ, δ₂ᵀ)`, sum `> 1`), `exr139U`, `exr139Profile`, `outcome_exr139Profile`, `exr139_feasible_sum` |
| Bridge (not a book item), MWG Chapters 9 and 12 | MWG's histories (most recent first), `osValue`, `IsRepeatedSPNE` | `toOS`, `ofOS`, `toOS_ofOS`, `ofOS_toOS`, `osPlay_toOS`, `osPath_toOS`, `osValue_toOS`, `toOS_update`, `discValue_eq_osValue`, `isSPE_disc_iff_isRepeatedSPNE` |

## §8.4 Strategies as machines (pp. 140-143)

| Source | Claim | Lean |
|---|---|---|
| Definition 8.4.a, p. 140 | Machine for player i: `⟨Qᵢ, qᵢ⁰, fᵢ, τᵢ⟩`, `fᵢ : Qᵢ → Aᵢ`, `τᵢ : Qᵢ × A → Qᵢ` | `Machine` (generic Moore machine `Machine Q I O`), `RMachine`, `def_8_4_a`; API `Machine.state`, `Machine.act`, `Machine.Executes`, `Machine.numStates`, `Machine.comap`, `Machine.startAt`, `Machine.state_append`, `Machine.state_append_singleton`, `Machine.act_append`, `Machine.executes_iff`, `Machine.executes_act`; Ch 9 embedding `opponentMachine`, `opponentMachine_act`, `opponentMachine_executes`, `Machine.state_comap`, `Machine.act_comap`, `Machine.executes_comap` |
| Definition 8.4.b, p. 140 | Operation of a machine: initial state in period 1, plays `fᵢ(qᵢ)`, moves to `τᵢ(qᵢ, a)`; the outcome of a machine profile is the outcome of the executed strategies | `jointInit`, `jointOut`, `jointStep`, `runState`, `runPath`, `execProfile`, `def_8_4_b`, `runState_zero`, `runState_succ`, `runState_eq`, `runPath_eq_outcome`, `runPath_eq_outcome_of_executes` |
| Claim 8.4.c, p. 140 | The names of the states have no significance | listed (verbal); precise kernel `claim_8_4_c` (relabelling states by a bijection leaves the executed strategy unchanged) |
| Claim 8.4.d, p. 140 | The transition must read the player's own action, since strategies prescribe actions after histories inconsistent with one's own plan | `claim_8_4_d` (grim is executed by no machine reading only one player's action) |
| Claim 8.4.i, p. 140 | The set `Qᵢ` is unrestricted: every strategy is executed by some machine | `claim_8_4_i` (`Machine.ofFun`, `Machine.state_ofFun`, `Machine.executes_ofFun`) |
| Example 141.1, p. 141 (Figure 141.1) | The two-state machine `{𝒞, 𝒟}` carries out the grim strategy | `grimStrategy`, `grimMachine`, `example_141_1` |
| Claim 8.4.e, p. 141 | The grim machine is "the simplest one" carrying out grim | `claim_8_4_e` (every machine executing grim has at least two states) |
| Example 141.2, p. 141 (Figure 141.2) | Machine `M₁` (punish `D` for three periods); a machine must have at least four states to carry out this strategy | `mOne`, `example_141_2` (behaviour, `numStates = 4`, every finite machine executing `mOne.act` has `≥ 4` states) |
| Example 141.3, pp. 141-142 (Figures 142.1, 142.2) | Machine `M₂`; play of `(M₁, M₂)` in periods 1-6: states, outcomes, payoffs | `mTwo`, `pdQ`, `pdMachines`, `figure_142_2`, `figure_142_2_payoffs` |
| Claim 8.4.f, p. 142 | In period 6 the state pair equals that of period 1; states and outcomes then cycle with period 5 | `claim_8_4_f` |
| Claim 8.4.g, pp. 142-143 | With finitely many states a cycle is eventually reached (the machines are "Markovian") | `claim_8_4_g` (via `iterate_eventually_periodic`, `jointStep`); single machine on a constant input `Machine.act_replicate_eventually_periodic` |
| Claim 8.4.h, p. 143 | The cycle does not necessarily start in period 1 | `claim_8_4_h` (`dOnceMachine`, `claimHMachines`) |
| Exercise 143.1, p. 143 | Not every strategy can be executed by a machine with finitely many states | `exercise_143_1` (`squareStrategy`, `not_eventually_periodic_squares`; needs `c ≠ d` in `Aᵢ` and nonempty `Aⱼ`), `exercise_143_1_printed_false`, `exercise_143_1_printed_false_empty` |

## §8.5 Trigger strategies: Nash folk theorems (pp. 143-146)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.5 (verbal), pp. 143, 146 | Punishment "may take many forms"; trigger strategies; SPE rules out incredible threats | listed (verbal) |
| Claim 8.5.a, p. 143 | `w = ∑ₐ (βₐ/γ)u(a)`: the path repeating a cycle of length γ with βₐ copies of each a has average payoff w over the cycle and in the whole repeated game | `claim_8_5_a`, `isFeasible_iff_nat` (rational weights = integer βₐ/γ), `exists_cycle`, `cyclePath`, `cyclePath_add`, `sum_range_cyclePath`, `sum_range_mul_periodic`, `hasLoMPayoff_periodic` |
| Definition 8.5.b, p. 143, (143.2) | Minmax payoff `vᵢ = min_{a₋ᵢ} max_{aᵢ} uᵢ(a₋ᵢ,aᵢ)` | `def_8_5_b` (MWG `minimaxValue`, min and max attained for finite games), `bestReplyValue_update_self`, `minimaxValue_le_bestReplyValue`, `IsMinmaxProfile`, `exists_isMinmaxProfile`, `bestReplyValue_eq_of_isMinmaxProfile` |
| Definition 8.5.c, p. 143 (+ footnote 1) | (Strictly) enforceable payoff profiles and outcomes; "individually rational" (footnote 1, verbal) | `IsEnforceable`, `IsStrictlyEnforceable`, `IsEnforceableOutcome`, `IsStrictlyEnforceableOutcome`, `def_8_5_c`; footnote listed (verbal) |
| Definition 8.5.d, pp. 143-144 | `p₋ᵢ` a solution of (143.2), `bᵢ(a₋ᵢ) ∈ Bᵢ(a₋ᵢ)`; `p₋ᵢ` is the most severe punishment | `punish`, `isMinmaxProfile_punish`, `u_update_punish_le`, `IsBestResp`, `exists_isBestResp`, `bestResp`, `isBestResp_bestResp`, `u_update_bestResp`, `bestReplyValue_eq_of_isBestResp`, `isBestResp_iff_mem_bestResponse` (bridge to project 01 `bestResponse`), `def_8_5_d` |
| Claim 8.5.e, p. 144 | `p₋ᵢ` and `bᵢ` depend only on the preferences, not on the payoff representations | `claim_8_5_e` |
| Claim 8.5.f, p. 144 | Punishments are deterministic; randomised punishments change the enforceable payoffs (the structure of the equilibrium set is unchanged: verbal) | `claim_8_5_f` (Matching Pennies: pure minmax 1, mixed ≤ 0), `mixedMinmax`, `mixedMinmax_le`, `mixedMinmax_le_minimaxValue`, `mpU`, `halfMixed`; "structure of the set of equilibria" listed (verbal) |
| Claim 8.5.g, p. 144 | "The set of NE payoff profiles of the LoM game is the set of all feasible enforceable payoff profiles" | FALSE as printed: `claim_8_5_g_printed_false` (`fracCount`, `fracCount_step`, `fracPath`, `pdU_fracPath`, `hasLoMPayoff_fracPath`, `isFeasible_pdU_rat`); corrected inclusions `claim_8_5_g` |
| Proposition 144.1, p. 144 | Every NE payoff profile of the LoM game, and of the δ-discounted game, is enforceable | `proposition_144_1_lom`, `proposition_144_1_disc` (finite games; δ ∈ [0,1)), SPE at every history via MWG: `minimax_le_discPayoff` (`minimax_le_spne_value` through `isSPE_disc_iff_isRepeatedSPNE`); helpers `play_update`, `le_discPayoff`, `minimaxValue_le_stream_bestResp`, `le_avg_of_forall_le` |
| Exercise 144.2, p. 144 | Two players: for any machine of player 2 there is a machine of player 1 giving her at least v₁ | `exercise_144_2` (per period, discounted for every δ ∈ [0,1), and LoM whenever it exists) |
| Proposition 144.3, pp. 144-145 | Nash folk theorem (LoM): every feasible enforceable payoff profile is a NE payoff profile | `proposition_144_3`; trigger profile `soleDeviant`, `firstDev`, `trigger`, `outcome_trigger`, `trigger_deviation`, `not_lomPrefers_of_eventually_le`, `trigger_isNE_lom` (any target path with enforceable LoM payoffs) |
| Exercise 145.1, p. 145 | A machine executing the trigger strategy sᵢ | `triggerMachine`, `triggerMachine_state`, `exercise_145_1` (executes sᵢ; γ + \|N\| states) |
| Claim 8.5.h, p. 145 | sᵢ is a trigger strategy; other strategies (e.g. those of Prop 146.2) also prove Prop 144.3 | `claim_8_5_h` (the Prop 146.2 machine profile is a NE with payoff w, payoff w after every history) |
| Proposition 145.2, p. 145 | Nash folk theorem (discounting): strictly enforceable feasible w; ∀ ε > 0 ∃ δ̲ < 1 ∀ δ > δ̲ a NE with \|w' − w\| < ε | `proposition_145_2` (coordinatewise); helpers `periodic_shift`, `sum_range_periodic_window`, `disc_periodic`, `periodic_disc_uniform`, `disc_deviation_nonpos`; MWG cross-check (two players, exact w, SPE): `proposition_145_2_mwg` |
| Claim 8.5.i, p. 145 | In G₁ and G₂ each minmax payoff is 1 and p₋₁ = p₋₂ = D | `claim_8_5_i`, `bestReplyValue_fin2` |
| Claim 8.5.j, pp. 145-146 | G₁: D dominates C, (D,D) a stable order (NE); G₂: A strictly dominates D for player 1, (D,D) not a NE | `claim_8_5_j` |
| Claim 8.5.k, p. 146 | G₂: the trigger profile supporting (A,A) is a NE but its punishment is incredible (not SPE) | `claim_8_5_k` (NE of LoM game with payoff (2,3); not SPE under LoM; not SPE under discounting for any δ ∈ [0,1)), `gTwoTrigger`, `gAA`, `gAD`, `punish_gTwoU_one`, `soleDeviant_eq_none_of_ne`, `stream_gTwoTrigger_after`, `stream_gTwoTrigger_after_dev` |
| Figure 146.1, p. 146 | The game `G₂`: `(A,A)=(2,3)`, `(A,D)=(1,5)`, `(D,A)=(0,1)`, `(D,D)=(0,1)` | `gTwoU`, `figure_146_1` |
| Exercise 146.1, p. 146 | δ = 1/2, G₂: ((A,A),(A,A),…) is not an SPE outcome path | `exercise_146_1` (helpers `discPayoff_mono`, `discPayoff_add_const`, `discPayoff_head`) |

## §8.6 Punishing for a limited length of time: a perfect folk theorem for the limit of means criterion (pp. 146-149)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.6.a, p. 146 | Indefinite punishment is unnecessarily harsh; under LoM finite punishment gives punishers the path payoff, hence is an SPE | listed (verbal); precise content = `proposition_146_2`, `claim_8_6_d` |
| Proposition 146.2, pp. 146-148 | Perfect folk theorem (LoM): every feasible strictly enforceable payoff profile is an SPE payoff profile | `proposition_146_2`, `proposition_146_2_machine` (book's machines, g*, m*), `pfProfile_isSPE` (any g ≥ gains, any m* with γg + m*vᵢ ≤ m*wᵢ); machine `PFState`, `pfStart`, `pfLast`, `pfNext`, `aloneDeviant`, `aloneDeviant_self`, `aloneDeviant_eq_some`, `pfTrans`, `pfOut`, `pfMachine`, `pfProfile`, `pfState`, `pfMachine_state`, `pfProfile_apply`, `pfState_append_singleton`, `pfMachine_numStates`; runs `pf_punish_run`, `pf_norm_run`, `pf_reach`, `pf_conform_run`, `pf_eq_update_of_norm`, `pf_eq_update_of_punish`, `pf_step_dev`, `pf_dev_cycle`, `pf_sum_cycle`, `pf_dev_block`, `pf_run_trans`, `pf_run_out`, `pathFrom_pfProfile_of_start`; averaging lemmas `sum_le_of_blocks`, `hasLoMPayoff_of_sum_bounded`, `not_lomPrefers_of_sum_le`, `not_lomPrefers_of_blocks`, `hasLoMPayoff_of_blocks`; `nat_succ_mod_of_lt`, `nat_succ_mod_of_not_lt`, `cyclePath_of_lt` |
| Claim 8.6.b, p. 147 | g* exists; there is m* ≥ 1, a multiple of γ, with γg* + m*vᵢ ≤ m*wᵢ | `claim_8_6_b`, `maxGain`, `le_maxGain`, `exists_punishLength` |
| Definition 8.6.c (footnote 2), p. 147 | m (mod γ) ∈ {1,…,γ} | `def_8_6_c`, `bookMod` |
| Claim 8.6.d, p. 147 | Under the machine profile the payoff profile is w after every history | `claim_8_6_d` |
| Claim 8.6.e, p. 148 | Punishment delayed to the end of the cycle so that the punishment length need not account for low payoffs in the rest of the cycle | listed (verbal); used in `pf_dev_block` (block = deviating cycle + m* punishment periods) |
| Exercise 148.1 (game), p. 148 | Infinite horizon game: G played between long-lived player 1 (limit of means) and short-lived players (one per period, informed of all previous actions, own-period payoff) | `IsLongShortSPE` (SPE of this game form on the same histories/strategies), `isLongShortSPE_iff` (short-lived condition ⟺ best response after every history) |
| Exercise 148.1 [a], p. 148 | Find the set of SPE when G is the Prisoner's Dilemma | `exercise_148_1_a` (SPE ⟺ short-lived always D and, after every history, player 1 plays C with lower density 0), `exercise_148_1_a_payoff` (player 1's LoM payoff is 1 whenever it exists; always-D is an SPE; C in period 1 only is an SPE), `coopInd`, `stream_pdU_of_shortD` |
| Exercise 148.1 [b], p. 148 | Modified PD (player 2's payoff at (C,D) is 0): for every rational x ∈ [1,3] an SPE with player 1's average payoff x | `exercise_148_1_b`; `pdModU`, `lsTarget`, `LSDev`, `lsProfile`, `lsDev_append_singleton`, `lsDev_histFrom_mono`, `lsPay`, `pdModU_target`, `ls_path_of_nodev`, `ls_nodev_self`, `ls_stream_lom`, `lsProfile_isLongShortSPE` |
| Claim 8.6.f, p. 148 | In G₂, v₁ = v₂ = 1; the Prop 146.2 profile for (A,A) has γ = 1 and m* = 2: each player plays A unless the other deviated in the previous period, then D for 2 periods, then A | `claim_8_6_f` (v = 1, g* = 2, m* = 2 works and m* = 1 fails, outcome (A,A) forever, the punisher's D-D-A after (A,D) and after (D,A)), `gTwoPF`, `gTwoCycle`, `gDA`, `maxGain_gTwoU`, `punish_gTwoU_zero`, `pfState_gTwo_dev`, `pfState_gAD`, `pfState_gDA`, `gTwoPF_apply`, `gTwoPF_isSPE` |
| Claim 8.6.g, pp. 148-149 | This profile is not an SPE under overtaking or discounting: after player 2's deviation player 1 prefers (1,1,2,2,…) to (0,0,2,2,…) (LoM-indifferent) | `claim_8_6_g` (SPE under LoM; not SPE under overtaking; not SPE under discounting for any δ ∈ (0,1)), `claim_8_6_g_streams` (the two printed streams), `gTwoPF_after_gAD`, `gTwoPF_streams` |
| Claim 8.6.h, p. 149 | To support (A,A) under overtaking/discounting, punishers must be punished for not punishing, and so on | listed (verbal); forward to §§8.7-8.8 |

## §8.7 Punishing the punisher: a perfect folk theorem for the overtaking criterion (pp. 149-150)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.7.a, p. 149 | For simplicity a strategy profile is constructed only for paths repeating a single strictly enforceable outcome a* | listed (verbal); precise content = `proposition_149_1` (constant path a*) |
| Proposition 149.1, pp. 149-150 | For any strictly enforceable outcome a* of G there is an SPE of the overtaking infinitely repeated game generating aᵗ = a* for all t | `proposition_149_1`, `proposition_149_1_machine` (machine form: `otMachine` executes, least tⱼ, T(j,t) ≥ 1, SPE, outcome a*), `otProfile_isSPE`, `outcome_otProfile` |
| Proposition 149.1 proof, p. 149 | M = max uᵢ(a); machine: states {Norm} ∪ {P(j,t): t ≥ 1}, initial Norm, output a*ᵢ / (p₋ⱼ)ᵢ / bᵢ(p₋ᵢ) | `OTState` (`some (j, n)` = P(j, n+1)), `punProf`, `u_punProf_self`, `otOut`, `otOut_some`, `otMachine`, `otProfile`, `otState`, `otMachine_state`, `otProfile_apply`, `otMachine_executes`, `otState_append_singleton`; M any upper bound |
| Proposition 149.1 proof, p. 150 | Transitions from Norm (lone deviant j → P(j, tⱼ), else stay) and from P(j,t) (all punish or ≥ 2 punishers deviate → P(j,t−1)/Norm; lone punisher j* deviates → P(j*, T(j,t))) | `otTrans`, `otTrans_norm_dev`, `otTrans_norm_stay`, `otTrans_punish_conform`, `otTrans_punish_two`, `otTrans_punish_one`, `otTrans_punish_update` (corrected reading: punished player's action irrelevant) |
| Claim 8.7.b, p. 150 | tⱼ (least t with M + t vⱼ < (t+1)uⱼ(a*)) and T(j,t) (as described) are well defined | `claim_8_7_b` (least tⱼ exists, tⱼ ≥ 1; T(j,t) ≥ 1 uniform in j* ≠ j), `exists_nat_forall_lt` |
| Claim 8.7.c, p. 150 | Any unilateral deviation after any history, incl. during punishments, is offset by subsequent punishment; "we leave it to you to verify that the strategy profile is an SPE" | listed (verbal); precise content `claim_8_7_c` (cumulative gain ≤ 0 at infinitely many periods, both paths in Norm); proof kernel: `otPot`, `ot_step_eq`, `ot_step_le`, `sum_le_of_pot`, `sum_eq_of_pot`, `otDec`, `otTrans_conform`, `otTrans_self_punish`, `otTrans_dev`, `otDec_run`, `ot_reach_norm`, `ot_conform_norm`, `otState_run`; lone-deviant helpers `aloneDeviant_spec`, `aloneDeviant_eq_none_of_two`, `aloneDeviant_eq_none_of_not`, `aloneDeviant_congr` |

## §8.8 Rewarding players who punish: a perfect folk theorem for the discounting criterion (pp. 150-153)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.8.a, p. 150 | The Prop 149.1 profile may fail to be an SPE under discounting | listed (verbal) |
| Claim 8.8.b, p. 151 | The extra hypothesis of Prop 151.1 is "usually called full dimensionality" | listed (verbal); cf. `exercise_152_1_c` (the hypothesis cannot be dropped) |
| Proposition 151.1, p. 151 | Perfect folk theorem for discounting: ∃ δ̲ < 1, ∀ δ ∈ (δ̲,1), an SPE with path a* | `proposition_151_1`, `proposition_151_1_machine`, `rwProfile_isSPE`, `rw_oneShot`; machine `RWState`, `rwTarget`, `rwTrans`, `rwOut`, `rwMachine`, `rwProfile`, `rwState`, `rwOutP`, `rwDec`, `rwMachine_state`, `rwProfile_apply`, `rwMachine_executes`, `play_rwProfile`, `rwState_append_singleton`, `update_punish_punProf`, `rwTrans_conform`, `rwTrans_self_punish`, `rwTrans_dev`, `pathFrom_rwProfile`, `rwDec_iterate_inl`, `rwDec_iterate_inr`, `outcome_rwProfile`, `rwState_good`, `rwValue`, `rwValue_head`, `rwValue_inl`, `rwValue_inr` |
| Claim 8.8.c, p. 152 | L, δ*, δ̲ satisfying the two displayed inequalities exist; they suffice | `claim_8_8_c`, `rw_cond1_iff`, `rw_cond2_iff`, `tsum_pow_add_mul`, `exists_lt_one_of_eventually` (sufficiency: `rw_oneShot`, `rwProfile_isSPE`) |
| Exercise 152.1 [a], pp. 152-153 | Enforceable payoffs of the 3-player game on [0,1]³: vᵢ = 0, enforceable = {(x,x,x) : x ∈ [0,1]}, strictly: x ∈ (0,1] | `exercise_152_1_a`, `exr_minimaxValue`; `ExrA`, `exrF`, `exrU`, `exrZero`, `exrOne`, `exrF_nonneg`, `exrF_le_one`, `exrU_abs_le`, `exrF_update_zero`, `exrF_update_one`, `exrF_update_two`, `exrPun`, `exrF_update_exrPun`, `exrProf`, `exrF_exrProf` |
| Exercise 152.1 [b], p. 153 | Every SPE payoff is ≥ 1/4 for every δ ∈ (0,1) | `exercise_152_1_b` (δ ∈ [0,1), after every history), `exr_dev` |
| Exercise 152.1 [c], p. 153 | Reconcile with Prop 151.1 | `exercise_152_1_c` (no family a(i) satisfies the hypothesis; a* = (9/10,1/10,1/2) strictly enforceable but no SPE path for any δ); `exrStar`, `exrF_exrStar` |

## §8.9 The structure of subgame perfect equilibria under the discounting criterion (pp. 153-154)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.9.a, p. 153 | After any deviation the subsequent play depends only on the deviant's identity | `claim_8_9_a` (deviant not currently punished), `claim_8_9_a_self` (punished player's own deviation is ignored) |
| Claim 8.9.b, p. 153 | For any common δ a profile of strategies whose post-deviation path depends only on the deviant supports every SPE outcome (verbal roadmap; precise content = Prop 154.1 with one penal code for all outcomes) | `claim_8_9_b`; `pathFrom_pcProfile_of_aloneDeviant` |
| Lemma 153.1, p. 153 | One-deviation property for the discounting criterion | `lemma_153_1` (O&R form), `lemma_153_1_value` (value form; bounded payoffs, any action sets; via MWG9 `oneShot_deviation_principle_discounted_iff` + `isSPE_disc_iff_isRepeatedSPNE`); `oneDev`, `play_oneDev`, `pathFrom_oneDev`, `stream_oneDev_zero`, `stream_oneDev_succ` |
| Exercise 153.2, p. 153 | Prove Lemma 153.1 | `exercise_153_2` |
| Lemma 153.3, pp. 153-154 | The limit of SPE payoff profiles of the δ-discounted game is an SPE payoff profile | `lemma_153_3`, `lemma_153_3_isClosed`, `lemma_153_3_isCompact`; `IsSPEPayoff`, `pc_eventually_play_eq`, `pc_eventually_histFrom_eq`, `pc_continuous_stream`, `pc_continuous_disc`, `pc_continuous_disc_sub`, `pc_isClosed_isSPE`, `pc_isCompact_isSPE`, `pc_continuous_discValue` (finite action sets); compact action sets with continuous payoffs (the book's setting): `lemma_153_3_compact`, `lemma_153_3_isClosed_compact`, `lemma_153_3_isCompact_compact`; `PCSupported`, `pcSupported_of_isSPE`, `pcProfile_isSPE_of_supported`, `pcc_continuous_tail`, `pcc_isClosed_supported`, `pcc_exists_penalCode` (outcome paths in the compact space `ℕ → ∏ᵢ Aᵢ`, Abreu's penal codes; the book's diagonal proof over strategies has a gap: correction 37) |
| Claim 8.9.c, p. 154 | Each player's SPE payoff set is closed and bounded, so has a minimum m(i), attained by an SPE with outcome (a(i)ᵗ) (needs an SPE to exist; finite action sets) | `claim_8_9_c`, `claim_8_9_c_isCompact`, `claim_8_9_c_isLeast`; compact action sets: `claim_8_9_c_compact`; existence assumption needed: `claim_8_9_c_no_spe` (`mpU_abs_le`, `mpU_loser`) |
| Proposition 154.1, p. 154 | The simple-strategy machine profile (states Norm_t, P(j,t)) built from an SPE outcome (aᵗ) and minimal-payoff SPE outcomes (a(j)ᵗ) is an SPE with outcome (aᵗ) | `proposition_154_1` (finite, via Lemma 153.3), `proposition_154_1_given` (paths given; any action sets), `proposition_154_1_iff`, `proposition_154_1_compact` (compact action sets, continuous payoffs), `proposition_154_1_pd`; `PCState`, `pcTarget`, `pcNext`, `pcTrans`, `pcMachine`, `pcProfile`, `pcState`, `pcMachine_state`, `pcProfile_apply`, `pcMachine_executes`, `play_pcProfile`, `pcState_append_singleton`, `pcTrans_conform`, `pcTrans_of_aloneDeviant`, `pcTrans_dev`, `pcNext_iterate_inl`, `pcNext_iterate_inr`, `pathFrom_pcProfile`, `outcome_pcProfile`, `pathFrom_histFrom`, `pc_support`, `pc_lower`, `pc_tsum_head`, `pcProfile_isSPE` |
| Claim 8.9.d, p. 154 (implicit) | The subgame after any history is the repeated game; the continuation of an SPE is an SPE whose outcome is the continuation path | `claim_8_9_d`, `cont`, `play_cont`, `histFrom_cont`, `pathFrom_cont`, `outcome_cont`, `stream_cont`, `cont_update`, `isSPE_iff_forall_isNE_cont` |

## §8.10.1 Finitely repeated games: definition (p. 155)

| Source | Claim | Lean |
|---|---|---|
| Definition 8.10.a, p. 155 | The T-period repeated game of ⟨N,(Aᵢ),(uᵢ)⟩: Def 137.1 with ∞ replaced by T, preferences represented by ∑ₜuᵢ(aᵗ)/T | `finVal`, `finPayoff`, `IsFinNE`, `IsFinSPE`, `isFinNE_iff_finVal`, `IsFinSPE.isFinNE`, `finForm`, `finGame`, `finTermPayoff`, `finForm_hasFiniteHorizon`, `ofF`, `toF`, `ofF_toF`, `outcomeFrom_ofF`, `isFinNE_iff_isNashEquilibrium`, `isFinSPE_iff_isSubgamePerfect`, `def_8_10_a` |
| One deviation property (Lemma 98.2 for the T-period game), p. 155 | s is an SPE of the T-period game iff no profitable one-period deviation | `FinOneShot`, `isFinSPE_iff_oneShot` (project 05 form: `def_8_10_a` via `SimultaneousGame.exercise_103_3_1`) |

## §8.10.2 Nash equilibrium (pp. 155-157)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.10.b, p. 155 | The last-period outcome of every NE of every finitely repeated game is a NE of G | `claim_8_10_b` (also `IsFinNE.oneShot`) |
| Claim 8.10.c, p. 155 | The shadow of the last period is longest when every NE payoff is the minmax profile | listed (verbal); precise content = `proposition_155_1` |
| Proposition 155.1, pp. 155-156 | If every NE payoff profile of G is (vᵢ), every NE outcome of the T-period game has aᵗ a NE of G for all t | `proposition_155_1` |
| Claim 8.10.d, p. 156 | Prop 155.1 applies to a very small set of games | listed (verbal) |
| Claim 8.10.e, p. 156 | If each player has a NE giving him more than vᵢ, every feasible strictly enforceable payoff profile is approximately a NE payoff of the T-period game for T large | `claim_8_10_e` (machine `frMachine`, `frProfile_isFinNE`, `fr_periodic_sum`) |
| Proposition 156.1, pp. 156-157 | Nash folk theorem for finitely repeated games | `proposition_156_1`, `proposition_156_1_machine`, `frTarget`, `FRState`, `frTrans`, `frOut`, `frMachine`, `frProfile`, `frState`, `frMachine_executes`, `outcome_frProfile`, `frProfile_isFinNE`, `sum_Ico_frTarget_const` |
| Exercise 157.1, p. 157 | Prop 156.1 with the NE â(i) depending on i | `exercise_157_1` (special case of `claim_8_10_e`) |

## §8.10.3 Subgame perfect equilibrium (pp. 157-160)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.10.f, p. 157 | In every SPE the last-period outcome after every history is a NE of G | `claim_8_10_f` |
| Claim 8.10.g, p. 157 | The punishments of Prop 156.1 are not consistent with SPE; no punishment is possible with a unique NE payoff profile | listed (verbal); precise content = `claim_8_10_f`, `proposition_157_2` |
| Proposition 157.2, pp. 157-158 | With a unique NE payoff profile, every SPE plays a NE of G after every history | `proposition_157_2`, `proposition_157_2_value`, `proposition_157_2_unique` (unique NE: MWG Prop 9.B.4 pure case), `isFinSPE_of_play_eq`, `constProfile`, `isFinSPE_constProfile`, `isStageNash_iff` |
| Claim 8.10.h, p. 158 | With more than one NE payoff profile, punishment can be embedded in an SPE | listed (verbal); illustrated by `claim_8_10_i` |
| Figure 158.1, p. 158 | The modified Prisoner's Dilemma; its NE are (D,D) and (E,E) | `Fig158A`, `fig158U`, `figure_158_1` |
| Claim 8.10.i, p. 158 | The strategy of p. 158 (completed) is an SPE with outcome (C,C) through T−3 and (D,D) in the last three periods; average payoff → 3 | `claim_8_10_i`, `fig158Trans`, `fig158Out`, `fig158Machine`, `fig158Profile`, `fig158_value`, `fig158V`, `fig158Profile_isFinSPE`, `outcome_fig158Profile` |
| Claim 8.10.j, p. 158 | A deviation to D up to T−3 gains 1 and loses at least 1.5; (E,E) is a NE | `claim_8_10_j` |
| Claim 8.10.k, pp. 158-159 | Same SPE with (½,½) replaced by (0,0); then G is the PD plus a weakly dominated action E | `claim_8_10_k` |
| Claim 8.10.l, p. 159 | If G has two NE, one Pareto dominating the other, every (feasible) payoff profile giving each player more than in the inferior NE is (approximately) an SPE average payoff of the T-period game for T large | `claim_8_10_l` (book form with "feasible", "within ε" added), `claim_8_10_l_of_le` (only `wᵢ ≥ uᵢ(ǎ)`), `nrProfile_isFinSPE`, `nrTrans`, `nrOut`, `nrMachine`, `nrProfile`, `nrState`, `nrStep`, `nrVal`, `nrVal_true`, `nrVal_late`, `nrVal_early`, `finVal_nrProfile`; instance `claim_8_10_l_fig158` |
| Claim 8.10.m, pp. 159-160 | "A stronger result": every strictly enforceable payoff profile is achievable; three-stage construction (a* with minmax punishments and reconciliation as in 151.1; stage-2 deviations punished by the deviant's worst NE in stage 3; stage 3 a sequence of NE; stage lengths independent of T) | listed (verbal); precise kernel `claim_8_10_m` (stage lengths `L`, `Q`, `R` independent of `T`; SPE for every `T ≥ Q + R`, payoff within `2RM/T` of `u(a*)`), machine `fpMachine`, `fpTrans`, `fpOutP`, `FPState`, `fpProfile`, `fpState`, `fpStep`, `fpVal`, `fp_oneShot`, `fpProfile_isFinSPE`, `fpProfile_finPayoff`, `rwSum`, `rwSum_inl`, `rwSum_inr`, `rwFin_oneShot` |
| Proposition 160.1, p. 160 | Perfect folk theorem for finitely repeated games (Benoît-Krishna): a* strictly enforceable, (i) two NE differing in i's payoff for each i, (ii) strictly enforceable a(i) with uᵢ(a*) > uᵢ(a(i)), uᵢ(a(j)) > uᵢ(a(i)); then ∀ ε > 0 ∃ T* ∀ T > T*, an SPE with payoffs within ε of u(a*) | `proposition_160_1` (finite action sets; proof ours, the book gives none); instance of all hypotheses `proposition_160_1_example` (`fp160U`, `fp160U_minimax_le`, `fp160U_isStageNash_dd`, `fp160U_isStageNash_ee`) |

## Notes (pp. 160-161)

| Source | Claim | Lean |
|---|---|---|
| Claim 8.notes.a, pp. 160-161 | Attributions; Luce-Raiffa argued Prop 155.1 for the PD | listed (verbal); the PD case is `claim_8_2_a` |
| Claim 8.notes.b, p. 161 | Equilibria need not be efficient; post-deviation outcome may be inefficient though the path is efficient | `claim_8_notes_b`; `allDProfile`, `play_allDProfile`, `pathFrom_allDProfile`, `allDProfile_isSPE`, `pd_cc_efficient` |
| Claim 8.notes.c, p. 161 | Mixed strategies, renegotiation, incomplete information, surveys | listed (verbal) |
