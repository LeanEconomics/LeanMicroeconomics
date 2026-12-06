# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 6,
"Extensive Games with Perfect Information", pp. 89-115 (chapter body pp. 89-114, Notes
pp. 114-115; the chapter has no footnotes). Printed pages; Lean names relative to
`OR.PerfectInformation` (names from project 01, `OR.StrategicGames`, and from MWG Chapters 7-9,
`MWG.NoncooperativeGames`, `MWG.SimultaneousMoveGames`, `MWG.DynamicGames`, are marked as such
where they appear). Covered: O&R's extensive games with perfect information (histories as lists
in book order, infinite histories as sequences `ℕ → A`, preferences over terminal histories as
the primitive with payoff representations), strategies, outcomes, Nash equilibrium, the
strategic and reduced strategic forms (§6.1); subgames, subgame perfect equilibrium, the one
deviation property for finite horizon games, Kuhn's theorem (directly and through a bridge to
MWG Chapter 9's finite trees), the Stackelberg example and Exercises 98.1-101.3 (§6.2); chance
moves (the one deviation property and Kuhn's theorem false as printed for arbitrary preferences
over lotteries, true for expected payoffs) and simultaneous moves (§6.3); the interpretation of
a strategy (§6.4); the chain-store and centipede games with Exercise 108.1 (§6.5); and iterated
elimination of weakly dominated actions in O&R's own form (project 03: domination by mixed
strategies, Definition 62.1), its relation with backward induction (through MWG's Exercise 9.D.1
and a pure-to-mixed bridge) and forward induction, with every order of elimination covered where
the tables allow (§6.6). Every numbered item (7 definitions, 1 lemma, 1 proposition, 6 examples,
15 exercises) and every exercise part (21 units; Exercises 94.2, 100.1, 100.2, 102.1, 103.3 and
114.1 have two unlettered parts, [1] and [2]) is formalised. Unnumbered claims are named
`claim_<chapter>_<section>_<letter>` in order of appearance (68 claim rows, two claims split over two rows;
16 claims are verbal only, 3 more have a verbal remainder). Items
marked **listed (verbal)** have no mathematical content. Nothing is OPEN: that EVERY order of
elimination in Exercise 114.1 [1] ends with the same outcome is proved through a kernel-checked
certificate (`IteratedDominanceOrders`, `B114Certificate`). Departures from the printed text are in
[corrections](corrections.md).

## Chapter opener (p. 89)

| Source | Claim | Lean |
|---|---|---|
| Claim 6.0.a, p. 89 | Aims of the chapter: NE ignores the sequential structure; SPE; comparison with IEWDS | listed (verbal) |

## §6.1 Extensive games with perfect information (pp. 89-97)

| Source | Claim | Lean |
|---|---|---|
| Claim 6.1.a, p. 89 | Perfect information: each mover is informed of all previous events; no simultaneous moves, no chance moves until §6.3 | listed (verbal) |
| Def 89.1, pp. 89-90 | Extensive game with perfect information `⟨N, H, P, (≿ᵢ)⟩`; histories satisfy (i) `∅ ∈ H`, (ii) initial segments, (iii) limits; terminal histories `Z`; player function; preference relations on `Z`; game form | `ExtensiveGameForm`, `ExtensiveGame`, `ActionSeq`, `seqPrefix`, `ExtensiveGameForm.IsInfiniteHistory`, `ExtensiveGameForm.IsHistory`, `ExtensiveGameForm.histories`, `ExtensiveGameForm.IsNonterminal`, `ExtensiveGameForm.IsFiniteTerminal`, `ExtensiveGameForm.IsTerminal`, `ExtensiveGameForm.Terminal`, `ExtensiveGameForm.IsHistorySet`, `ExtensiveGameForm.histories_isHistorySet`, `definition_89_1` |
| Claim 6.1.b, p. 90 | Game form; finite game (H finite); finite horizon; `(h, a)`; `A(h)`; finite ⇒ finite horizon ⇒ no infinite history | `ExtensiveGameForm.IsFinite`, `ExtensiveGameForm.HasFiniteHorizon`, `ExtensiveGameForm.actionSet`, `ExtensiveGameForm.isFinite_iff`, `ExtensiveGameForm.hasFiniteHorizon_of_isFinite`, `ExtensiveGameForm.not_isInfiniteHistory_of_hasFiniteHorizon`, `ExtensiveGameForm.claim_6_1_b`, `claim_6_1_b_horizon_gap` (correction) |
| Claim 6.1.c, p. 90 | After nonterminal `h`, `P(h)` chooses from `A(h)`: `h` nonterminal iff `A(h) ≠ ∅`; members of `A(∅)` are the length-one histories | `ExtensiveGameForm.claim_6_1_c`, `ExtensiveGameForm.isNonterminal_iff` |
| Claim 6.1.d, p. 90 | No action after an infinite history: every infinite history is terminal | `ExtensiveGameForm.claim_6_1_d` |
| Claim 6.1.e, p. 90 | Preferences are often given by payoff functions representing them (finite games: always possible) | `ExtensiveGame.ofPayoff`, `ExtensiveGame.IsPayoffRep`, `ExtensiveGame.ofPayoff_isPayoffRep`, `ExtensiveGame.exists_isPayoffRep`, `ExtensiveGameForm.finite_terminal`, `claim_6_1_e` |
| Example 91.1, p. 91 | Two-object division game: `N = {1,2}`, the ten histories, `P(∅) = 1`, `P(h) = 2` otherwise, the printed preference chains; finite; six terminal histories | `fig91_1Histories`, `fig91_1Player`, `fig91_1Form`, `fig91_1Pay`, `fig91_1Payoff`, `fig91_1Game`, `fig91_1Terminal`, `fig91_1_isFiniteTerminal`, `fig91_1_isFinite`, `fig91_1_terminal_cases`, `example_91_1` |
| Claim 6.1.f, p. 91 | Figure 91.1 represents Example 91.1: the payoffs `(k, 2−k)` / `(0,0)` represent the printed preferences (any preferences satisfying the printed relations are represented by them and equal those of `fig91_1Game`) | `claim_6_1_f`, `represents_of_canon`, `strict_utilityPref_iff`, `indifferent_utilityPref_iff` |
| Claim 6.1.g, p. 92 | Alternative tree-based definition (nodes = histories, edges = actions) | listed (verbal); formal counterpart: the MWG `ExtensiveForm` bridge (batch 3) |
| Def 92.1, p. 92 | Strategy: an action in `A(h)` for each nonterminal `h` with `P(h) = i`; depends only on the game form | `ExtensiveGameForm.Strategy`, `ExtensiveGameForm.definition_92_1`, `ExtensiveGameForm.act`, `ExtensiveGameForm.strategy_congr` |
| Claim 6.1.h, p. 92 | Fig 91.1: player 1's strategies ↔ her 3 proposals; player 2's ↔ triples `a₂b₂c₂` (8 strategies) | `claim_6_1_h`, `fig91_1Proposal`, `fig91_1Response`, `fig91_1Proposal_bijective`, `fig91_1Response_bijective`, `fig91_1_profile_cases`, `fig91_1_isNonterminal_iff` |
| Claim 6.1.i, pp. 92-93 | Fig 93.1: player 1 has exactly four strategies AE, AF, BE, BF (BE ≠ BF: a strategy specifies an action after `(A,C)` even when it chooses B); player 2 has C, D | `claim_6_1_i`, `fig93_1Histories`, `fig93_1Player`, `fig93_1Form`, `fig93_1Label`, `fig93_1Game`, `fig93_1Strat1`, `fig93_1Strat2`, `fig93_1Strat1_bijective`, `fig93_1Strat2_bijective`, `fig93_1_isNonterminal_iff` |
| Def 93.1, p. 93 (outcome) | `O(s)`: the (possibly infinite) terminal history with `s_{P(a¹..aᵏ)}(a¹..aᵏ) = a^{k+1}` | `ExtensiveGameForm.step`, `ExtensiveGameForm.playFrom`, `ExtensiveGameForm.Reaches`, `ExtensiveGameForm.exists_reaches`, `ExtensiveGameForm.reaches_unique`, `ExtensiveGameForm.outcomeFrom`, `ExtensiveGameForm.outcome`, `ExtensiveGameForm.IsOutcome`, `ExtensiveGameForm.isOutcome_iff_reaches`, `ExtensiveGameForm.definition_93_1_outcome` |
| Claim 6.1.j, p. 93 | `O(s)` exists and is unique (possibly infinite) | `ExtensiveGameForm.claim_6_1_j` |
| Claim 6.1.k, p. 93 | Mixed strategies add little with perfect information; postponed to Ch 11 | listed (verbal) |
| Def 93.1, p. 93 (NE) | `s*` is a NE iff `O(s*₋ᵢ, s*ᵢ) ≿ᵢ O(s*₋ᵢ, sᵢ)` for all `i`, `sᵢ` | `ExtensiveGame.IsNashEquilibrium`, `ExtensiveGame.definition_93_1` |
| Claim 6.1.l, p. 93 | NE of Γ = NE (OR1 Def 14.1) of its strategic form | `ExtensiveGame.claim_6_1_l` |
| Def 94.1, p. 94 | Strategic form `⟨N, (Sᵢ), (≿'ᵢ)⟩`, `s ≿'ᵢ s'` iff `O(s) ≿ᵢ O(s')` | `ExtensiveGame.strategicForm`, `ExtensiveGame.definition_94_1`, `ExtensiveGame.IsPayoffRep.strategicForm` |
| Claim 6.1.m, p. 94 | `O(s)` is unaffected by the actions `sᵢ` prescribes after histories inconsistent with `sᵢ` | `ExtensiveGameForm.claim_6_1_m`, `ExtensiveGameForm.IsConsistent`, `ExtensiveGameForm.outcome_eq_of_reduce_eq`, `ExtensiveGameForm.reduce_eq_reduce_iff` |
| Claim 6.1.n, p. 94 | Reduced strategy (definition (i), (ii)); each reduced strategy corresponds to the set of strategies agreeing with it on its domain (nonempty); these are outcome-equivalent | `ExtensiveGameForm.IsReducedStrategy`, `ExtensiveGameForm.ReducedStrategy`, `ExtensiveGameForm.reduceFn`, `ExtensiveGameForm.reduce`, `ExtensiveGameForm.isReducedStrategy_reduceFn`, `ExtensiveGameForm.claim_6_1_n`, `ExtensiveGameForm.reducedStrategy_eq_some`, `ExtensiveGameForm.liftReduced` |
| Claim 6.1.o, p. 94 | The NE of Γ correspond to the NE of the strategic game whose actions are reduced strategies | `ExtensiveGame.reducedStrategyGame`, `ExtensiveGame.outcome_liftReduced`, `ExtensiveGame.claim_6_1_o` |
| Claim 6.1.p, p. 94 | Fig 93.1: player 1 has exactly three reduced strategies `{∅↦B}`, `{∅↦A,(A,C)↦E}`, `{∅↦A,(A,C)↦F}` (BE, BF reduce to the first) | `claim_6_1_p`, `fig93_1RedB`, `fig93_1RedA`, `fig93_1_isReducedStrategy_redB`, `fig93_1_isReducedStrategy_redA`, `forall_prefix_concat_iff` |
| Exercise 94.2 [1], p. 94 | A two-player game with two actions each that is (isomorphic to) the strategic form of a PI game has a row or a column indifferent for both players | `exercise_94_2_1`, `ExtensiveGameForm.exists_third_strategy`, `ExtensiveGameForm.exists_ne_of_step_update_ne`, `ExtensiveGameForm.exists_first_divergence`, `exercise_94_2_instance` |
| Exercise 94.2 [2], p. 94 | Conversely, under the condition the game is (isomorphic to) the strategic form of a PI game | `exercise_94_2_2`, `exercise_94_2`, `ex94_2Histories`, `ex94_2Player`, `ex94_2Form`, `ex94_2First`, `ex94_2Second`, `ex94_2_outcome`, `ex94_2Prof`, `gameOfProfiles`, `isIsomorphic_gameOfProfiles`, `boolEquivPair` |
| Def 95.1, p. 95 | Equivalent strategies (`(s₋ᵢ, sᵢ) ∼ⱼ (s₋ᵢ, s'ᵢ)` for all `s₋ᵢ`, `j`); reduced strategic form: one member of each class, preferences restricted | `IsEquivalentStrategy`, `isEquivalentStrategy_equivalence`, `IsRepresentativeSet`, `reducedForm`, `definition_95_1`, `exists_isRepresentativeSet`, `isRepresentativeSet_of`, `isEquivalentStrategy_zero_iff`, `isEquivalentStrategy_one_iff` |
| Claim 6.1.r, p. 95 | The reduced strategic form depends on the choice of representatives only up to the names of the actions (isomorphic games) | `claim_6_1_r` (finitely many players), `IsIsomorphic`, `indifferent_of_isEquivalentStrategy`; `claim_6_1_r_infinite_players` (fails for strategic games with infinitely many players; correction), `infPlayersGame`, `infPlayersPayoff`, `infinite_iff_of_eq_off` |
| Claim 6.1.q, p. 95 | Reduced strategies may still be payoff-equivalent: in Fig 93.1, if `a = b` then AE and AF are equivalent (same payoffs, different outcomes) | `claim_6_1_q` (iff `a ∼ⱼ b` for all `j`; different reduced strategies and outcomes), `fig93_1_equiv1_iff`, `fig93_1_equiv2_iff`, `fig93_1Strategic` |
| Claim 6.1.s / Fig 96.1, pp. 95-96 | Strategic form of Fig 93.1 (4×2 table); BE ∼ BF; reduced form with rows AE, AF, B; if `a = b`, player 1 has only two actions | `figure_96_1`, `fig96_1Table`, `fig93_1_outcome`, `fig93_1Path`, `fig93_1_pref_iff`, `fig93_1_BE_equiv_BF`, `claim_6_1_s`, `fig93_1Reps`, `claim_6_1_s_instances`, `fig93_1ExamplePay` |
| Example 95.2, pp. 95-96 | Fig 96.2 has exactly two NE, `(A,R)` and `(B,L)`, with payoff profiles `(2,1)`, `(1,2)` | `example_95_2`, `fig96_2Histories`, `fig96_2Player`, `fig96_2Form`, `fig96_2Pay`, `fig96_2Payoff`, `fig96_2Game`, `fig96_2Strat1`, `fig96_2Strat2`, `fig96_2Strat1_bijective`, `fig96_2Strat2_bijective`, `fig96_2Path`, `fig96_2_outcome`, `fig96_2_pref_iff` |
| Claim 6.1.t, pp. 95-96 | `(B,L)` is a NE (player 1 gets 0 < 1 from A; player 2's choice irrelevant to the outcome); after A player 2 strictly prefers R (non-credible threat); player 1 prefers the outcome of `(A,R)` to B | `claim_6_1_t` (precise comparisons); the rest listed (verbal) |
| Example 96.1, p. 96 | The NE of Fig 91.1 are exactly the nine listed profiles; divisions `(2,0)`×4, `(1,1)`×2, `(0,2)`×1, `(0,0)`×2 | `example_96_1`, `example_96_1_profiles`, `example_96_1_divisions`, `fig91_1NashList`, `fig91_1_outcome`, `fig91_1_pref_iff` |
| Claim 6.1.u, pp. 96-97 | All NE of Fig 91.1 except `((2,0),yyy)`, `((1,1),nyy)` have player 2 rejecting a proposal giving him ≥ 1 object (those two accept all such); they are ruled out by SPE | `claim_6_1_u` (the SPE part is `claim_6_2_c`, §6.2, batch 4) |
| Claim 6.1.u (SPE half), pp. 96-97 | The seven other NE of Fig 91.1 are ruled out by SPE | `claim_6_1_u_spe` |

## §6.2 Subgame perfect equilibrium (pp. 97-101)

| Source | Claim | Lean |
|---|---|---|
| Def 97.1, p. 97 | Subgame `Γ(h) = ⟨N, H|h, P|h, (≿ᵢ|h)⟩`, itself an extensive game; `Γ(h)(h') = Γ(h, h')` | `ExtensiveGameForm.subform`, `embedSeq`, `prependSeq`, `ExtensiveGameForm.embed`, `ExtensiveGameForm.isTerminal_subform`, `ExtensiveGameForm.isNonterminal_subform`, `ExtensiveGame.subgame`, `ExtensiveGame.definition_97_1`, `ExtensiveGameForm.subform_subform`, `ExtensiveGame.subgame_subgame`, `ExtensiveGameForm.subform_nil` |
| Claim 6.2.a, p. 97 | `sᵢ|h(h') = sᵢ(h, h')` is a strategy of `Γ(h)`; `O_h`; `O(s) = (h, O_h(s|h))` when `h` is on the path of `s` | `ExtensiveGameForm.restrict`, `ExtensiveGameForm.restrictProfile`, `ExtensiveGameForm.extend`, `ExtensiveGameForm.restrict_extend`, `ExtensiveGameForm.extend_restrict`, `ExtensiveGameForm.playFrom_append`, `ExtensiveGameForm.outcomeFrom_eq_embed`, `ExtensiveGameForm.claim_6_2_a` |
| Def 97.2, p. 97 | SPE: for every `i` and nonterminal `h` with `P(h) = i`, `O_h(s*₋ᵢ|h, s*ᵢ|h) ≿ᵢ|h O_h(s*₋ᵢ|h, sᵢ)` for all strategies `sᵢ` of `i` in `Γ(h)` | `ExtensiveGame.IsSubgamePerfect`, `ExtensiveGame.definition_97_2`, `ExtensiveGame.isSubgamePerfect_iff_outcomeFrom`, `oneMoveGame_isSubgamePerfect` (instance) |
| Claim 6.2.b, p. 97 | Equivalently: `s*|h` is a NE of `Γ(h)` for every history `h` (hence an SPE is a NE) | `ExtensiveGame.claim_6_2_b`, `ExtensiveGame.pref_outcomeFrom_of_isSubgamePerfect`, `ExtensiveGame.IsSubgamePerfect.isNashEquilibrium` |
| Example 97.3 (a), pp. 97-98 | Stackelberg game (leader chooses `a₁ ∈ A₁`, informed follower `a₂ ∈ A₂`); some SPE correspond to solutions of `max u₁` s.t. `a₂ ∈ argmax u₂(a₁, ·)`: if the follower has a best reply to every `a₁`, every solution is the outcome of an SPE | `stackelbergForm`, `stackelbergPayoff`, `stackelbergGame`, `IsStackelbergSolution`, `stackelbergProfile`, `stackelbergProfile_isSubgamePerfect_iff`, `example_97_3_a`, `example_97_3_a_printed_false` (best replies needed), `example_97_3_instance` |
| Claim 6.2.c, p. 97 | Only SPE of Fig 96.2 is `(A,R)`; only SPE of Fig 91.1 are `((2,0),yyy)`, `((1,1),nyy)` | `claim_6_2_c`, `fig91_1_isSubgamePerfect_iff`, `fig91_1_isSubgamePerfect_iff_mem`, `fig91_1_outcomeFrom_single` |
| Example 97.3 (b), p. 98 | Not all SPE correspond to solutions | `exercise_98_1` |
| Example 97.3 (c), p. 98 | `Aᵢ` compact, `uᵢ` continuous ⇒ the problem has a solution (needs `Aᵢ` nonempty) | `example_97_3_c`, `example_97_3_c_printed_false`, `example_97_3_instance` |
| Exercise 98.1, p. 98 | An SPE of a Stackelberg game whose outcome is not a solution | `exercise_98_1` |
| Lemma 98.2, pp. 98-99 | One deviation property for finite horizon games (any action sets, preferences) | `ExtensiveGame.lemma_98_2` (printed form), `ExtensiveGame.one_deviation_property`, `ExtensiveGame.isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon`, `ExtensiveGame.isSubgamePerfect_iff_oneDeviation` (only: no infinite history), `ExtensiveGame.pref_outcomeFrom_of_noProfitableOneDeviation`, `ExtensiveGame.restrictProfile_update`, `ExtensiveGame.lemma_98_2_bridge` (finite games, cross-check with MWG `isSPNE_iff_oneShotOptimal`) |
| Claim 6.2.d, p. 98 | SPE is the solution usually applied to Stackelberg games in economics | listed (verbal) |
| Claim 6.2.e, p. 98 | Prose form of Lemma 98.2; `ℓ(Γ)` = length of the longest history | `claim_6_2_e`, `ExtensiveGameForm.IsLength`, `ExtensiveGameForm.existsUnique_isLength`, `fig91_1_isLength` |
| Exercise 99.1, p. 99 | An infinite horizon game where the one deviation property fails | `exercise_99_1`, `stopForm`, `stopGameInf`, `stopFormConst`, `stopForm_isInfiniteHistory_true`, `stopForm_not_hasFiniteHorizon` |
| Proposition 99.2, p. 99 | Kuhn: every finite extensive game with perfect information has an SPE (backward induction) | `ExtensiveGame.proposition_99_2`, `ExtensiveGame.kuhn_theorem`, `ExtensiveGame.exists_isSubgamePerfect_of_hasFiniteHorizon` (finite horizon + finite `A(h)`, any action type), `ExtensiveGame.biChoice`, `ExtensiveGame.biProfile`, `ExtensiveGame.biProfile_noProfitableOneDeviation`, `exists_pref_best`, `ExtensiveGame.proposition_99_2_bridge` (MWG `exists_backwardInduction`) |
| Claim 6.2.f, p. 99 | Backward induction computes the SET of SPE of a finite game | `ExtensiveGame.claim_6_2_f` |
| Claim 6.2.g, pp. 99-100 | Appeal of SPE: backward induction as natural reasoning for short horizons | listed (verbal) |
| Exercise 100.1 [1], p. 100 | "finite" cannot be replaced by "finite horizon" | `exercise_100_1_1`, `intervalForm`, `intervalGame` |
| Exercise 100.1 [2], p. 100 | "finite" cannot be replaced by "finitely many actions after every history" | `exercise_100_1_2`, `stopGameIncreasing` |
| Claim 6.2.h, p. 100 | Chess (finite) has an SPE, hence a NE; strictly competitive ⇒ unique equilibrium payoff (Prop 22.2); White can force a win, or Black can, or each can force at least a draw | `claim_6_2_h` (abstract finite two-player game with outcomes W/D/L; uses OR1 `proposition_22_2_b_pref`), `claim_6_2_h_instance`, `toyChessValue`, `toyChessGame` |
| Claim 6.2.i, p. 100 | Under the official rule (draw may be claimed) chess is not finite | listed (verbal) |
| Claim 6.2.j, p. 100 | Kuhn gives no uniqueness: Fig 91.1 has two SPE, not equivalent for either player | `claim_6_2_j` |
| Claim 6.2.k, p. 100 | A finite game without indifference between terminal histories has a unique SPE | `ExtensiveGame.claim_6_2_k` (direct, any action type), `ExtensiveGame.isSubgamePerfect_unique`, `ExtensiveGame.outcomeFrom_eq_of_isSubgamePerfect` (finite horizon), `ExtensiveGame.claim_6_2_k_bridge` (MWG `proposition_9_B_2`), `claim_6_2_k_fig96_2` |
| Claim 6_2_l, p. 100 | If all players are indifferent whenever one is, all players are indifferent between all SPE (announces Exr 100.2) | `claim_6_2_l` |
| Exercise 100.2 (definition), p. 100 | No indifference condition: `z ∼ᵢ z'` for some `i` implies `z ∼ⱼ z'` for all `j` | `ExtensiveGame.NoIndifferenceCondition`, `ExtensiveGame.noIndifferenceCondition_of_injective`; instance `exercise_100_2_instance` (`oneMoveIndiffGame`, `oneMoveChoose`) |
| Exercise 100.2 [1], p. 100 | Finite game with the no indifference condition: every player is indifferent among all SPE outcomes (by induction on the length of subgames) | `ExtensiveGame.exercise_100_2_1`; general finite-horizon form for every subgame `ExtensiveGame.indifferent_outcomeFrom_of_isSubgamePerfect`; the condition is needed: `exercise_100_2_condition_needed` (Fig 91.1) |
| Exercise 100.2 [2], pp. 100-101 | Same hypothesis: SPE are interchangeable (`s''ᵢ ∈ {sᵢ, s'ᵢ}` gives an SPE) | `ExtensiveGame.exercise_100_2_2`; finite-horizon form `ExtensiveGame.isSubgamePerfect_of_mix`, via `ExtensiveGame.indifferent_outcomeFrom_of_mix` |
| Exercise 101.1, p. 101 | An SPE stays an SPE after deleting a subgame not reached and assigning to the new terminal history the equilibrium outcome of the deleted subgame | `ExtensiveGame.exercise_101_1` (any history, reached or not; no finiteness), `ExtensiveGame.exercise_101_1_printed` (not reached; the outcome is unchanged); core `ExtensiveGame.isSubgamePerfect_pruneGame` (`HistoryFilter`, `HistoryFilter.cut`, `ExtensiveGameForm.prune`, `ExtensiveGameForm.pruneCont`, `ExtensiveGameForm.pruneProfile`, `ExtensiveGame.pruneGame`) |
| Exercise 101.2, p. 101 | Deleting the histories `(h, a', h')` with `a' ≠ sᵢ(h)`: the induced profile of an SPE is an SPE of the smaller game | `ExtensiveGame.exercise_101_2` (`HistoryFilter.avoidAfter`, `ExtensiveGameForm.avoidAfter_isTerminal`, `ExtensiveGameForm.avoidAfter_keep_append`) |
| Exercise 101.3, p. 101 | Armies 1 (K) and 2 (L) fight over an island held by a battalion of army 2; model as an extensive game and predict the winner by SPE | Game: `armiesForm`, `armiesGame` (`armiesPay`, `armiesU`, `armiesIdx`, `armiesBase`, `armiesAttacker`, `armiesOccupier`, `armiesM`, `armiesN`); `exercise_101_3` (unique SPE; attacker with `m` vs `n` attacks iff `m ≥ 2 ∧ n ≤ 2⌊m/2⌋`; never a counterattack; army 1 wins iff `L < K ∨ (L = K ∧ K even)`), `exercise_101_3_excluding_occupier` (L excludes the occupier: army 1 wins iff `L + 1 ≤ 2⌊K/2⌋`); steps `armiesAttacks_rec`, `armiesW_iff`, `armiesPay_compare`, `armies_idx_outcomeFrom`, `armies_act_of_isSubgamePerfect`, `armiesProfile_isSubgamePerfect`, `armies_isSubgamePerfect_unique`, `armiesHolds_tau_zero`, `armies_win_iff` |

## §6.3 Two extensions of the definition of a game (pp. 101-103)

| Source | Claim | Lean |
|---|---|---|
| Claim 6.3.a, p. 101 | Definition 89.1 extends easily in two directions | listed (verbal) |
| Claim 6.3.b, pp. 101-102 | Extensive game with perfect information and chance moves `⟨N, H, P, f_c, (≿ᵢ)⟩`: `P : H \ Z → N ∪ {c}`, `f_c(·|h)` a probability measure on `A(h)` (independent across `h`), `≿ᵢ` on lotteries over `Z`; strategies as before; the outcome is a probability distribution over `Z`; SPE as in Def 97.2 | `ChanceGameForm`, `ChanceGameForm.IsChanceHistory`, `ChanceGameForm.Strategy`, `ChanceGameForm.fillChance`, `ChanceGameForm.stepLottery`, `ChanceGameForm.playLottery`, `ChanceGameForm.histLottery`, `ChanceGameForm.horizonBound`, `ChanceGameForm.outcomeLottery`, `ChanceGameForm.outcomeLottery_eq_map`, `ChanceGameForm.histLottery_player`, `ChanceGameForm.histLottery_chance`, `ChanceGameForm.outcomeLottery_player`, `ChanceGameForm.outcomeLottery_of_isFiniteTerminal`, `ChanceGameForm.claim_6_3_b`, `ChanceGame`, `ChanceGame.IsSubgamePerfect`, `ChanceGame.NoProfitableOneDeviation`, `ChanceGame.IsExpectedPayoffRep`, `ChanceGame.ofExpectedPayoff`, `ChanceGame.ofExpectedPayoff_isExpectedPayoffRep` ("independent" is built into `playLottery`: verbal otherwise) |
| Exercise 102.1 [1], p. 102 | One deviation property (Lemma 98.2) with chance moves: FALSE as printed (arbitrary preferences over lotteries); TRUE for finite games with expected-payoff preferences | `exercise_102_1_1_printed_false` (`exr102Game`, `exr102Value`, `exr102Prof`), `ChanceGame.exercise_102_1_1`, `ChanceGame.IsSubgamePerfect.noProfitableOneDeviation` (easy half, any preferences, finite horizon) |
| Exercise 102.1 [2], p. 102 | Kuhn's theorem (Prop 99.2) with chance moves: FALSE as printed; TRUE for finite games with expected-payoff preferences | `exercise_102_1_2_printed_false`, `ChanceGame.exercise_102_1_2`, `ChanceGameForm.cbiProfile`, `ChanceGameForm.cbiProfile_oneShot`, `ChanceGameForm.lotteryExpect_outcomeLottery`, `ChanceGameForm.expectFrom_chance`, `ChanceGameForm.expectFrom_player` |
| Claim 6.3.c, p. 102 | Extensive game with perfect information and simultaneous moves: `P(h)` a set of players, `A(h) = ×_{i∈P(h)} Aᵢ(h)`; histories are sequences of action vectors; strategies `sᵢ(h) ∈ Aᵢ(h)` for `i ∈ P(h)`; SPE as Def 97.2 with `i ∈ P(h)`; precise kernel: a game with perfect information is the special case `P(h)` a singleton | `SimultaneousGameForm`, `SimultaneousGameForm.actionSetOf`, `SimultaneousGameForm.claim_6_3_c` (product), `SimultaneousGameForm.Strategy`, `SimultaneousGameForm.jointAct`, `SimultaneousGameForm.outcomeFrom`, `SimultaneousGameForm.outcome`, `SimultaneousGame`, `SimultaneousGame.strategicForm`, `SimultaneousGame.IsNashEquilibrium`, `SimultaneousGame.IsSubgamePerfect`; embedding `ExtensiveGameForm.toSimultaneous`, `ExtensiveGameForm.simStrategyEquiv`, `ExtensiveGameForm.outcomeFrom_toSimProfile`, `ExtensiveGame.toSimultaneous`, `claim_6_3_c_embedding` |
| Exercise 103.1, p. 103 | Three players share a pie (1 proposes `x ∈ Δ`, 2 and 3 respond simultaneously): formulate and find the SPE | `pieDelta`, `pieForm`, `pieGame`, `PieResponseNE`, `pie_exists_offer_resp`, `exercise_103_1` (characterisation: responses a NE after every proposal, proposal optimal given responses), `exercise_103_1_outcomes` (every division, and disagreement, is an SPE outcome) |
| Exercise 103.2, p. 103 | Stop `(1,1)` or Continue, then simultaneous announcements `m, n ∈ ℕ` with payoffs `(mn, mn)`: formulate and find the SPE | `exr103_2Form`, `exr103_2Game`, `exercise_103_2` (SPE ⇔ Stop and `(0,0)` after Continue), `exercise_103_2_unique` |
| Exercise 103.3 [1], p. 103 | The one deviation property holds for (finite horizon) extensive games with simultaneous moves | `SimultaneousGame.exercise_103_3_1`, `SimultaneousGame.isSubgamePerfect_iff_oneDeviation` (only: no infinite history), `SimultaneousGame.NoProfitableOneDeviation`, `SimultaneousGame.IsSubgamePerfect.noProfitableOneDeviation`, shared step `ExtensiveGameForm.rel_outcomeFrom_of_step` (also re-derives Lemma 98.2: `ExtensiveGame.isSubgamePerfect_of_noProfitableOneDeviation_step`) |
| Exercise 103.3 [2], p. 103 | Kuhn's theorem does not hold with simultaneous moves | `exercise_103_3_2` (Matching Pennies `mpTree`, `mpForm`, `mpPay`, `mpGame`: finite, no SPE) |

## §6.4 The interpretation of a strategy (pp. 103-104)

| Source | Claim | Lean |
|---|---|---|
| Claim 6.4.a, p. 103 | A strategy is not a plan of action: in Fig 104.1 player 1's strategy specifies her action after `(A, C)` even if she chooses `B` | `claim_6_4_a`, `fig104_1Pay`, `fig104_1Game` |
| Claim 6.4.b, pp. 103-104 | Off-path components as the other players' beliefs; three implications | listed (verbal) |
| Claim 6.4.c, p. 104 | In Fig 104.1 player 1 prefers `B` to every terminal history after `A`, so player 2 cannot rationalise `A` within the game | `claim_6_4_c` (the strict comparison); rationalisation: listed (verbal) |

## §6.5 Two notable finite horizon games (pp. 105-108)

| Source | Claim | Lean |
|---|---|---|
| Claim 6.5.a, p. 105 | Time is not part of the formal model, only a descriptive device | listed (verbal) |
| Claim 6.5.b, pp. 105-106 | Chain-store game: `K` cities; in period `k` challenger `k` chooses `Out`/`In`, then `CS` chooses `F`/`C`; `Q = {Out, (In,C), (In,F)}`; `H = (∪_{k=0}^{K} Qᵏ) ∪ (∪_{k=0}^{K-1} Qᵏ × {In})`; `P(h) = k+1` on `Qᵏ`, `CS` on `Qᵏ × {In}`; CS's payoff = sum of city payoffs (Fig 105.1); rankings per city | `chainStoreNext`, `chainStorePos`, `chainStoreCount`, `chainStoreForm`, `chainStoreChunk`, `chainStoreFlatten`, `claim_6_5_b_histories`, `claim_6_5_b_player`, `chainStoreCityCS`, `chainStoreCityEnt`, `chainStoreEvent`, `chainStorePayList`, `chainStorePay`, `chainStoreGame`, `claim_6_5_b_payoff`, `chainStore_parse`, `chainStore_isNonterminal_iff`, `chainStore_isFinite`, `chainStore_hasFiniteHorizon` (flattening of `Q` and entrants' preferences: corrections 1-2) |
| Figure 105.1, p. 105 | City-`k` payoffs: `Out ↦ (5,1)`, `(In,C) ↦ (2,2)`, `(In,F) ↦ (0,0)`; CS: `Out ≻ (In,C) ≻ (In,F)`; `k`: `(In,C) ≻ Out ≻ (In,F)` | `figure_105_1`, `chainStoreCityCS`, `chainStoreCityEnt` |
| Claim 6.5.c, p. 106 | Every terminal history in which the outcome in every period is `Out` or `(In,C)` is the outcome of a Nash equilibrium | `claim_6_5_c` (tools `chainStore_value_le`, `chainStore_value_ge`, `chainStore_outcome_of_follow`, `chainStoreProfile`) |
| Claim 6.5.d, p. 106 | In any NE in which player `k` chooses `Out`, CS's strategy fights if `k` enters | `claim_6_5_d` (on-path reading: correction 3; tools `chainStore_value_settled`, `outcome_eq_outcomeFrom_of_acts`, `acts_of_prefix_outcome`, `act_update_deviateAt_of_ne`) |
| Claim 6.5.e, p. 106 | Unique SPE: every challenger `In`, CS always `C` (backward argument from city `K`) | `claim_6_5_e`, `chainStoreSPE`, `chainStoreSPE_value_cs`, `chainStoreSPE_value_ent`, `chainStoreSPE_strict` (through `bridge_isSubgamePerfect_iff_oneDeviation`, `bridge_act_eq_of_strict`) |
| Claim 6.5.f, p. 106 | For large `K` the SPE is unappealing; reputation (Section 12.3.2) | listed (verbal) |
| Claim 6.5.g, pp. 106-107 | Centipede game: histories `C(t)` (`0 ≤ t ≤ T`), `S(t)` (`1 ≤ t ≤ T`), `T` even; `P(C(t)) = 1` (t even), `2` (t odd); `P(C(t))` prefers `S(t+3) ≻ S(t+1) ≻ S(t+2)` (`t ≤ T−3`); 1: `C(T) ≻ S(T−1) ≻ S(T)`; 2: `S(T) ≻ C(T)` | `centipedeMover`, `centipedeForm`, `centC`, `centS`, `centipede_isNonterminal_iff`, `centipede_isFiniteTerminal_C`, `centipede_isFiniteTerminal_S`, `CentipedePrefs`, `IsCentipedePref`, `centipedeGame` (a family: correction 4); instance `centipedePay_isCentipedePref` |
| Figure 107.1, p. 107 | Six-period centipede payoffs `S(1)=(1,0)`, …, `S(6)=(4,6)`, `C(6)=(6,5)` | `figure_107_1`, `centipedePayList`, `centipedePay`, `centipedePayGame`, `centipedePay_isCentipedePref`, `centipedePayGame_equilibria` |
| Claim 6.5.h, p. 107 | Unique SPE: each player stops in every period | `claim_6_5_h`, `centipedeStopAll`, `centipede_stopAll_strict`, `IsCentipedePref.strict_stop`, `IsCentipedePref.strict_last` (general tool `centipede_outcomeFrom_spec`) |
| Claim 6.5.i, p. 107 | The SPE outcome is the outcome of every NE: no NE has outcome `C(T)`; a stop in period `t ≥ 2` is broken by the other player stopping at `t−1`; so player 1 stops in period 1, and player 2 must stop in period 2 | `claim_6_5_i` |
| Claim 6.5.j, p. 107 | Any pair with 1 stopping in period 1 and 2 stopping in period 2 is a NE (hence NE ⇔ these two conditions) | `claim_6_5_j` |
| Claim 6.5.k, p. 107 | The reduced strategic form has a unique NE | `claim_6_5_k` (every choice of representatives; `reducedForm_isNashEquilibrium_lift`, `reducedForm_isNashEquilibrium_of`, `centipede_isEquivalent_zero`, `centipede_isEquivalent_one`) |
| Claim 6.5.l, pp. 107-108 | SPE beliefs unappealing; after long histories both players have repeatedly violated rationality | listed (verbal) |
| Exercise 108.1, p. 108 | For every `k ≥ 1`, `ε > 0` there is `T` such that the strategic form of the centipede game with payoffs divided by `T` has an ε-equilibrium whose first stop is in period `k` | `IsEpsEquilibrium`, `exercise_108_1`, `exercise_108_1_of_le` (every even `T ≥ max(k, 3/ε)`; payoffs `centipedePay`: correction 5) |

## §6.6 Iterated elimination of weakly dominated strategies (pp. 108-114)

| Source | Claim | Lean |
|---|---|---|
| Claim 6.6.a, p. 108 | (back-reference to §4.3) IEWDS is less appealing than IESDS "since a weakly dominated action is a best response to some belief" | `claim_6_6_a_printed_false` (false for a strictly dominated action, via project 03's `lemma_60_1`); corrected: `claim_6_6_a` (weakly but not strictly dominated ⇒ best response to some belief, project 03's `claim_4_3_b`) |
| Claim 6.6.b, p. 108 | Backward induction yields the set of SPE | = claim 6.2.f (`ExtensiveGame.claim_6_2_f`, SubgamePerfect) |
| Claim 6.6.c, p. 108 | Finite game, no indifference between terminal histories: unique SPE | = claim 6.2.k (`ExtensiveGame.claim_6_2_k`); restated inside `claim_6_6_d` |
| Claim 6.6.d, pp. 108-109 | No indifference: an order of IEWDS (deviations from backward induction at histories, by length of subgame) leaves strategies following BI; the SPE survives and every remaining profile has the SPE outcome | `claim_6_6_d`, `claim_6_6_d_pref` (O&R's `SurvivesIEWDAFamily` of project 03; MWG's order through `bridge_dominanceBI` = MWG `exercise_9_D_1`), bridges `isWeaklyDominatedIn_of_isWDominatedIn`, `survivesIEWDAFamily_of_reflTransGen`, `isIEWDATerminal_of_payoff_eq` |
| Claim 6.6.e, p. 109 (Figure 109.1) | Unique SPE `(BE, D)`; eliminating AE, then D, then AF leaves `{BE, BF} × {C}`, none of which is an SPE | `claim_6_6_e`, `figure_109_1`, `fig109_1Game`, `fig109_1Pay`, `fig109_1U₁`, `fig109_1U₂`, `fig109_1_isSubgamePerfect_BE_D`, `fig109_1_no_indifference`, `fig93_1_terminal_cases` |
| Claim 6.6.f, pp. 109-110 (Figure 110.1 (i)) | SPE outcomes `(A,R)` and `(B,C)`; AC, AD, BD weakly dominated by BC; after eliminating them no remaining profile yields `(A,R)` | `claim_6_6_f`, `figure_110_1`, `fig110_1Game`, `fig110_1_isSubgamePerfect_iff`, `fig110_1U₁`, `fig110_1U₂` |
| Claim 6.6.g, p. 110 (Figure 110.1 (ii)) | With `(1,2)` replaced by `(2,0)`: `(A,L)` is not a NE outcome but survives every order of elimination; no order leaves only SPE outcomes | `claim_6_6_g` (every order of O&R's procedure, mixed dominators), `fig110_1_not_nash_AL`, `fig110iiMReach`, `iwd_survives_final`, `iwd_chain_mem` |
| Example 110.1, pp. 110-111 | BoS with an outside option: `S` strictly dominated for 1 by Book; then `S` weakly dominated for 2 by `B`; then Book strictly dominated by `B`; `(B,B)` remains | `example_110_1` (incl. every order of O&R's procedure ends at `{B} × {B}`), `figure_111_1`, `ex110Game`, `ex110U₁`, `ex110U₂`, `ex110MReach` |
| Claim 6.6.h, pp. 110-111 | The verbal preferences of Example 110.1 agree with the payoffs of Figure 111.1 | `claim_6_6_h` |
| Claim 6.6.i, pp. 110-111 | Forward-induction reading of Example 110.1 | listed (verbal) |
| Example 111.1, pp. 111-112 | Burning money: the six elimination steps (DS; SS; BS; 0S strictly; SB; DB strictly) leave `(0B, BB)`, outcome `(0,(B,B))`, player 1's favourite | `example_111_1` (the book's order; every order of O&R's procedure ends at `{0B} × {BB}` or `{0B} × {BB, BS}`, both with outcome `(0,(B,B))`), `example_111_1_mixed` (`0S` dominated by `⅓ 0B + ⅔ DB` but by no pure strategy), `figure_112_1`, `burnGame`, `burnProf`, `burnU₁`, `burnU₂`, `burnMReach`, `burnMix` |
| Claim 6.6.j, p. 111 | The BoS subgames after `0` and after `D` are strategically identical | `claim_6_6_j` |
| Claim 6.6.k, p. 112 | Bounds of the intuitive argument: `max(3p, 1−p) ≥ 3/4` (equality at `p = 1/4`); after `D`, `S` yields at most `0` (book: not in excess of 3/4); after `D` against `B`, `B` yields 2; after `0`, `S` yields at most `1 < 2` | `claim_6_6_k` |
| Claim 6.6.l, pp. 112-113 | Book (Ex 110.1) and `(0,(S,S))` (Ex 111.1) are SPE outcomes; steady-state vs deductive readings | `claim_6_6_l`, `ex110_book_isSubgamePerfect`, `burn_SS_isSubgamePerfect`; readings listed (verbal) |
| Claim 6.6.m, p. 113 | Burning money should be excluded from the model; arguments (a)-(c) | listed (verbal) |
| Claim 6.6.n, p. 114 | Cheap talk: BoS preceded by player 1's message; there are SPE outcomes with `(B,B)` and with `(S,S)`, including an SPE in which player 2 ignores the message | `cheapTalkForm`, `bosPay`, `cheapTalkPay`, `cheapTalkGame`, `cheapTalkProfile`, `claim_6_6_n`, `claim_6_6_n_both` |
| Claim 6.6.o, p. 114 | Names of actions play no role in NE; modelling communication needs a modified model | listed (verbal) |
| Exercise 114.1 [1], p. 114 | Both players may burn a dollar (1, then 2 having observed), then BoS: the outcomes surviving iterated elimination | `exercise_114_1_1` (an order of O&R's procedure to `{(0,S,S)} × {(0,1,S,S)}`, which survives; every profile in it has outcome: nobody burns, `(S,S)`, payoffs `(1,3)`), `exercise_114_1_1_every_order` (EVERY order of O&R's procedure, mixed dominators, any set removed per stage, ends at rows `{3}` or `{2,3}` times columns `{3}`, `{7}` or `{3,7}`), `exercise_114_1_1_every_order_outcome` (so the surviving outcome is always: nobody burns, `(S,S)`), `exercise_114_1_table`, `b114Outcome`, `b114Pay`, `b114U₁`, `b114U₂`; method: the certificate of `B114Certificate` (3648 listed states, `b114kCheckState`, `b114k_chunk_0`-`b114k_chunk_130` by `decide +kernel`) and its soundness `b114kState`, `B114kListed`, `b114k_free1`, `b114k_free2`, `b114k_allSub`, `b114k_step`, `b114k_chain`, `b114k_good` |
| Exercise 114.1 [2], p. 114 | Comparison with Figure 112.1: there player 1's favourite outcome survives, here player 2's | `exercise_114_1_2` |
| Exercise 114.2, p. 114 | Burning money before the coordination game of Figure 114.1: the surviving outcomes | `exercise_114_2` (every order of O&R's procedure ends at `{0A} × {AA}`: outcome `(0,(A,A))`, payoffs `(2,2)`), `figure_114_1_reduced`, `coordPay`, `coordU₁`, `coordU₂`, `coordMReach` |
| (tools, §6.6) | O&R's procedure on integer tables: pure ⇒ mixed bridges, full-support best-reply certificates against mixed domination, explicit orders and all orders | `iwdTable`, `iwdGame`, `iwdFam`, `IwdRowDom`, `IwdColDom`, `iwd_isWeaklyDominatedIn_row`, `iwd_isWeaklyDominatedIn_col`, `IwdRowFree`, `IwdColFree`, `iwd_not_dom_row`, `iwd_not_dom_col`, `IwdStepOK`, `iwd_isIEWDAStep`, `iwd_isIEWDATerminal`, `iwd_not_terminal`, `iwd_survives_of_path`, `IwdEntry`, `iwd_chain_mem`, `iwd_survives_final` |

## Notes (pp. 114-115)

| Source | Claim | Lean |
|---|---|---|
| Notes, pp. 114-115 | Attributions (von Neumann–Morgenstern, Kuhn, Selten, Dubey–Kaneko, Rubinstein, Rosenthal, Reny, Moulin, Kohlberg–Mertens, van Damme, Radner); the one deviation property and dynamic programming | listed (verbal) |

## Supporting declarations

| Source | Claim | Lean |
|---|---|---|
| (tools) | Concrete game forms from lists of histories; strategies from choice functions; outcome computation | `ExtensiveGameForm.ofList`, `ExtensiveGameForm.mem_ofList`, `ExtensiveGameForm.ofList_isFinite`, `ExtensiveGameForm.ofChoice`, `ExtensiveGameForm.strategy_ext`, `ExtensiveGameForm.outcomeFrom_of_isFiniteTerminal`, `ExtensiveGameForm.outcome_eq_of_playFrom`, `ExtensiveGameForm.outcome_eq_of_isOutcome` |
