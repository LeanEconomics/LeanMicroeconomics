# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 12,
"Sequential Equilibrium", Sections 12.1 and 12.2 (pp. 219-231), Section 12.5 (pp. 246-253) and
the Notes (p. 254); Sections 12.3-12.4 (perfect Bayesian equilibrium, signalling) are a separate
project. Printed pages; Lean names relative to `OR.SequentialEquilibrium`; names marked MWG,
Tirole or project 02, 03, 05 or 10 are declarations of those dependencies. Games are project 10's
finite `ImperfectGameForm`s; beliefs are given per information set, as in O&R, and bridged to
MWG's nodewise beliefs on project 10's tree `toMWG` (`toMWGBelief`, `fromMWGBelief`). Covered:
assessments (Definition 222.1), the conditional outcome `O(β, μ | I)`, sequential rationality
(Definition 224.1), consistency (Definition 224.2) and sequential equilibrium (Definition 225.1),
each shown equivalent to MWG's notion (Chapter 9), the examples of Figures 219.1, 220.1, 224.1,
225.1, 226.1 and 227.1, the one deviation property (Exercise 227.1), the perfect-information case
(claim 12.2.m), structural consistency (Definition 228.1) with Examples 228.2, 229.2 and 230.1
and Exercise 229.1 (§§12.1-12.2); trembling hand perfect equilibrium of strategic games
(Definition 248.1, bridged to MWG Definition 8.F.1 and Tirole's definition), Propositions 248.2
and 249.1 and Figures 248.1 and 249.1 (§12.5.1); the agent strategic form, trembling hand
perfection of extensive games (Definition 251.1, bridged to MWG Definition 9.BB.1), Proposition
251.2, Example 252.1, Exercises 252.2 and 253.1 and Corollary 253.2 (§12.5.2). Every numbered
item (7 definitions, 7 examples, 3 propositions, 1 corollary, 5 exercises with 8 exercise
parts) is formalised, except the verbal Exercises 229.1 (b) and 253.1 (b). Unnumbered claims are
named `claim_12_<section>_<letter>` and `claim_12_notes_<letter>` in order of appearance (54
claims): 36 are formalised, 17 are listed as verbal and 1 is OPEN in its general form: claim 12.5.q (Kreps-Wilson,
for almost every game almost every sequential equilibrium is trembling hand perfect), a
genericity theorem over payoff space resting on semialgebraic geometry. Items marked verbal have
no mathematical content. False as printed, with counterexample theorems: Proposition 251.2 and
the sequential-equilibrium part of Corollary 253.2 (and so claim 12.2.k) when chance moves may
have probability zero (`proposition_251_2_printed_false`, `corollary_253_2_printed_false`), the
consistency sequences of claim 12.2.n and Example 225.2 (`claim_12_2_n_printed_false`,
`example_225_2_printed_false`). Departures from the printed text are in
[corrections](corrections.md).

## §12.1 Strategies and Beliefs, §12.2 Sequential Equilibrium: definitions (Assessment.lean)

Module `ORSequentialEquilibrium/Assessment.lean` (51 theorems; imports `ORImperfectInformation.Nash`
and `MWGDynamicGames.Sequential`); names relative to `OR.SequentialEquilibrium`. Finite game forms
of project 10 (`hfin`, a finite type of actions, `h0`); `T = F.toMWG hfin h0 u` is project 10's MWG
tree. Beliefs per information set `μ j S h`, bridged to MWG's nodewise beliefs by `toMWGBelief` /
`fromMWGBelief`.

| Source | Claim | Lean |
| --- | --- | --- |
| Chapter intro, p. 219 (claim_12_1_a) | SPE requires optimality at every history; natural extension: optimality at each information set | verbal |
| p. 220-221 (claim_12_1_h) | Solution = strategy profile + belief system; beliefs about the past, off-path components as beliefs (§6.4) | verbal |
| p. 221 (claim_12_1_i) | Perfect information: all information sets singletons, exactly one belief system, assessments are strategy profiles | `claim_12_1_i` (for `ofChance B`, through project 10's `claim_11_1_c`) |
| p. 221 (claim_12_1_j) | Sequential rationality, informally | verbal (formal: Definition 224.1) |
| p. 222 (claim_12_1_l) | Structural consistency (informal) and common beliefs | verbal (formal structural consistency: Definition 228.1, StructuralConsistency module) |
| p. 222 (claim_12_1_m) | "Chance first, then everything observed" games; SE leaves many degrees of freedom; refinements | verbal |
| p. 222 (claim_12_2_a) | Standing restriction: perfect recall, finitely many histories per information set | verbal/setting (`hfin`; perfect recall `HasPerfectRecall` is a hypothesis where used) |
| Definition 222.1, p. 222 | Assessment `(β, μ)`: behavioral profile and a probability measure `μ(I)` on each information set | `IsBeliefs`, `IsAssessment`, `definition_222_1` (⇔ MWG `IsBehaviorProfile` ∧ `IsBeliefSystem` on `T`); bridge `toMWGBelief`, `fromMWGBelief`, `toMWGBelief_of_movesAt`, `toMWGBelief_of_mem`, `toMWGBelief_of_chance`, `isBeliefs_iff`, `isBeliefs_fromMWGBelief`, `toMWGBelief_fromMWGBelief`; information sets `movesAt_of_mem`, `infoOf_eq_of_mem`, `exists_eq_infoOf`, `infoFinset`, `mem_infoFinset`, `mem_toMWG_infoSet_of_movesAt`, `mem_toMWG_infoSet_of_chance`, `mem_toMWG_infoSet`, `sum_toMWG_infoSet`, `toMWG_infoSet_of_chance`, `exists_info_eq` |
| p. 223 (claim_12_2_b) | Interpretation of `μ(I)(h)` as the probability of `h` given `I` reached | verbal |
| p. 223 | Definition of `O(β, μ \| I)`: `0` if no subhistory of `h*` in `I`, else `μ(I)(h) · ∏_{k=L}^{K-1} β_{P(a¹…aᵏ)}(a¹…aᵏ)(aᵏ⁺¹)` | `condOutcome` (sum over the subhistories in `I`), `pathProb`, `pathProb_self`, `pathProb_append_movesAt`, `pathProb_append_chance` (chance factors `f_c`, correction), `condOutcome_of_prefix`, `condOutcome_of_no_prefix`; expected payoff `condExpPayoff`, `condExpPayoff_eq_condPayoff` (MWG `condPayoff`), `cont_eq_sum`, `sum_termSet_pathProb` |
| p. 223 (claim_12_2_c) | `O(β, μ \| I)` is a distribution over terminal histories | `claim_12_2_c` |
| p. 223 (claim_12_2_d) | `I = {∅}`: `O(β, μ \| I) = O(β)` (§11.4) | `claim_12_2_d` (project 10 `behavOutcome`) |
| p. 223 (claim_12_2_e) | Perfect recall: at most one subhistory of `h*` in `I` | `claim_12_2_e`; `claim_12_2_e_of_noAbsentMinded` (only no absent-mindedness needed) |
| p. 223 (claim_12_2_f) | Perfect recall: the histories `(a¹…aᵏ)`, `L ≤ k < K`, lie in different information sets | `claim_12_2_f`; `claim_12_2_f_of_noAbsentMinded` |
| p. 223 (claim_12_2_g) | `O(β, μ \| I)` has undesirable features when information sets precede each other | verbal (illustrated by Example 223.1) |
| p. 224 (claim_12_2_h) | Complexity of extending SPE; SE covers such games but may lack appeal | verbal |
| Definition 224.1, p. 224 | Sequential rationality: `O(β, μ \| Iᵢ) ≿ᵢ O((β₋ᵢ, βᵢ'), μ \| Iᵢ)` for all `i`, `Iᵢ`, `βᵢ'` | `IsSeqRational` (expected payoffs of `u`), `definition_224_1` (⇔ MWG `SeqRational` on `T`); `toMWGBeh_update`, `assemble_update_fromMWGBeh` |
| p. 224 (claim_12_2_i) | Completely mixed behavioral profile | `IsCompletelyMixed`, `claim_12_2_i` (⇔ MWG `IsTotallyMixedB`) |
| Definition 224.2, p. 224 | Consistency: completely mixed `βⁿ → β` with Bayes beliefs `μⁿ → μ` | `bayesBeliefs`, `bayesBeliefs_eq_bayesBelief` (MWG `bayesBelief`), `IsConsistentAssessment`, `IsConsistentAssessment.congr`, `tendsto_toMWGBeh`, `fromMWGBeh_toMWGBeh`; `ChanceFullSupport`, `chanceFullSupport_iff` (MWG `NatureFullSupport`); `definition_224_2` (⇔ MWG `IsConsistent`, under `ChanceFullSupport`), `toMWG_isConsistent`, `isConsistentAssessment_of_toMWG` (MWG ⇒ O&R with no hypothesis) |
| p. 225 (claim_12_2_j) | Idea of consistency; "bodies buried" (Kreps) | verbal |
| Definition 225.1, p. 225 | Sequential equilibrium: sequentially rational and consistent | `IsSeqEquilibrium`, `definition_225_1` (⇔ MWG `IsSequentialEq`, under `ChanceFullSupport`); `assemble_congr_of`, `isSequentialEq_congr` |
| p. 225 (claim_12_2_k) | Every finite game with perfect recall has an SE (printed "Proposition 249.1") | `claim_12_2_k` (MWG `exists_isSequentialEq`; hypothesis `ChanceFullSupport`, correction) |
| p. 225 (claim_12_2_l) | SE ⇒ `β` is a Nash equilibrium | `claim_12_2_l` (perfect recall; no chance hypothesis), via `isBehavNE_iff_isNashB` (project 10 `IsBehavNE` ⇔ MWG `IsNashB`), `behavPayoff_eq_cont`, MWG `isNashB_of_isWeakPBE` |

## §12.1-§12.2 examples: Figures 219.1, 220.1 (Examples.lean)

Module `ORSequentialEquilibrium/Examples.lean` (82 theorems; imports `ORSequentialEquilibrium.Assessment`);
names relative to `OR.SequentialEquilibrium`. Figures 219.1, 220.1, 226.1 and the top game of Figure 227.1
share the game form `triForm` (player 1: `L = 0`, `M = 1`, `R = 2`; player 2 at `triS1 = {M, R}`: `L = 0`,
`R = 1`) with payoff tables `w219`, `w220`, `w226`, `w227` (`triPay w`).

| Source | Claim | Lean |
| --- | --- | --- |
| Figs 219.1, 220.1, 226.1, 227.1 (top) | The common game form; expected and conditional payoffs; NE, sequential rationality, consistency and SE of every payoff table | `triHist`, `triPlayer`, `triBase`, `triInfo`, `triForm`, `triPay`, `triS0`, `triS1`, `tri_mem_H`, `tri_finite`, `tri_movesAt_iff`, `tri_hm0`, `tri_hm1`, `tri_hm2`, `tri_h0`, `tri_infoOf2`, `tri_infoSet0`, `tri_infoSet1`, `tri_S0_eq`, `tri_mem_S1`, `tri_infoFinset0`, `tri_infoFinset1`, `tri_terminal_iff`, `tri_termSet`, `tri_actionsAt0`, `tri_actionsAt1`, `tri_liftPayoff`, `tri_bo1`, `tri_bo2M`, `tri_bo2R`, `tri_behavPayoff`, `tri_condExpPayoff1`; pure deviations `triDirac`, `triV1`, `triV2N`, `triV2`, `tri_beh1_two`, `tri_beh1_sum`, `tri_beh0_sum`, `tri_isBehavioral0_dirac`, `tri_isBehavioral1_dirac`, `tri_payoff0_update`, `tri_payoff1_update`, `tri_cond1_update`, `tri_payoff0_eq`, `tri_payoff1_eq`, `tri_cond1_eq`, `tri_le_of_pure0`, `tri_le_of_pure1`, `tri_dirac_sum0`, `tri_opt1_iff`, `tri_isBehavNE_iff`, `tri_isSeqRational_iff`; consistency `tri_bayesM`, `tri_bayesR`, `triC`, `triSeq`, `continuous_triC`, `triC_sum`, `triC_nonneg`, `triC_pos`, `tri_triSeq_completelyMixed`, `tri_triSeq_tendsto`, `tri_isConsistent_iff`, `tri_isSeqEquilibrium_iff`; profiles and beliefs `triProf`, `triBel`, `triLR`, `triML`, `triDirac_nonneg`, `triDirac_sum`, `tri_isBehavioral_prof`, `tri_isBeliefs_bel`, `tri_isAssessment_prof`, `tri_isCompletelyMixed_prof`, `tri_tendsto_prof`, `tri_beliefs_sum`, `tri_beliefs_nonneg`, `triLR_isBehavioral`, `triML_isBehavioral`, `triLR_unreached` |
| (general) | The information set `{∅}`: `O(β, μ \| {∅}) = μ({∅})(∅) · O(β)`, conditional payoff, Bayes belief `1`, belief `1`; coordinates of convergent profiles; trembles `εₙ = 1/(2(n+1))` | `condOutcome_root`, `condExpPayoff_root`, `bayesBeliefs_root`, `IsBeliefs.root`, `tendsto_coord`, `seqEps`, `seqEps_pos`, `seqEps_le_half`, `tendsto_seqEps`, `tendsto_comp_seqEps` |
| p. 219 (claim_12_1_b) | Fig 219.1: `(L, R)` is a Nash equilibrium; player 2's information set is not reached | `claim_12_1_b` (`w219`) |
| p. 220 (claim_12_1_c) | Fig 219.1: `R` worse than `L` whatever 2 believes, so `(L, R)` fails optimality at 2's set; `(M, L)` (an NE) satisfies it | `claim_12_1_c` (strict for every belief; `(L, R)` not sequentially rational with any belief system; `(M, L)` is an NE and, with `μ(M) = 1`, a sequential equilibrium) |
| p. 220 (claim_12_1_d) | Such games are rare; Fig 220.1 is more common | verbal |
| p. 220 (claim_12_1_e) | Fig 220.1: `(L, R)` is a Nash equilibrium with 2's set unreached | `claim_12_1_e` (`w220`) |
| p. 220 (claim_12_1_f) | Fig 220.1: `R` optimal iff `μ(M) ≥ 1/2`, `L` optimal iff `μ(M) ≤ 1/2` | `claim_12_1_f` (optimality against all behavioral strategies of player 2 at `{M, R}`) |
| p. 220 (claim_12_1_g) | Fig 220.1: the belief cannot be derived from `(L, R)` | `claim_12_1_g` (`{M, R}` has probability `0`; the Bayes beliefs are not a belief system) |
| p. 221 (claim_12_1_k) | Fig 220.1: Bayes' rule `μ(M) = β₁(M)/(β₁(M) + β₁(R))` when `M` or `R` has positive probability; `(M, L)` not supported by the belief `R` | `claim_12_1_k` (every consistent assessment with profile `(M, L)` has `μ(M) = 1`; `((M, L), μ(R) = 1)` is sequentially rational but not consistent) |
| p. 225 (claim_12_2_n) | Fig 220.1: `(β₁(L) = 1, β₂(R) = 1, μ(M) = α)` is consistent for every `α ∈ [0, 1]` (printed sequence `β₁ᵉ = (1 - ε, αε, (1 - α)ε)`, `β₂ᵉ = (ε, 1 - ε)`) | `claim_12_2_n` (corrected sequence `triSeq`); `fig220Printed`, `claim_12_2_n_printed_false` (not completely mixed for `α ∈ {0, 1}`; `α = 1` is in the range `α ≥ 1/2`), `claim_12_2_n_printed_interior` (for `0 < α < 1` the printed sequence is completely mixed with Bayes belief exactly `α`) |
| p. 225 (claim_12_2_o) | Fig 220.1: for `α ≥ 1/2` the assessment is sequentially rational, hence an SE | `claim_12_2_o` (iff: sequentially rational, and an SE, exactly when `α ≥ 1/2`) |

## §12.2 Exercise 226.1, Example 226.2 (Examples2.lean)

Module `ORSequentialEquilibrium/Examples2.lean` (38 theorems; imports `ORSequentialEquilibrium.Examples`,
`ORImperfectInformation.EquivalenceExamples`).

| Source | Claim | Lean |
| --- | --- | --- |
| Exercise 226.1, p. 226 | Find the set of sequential equilibria of Fig 226.1 | `exercise_226_1` (`w226`; iff: (i) `β₁ = M`, `β₂ = L`, `μ(M) = 1`; (ii) `β₁ = L`, `β₂(L) = 0`, `μ(M) ≤ 1/2`; (iii) `β₁ = L`, `0 < β₂(L) ≤ 3/5`, `μ(M) = 1/2`); `fin3_forall_iff`, `fin3_forall_ne_two_iff` |
| Example 226.2, pp. 226-227 (`Γ₁`) | `β₁ = L`, `β₂ = L`, `μ({M, R})(R) = 0` is an SE of `Γ₁` with payoffs `(3, 3)`; consistency sequence `β₁ᵉ = (1 - ε - ε², ε, ε²)`, `β₂ᵉ = (1 - ε, ε)` | `w227`, `triLL`, `example_226_2_gamma1`; `gam1Seq`, `example_226_2_sequence` (the printed sequence works) |
| Example 226.2, p. 226 (`Γ₂`) | In every SE of `Γ₂`: 1 plays `R` at her second set (R dominates L), 2 believes `(C, R)` with probability 1, plays `R`, `β₁ = (C, R)`; unique SE payoff `(5, 1)` | `coalG2Hist`, `coalG2Player`, `coalG2Base`, `coalG2Info`, `coalG2Form`, `coalG2W`, `coalG2Pay`, `coalG2S0`, `coalG2S1`, `coalG2T`, `coalG2_mem_H`, `coalG2_finite`, `coalG2_movesAt_iff`, `coalG2_hm0`, `coalG2_hmC`, `coalG2_hmL`, `coalG2_hmR`, `coalG2_h0`, `coalG2_infoOfR`, `coalG2_infoSet0`, `coalG2_infoSet1`, `coalG2_S0_eq`, `coalG2_S1_eq`, `coalG2_S0_ne_S1`, `coalG2_mem_T`, `coalG2_infoFinsetS1`, `coalG2_infoFinsetT`, `coalG2_terminal_iff`, `coalG2_termSet`, `coalG2_actionsAt`, `coalG2_liftPayoff`, `coalG2_beh_sum`, `coalG2_bo`, `coalG2Cont`, `coalG2_behavPayoff`, `coalG2_condS1`, `coalG2_condT`, `coalG2_bayesL`, `coalG2_bayesS1`, `coalG2Pure`, `coalG2Pure_isBehavioral`; `example_226_2_gamma2`; existence `coalG2CRR`, `coalG2Bel`, `coalG2Seq`, `example_226_2_gamma2_exists` |
| Example 226.2, p. 226 | `Γ₁` is obtained from `Γ₂` by coalescing the moves of player 1 (§11.2) | `coalG1Hist`, `coalG1Player`, `coalG1Base`, `coalG1Info`, `coalG1Form`, `coalG2Lab`, `coalG1Lab`, `example_226_2_coalescing` (project 10's `IsCoalescing`, `I = {∅}`, `a = C`); `coalG1Act`, `example_226_2_iso` (`coalG1Form` is `triForm` with `w227` up to renaming the actions) |
| pp. 226-227 (claim_12_2_p) | In `Γ₂` player 2's belief comes from 1's rational choice, in `Γ₁` it is unconstrained; strategies as beliefs (§6.4) | verbal (the precise contrast is `example_226_2_gamma1` vs `example_226_2_gamma2`) |

## §12.2 Example 223.1, Example 225.2 (Examples3.lean)

Module `ORSequentialEquilibrium/Examples3.lean` (69 theorems; imports `ORSequentialEquilibrium.Examples`).

| Source | Claim | Lean |
| --- | --- | --- |
| Example 223.1, pp. 223-224 (Fig 224.1) | With `β₁ = β₃ = Out`, 2's set `I` is unreached; a profile generating (by Bayes) `μ(I)(A, C) > 0` and `μ(I)(B, C) > 0` has `β₁(C) > 0`, `β₃(C) > 0` (differs from `β`); explanation of the past inconsistent with expectation of the future; information sets precede each other (claim_12_2_g's situation) | `fig224Hist`, `fig224Player`, `fig224Base` (chance `A`, `B` with probability `1/2`), `fig224Info`, `fig224Form`, `fig224I1`, `fig224I2`, `fig224I3`, `fig224_mem_H`, `fig224_finite`, `fig224_chance`, `fig224_h0`, `fig224_chance_half`, `fig224_movesAt_of`, `fig224_hm1A`, `fig224_hm2A`, `fig224_hm3A`, `fig224_hm3B`, `fig224_hm2B`, `fig224_mem_I1`, `fig224_mem_I2`, `fig224_mem_I3`, `fig224_infoOf3B`, `fig224_infoOf2B`, `fig224_infoFinset2`, `fig224_bo`; `example_223_1` (for every payoff function `u`; also `O(β, μ \| I)(A, C, C, C) = μ(I)(A, C) β₂(C) β₃(C)`, and each pair of the three information sets precedes each other) |
| Example 225.2, p. 225 (Fig 225.1, Selten's horse) | The NE are exactly type 1 (`β₁(D) = 1`, `1/3 ≤ β₂(c) ≤ 1`, `β₃(L) = 1`) and type 2 (`β₁(C) = 1`, `β₂(c) = 1`, `3/4 ≤ β₃(R) ≤ 1`) | `horseHist`, `horsePlayer`, `horseBase`, `horseInfo`, `horseForm`, `horseW`, `horsePay`, `horseS0`, `horseS1`, `horseS2`, `horse_mem_H`, `horse_finite`, `horse_movesAt_iff`, `horse_hm0`, `horse_hm1`, `horse_hmD`, `horse_hmCd`, `horse_h0`, `horse_infoOfCd`, `horse_infoSet0`, `horse_infoSet1`, `horse_infoSet2`, `horse_S0_eq`, `horse_S1_eq`, `horse_mem_S2`, `horse_infoFinset1`, `horse_infoFinset2`, `horse_terminal_iff`, `horse_termSet`, `horse_actionsAt`, `horse_liftPayoff`, `horse_beh_sum`, `horse_bo`, `horseCd`, `horseD`, `horseC`, `horse_behavPayoff`, `horse_cond1`, `horse_cond2`, `horse_bayesD`, `horse_bayesCd`, `horse_bayes1`, `horsePure`, `horsePure_isBehavioral`, `horse_two_le`, `horse_u01`, `horse_u02`, `horse_u10`, `horse_u12`, `horse_u20`, `horse_u21`, `horse_upd0`, `horse_upd1`, `horse_upd2`, `horse_isBehavNE_iff`; `example_225_2` |
| Example 225.2, pp. 225-226 | A type-1 NE is in no SE (sequential rationality fails at 2's singleton set) | `example_225_2_type1` (for every assessment with `β₂(c) ≥ 1/3`, `β₃(L) = 1`) |
| Example 225.2, p. 226 | Every type-2 NE `β` has an SE `(β, μ)` with `μ(I)(D) = 1/3`; consistency sequence `β₁ᵉ(C) = 1 - ε`, `β₂ᵉ(C)(c) = 2ε/(1 - ε)`, `β₃ᵉ(R) = β₃(R) - ε` | `horseBel`, `example_225_2_type2` (corrected sequence `horseSeq`: `β₂ⁿ(d) = 2δ/(1 - δ)`, `δ = εₙ/2 ≤ 1/4`; `horseDelta`, `horseDelta_pos`, `horseDelta_le`, `tendsto_horseDelta`, `horse_trem_lt`, `horse_trem_pos`); `horsePrinted`, `example_225_2_printed_false` (the printed sequence does not converge to `β` along any `ε → 0`) |

## §12.2 Sequential Equilibrium: one deviation property, perfect information (OneDeviation.lean)

Module `ORSequentialEquilibrium/OneDeviation.lean` (26 theorems, 3 definitions; imports
`ORSequentialEquilibrium.Assessment`); names relative to `OR.SequentialEquilibrium`. Exercise 227.1
is proved on the MWG tree `T = F.toMWG hfin h0 u` (`mwg_*` lemmas, general MWG trees) and transported
with the bridges of `Assessment`; claim 12.2.m is for `ofChance B` (perfect information with chance
moves).

| Source | Claim | Lean |
| --- | --- | --- |
| p. 225 (claim_12_2_m) | Perfect information: `(β, μ)` is a sequential equilibrium iff `β` is a subgame perfect equilibrium | `claim_12_2_m` (⇔, `μ` the unique belief system, SPE = MWG `IsSPNE` on `T`; hypothesis `ChanceFullSupport`, correction), `claim_12_2_m_spne` (⇒, no hypothesis on chance), `claim_12_2_m_of_spne` (⇐), `claim_12_2_m_pure` (pure profiles: project 05's `ChanceGame.IsSubgamePerfect` of `ofExpectedPayoff B u`, through `isSPNE_iff_oneShotOptimal` and project 05's `exercise_102_1_1`); `ofChance_cell`, `ofChance_perfectInformation`, `mwg_infoSet_of_perfectInformation`, `mwg_belief_eq_one`, `mwg_condPayoff_of_perfectInformation`, `mwg_isSPNE_of_seqRational`, `mwg_seqRational_of_isSPNE`, `mwg_isConsistent_of_perfectInformation`, `mem_toMWG_avail_info`, `cont_pure_eq_expectFrom` |
| Exercise 227.1(a), p. 227 | Consistent `(β, μ)`, perfect recall, `β' = (β₋ᵢ, βᵢ')`, `Iᵢ'` containing a history with a subhistory in `Iᵢ`: `O(β', μ \| Iᵢ)(h) = O(β', μ \| Iᵢ')(h) · Pr(β', μ \| Iᵢ)(Iᵢ')` for `h` with a subhistory in `Iᵢ'` | `exercise_227_1_a` (hypothesis `ChanceFullSupport`, correction; every history `h`, not only terminal), `condReachProb` (`Pr(β, μ \| I)(I') = ∑_{h' ∈ I'} O(β, μ \| I)(h')`), `condOutcome_eq_mwg`; on MWG trees `mwgCondOutcome`, `mwgCondOutcome_of_suffix`, `mwg_reach_update`, `mwg_weight_eq_of_recall` (own weights constant on an information set, via MWG's Kuhn theorem), `mwg_weight_pos`, `mwg_pred_all`, `mwg_propagate` (Bayes propagation under a deviation of `i`), `mwg_factor` |
| Exercise 227.1(b), p. 227 | One deviation property: a consistent `(β, μ)` is sequentially rational iff no `i`, `Iᵢ` with a change of `βᵢ(Iᵢ)` alone raising `i`'s expected payoff conditional on `Iᵢ` | `exercise_227_1_b` (hypotheses perfect recall, `ChanceFullSupport`; ⇐ by MWG `oneShot_consistent` with `cont_update_dirac`), `NoOneDeviationGain`; `mwg_assemble_update_dirac`, `mwg_isBehaviorStrategy_update_dirac` |
| p. 227 (claim_12_2_q) | Exercise 227.1 extends the one deviation property (Lemma 98.2) to sequential equilibria | verbal (formal: `exercise_227_1_b`; the perfect-information one deviation property with chance moves is project 05's `ChanceGame.exercise_102_1_1`, used in `claim_12_2_m_pure`) |

## §12.2 Sequential Equilibrium: structural consistency, pp. 228-231 (StructuralConsistency*.lean)

Modules, in dependency order: `ORSequentialEquilibrium/StructuralConsistency.lean` (62 theorems, 16
definitions; imports `ORSequentialEquilibrium.Examples`), `ORSequentialEquilibrium/StructuralConsistency2.lean`
(57 theorems, 17 definitions; imports `StructuralConsistency`), `ORSequentialEquilibrium/StructuralConsistency3.lean`
(77 theorems, 27 definitions; imports `StructuralConsistency`). Names relative to `OR.SequentialEquilibrium`.
Games: Figure 228.1 `g228Form` (payoffs `g228Pay`), Figure 229.1 `g229Form` (chance move, `g229Pay`),
Figure 230.1 `g230Form` (`g230Pay`), Example 230.1 `krForm` (payoffs `u` arbitrary).

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 228.1, p. 228 | `μ` is structurally consistent if for each information set `I` some profile `β` reaches `I` with positive probability and gives `μ(I)` by Bayes' rule | `IsStructurallyConsistent` (behavioral `β`, `0 < infoReachProb β I = ∑_{h ∈ I} O(β)(h)`, `μ(I)(h) = bayesBeliefs β I h`), `definition_228_1` (unfolded, `Iff.rfl`), `infoReachProb`, `isStructurallyConsistent_of_bayes` (one profile for all sets suffices); general tools `tendsto_behavOutcome`, `tendsto_bayesBeliefs`, `bayesBeliefs_of_consistent` (consistent ⇒ Bayes' rule at every set reached with positive probability), `bayesBeliefs_eq_div`, `sc_two_le` |
| p. 228 (claim_12_2_r) | Different profiles may justify the beliefs at different information sets | `claim_12_2_r` (Example 230.1: `krBel` is structurally consistent, but no single behavioral profile reaches every information set and gives `krBel` by Bayes' rule everywhere) |
| p. 228 (claim_12_2_s) | In many games consistency implies structural consistency; but some games have consistent assessments, even sequential equilibria, whose `μ` is not structurally consistent | first half verbal ("in many games"); second half `claim_12_2_s` (a sequential equilibrium of Figure 228.1 with `μ` not structurally consistent), via Example 228.2 |
| Example 228.2, pp. 228-229 | Figure 228.1: unique Nash equilibrium outcome `(R, R)`; NE iff `α₁ = α₂ = 1`, `α₃ ∈ [1/3, 2/3]`; sequential rationality forces `μ(I₃) = (1 - 2γ, γ, γ)`; consistent iff `γ = 1/2` (sequence `β₁ᵉ(R) = β₂ᵉ(R) = 1 - ε`, `β₃ᵉ(R) = α₃`); `(0, 1/2, 1/2)` not structurally consistent | `example_228_2` (NE ⇔ `β₁(R) = β₂(R) = 1`, `1/3 ≤ β₃(R) ≤ 2/3`; the book's two cases in `g228_alg`), `example_228_2_outcome` (outcome `(R, R)` with probability 1, `I₃` unreached), `example_228_2_seqRational` (`μ(I₃)(L, R) = μ(I₃)(R, L)`), `example_228_2_consistent` (⇔ `γ = 1/2` and `μ(I₂)(R) = 1`; sequence `g228Seq`), `g228_LL_of_consistent` (consistency forces `μ(I₃)(L, L) = 0`), `example_228_2_seqEquilibrium` (complete classification of the sequential equilibria), `example_228_2_not_structurallyConsistent` (every belief with `μ(L, L) = 0`, `μ(L, R), μ(R, L) > 0`); `g228_isBehavNE_iff`, `g228_isBehavNE_of_seq`, `g228_lin`, `g228_behavPayoff`, `g228_cond1`, `g228_cond2`, `g228_bayes1`, `g228_bayes2`, `g228Bel` |
| Exercise 229.1(a), p. 229 | Figure 229.1 has three sequential equilibria in pure strategies, in one of which players 1 and 3 both choose `S` | `exercise_229_1_a` (a pure profile `x` with beliefs `μ` is a sequential equilibrium iff `x ∈ {(s, d, s), (c, ℓ, e), (c, r, e)}` and `μ₁(a) = 1`, `μ₂(a, c) = 1/2`, `μ₃(b) = 1`), `exercise_229_1_a_three` (the set of pure sequential-equilibrium profiles is exactly these three; `(s, d, s)` has players 1 and 3 choosing `s`); `g229_consistent` (consistency sequence `g229Seq`), `g229_cond1`, `g229_cond2`, `g229_cond3`, `g229_bo`, `g229Bel` |
| Exercise 229.1(b), p. 229 | Discuss the reasonableness of these sequential equilibria | verbal |
| Example 229.2, pp. 229-230 | Figure 230.1: `((R, S, R), μ₂(R) = 1, μ₃(L, C) = 1)` is sequentially rational and structurally consistent (support `(L, C)`), but not consistent (beliefs of player 3 tend to `(R, C)`); the only sequential equilibrium is `(R, C, L)` with `μ₂(R) = 1`, `μ₃(R, C) = 1` | `example_229_2_seqRational`, `example_229_2_structurallyConsistent`, `g230_consistent_beliefs` (every consistent assessment has `μ(I₂)(a) = μ(I₃)(a, C) = β₁(a)`), `example_229_2_not_consistent` (not consistent, not a sequential equilibrium), `example_229_2_unique` (SE ⇔ `(R, C, L)`, `μ₂(R) = 1`, `μ₃(R, C) = 1`; sequence `g230Seq`) |
| p. 230 (claim_12_2_t) | Structural consistency lets player 3 revise her belief about player 1 although she only knows that 2 deviated | verbal; precise content `claim_12_2_t` (a profile reaching `I₃` and justifying `μ₃(L, C) = 1` has `β₁(L) = 1` and `β₂(C) > 0`) |
| Example 230.1, pp. 230-231 | Kohlberg-Reny: beliefs `2/3` on `(M, L)`, `(L, R)`, `(R, M)` are structurally consistent but inconsistent for every `β` (likelihood ratios tend to 2, product ≡ 1, product of limits 8) | `example_230_1` (structural consistency of `krBel`; for every `β`, every `μ` with the three beliefs `2/3` is inconsistent, for arbitrary payoffs `u`), `example_230_1_identity` (for every profile `x₁ x₂ x₃ = (1 - x₁)(1 - x₂)(1 - x₃)` for the three Bayes beliefs: the product of the three ratios is `1`), `kr_consistent_identity` (the identity for consistent `μ`), `krBel_structurallyConsistent`, `krBel_isBeliefs`, `kr_bayes` |

## §12.5 Trembling hand perfect equilibrium: opening and §12.5.1 Strategic games, pp. 246-250 (TremblingStrategic.lean)

Module: `ORSequentialEquilibrium/TremblingStrategic.lean` (33 theorems, 16 definitions; imports
`ORMixedCorrelatedEvolutionary.FiniteExamples`, `ORRationalizability.WeakDominance`,
`MWGSimultaneousMoveGames.TwoPlayerConverse`, `MWGSimultaneousMoveGames.ExercisesCF`,
`TIOGameTheoryManual.ExistenceRefinements`; no earlier module of this library). Names relative to
`OR.SequentialEquilibrium`. Finite strategic games are MWG's `NormalForm ι A` with project 02's
`MixedStrategy`, `MixedProfile`, `mixedVals`, `expectedPayoff`, `IsMixedNE` and best responses in
`mixedExtGame`. Games: Figure 248.1 `fig248Game` (`bimatrix fig248U₁ fig248U₂`, actions `A, B, C` =
`0, 1, 2`), Figure 249.1 `fig249Game` (`= vanDamme`, MWG Exercise 8.F.2), our example for
claim 12.5.d `thpDGame` (`payoffTable thpDU₁ thpDU₂`).

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 246-247 (claim_12_5_a) | Trembling hand perfection: off-path rationality from the other players' uncorrelated small mistakes; a single perturbed profile common to all players | verbal |
| p. 247 (claim_12_5_b) | A completely mixed strategy assigns positive probability to each action | `IsCompletelyMixedStrategy`, `claim_12_5_b` (⇔ MWG `IsTotallyMixed`) |
| Definition 248.1, p. 248 | `σ` is trembling hand perfect if some sequence of completely mixed profiles `σᵏ → σ` has `σᵢ` a best response to `σᵏ₋ᵢ` for every `i` and all `k` | `IsTHPE` (primary; convergence of the probability vectors `mixedVals`), `definition_248_1` (`Iff.rfl`), `isTHPE_iff_tendsto` (convergence in the topology of `MixedProfile A`, via `tendsto_mixedVals_iff`), `isTHPE_iff_seq` (MWG vectors); bridges `isTHPE_iff_isTHP` (MWG Definition 8.F.1, through `proposition_8_F_1` and claim_12_5_c), `isTHP_iff_exists_isTHPE`, `isTHPE_iff_isTTHP` (Tirole's limit of `ε`-perfect equilibria, `isTTHP_iff_isTHP`); tail lemma `isTHPE_of_eventually` |
| p. 248 (claim_12_5_c) | Every trembling hand perfect equilibrium is a Nash equilibrium (continuity of expected payoffs) | `claim_12_5_c` (via MWG `tendsto_mixedPayoff_update`) |
| p. 248 (claim_12_5_d) | Each `σᵢ` must be a best response to some sequence (the same for all players), not to all sequences converging to `σ` | `claim_12_5_d` (our example `thpDGame`: `(T, L)` = `thpDEq` is trembling hand perfect, but `T` is a best response to no term of the completely mixed sequence `thpDSeq` → `(T, L)`); `thpDU₁`, `thpDU₂`, `thpDTremble`, `thpDTremble_pos`, `thpDTremble_le`, `tendsto_thpDTremble`, `thpDVec`, `isMixedProfile_thpDVec`, `thpDSeq`; "the same sequence for all players" is part of `IsTHPE` |
| p. 248 (claim_12_5_e) | Figure 248.1: `(A, A)` and `(C, C)` are Nash equilibria but not trembling hand perfect; `(B, B)` is the only trembling hand perfect equilibrium | `claim_12_5_e` (with `∀ α, IsTHPE fig248Game α ↔ α = fig248Pure 1 1`), `fig248_eq_of_isTHPE`; `fig248Game`, `fig248U₁`, `fig248U₂`, `fig248Pure` |
| p. 248 (claim_12_5_f) | Figure 248.1: `A` and `C` are weakly dominated; Nash equilibrium does not rule them out | `claim_12_5_f` (Definition 62.1 `IsWeaklyDominated` for both players, and `(A, A)`, `(C, C)` mixed Nash equilibria), `fig248_dom_zero`, `fig248_dom_one` (MWG `WeaklyDominates`, by `B`) |
| p. 248 (claim_12_5_g) | A weakly dominated strategy is not a best response to completely mixed strategies; so trembling hand perfection rules out weakly dominated strategies | `claim_12_5_g_not_bestResponse`, `claim_12_5_g` (MWG `MixedWeaklyDominated`), `claim_12_5_g_pmf` (O&R's `IsMixedWeaklyDominated` of Exercise 64.2, via `mixedWeaklyDominated_iff_isMixedWeaklyDominated`), `claim_12_5_g_action` (a weakly dominated action, Definition 62.1, has probability 0) |
| Proposition 248.2, pp. 248-249 | Two-player finite game: THP ⇔ mixed Nash equilibrium in which neither player's strategy is weakly dominated (⇐ via Exercise 64.2 and `σⱼ(ε) = (1-ε)σⱼ* + εσⱼ'`) | `proposition_248_2` (⇒ `claim_12_5_c`, `claim_12_5_g`; ⇐ MWG `isTHP_of_not_weaklyDominated_two`, whose `exists_totallyMixed_bestResponse` is the Exercise 64.2 step), `proposition_248_2_pmf` (O&R's weak domination of mixed strategies) |
| p. 249 (claim_12_5_h) | Figure 249.1: `(B, L, ℓ)` is a Nash equilibrium, no player's strategy is weakly dominated, but it is not trembling hand perfect: `T` beats `B` for small positive `q = σ₂(R)`, `r = σ₃(r)` | `claim_12_5_h` (NE, `¬IsWeaklyDominated` for `B`, `L`, `ℓ`, `¬IsTHPE`, and `U₁(T) > U₁(B)` for `0 < q, r < 1/3`), `fig249_payoff_diff` (`U₁(T) - U₁(B) = q + r - 3qr`), `fig249Game_eq_vanDamme` (Figure 249.1 is MWG's `vanDamme`; results via `exercise_8_F_2_nash`, `exercise_8_F_2_undominated`, `exercise_8_F_2`); `fig249U`, `fig249Game`, `fig249BLl` |
| Proposition 249.1, pp. 249-250 | Every finite strategic game has a trembling hand perfect equilibrium | `proposition_249_1` (bridge MWG `exercise_8_F_3`), `proposition_249_1_book` (the book's proof: `exists_perturbedNash` for uniform trembles, compactness, `claim_12_5_i`) |
| pp. 249-250 (claim_12_5_i) | Proof of 249.1: NE of perturbed games (minimum probabilities `εᵏ → 0`) converge along a subsequence; the limit is trembling hand perfect | `claim_12_5_i` (any limit of perturbed equilibria with `εᵏ → 0` is THP; the witnessing sequence is a tail, `isTHPE_of_eventually`) |

## §12.5.2 Trembling hand perfect equilibrium of extensive games, pp. 250-253, and Notes, p. 254 (TremblingExtensive.lean, TremblingExtensive2.lean, TremblingExtensive3.lean, Mertens.lean)

Modules, in dependency order: `ORSequentialEquilibrium/TremblingExtensive.lean` (49 theorems,
12 definitions; imports `ORSequentialEquilibrium.OneDeviation`, `ORSequentialEquilibrium.TremblingStrategic`),
`ORSequentialEquilibrium/TremblingExtensive2.lean` (69 theorems, 33 definitions; imports
`TremblingExtensive`), `ORSequentialEquilibrium/TremblingExtensive3.lean` (33 theorems,
16 definitions; imports `TremblingExtensive`, `Examples3`), `ORSequentialEquilibrium/Mertens.lean`
(63 theorems, 35 definitions; imports `TremblingExtensive3`, `ORImperfectInformation.EquivalenceExamples`).
Names relative to `OR.SequentialEquilibrium`. Games are project 10's `ImperfectGameForm`; `T` is the
MWG tree `F.toMWG hfin h0 u`; the agent strategic form is MWG's `agentNF T`. Games: Figure 250.1
`fig250Form` (and strategic form `fig250SF`), Figure 248.1 as a simultaneous-move game `fig248sForm`,
the counterexample `pfForm`, Selten's horse `horseForm` (from Examples3), Figure 253.1 `fig253Form`
(strategic form `fig253SF`), its coalesced version `coal253Form`, Mertens' game `mertensForm`
(strategic form `mertensSF`).

| Source | Claim | Lean |
| --- | --- | --- |
| p. 250 (claim_12_5_j) | Figure 250.1 has a unique subgame perfect equilibrium `((B, b), R)` | `claim_12_5_j` (a behavioral profile is MWG `IsSPNE` on the tree iff it is `fig250Pure 1`; via claim 12.2.m, sequential rationality at the three singleton sets, `fig250_cond0/1/2`, and Proposition 251.2 for ⇐) |
| p. 250 (claim_12_5_k) | `((A, a), L)` is a THP of the strategic form: `(A, a)` is a best response when `σ₂(L)` is close to 1, `L` when `σ₁(A, a)` is close to 1 and `σ₁(B, a)` is high relative to `σ₁(B, b)` | `claim_12_5_k` (`IsTHPE fig250SF fig250AaL` with trembles `fig250SFSeq`; exact conditions: `(A, a)` best iff `σ₂(L) ≥ 2/3`, `L` best iff `σ₁(B, b) ≤ 2σ₁(B, a)`); `fig250U₁`, `fig250U₂` |
| pp. 250-251 (claim_12_5_l) | Player 1 does not consider her own mistakes; hence the agent strategic form | verbal |
| pp. 250-251 (claim_12_5_m) | Agent strategic form: one player per information set with the owner's payoffs; mixed profiles of it correspond to behavioral profiles | `claim_12_5_m` (bijection `behavOfAgent` / `agentOfBehav` between mixed profiles of MWG's `agentNF T` and behavioral profiles, agent payoff = owner's `behavPayoff`, no absent-mindedness); `agentOf`, `owner_agentOf`, `exists_agentOf`, `toMWGBeh_behavOfAgent`, `assemble_behavOfAgent`, `behavOfAgent_agentOfBehav`, `agentOfBehav_behavOfAgent`, `isBehavioral_behavOfAgent`, `isMixedStrategy_agentOfBehav`, `isCompletelyMixed_behavOfAgent`, `isTotallyMixed_agentOfBehav`, `tendsto_behavOfAgent`, `tendsto_agentOfBehav`; MWG-level `agentMixedOf`, `agentMoves`, `agentNF_mixedPayoff_update`, `agent_isBestResponse_iff` |
| Definition 251.1, p. 251 | THP of a finite extensive game: a behavioral profile corresponding to a THP of the agent strategic form | `IsTHPExt` (Definition 248.1 `IsTHPE` on `agentNF T`); `definition_251_1` (⇔ MWG `IsEFTHP`, Definition 9.BB.1); `isTHPExt_iff_seq` (completely mixed `βᵏ → β`, each agent best responds, `agentUpdate`, `IsActionDist`) |
| p. 251 (claim_12_5_n) | `((A, a), L)` is not a THP of the extensive game: against completely mixed first agent of 1 and player 2, the second agent's unique best response is `b` | `claim_12_5_n` (unique best response `b`; `¬IsTHPExt (fig250Pure 0)`; unique THP `fig250Pure 1`, `fig250_eq_of_isTHPExt`, `fig250_isTHPExt`) |
| Proposition 251.2, p. 251 | Finite, perfect recall: every THP `β` has `μ` with `(β, μ)` a sequential equilibrium | `proposition_251_2` (with `ChanceFullSupport`; MWG `isSequentialEq_of_isEFTHP` via `definition_251_1`, `definition_225_1`); `proposition_251_2_printed_false` (without full support of chance) |
| p. 251 (claim_12_5_o) | In a game with simultaneous moves every Nash equilibrium is the profile of a sequential equilibrium; so the converse of 251.2 fails | `claim_12_5_o` (perfect recall, full support, every information set and chance history reached with positive probability under `β`); MWG version `isSequentialEq_of_isNashB_of_reached` (`trembleUniform`, `uniformMoves`); the converse fails by `claim_12_5_p` |
| p. 251 (claim_12_5_p) | Figure 248.1 as a simultaneous-move game: `(A, A)`, `(C, C)` are SE profiles but not THP | `claim_12_5_p` (also: the unique THP is `(B, B)`, `fig248s_eq_of_isTHPExt`); `fig248sForm`, `fig248s_isBehavNE`, `fig248s_hasPerfectRecall` |
| p. 252 (claim_12_5_q) | Kreps-Wilson: for almost every game almost every SE profile is a THP | Partly formalised, general statement OPEN. Stated as `KrepsWilsonGenericity` (finite game form, perfect recall, chance with full support: for Lebesgue-a.e. payoff vector `w ∈ ℝ^{N×Z}` (`payOfVec`) the non-THP SE profiles are nowhere dense among the SE profiles, `AlmostEverySeqIsTHP`, `seqEqProfiles`, `nonTHPSeqProfiles`); OPEN: its proof needs semialgebraic dimension theory (generic finiteness of equilibrium outcomes, Kreps and Wilson 1982b, Theorems 1 and 3), not formalised. Proved: the qualifier "almost every game" is needed, `claim_12_5_q_not_every_game` (Figure 248.1: the non-THP SE profiles contain a nonempty relatively open set, `not_almostEverySeqIsTHP_of_open`); a generic perturbation restores it, `claim_12_5_q_perturbed` (bonus `ε > 0` for `B`, `fig248sPayε`, `fig248sε_dominant`: the only SE profile is `(B, B)`, it is THP, `fig248sε_eq_of_isBehavNE`, `almostEverySeqIsTHP_of_forall`); `claim_12_5_q` (on the line `ε ↦ fig248sPayε ε` the conclusion fails at `ε = 0` and holds for every `ε > 0`); tool `isBehavNE_of_isSeqEquilibrium` |
| Example 252.1, p. 252 | Selten's horse: type-1 NE are not THP; type-2 NE are THP via `σ₁(D) = ε`, `σ₂(d) = 2ε/(1 - ε)`, `σ₃(R)` | `example_252_1_type1`, `example_252_1_type2`, `example_252_1_trembles` (`horseTrem`, `0 < ε ≤ 1/4`), `example_252_1_range` (`2ε/(1 - ε) < 1 ⇔ ε < 1/3`) |
| p. 252 (claim_12_5_r) | Figure 253.1: `((L, r), R)` is a THP of the extensive game (player 1's second agent trembles more than player 2) | `claim_12_5_r` (`fig253LrR`, trembles `fig253Trem`: `σ₂(L) = ε`, `σ₁(R)(ℓ) = 2ε`) |
| p. 252 (claim_12_5_s) | `((L, r), R)` is not a THP of the strategic form (`(L, r)` weakly dominated by `(R, r)`): extensive THP ⊄ strategic THP; an extensive THP may use a weakly dominated strategy | `claim_12_5_s` (`IsWeaklyDominated fig253SF 0 (L, r)` and `¬IsTHPE`); `fig253U`, `fig253SF` |
| Exercise 252.2, p. 252 | THP of extensive games is not invariant to coalescing of moves (Figure 253.1) | `exercise_252_2` (`coal253_isCoalescing`: project 10's `IsCoalescing` with `I = {∅}`, `a = R`; `((L, r), R)` THP of Figure 253.1, but `(L, R)` not THP of the coalesced game, whose unique THP is `(Rr, R)`, `coal253_eq_of_isTHPExt`) |
| Exercise 253.1 (a), p. 253 | Mertens' game: the THP of the extensive game are disjoint from the behavioral profiles of the THP of its strategic form | `exercise_253_1_a` (extensive THP: choosers `Good`, at least one player names the other with probability one, `mertens_good_of_isTHPExt`, `mertens_names_of_isTHPExt`; existence; the unique strategic THP is `((S, G), (S, G))`, `mertens_isTHPE_iff`; disjointness; `(O, G)` weakly dominated, `mertens_dom_zero`, `mertens_dom_one`); `mertens_strategicForm` (the table is the strategic form); `mertens_SO_isTHPExt` (player 1 names Self, player 2 Other: a THP) |
| Exercise 253.1 (b), p. 253 | Interpret the equilibria | verbal |
| Corollary 253.2, p. 253 | Every finite extensive game with perfect recall has a THP and hence an SE | `corollary_253_2_thp` (THP, no hypothesis, MWG `exists_isEFTHP`), `corollary_253_2` (THP and SE, with `ChanceFullSupport`); `corollary_253_2_printed_false` (finite, perfect recall, chance move of probability 0: THP exists, no SE; also refutes claim_12_2_k as printed) |
| p. 253 (closing sentence) | Corollary 253.2 follows from Propositions 249.1 and 251.2 | the proof of `corollary_253_2` |
| p. 254 (claim_12_notes_a) | Attributions (Selten; Kreps-Wilson; Kreps-Ramey; Battigalli; Kohlberg-Mertens; Hendon-Jacobsen-Sloth; Kohlberg-Reny; Cave, Kohlberg, van Damme; Mertens) | verbal |
| p. 254 (claim_12_notes_b) | Battigalli's characterisation of consistency; Kohlberg-Reny's relative-probability SE; Myerson's proper equilibrium; surveys | verbal (no statement given) |
