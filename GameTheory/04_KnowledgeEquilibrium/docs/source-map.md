# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 5,
"Knowledge and Equilibrium", pp. 67-87 (chapter body pp. 67-84, Notes pp. 84-85, p. 86 blank,
p. 87 the Part II opener; the chapter has no footnotes). Printed pages; Lean names relative to
`OR.KnowledgeEquilibrium`; names from project 01 (`OR.StrategicGames`), project 02
(`OR.MixedCorrelatedEvolutionary`) and project 03 (`OR.Rationalizability`) are marked as such
where they appear. CK abbreviates common knowledge. Covered: information functions (possibly
non-partitional, on any set of states) and knowledge functions, properties K1-K6 and the passage
between the two primitives (Exercise 71.1, false as printed for infinite `Ω`), the value of
information in a decision problem (Exercise 71.2) and the puzzle of the hats for every number of
individuals and white hats (§5.1); mutual knowledge, common knowledge in both of the book's
forms (Definitions 73.1 and 73.2), their equivalence for partitional information on any set of
states (Proposition 74.2) and the all-words notion of project 02 (§5.2); the agreement theorem
(Proposition 75.1, for any set of individuals) with Exercises 76.1 and 76.2 and the forwarded
claim 2.6 (g) of project 01 (§5.3); the epistemic model of §5.4 with Propositions 77.1, 78.1 and
80.1 (also for any number of players), beliefs derived from a common prior, Exercise 81.1
(correlated equilibrium), the three-player example of Figure 79.1 with its exact mixed-equilibrium
thresholds, the agreement of beliefs about a third player and the Aumann–Brandenburger theorem
(false as printed in the model of §5.4, proved when players know their own actions); and the
electronic mail game as a Bayesian game with countably many states (§5.5): the component games,
no and full communication, the knowledge iterates (no state has `G_b` as CK), the prior and
posteriors, and Proposition 83.1 with the existence of the all-`A` equilibrium that the book
does not check. Every numbered item (4 definitions, 2 lemmas, 6 propositions, 2 examples,
7 exercises) and every exercise part (10 units; Exercises 76.1 and 76.2 have two unlettered parts,
[1] and [2]) is formalised. Unnumbered claims are named `claim_<chapter>_<section>_<letter>` in
order of appearance (76 claims, 27 verbal). Items marked **listed (verbal)** have no mathematical
content. Nothing is OPEN. Departures from the printed text are in [corrections](corrections.md).

## Chapter opener and §5.1.1-§5.1.2 The information and knowledge functions (pp. 67-71)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 5.0 (a), p. 67 | Aims of the chapter: a model of knowledge, common knowledge, agreeing to disagree, knowledge behind NE and rationalizability | listed (verbal) |
| Claim 5.1 (a), p. 67 | Two interpretations of a state | listed (verbal) |
| Claim 5.1 (b), pp. 67-68 | Interpretation of `P(ω)`: the states the decision-maker considers possible | listed (verbal) |
| Definition 68.1, p. 68 | Information function: `P(ω)` nonempty for every `ω` | `IsInfoFn`, `definition_68_1` |
| Claim 5.1 (c), p. 68 | Conditions P1 (`ω ∈ P(ω)`) and P2 (`ω' ∈ P(ω) → P(ω') = P(ω)`) | `InfoP1`, `InfoP2`, `claim_5_1_c`, `InfoP1.isInfoFn` |
| Claim 5.1 (d), p. 68 | Interpretation of P1 | listed (verbal) |
| Claim 5.1 (e), p. 68 | Rationale for P2 (inference from (in)consistency of states) | listed (verbal) |
| Definition 68.2, p. 68 | Partitional: `P(ω)` is the member of a partition containing `ω` | `IsPartitional`, `definition_68_2`, `isPartitional_iff_exists_setoid` |
| Lemma 68.3, p. 68 | An information function is partitional iff P1 and P2 | `lemma_68_3`, `isPartitional_iff` (any `P`), `IsPartitional.p1`, `IsPartitional.p2`, `IsPartitional.of_p1_p2`, `IsPartitional.mem_self`, `IsPartitional.eq_of_mem`, `IsPartitional.eq_iff_mem`, `IsPartitional.mem_comm`, `IsPartitional.eq_or_disjoint`, `IsPartitional.isInfoFn` |
| Claim 5.1 (f), p. 68 | A P1+P2 information function may be specified by its partition (bijection with partitions) | `claim_5_1_f`, `partitionalEquivSetoid`, `setoidOfInfo`, `infoOfSetoid`, `isPartitional_infoOfSetoid`, `isPartitionOf_range` (bridge to project 01 `IsPartitionOf`, `claim_1_7_i`, Mathlib `Setoid.IsPartition`) |
| Example 68.4, pp. 68-69 | `Ω = [0,1)`, first four decimal digits observed: partitional | `fourDigitInfo`, `example_68_4`, `example_68_4_cell`; kernel lemma `infoOfSignal`, `isPartitional_infoOfSignal` |
| Exercise 69.1, p. 69 | Not necessarily partitional ("No") | `agreeFirst`, `exercise_69_1_i` (never partitional when `ω₂ ∈ P(ω₁)`), `exercise_69_1_ii` (a non-partitional instance), `exercise_69_1_iii` (a partitional instance) |
| Exercise 69.2, p. 69 | `P(n) = {n−1, n, n+1}` on `ℤ`: information function, P1, not P2, not partitional | `nearbyInfo`, `exercise_69_2` |
| Claim 5.1 (g), p. 69 | Event; knowing `E` at `ω` iff `P(ω) ⊆ E`; knowledge function (69.3) | `knowledgeFn`, `mem_knowledgeFn`, `claim_5_1_g`; bridges `knowsEvent_eq_knowledgeFn` (project 02), `bayesianGame_knows_iff` (project 01 `BayesianGame.Knows`) |
| Claim 5.1 (h), p. 69 | K1, K2, K3 hold for the knowledge function of any `P` | `KnowledgeK1`, `KnowledgeK2`, `KnowledgeK3`, `claim_5_1_h`, `claim_5_1_h_iInter` (arbitrary intersections), `knowledgeFn_univ`, `knowledgeFn_mono`, `knowledgeFn_inter`, `knowledgeFn_iInter`, `knowledgeFn_sInter`, `knowledgeFn_empty`, `knowledgeFn_empty_of_isInfoFn` |
| Claim 5.1 (i), p. 69 | Interpretations of K1-K3 | listed (verbal) |
| Claim 5.1 (j), p. 70 | P1 implies K4 (and conversely) | `KnowledgeK4`, `claim_5_1_j`, `knowledgeFn_subset` |
| Claim 5.1 (k), p. 70 | Partitional: `K(E)` = union of partition members inside `E` (∅ if none) | `claim_5_1_k` |
| Claim 5.1 (l), p. 70 | Partitional implies K5, via "a union of members `F` has `K(F) = F`" | `KnowledgeK5`, `claim_5_1_l`, `claim_5_1_l_union`, `knowledgeK5_of_p2` (P2 alone suffices) |
| Claim 5.1 (m), p. 70 | Partitional implies K6 | `KnowledgeK6`, `claim_5_1_m`, `knowledgeK6_of_p2` (P2 alone suffices) |
| Claim 5.1 (n), p. 70 | Given K4, K5 and K6 hold with equality | `claim_5_1_n`, `knowledgeFn_knowledgeFn`, `knowledgeFn_compl_knowledgeFn` |
| Claim 5.1 (o), p. 70 | Names and interpretations of K4 (knowledge), K5 (transparency), K6 (wisdom) | listed (verbal) |
| Claim 5.1 (p), p. 70 | Knowledge function as primitive; (70.1) `P(ω) = ⋂{E : ω ∈ K(E)}`, empty intersection = Ω | `infoOfKnowledge`, `mem_infoOfKnowledge`, `claim_5_1_p`, `claim_5_1_p_empty` (`ω ∈ K(∅)` gives `P(ω) = ∅`) |
| Exercise 71.1 (a), p. 71 | `P' = P` | `exercise_71_1_a` (any `P`, any `Ω`) |
| Exercise 71.1 (b), p. 71 | K1-K3 imply `K' = K` | `exercise_71_1_b` (finite `Ω`), `exercise_71_1_b_of_sInter` (any `Ω`, `K` commuting with arbitrary intersections), `exercise_71_1_b_printed_false` (`Ω = ℕ`, `cofiniteKnowledge`), `exercise_71_1_b_isInfoFn_iff` (P of (70.1) is an information function iff `K(∅) = ∅`, finite `Ω`); tools `knowledgeFn_infoOfKnowledge`, `knowledge_mem_sInter_finset`, `knowledge_mem_infoOfKnowledge` |
| Exercise 71.2, p. 71 | Decision problem: acts measurable w.r.t. `P`, expected utility; if `P'` is coarser than `P` the best `P'`-act is no better than the best `P`-act | `IsAct`, `actValue`, `IsCoarserInfo`, `IsBestAct`, `isAct_of_coarser`, `exercise_71_2`, `exists_isBestAct`, `isCoarserInfo_univ`, `exercise_71_2_strict` |
| Claim 5.1 (q), p. 71 | For partitional `P`, `P'`: `P(ω) ⊆ P'(ω)` for all `ω` iff each cell of `P'` is a union of cells of `P` | `claim_5_1_q` |
| Claim 5.1 (r), p. 71 | Contrast with Exr 28.2: in a game more information can hurt (verbal) | listed (verbal); `claim_5_1_r` (= project 01 `exercise_28_2`, player 2 strictly better off uninformed) |

## §5.1.3 An illustrative example: the puzzle of the hats (pp. 71-72)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 5.1 (s), p. 71 | The puzzle of the hats (statement, Littlewood) | listed (verbal) |
| Claim 5.1 (t), p. 72 | `Ω = {c ∈ {B,W}ⁿ : #W(c) ≥ 1}` has `2ⁿ − 1` states | `numWhite`, `claim_5_1_t` |
| Claim 5.1 (u), p. 72 | `Pᵢ¹(c) = {(c₋ᵢ,W),(c₋ᵢ,B)}` if another hat is white, `{c}` if all others black; at most two states; partitional | `hatInfo`, `hatInfo_eq`, `claim_5_1_u`, `hatInfo_p2`, `hatInfo_isPartitional` |
| Claim 5.1 (v), p. 72 | `Eᵢ = {c : Pᵢ(c) ⊆ {cᵢ = B} or Pᵢ(c) ⊆ {cᵢ = W}}` | `hatKnows`, `claim_5_1_v` |
| Claim 5.1 (w), p. 72 | Stage 1: `Pⱼ¹(c) ⊆ Eⱼ` for some `j` iff exactly one white hat, and then exactly the white-hatted individual knows | `claim_5_1_w`, `hatInfo_subset_hatKnows_iff` |
| Claim 5.1 (x), p. 72 | Stage 2: `Pᵢ²(c) = Pᵢ¹(c) \ F¹`; `Pᵢ²(c) = {c}` if `cᵢ = W` and exactly one other white, else `= Pᵢ¹(c)`; with two whites exactly those two know; `F² = {#W = 2}`; `Pᵢ³(c) = Pᵢ²(c) \ F²` | `hatRaised`, `hatProcess`, `claim_5_1_x`, `hatRaised_hatInfo`, `hatInfo_succ` |
| Claim 5.1 (y), p. 72 | With `k` white hats nobody raises a hand until the count `k`, when exactly the `k` white-hatted individuals do | `claim_5_1_y`, `claim_5_1_y_first`, `hatKnows_hatInfo_iff`, `hatProcess_eq`, `exists_numWhite_eq` |

## §5.2 Common knowledge (pp. 73-75)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 5.2 (a), p. 73 | Mutual knowledge: every individual knows `E` at `ω`, i.e. `ω ∈ ⋂ᵢ Kᵢ(E)` | `IsMutualKnowledge`, `claim_5_2_a` |
| Claim 5.2 (b), p. 73 | Informal common knowledge for any number of individuals ("each knows that all others know ... and so on"); formal n-individual all-words version, = project 02 `IsCommonKnowledgeAt` with `Set` cells | listed (verbal); `knowsIter`, `IsCommonKnowledgeWords`, `claim_5_2_b`, `isCommonKnowledgeAt_iff_words`, `iteratedKnows_eq_knowsIter` |
| Definition 73.1, p. 73 | `E` CK between 1 and 2 at `ω` iff `ω` is in every set of `K₁(E), K₂(E), K₁(K₂(E)), K₂(K₁(E)), …` | `altKnows`, `IsCommonKnowledgeAlt`, `definition_73_1`, `altKnows_zero`, `altKnows_succ`, `IsCommonKnowledgeAlt.symm` |
| Definition 73.2, p. 73 | `F` self-evident iff `Pᵢ(ω) ⊆ F` for all `ω ∈ F`, `i = 1, 2`; `E` CK at `ω` iff some self-evident `F` has `ω ∈ F ⊆ E` (any set of individuals) | `IsSelfEvident`, `IsCommonKnowledge`, `definition_73_2`, `isSelfEvident_two_iff`, `isSelfEvident_iff_subset` |
| Claim 5.2 (c), p. 73 | `F` self-evident iff whenever it occurs it is mutual knowledge (`F ⊆ K₁(F) ∩ K₂(F)`); CK iff a self-evident event containing `ω` implies `E` | `claim_5_2_c`, `claim_5_2_c_two` |
| Example 73.3, pp. 73-74 | `Fin 6` partitions; `E = {ω₁,…,ω₄}` contains no (nonempty) self-evident event, CK nowhere in both senses; the six printed iterates; `F = {ω₁,…,ω₅}` self-evident, `K₁(F) = K₂(F) = F`, CK at every state of `F` in both senses | `example733P₁`, `example733P₂`, `example_73_3_partitional`, `example_73_3_iterates`, `example_73_3_not_commonKnowledge`, `example_73_3_no_selfEvident`, `example_73_3_printed_false`, `example_73_3_selfEvident` |
| Lemma 74.1, p. 74 | Partitional `P₁, P₂`: (a) `Kᵢ(E) = E` ⟺ (b) `E` self-evident ⟺ (c) `E` a union of cells of each partition (proved for any set of individuals) | `lemma_74_1`, `isSelfEvident_of_knowledgeFn_eq` ((a)⇒(b), any `P`), `IsSelfEvident.eq_sUnion` ((b)⇒(c), P1 only), `IsSelfEvident.knowledgeFn_eq` |
| Proposition 74.2, pp. 74-75 | `Ω` finite, `P₁, P₂` partitional: Def 73.1 ⟺ Def 73.2 | `proposition_74_2` (printed, `[Finite Ω]`), `proposition_74_2_general` (any `Ω`), `IsCommonKnowledge.alt` (73.2 ⇒ 73.1, any `P`), `altKnows_info_subset`, `altKnows_eq_apply`, `isCommonKnowledgeAlt_iff_words` |
| Proposition 74.2 remark, p. 74 | Without P1, Def 73.1 does not imply Def 73.2 (`Ω = {0,1}`, `P₁ = P₂ ≡ {1}`, `E = {1}`, `ω = 0`) | `proposition_74_2_not_p1` |
| Claim 5.2 (d), p. 74 | (proof of Prop 74.2) under P1 the chain `E ⊇ Kᵢ(E) ⊇ Kⱼ(Kᵢ(E)) ⊇ …` is decreasing | `claim_5_2_d` |
| Definition 73.1 vs project 02, p. 73 | All words vs alternating words: equal for partitional `P` (any `Ω`); all-words ⟺ Def 73.2 under P1 alone; Def 73.1 strictly weaker without partitionality (`Fin 3` gap example) | `isCommonKnowledgeWords_iff`, `IsCommonKnowledge.words`, `IsCommonKnowledgeWords.isCommonKnowledge`, `isCommonKnowledgeAlt_of_words`, `altKnows_eq_knowsIter`, `isCommonKnowledgeAt_iff`, `isCommonKnowledgeAt_iff_alt`, `ckGapInfo`, `isCommonKnowledgeAlt_gap` |

## §5.3 Can people agree to disagree? (pp. 75-76)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 5.3 (a), p. 75 | Can two individuals with the same prior have it be common knowledge that they assign different probabilities `η₁ ≠ η₂` to an event? The answer could seem positive when they have different information | listed (verbal); answered by `proposition_75_1` (fixed values) and `exercise_76_1_a` (non-fixed values) |
| Claim 5.3 (b), p. 75 | In a Bayesian game with identical priors it cannot be common knowledge that the players assign different posterior probabilities to the same event (correct for fixed values `η₁ ≠ η₂`; false literally) | `claim_5_3_b`, `pmfProb_posterior_eq`, `claim_5_3_b_instance`; printed literal reading: `claim_5_3_b_printed_false` (`ex761Game`, `ex761Signal_pos`, `ex761Game_posterior`) |
| Claim 2.6 (g), pp. 28-29 (carried from project 01, which forwards it to §5.3) | (i) With a common prior it cannot be CK after the signals that 1's posterior of an event is `α` and 2's is `β ≠ α`; (ii) it is possible that 1 believes `α`, 2 believes `β ≠ α` and one is unsure of the other's belief | (i) `claim_2_6_g_carried_i` (from `claim_5_3_b`); (ii) `claim_2_6_g_carried_ii` (`ex761Game`, state `3`) |
| Claim 5.3 (c), p. 75 | To model common knowledge of differences in beliefs one must assume different priors | listed (verbal); the "must" is `claim_5_3_b`; instance with different priors: `claim_5_3_c` (`diffPriorGame`, `constSignal_pos`) |
| Claim 5.3 (d), p. 75 | `ρ(E | Pᵢ(ω))` is the probability `i` assigns to `E` in `ω`; the event "i assigns probability `ηᵢ` to `E`" is `{ω : ρ(E | Pᵢ(ω)) = ηᵢ}` | `priorCondProb`, `assignsProb`, `claim_5_3_d`; bridges `priorCondProb_coe`, `priorCondProb_eq_condProbFin`, `sum_indicator_eq_finset_sum`, `isPartitionalInfo_filter` |
| Proposition 75.1, pp. 75-76 | `Ω` finite, common prior, partitional `P₁`, `P₂`; if it is CK at `ω*` that 1 assigns `η₁` and 2 assigns `η₂` to `E`, then `η₁ = η₂` | `proposition_75_1` (Def 73.1), `proposition_75_1_selfEvident` (Def 73.2), `agreement` (any set of individuals, Def 73.2; via project 02 `claim_3_3_g_agreement`), non-vacuity `proposition_75_1_instance` |
| Claim 5.3 (e), p. 76 (proof of Prop 75.1) | For disjoint `C`, `D` with `ρ(E|C) = ρ(E|D) = η`, `ρ(E|C ∪ D) = η`; by induction for finite disjoint unions (book: "nonempty"; needs positive probability, or no hypothesis with `x/0 = 0`) | `claim_5_3_e`, `claim_5_3_e_finset`, `sum_inter_indicator_eq_mul` |
| Exercise 76.1 [1], p. 76 | With partitional information and a common prior it can be CK that the individuals assign different probabilities to some event | `exercise_76_1_a` (`Fin 4`, uniform prior, partitions `{{0,1},{2,3}}`, `{{0,1,2},{3}}`, `E = {0,3}`; Defs 73.2 and 73.1); `ex761Signal`, `ex761Info`, `ex761Prior`, `ex761Event`, `ex761Info_partitional`, `ex761_post₁`, `ex761_post₂`, `ex761_post_univ` |
| Exercise 76.1 [2], p. 76 | It cannot be CK that the probability assigned by 1 exceeds that assigned by 2 | `exercise_76_1_b` (Def 73.2), `exercise_76_1_b_alt` (Def 73.1), via `not_commonKnowledge_condExp_lt` |
| Exercise 76.2 [1], p. 76 | It cannot be CK that 1 believes the expectation of a lottery exceeds `η` while 2 believes it is less than `η` | `exercise_76_2_a` (Def 73.2), `exercise_76_2_a_alt` (Def 73.1); `priorCondExp`, `priorCondExp_eq_sum`, `priorCondProb_eq_condExp`, `priorCondProb_tower` (from project 02 `condProbFin_tower`), `priorCondExp_tower`, `not_commonKnowledge_condExp_lt` |
| Exercise 76.2 [2], p. 76 | The result depends on partitional information (example) | `exercise_76_2_b` (`Fin 4`, P1 holds, P2 fails; `ex762Info₁`, `ex762Info₂`, `ex762Lottery`), `exercise_76_2_b_two` (two states, P1 fails) |

## §5.4 Knowledge and solution concepts (pp. 76-81)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 5.4 (a), p. 76 | Aim of the section: examine formally the knowledge assumptions behind Nash equilibrium and rationalizability | listed (verbal) |
| Claim 5.4 (b), pp. 76-77 | The model: each state `ω` specifies for each player `Pᵢ(ω)` (`Pᵢ` partitional), the action `aᵢ(ω) ∈ Aᵢ` and the belief `μᵢ(ω)`, a probability measure on `A₋ᵢ` (correlation allowed) | `EpistemicModel` (fields `info`, `partitional`, `act`, `belief`), `EpistemicModel.profile`, `EpistemicModel.profile_apply`; conditions `EpistemicModel.KnowsOthersActions`, `EpistemicModel.IsConsistent`, `EpistemicModel.IsRational`, `EpistemicModel.KnowsOwnAction`, `EpistemicModel.KnowsBelief`, `EpistemicModel.KnowsRational`; constructions `diracModel`, `EpistemicModel.ofPrior` |
| Claim 5.4 (c), p. 77 | States may be self-referential | listed (verbal); `Ω` is an abstract type, so no issue arises |
| Claim 5.4 (d), p. 77 | Implicit assumption: it is common knowledge that the game is `G`; weaker assumptions need states that specify the game | listed (verbal); the game `N` is fixed outside the model |
| Claim 5.4 (e), p. 77 | Knowing the other players' actions is a very strong assumption | listed (verbal) |
| Proposition 77.1, p. 77 | If in `ω` every player knows the others' actions, has a belief consistent with his knowledge and is rational, then `(aᵢ(ω))` is a Nash equilibrium | `proposition_77_1` (payoff form, any players), `EpistemicModel.belief_eq_pure` (the proof's step); preference form `proposition_77_1_pref` with `EpistemicModel.IsRationalPref`, agreement of the two forms `isRationalPref_ofPayoff_iff`; converse in the one-state model `diracModel_conditions_iff`; non-vacuity `proposition_77_1_instance` (`soloGame`, `soloNash`, `soloGame_nash`) |
| Proposition 78.1, p. 78 | Two players: if in `ω` each player knows the other's belief, has a belief consistent with his knowledge and knows the other is rational, then `(α₁, α₂) = (μ₂(ω), μ₁(ω))` is a mixed strategy Nash equilibrium | `proposition_78_1` (finite action sets; project 02 `IsMixedNE` via `lemma_33_2_pure`), `EpistemicModel.beliefMixedProfile`, `beliefMixedProfile_rev`, `beliefMarginal` (through project 03 `pmfToVec`), bridge `expectedPayoff_eq_beliefValue`, `sum_pmfToVec_map_mul`; non-vacuity `proposition_78_1_instance` (one state, pure) and `proposition_78_1_instance_pennies` (four-state Matching Pennies model at `(H, H)`: no player knows the other's action, the conclusion is the mixed equilibrium `(½, ½)`; `penniesGame`, `penniesAct`, `penniesInfo`, `penniesInfo_cell_pos`, `penniesModel`, `penniesModel_act`, `penniesModel_info`, `penniesModel_derived`, `penniesModel_knowsOwnAction`, `penniesModel_belief`, `penniesModel_belief_const`, `penniesModel_isRational`, `penniesModel_beliefMixedProfile`) |
| Claim 5.4 (f), p. 78 | Neither Proposition 77.1 nor 78.1 requires beliefs derived from a common prior; (b) only requires consistency with knowledge | listed (verbal); the statements `proposition_77_1`, `proposition_78_1` carry no prior |
| Claim 5.4 (g), p. 78 | Common knowledge of the game can be weakened: own action set and preferences suffice for 77.1, mutual knowledge of the game for 78.1 | listed (verbal) |
| Claim 5.4 (h), pp. 78-79 (Fig 79.1) | The three-player game (player 3's payoff always 0), states `α,…,ξ`, prior `(32,16,8,4,2,1)/63`, action and information functions of the table, beliefs derived from the common prior | `claim_5_4_h`; data `fig79Table`, `fig79Game`, `fig79Prior`, `fig79Act`, `fig79Info`, `fig79Model` (via `EpistemicModel.ofPrior`); `fig79_payoff_zero`, `fig79_payoff_one`, `fig79_payoff_two`, `fig79Info_partitional`, `fig79Prior_nonneg`, `fig79Prior_sum`, `fig79_cell_pos`, `fig79Model_derived` |
| Claim 5.4 (i), p. 78 | Beliefs defined from a common prior satisfy condition (b) (consistency with knowledge) | `claim_5_4_i` (no positivity needed), `EpistemicModel.IsBeliefFromPrior`, `EpistemicModel.IsDerivedFromPrior`, `EpistemicModel.IsBeliefFromPrior.cell_pos`; instances `condPMF`, `EpistemicModel.ofPrior`, `EpistemicModel.ofPrior_isDerivedFromPrior` |
| Claim 5.4 (i), p. 78 (instance) | At `δ` condition (b) holds since each player's belief is defined from the common prior | `claim_5_4_i_fig79` (every state; via `claim_5_4_i` of SolutionConcepts) |
| Claim 5.4 (j), pp. 78-79 | At `δ` player 1 knows 2's information is `{γ,δ}` or `{ε,ξ}`; in both 2 believes `(D,A)` w.p. 2/3, `(D,B)` w.p. 1/3; `L` optimal; so 1 knows 2 is rational | `claim_5_4_j`; `fig79_belief_one`, `fig79_value_one`, `fig79_isRational` |
| Claim 5.4 (k), p. 79 | At `δ` player 2 knows 1's information is `{β,γ}` or `{δ,ε}`; in both 1 believes `(L,B)` w.p. 2/3, `(L,A)` w.p. 1/3; `D` optimal; so 2 knows 1 is rational | `claim_5_4_k`; `fig79_belief_zero`, `fig79_value_zero` |
| Claim 5.4 (l), p. 79 | Player 3 knows 1's information `{δ,ε}` and 2's `{γ,δ}`, hence knows 1 and 2 are rational | `claim_5_4_l` |
| Claim 5.4 (m), p. 79 | In `γ, δ, ε` player 3 believes `(D,L)` (also in `β`, `ξ`); at `δ` 1 and 2 know her belief and her rationality (payoffs always 0); so the three conditions of Prop 78.1 hold at `δ` | `claim_5_4_m`, `claim_5_4_m_conditions` (n-player (a)-(c) at `δ`); `fig79_belief_two`, `fig79_belief_two_eq_pure`, `fig79_knowsBelief`, `fig79_rational_two`, `fig79Opp0`, `fig79Opp1`, `fig79Opp2`, `fig79Opp0_eta`, `fig79Opp1_eta`, `fig79Opp2_eta`, `fig79_others_zero_eq_iff`, `fig79_others_one_eq_iff`, `fig79_others_two_eq_iff`, `fig79Opp2_eq_iff` |
| Claim 5.4 (n), pp. 79-80 | At `δ` the beliefs do not define a NE: beliefs about 3 differ (1: `A` w.p. 1/3; 2: w.p. 2/3), and neither, with `D` and `L`, is a mixed NE | `claim_5_4_n`; thresholds `claim_5_4_n_thresholds` (`D` BR iff `q ≤ 3/5`, `L` BR iff `q ≥ 2/5`, 3 indifferent), `fig79_isMixedNE_iff` (NE iff `2/5 ≤ q ≤ 3/5`), `fig79_isMixedNE_half`, `claim_5_4_n_actions` (beliefs about 1 and 2 are `D`, `L`), `fig79_marginal_zero`, `fig79_marginal_one`, `fig79Mixed`, `fig79_expectedPayoff`, `fig79_value_dev_zero`, `fig79_value_dev_one`, `fig79_value_dev_two`, `fig79_update_degenerate`, `fig79_mixed_sum` |
| Claim 5.4 (o), p. 80 | What makes it work: at `δ` player 1 does not know that 2 knows her belief (state `ε`, `P₂(ε) = {ε,ξ}`, `μ₁(ξ)` = `B` for sure vs `μ₁(ε)` = `B` w.p. 2/3) | `claim_5_4_o` (`δ ∉ K₁(K₂({ω : μ₁(ω) = μ₁(δ)}))`, with the witnesses), `fig79_belief_zero_xi`, `fig79_belief_zero_xi_ne` |
| Claim 5.4 (p), p. 80 | Aumann–Brandenburger (1995): with a common prior, if in some state rationality is mutual knowledge and the beliefs are common knowledge, the beliefs form a mixed NE (any number of players) | `claim_5_4_p` (corrected: players know their own actions; NE part needs every player to have an opponent; finite game and states), `claim_5_4_p_instance` (non-vacuity, one state, `unitPriorModel soloNash`), `claim_5_4_p_instance_three` (non-degenerate: three players, eight states, uniform prior, each player knows only his own action, beliefs `½`-`½`, conclusion the fully mixed equilibrium; `matchNextPlayer`, `matchNextGame`, `matchNextAct`, `matchNextInfo`, `matchNextInfo_cell_pos`, `matchNextModel`, `matchNextModel_act`, `matchNextModel_info`, `matchNextModel_derived`, `matchNextModel_belief_zero`, `matchNextModel_belief_one`, `matchNextModel_belief_two`, `matchNextModel_belief_const`, `matchNextModel_isRational`); false as printed in the model of §5.4: `claim_5_4_p_printed_false` (`abGame`, `abAct`, `abModel`, `abModel_derived`, `abModel_isRational`, `abModel_belief_const`, `abModel_marginal`, `abMixed`, `abMixed_update_two`, `abMixed_not_isMixedNE`, `halfMixed`, `expectedPayoff_three_bool`); tools `condPMF_toOuterMeasure_toReal`, `EpistemicModel.IsBeliefFromPrior.toOuterMeasure_toReal`, `weight_inter_eq_mul_of_const`, `ab_independence_step`, `ab_independence` (A–B independence lemma), `ab_belief_eq_prod`, `expectedPayoff_update_degenerate_eq_sum` (n-player bridge project 02 `expectedPayoff` ↔ project 03 `beliefValue`) |
| Claim 5.4 (q), p. 80 | With a common prior, if the beliefs of 1 and 2 about 3's action are common knowledge, they coincide (argument of Prop 75.1) | `claim_5_4_q` (any players, per action; via `agreement`), `claim_5_4_q_marginal` (whole marginal), `claim_5_4_q_instance` (`unitPriorModel`), `fig79_not_commonKnowledge`; tools `pmf_ext_toReal`, `condPMF_map_toReal`, `EpistemicModel.IsBeliefFromPrior.eq_condPMF_map`, `beliefMarginal_toReal_of_prior`, `belief_eq_of_priorCondProb_eq` |
| Proposition 80.1, p. 80 | Two players: if `F ∋ ω` is self-evident and in every state of `F` beliefs are consistent with knowledge and players are rational, then each `aᵢ(ω)` is rationalizable | `proposition_80_1` (as printed, `Fin 2`), `proposition_80_1_commonKnowledge` (with Definition 73.2, any players; `EpistemicModel.rationalEvent`), `isConsistent_two_iff`, `fin2_ne_rev`, `fin2_eq_rev_of_ne`; non-vacuity `proposition_80_1_instance` (one state) and `proposition_80_1_instance_pennies` (Matching Pennies model, `F = Ω`; both actions of each player covered) |
| Claim 5.4 (r), p. 80 | Proposition 80.1 formalises Chapter 4's argument that rationalizability rests only on common knowledge of rationality | listed (verbal) |
| Claim 5.4 (s), p. 80 | Proposition 80.1 does not depend essentially on there being two players | `claim_5_4_s` (any set of players, correlated beliefs, project 03 `IsRationalizable`) |
| Claim 5.4 (t), pp. 80-81 | The three results concern knowledge in one state; Exercise 81.1 assumes rationality is common knowledge in every state | listed (verbal); "true in every state ⇒ common knowledge in every state" is `claim_5_4_u` (CommonKnowledge.lean) |
| Claim 5.4 (u), p. 81 | Any fact true in all states is CK in every state | `claim_5_4_u`, `claim_5_4_u_alt`, `claim_5_4_u_or2` (= project 02 `isCommonKnowledgeAt_univ` via the bridge) |
| Exercise 81.1, p. 81 | Rationality in every state, beliefs derived from a common prior `ρ` with `ρ(Pᵢ(ω)) > 0`, and `aᵢ` constant on `Pᵢ(ω)`: `⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` is a correlated equilibrium | `exercise_81_1` (finite `Ω`; project 02 `CorrelatedStructure.IsCE`), `EpistemicModel.toCorrelatedStructure`, `beliefValue_eq_priorCondExp`, `priorCondExp_congr`; the positivity hypothesis is implied: `EpistemicModel.IsBeliefFromPrior.cell_pos`; non-vacuity `exercise_81_1_instance` (`unitPrior`, one state) and `exercise_81_1_instance_pennies` (four equally likely states, `uniformFour`) |
| Claim 5.4 (v), p. 81 | Under rationality in every state and a common prior, the distribution of the players' actions over `Ω` is a correlated equilibrium | `claim_5_4_v` (project 02 `obedient_outcomeDist`, `proposition_47_1`) |

## §5.5 The electronic mail game (pp. 81-84)

| Source | Claim | Lean |
| --- | --- | --- |
| Figure 81.1, p. 81 | The component games `G_a`, `G_b` (payoff table), parameters `L > M > 1`, `p < 1/2` | `emailOwn`, `componentPayoff`, `componentGame`, `figure_81_1`, `componentGame_isNashEquilibrium_iff`; parameters `EmailParams` (instance `emailParamsExample`) |
| Claim 5.5 (a), p. 81 | In `G_a` `(A,A)` is best (A strictly dominant); in `G_b` `(B,B)` is best; mutually beneficial to coordinate; both `(A,A)`, `(B,B)` NE of `G_b` | `claim_5_5_a` |
| Claim 5.5 (b), p. 81 | Even if sure the game is `G_b`, `B` is risky unless confident the partner plays `B` | `claim_5_5_b` (B is a best response iff the partner plays B w.p. q ≥ L/(L+M-1), and L/(L+M-1) > 1/2) |
| Claim 5.5 (c), p. 82 | No communication (partitions `{{a},{b}}`, `{{a,b}}`): unique NE, both always `A`; expected payoff `(1-p)M` each | `claim_5_5_c`; `twoStatePrior`, `twoStatePrior_toReal`, `twoState_pos`, `twoStateGame`, `twoStateGame_isNashEquilibrium_iff`, `twoStateExAnte`, `noCommInfo`, `noCommA`, `noCommB`, `noCommU`, `noComm_types`, `noCommB_ne_A`, `noComm_sum_A`, `noComm_sum_B`, `noComm_sum_U`, `fin2_sigma_ne`; generic `ofExpectedPayoff_isNashEquilibrium_iff`, `ofExpectedPayoff_isNashEquilibrium_of_forall`, `emailRealPMF`, `emailRealPMF_apply`, `emailRealPMF_toReal`, `emailRealPMF_toOuterMeasure_finset`, `pmf_toOuterMeasure_pos_of_mem` |
| Claim 5.5 (d), p. 82 | Full communication (both `{{a},{b}}`): NE with `A` in `a`, `B` in `b`; payoff `M` each | `claim_5_5_d`; `fullCommInfo`, `fullCommProfile`, `fullCommProfile_apply` |
| Claim 5.5 (e), p. 82 | The message protocol (automatic confirmations, loss probability ε, screens show messages sent) | listed (verbal); its outcome is the state space and prior of claims (f), (k) |
| Claim 5.5 (f), p. 82 | `Ω = {(Q₁,Q₂) : Q₁ = Q₂ ∨ Q₁ = Q₂+1}`; `P₁(0,0) = {(0,0)}`, `P₁(q,q) = {(q,q),(q,q-1)}`, `P₂(q,q) = {(q,q),(q+1,q)}` | `claim_5_5_f` (partitional; values at all states incl. (q+1,q), as images under `emailState`); `emailOmega`, `emailState`, `emailState_bijective`, `emailState_even`, `emailState_odd`, `emailState_even_succ`, `emailSignal`, `emailSignal_zero`, `emailSignal_one`, `emailInfo` |
| Claim 5.5 (g), p. 82 | Player 1 knows the game in all states; player 2 in all states except `(0,0)`, `(1,0)` | `claim_5_5_g`; `emailGameIndex`, `emailGameIndex_zero`, `emailGameIndex_of_ne` |
| Claim 5.5 (h), pp. 82-83 | At `(1,0)`, `(1,1)` player 1 knows `G_b` but not that 2 knows it; at `(1,1)`, `(2,1)` player 2 knows `G_b` but does not know whether 1 knows that 2 knows it | `claim_5_5_h`; `emailEb`, `emailUp`, `emailEb_eq`, `email_knows_zero_up`, `email_knows_one_up` |
| Claim 5.5 (i), p. 83 | The larger `q`, the more "i knows that j knows ... `G_b`" statements hold; in no state is `G_b` common knowledge | `claim_5_5_i` (every word of fewer than n operators holds at n; some word of n operators fails; the only self-evident events are ∅ and Ω; not CK by Def 73.2 nor Def 73.1); `email_up_succ_subset_knows`, `email_isSelfEvident_iff` |
| Claim 5.5 (j), p. 83 | Heuristic: seeing "17" seems "almost" common knowledge; her decision depends on beliefs about 16/17 | listed (verbal); the formal content is claims (i), (l) and Prop 83.1 |
| Claim 5.5 (k), p. 83 | The electronic mail game as a Bayesian game: states, signals `τᵢ(Q₁,Q₂) = Qᵢ`, common prior `p(0,0) = 1-p`, `p(q+1,q) = pε(1-ε)^{2q}`, `p(q+1,q+1) = pε(1-ε)^{2q+1}`, payoffs `G(Q₁,Q₂)`; prior sums to 1; every type has positive probability iff `0 < p`, `ε < 1` | `claim_5_5_k`, `claim_5_5_k_printed_false`, `emailGame`, `emailPriorR`, `emailPriorR_book`, `emailPriorR_of_ne`, `emailPriorR_nonneg`, `emailPriorR_hasSum`, `emailPriorR_hasSum_eps_zero`, `emailPriorPMF`, `EmailParams.prior`, `EmailParams.prior_toReal`, `EmailParams.priorR_pos`, `EmailParams.prior_pos`, `emailCell`, `emailSignal_eq_iff_mem`, `emailSignal_preimage`, `emailCell_zero_zero`, `emailCell_zero_succ`, `emailCell_one`, `email_tsum_ite_eq`, `email_not_isBayesianGameData` |
| Proposition 83.1, p. 83 | The electronic mail game has a unique Nash equilibrium, in which both players always choose `A` | `proposition_83_1` (NE iff all-A, and unique existence), `proposition_83_1_unique` (book's induction), `proposition_83_1_exists` (not checked in the book), `proposition_83_1_instance`; `emailS`, `emailGame_isNashEquilibrium_iff`, `emailS_zero_zero`, `emailS_zero_succ`, `emailS_one_zero`, `emailS_one_succ`, `email_key_step`, `email_base_step`, `EmailParams.weight_pos`, `email_sigma_ne` |
| Claim 5.5 (l), p. 84 | Posteriors: player 1 with `q ≥ 1` gives `z = ε/[ε+(1-ε)ε] = 1/(2-ε) > 1/2` to `Q₂ = q-1`; player 2 with `q ≥ 1` gives `1/(2-ε)` to `Q₁ = q`; player 2 with `0` gives `(1-p)/[(1-p)+pε]` to `(0,0)` | `claim_5_5_l`; `emailGame_posterior_toReal` |
| Claim 5.5 (m), p. 84 | Even if both know `G_b` and ε is arbitrarily small, the players act as without the email system (play `A`) | `claim_5_5_m` (both know G_b when Q₁+Q₂ ≥ 2; unique NE all-A for every admissible ε; ex-ante payoff (1-p)M = no-communication payoff); `emailExAnte` |
| Claim 5.5 (n), p. 84 | Paradox: intuition says play `B` at 17; induction is not part of human reasoning; links to Prop 155.1, §6.5.1, §6.5.2 | listed (verbal; forward references to Chapters 6 and 8) |

## Notes (pp. 84-85) and Part II opener (p. 87)

| Source | Claim | Lean |
| --- | --- | --- |
| Notes (a), pp. 84-85 | History: Hintikka (1962); common knowledge Lewis (1969), Aumann (1976) (formal definition, Prop 75.1); §5.4 from Brandenburger (1992), Aumann-Brandenburger (1995); Spohn (1982) precursor of Prop 78.1; email game Rubinstein (1989), coordinated attack (Halpern 1986) | listed (verbal) |
| Notes (b), p. 85 | Hats puzzle origin (Littlewood 1953); Exr 76.2 from Milgrom-Stokey (1982); Exr 81.1 from Aumann (1987a) | listed (verbal) |
| Notes (c), p. 85 | Non-partitional information (Bacharach 1985, Samet 1990); surveys (Binmore-Brandenburger 1990, Geanakoplos 1992, 1994) | listed (verbal) |
| Part II opener, p. 87 | Extensive games with perfect information; plan of Chapters 6-10 | listed (verbal; outside Chapter 5, belongs with Chapter 6) |

## Bridges and tools

| Source | Claim | Lean |
| --- | --- | --- |
| Bridge (project 02, p. 48) | `Finset`-valued `IsPartitionalInfo`, `knowsEvent` | `isPartitionalInfo_iff`, `knowsEvent_eq_knowledgeFn` |
| Tools | Self-evident events closed under unions/intersections; CK monotone, closed under `∩`, under "i knows", spreads along cells; `commonKnowledgeSet` = largest self-evident subset of `E` | `isSelfEvident_univ`, `isSelfEvident_empty`, `isSelfEvident_sUnion`, `isSelfEvident_sInter`, `IsSelfEvident.inter`, `IsSelfEvident.subset_knowsIter`, `IsSelfEvident.isCommonKnowledge`, `IsCommonKnowledge.mem`, `IsCommonKnowledge.mono`, `IsCommonKnowledge.inter`, `IsCommonKnowledge.knows`, `IsCommonKnowledge.of_mem_info`, `commonKnowledgeSet`, `mem_commonKnowledgeSet`, `isSelfEvident_commonKnowledgeSet`, `commonKnowledgeSet_subset`, `commonKnowledgeSet_isGreatest`, `knowsIter_nil`, `knowsIter_cons`, `knowsIter_append`, `knowsIter_mono`, `knowsIter_subset`, `knowsIter_univ`, `altKnows_mono` |
