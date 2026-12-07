# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 1,
"Introduction", pp. 1-9 (with the Part I opener, p. 9), and Chapter 2, "Nash Equilibrium",
pp. 11-30. Printed pages; Lean names relative to `OR.StrategicGames`; names from MWG, Kreps,
LeanEconomics and Mathlib are marked as such. Covered: the rational-choice model and the
terminology of §1.7 (preference relations, continuity, quasi-concavity, profiles, Pareto
efficiency, probability measures); strategic games in preference form with payoff
representations and bridges to MWG's `NormalForm`; Nash equilibrium and best responses; every
example of §2.3 (BoS, coordination, Prisoner's Dilemma, Hawk–Dove, Matching Pennies, first- and
second-price auctions, the war of attrition and the Hotelling location game); Kakutani's lemma
and Proposition 20.3 in preference form; strictly competitive games, maxminimizers, Lemma 22.1
and Proposition 22.2 with `sup`/`inf` in `EReal`; Bayesian games with individual priors,
posteriors, the agent form and Definition 26.1, with Example 27.1 and Exercises 27.2-28.2. Every
numbered item (6 definitions, 2 lemmas, 2 propositions, 9 examples) and every exercise part is
formalised. Unnumbered claims are named `claim_<chapter>_<section>_<letter>` in order of
appearance. Items marked **listed (verbal)** have no mathematical content; claims 1.6 (a) and
2.6 (g) are forward references to Chapters 6 and 5; the Mertens–Zamir theorem (claim 2.6 (i),
p. 29), which the book states without proof, is **OPEN**. Departures from the printed text are in
[corrections](corrections.md).

## §1.1-1.3 Game theory; games and solutions; competitive equilibrium (pp. 1-4)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.1, pp. 1-2 | Game theory: scope and aims | listed (verbal) |
| §1.2, pp. 2-3 | Games and solutions; noncooperative/cooperative, strategic/extensive, perfect/imperfect information | listed (verbal) |
| §1.3, pp. 3-4 | Game theory and competitive equilibrium (fishing/pollution illustration) | listed (verbal) |

## §1.4 Rational behavior (pp. 4-5)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 1.4 (a), p. 4 | Model of rational choice: actions `A`, consequences `C`, `g : A → C`, preference relation on `C` | `RationalChoiceModel`, `RationalChoiceModel.optimal`, `claim_1_4_a` (an instance) |
| Claim 1.4 (b), p. 4 | A utility `U : C → ℝ` defines a preference relation `x ≿ y ↔ U(x) ≥ U(y)` | `claim_1_4_b` (via MWG `proposition_1_B_2`), `isPreference_of_represents` |
| Claim 1.4 (c), p. 4 | Optimal `a* ∈ B` (`g(a*) ≿ g(a)` for all `a ∈ B`) iff `a*` solves `max_{a∈B} U(g(a))` | `claim_1_4_c` |
| Claim 1.4 (d), p. 5 | Choice under risk: vNM expected utility of lotteries; Savage state space `Ω`, `g : A × Ω → C`, maximise `E[u(g(a, ω))]` | `expectedUtility`, `savageValue`, `claim_1_4_d` (Savage value = vNM value of the induced lottery), `claim_1_4_d_choice` |
| §1.4 end, p. 5 | Same preference relation used for different `B`; experimental critique | listed (verbal) |

## §1.5 The steady state and deductive interpretations (p. 5)

| Source | Claim | Lean |
| --- | --- | --- |
| §1.5, p. 5 | Steady-state and deductive interpretations | listed (verbal) |

## §1.6 Bounded rationality (p. 6)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 1.6 (a), p. 6 | Chess: strategies guaranteeing the equilibrium outcome (by Props 22.2 and 99.2) | listed (forward reference: Proposition 22.2 is `proposition_22_2_b` below; Proposition 99.2, Kuhn's theorem, is in Chapter 6); rest of §1.6 verbal |

## §1.7 Terminology and notation (pp. 6-7)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 1.7 (a), p. 7 | `ℝ₊`, `ℝⁿ`, `ℝⁿ₊`; `x ≥ y` coordinatewise; `x > y` strictly in every coordinate | `CoordGe`, `CoordGt`, `nonnegOrthant`, `claim_1_7_a`, `claim_1_7_a_gt_ne_lt` (`ℝ₊` is Mathlib `Set.Ici 0`) |
| Claim 1.7 (b), p. 7 | Increasing / nondecreasing functions | `IncreasingFn`, `NondecreasingFn`, `claim_1_7_b` (= `StrictMono` / `Monotone`) |
| Claim 1.7 (c), p. 7 | Concave function | `ConcaveFn`, `claim_1_7_c` (= `ConcaveOn ℝ univ`) |
| Claim 1.7 (d), p. 7 | `arg max_{x∈X} f(x)`; `f(Y)` | `argmaxOn`, `claim_1_7_d` (incl. `f '' Y` and Kreps `PrefChoice`) |
| Claim 1.7 (e), p. 7 | Profiles `(xᵢ)`, `x₋ᵢ`, `(x₋ᵢ, xᵢ)`, `X₋ᵢ` | `Profile`, `OthersProfile`, `others`, `combine`, `claim_1_7_e`, `combine_others`, `others_combine`, `combine_self`, `combine_of_ne`, `others_apply`, `others_update` |
| Claim 1.7 (f), p. 7 | Complete, reflexive, transitive; preference relation; `≻`; `∼` | `IsPreference`, `claim_1_7_f` (`≻`, `∼` = Kreps `Strict`, `Indifferent`), `isPreference_iff_rational` (bridge to Kreps/MWG `Rational`), `IsPreference.strict_irrefl`, `.strict_trans`, `.strict_of_strict_of_pref`, `.strict_of_pref_of_strict`, `.indifferent_refl`, `.indifferent_symm`, `.indifferent_trans`, `.indifferent_equivalence`, `.not_pref_iff`, `.strict_iff_not_pref`, `.pref_iff_strict_or_indifferent`, `.strict_or_indifferent_or_strict` |
| Claim 1.7 (g), p. 7 | Continuous preference relation (sequences) | `SeqContinuousPref`, `claim_1_7_g` (closed graph, first-countable spaces), `seqContinuousPref_iff_continuousPreference` (bridge to Kreps `ContinuousPreference`), `seqContinuousPref_of_represents` |
| Claim 1.7 (h), p. 7 | Quasi-concave and strictly quasi-concave preference relations on `ℝⁿ` | `QuasiConcavePref`, `StrictlyQuasiConcavePref` (Mathlib `StrictConvex`; book leaves "strictly convex" undefined), `claim_1_7_h` (iff `QuasiconcaveOn` of a representation; strict ⇒ weak) |
| Claim 1.7 (i), p. 7 | `\|X\|`; partition of `X` | `IsPartitionOf`, `claim_1_7_i` (bridge to `Setoid.IsPartition`; empty member allowed); `\|X\|` is Mathlib `Set.ncard`/`Nat.card` (no declaration) |
| Claim 1.7 (j), p. 7 | Pareto efficient; strongly Pareto efficient | `ParetoEfficient`, `StronglyParetoEfficient` |
| Claim 1.7 (k), p. 7 (implicit) | Strongly Pareto efficient ⇒ Pareto efficient | `claim_1_7_k` (nonempty player set), `claim_1_7_k_empty` (fails with no players), `claim_1_7_k_converse_false` |
| Claim 1.7 (l), p. 7 | Probability measure on a finite or countable set | `IsFinAddProb`, `pmfProb`, `pmfProb_isFinAddProb`, `IsFinAddProb.eq_sum`, `claim_1_7_l` (finite case = `PMF`), `hyperfilterProb`, `claim_1_7_l_printed_false` (countable case needs countable additivity) |

## Chapter 1 Notes (p. 8) and Part I opener (p. 9)

| Source | Claim | Lean |
| --- | --- | --- |
| Notes, p. 8 | Literature | listed (verbal) |
| Part I opener, p. 9 | Strategic games: overview | listed (verbal) |

## §2.1 Strategic games (pp. 11-14)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 11.1, p. 11 | Strategic game `⟨N, (Aᵢ), (≿ᵢ)⟩`; finite game | `StrategicGame`, `IsStrategicGameData`, `definition_11_1`, `definition_11_1_example`, `IsFiniteGame` |
| Claim 2.1 (a), p. 11 | Outcomes = action profiles, `A = ×ⱼ Aⱼ` | `Profile`, `claim_2_1_a` (finite/nonempty outcome set) |
| §2.1.1, pp. 11-12 | Range of application (players may be organisms, etc.) | listed (verbal) |
| Claim 2.1 (b), p. 12 | Consequence-induced preferences `a ≿ᵢ b ↔ g(a) ≿*ᵢ g(b)` | `consequencePref`, `claim_2_1_b`, `StrategicGame.ofConsequences` |
| Claim 2.1 (c), p. 12 | Lottery-induced preferences via `g : A × Ω → C` | `lotteryPref` (measure space), `pmfLotteryPref` (discrete), `claim_2_1_c` (incl. expected-utility representation via `claim_1_4_d`) |
| Claim 2.1 (d), p. 13 | Payoff function representing `≿ᵢ`; game `⟨N, (Aᵢ), (uᵢ)⟩` | `StrategicGame.IsPayoffRep`, `claim_2_1_d` (iff form, via MWG `definition_1_B_2`), `StrategicGame.ofPayoff` (payoff game = MWG `NormalForm`), `StrategicGame.ofPayoff_isPayoffRep`, `StrategicGame.isPayoffRep_iff_eq_ofPayoff`, `PrintedPayoffRep`, `claim_2_1_d_printed_false`, `claim_2_1_d_corrected` |
| Claim 2.1 (e), p. 13 | Figure 13.1 table convention (row player = player 1) | `figure_13_1` (MWG `bimatrix`), `claim_2_1_e` |
| §2.1.2, pp. 13-14 | Comments on interpretation (one-shot vs repeated play; "simultaneous") | listed (verbal) |

## §2.2 Nash equilibrium (pp. 14-15)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 14.1, p. 14 | Nash equilibrium: `(a*₋ᵢ, a*ᵢ) ≿ᵢ (a*₋ᵢ, aᵢ)` for all `i`, `aᵢ` | `StrategicGame.IsNashEquilibrium`, `StrategicGame.definition_14_1`, `StrategicGame.isNashEquilibrium_iff_update`, `StrategicGame.IsNashEquilibrium.pref_update`; instance `StrategicGame.trueGame_bestResponse_isNashEquilibrium` |
| §2.2, p. 14 | "No player can profitably deviate" | `StrategicGame.isNashEquilibrium_iff_not_strict` |
| §2.2, p. 14 | Steady-state interpretation of Nash equilibrium | listed (verbal) |
| Claim 2.2 (a), (15.1), p. 15 | Best-response function `Bᵢ(a₋ᵢ)` | `StrategicGame.bestResponse`, `StrategicGame.claim_2_2_a`, `StrategicGame.mem_bestResponse_iff_update` |
| Claim 2.2 (b), (15.2), p. 15 | `a*` NE iff `a*ᵢ ∈ Bᵢ(a*₋ᵢ)` for all `i` | `StrategicGame.claim_2_2_b` |
| Claim 2.2 (c), p. 15 | Singleton-valued `Bᵢ = {βᵢ}`: NE iff `a*ᵢ = βᵢ(a*₋ᵢ)` (`|N|` equations) | `StrategicGame.claim_2_2_c`; hypothesis instance `StrategicGame.trueGame_bestResponse_isNashEquilibrium` |
| §2.2, p. 15 | Method of finding NE via best responses ("not necessarily efficient") | listed (verbal) |
| Bridge (MWG 8.D) | NE and best responses of a payoff game = MWG `IsNashEquilibrium`, `bestResponse` | `StrategicGame.isNashEquilibrium_ofPayoff_iff`, `StrategicGame.bestResponse_ofPayoff`, `StrategicGame.IsPayoffRep.isNashEquilibrium_iff` |
| (implicit, §2.1-2.2) | NE invariant under the choice of payoff representation / strictly increasing transformations | `StrategicGame.IsPayoffRep.isNashEquilibrium_iff_of_isPayoffRep`, `StrategicGame.ofPayoff_comp_strictMono`, `StrategicGame.isNashEquilibrium_ofPayoff_comp` |

## §2.3 Examples (pp. 15-19)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.3 encoding (Fig 13.1 convention), pp. 15-17 | Two-player payoff tables with `A₁ = A₂`, rows = player 1; payoffs represent preferences | `payoffTable`, `payoffTable_payoff_zero`, `payoffTable_payoff_one`, `pref_payoffTable_zero`, `pref_payoffTable_one`, `isNashEquilibrium_payoffTable_iff`, `prof2_inj`, `StrategicGame.strict_ofPayoff_iff` |
| Example 15.3, p. 15 (Fig 16.1) | BoS; Nash equilibria exactly `(Bach, Bach)`, `(Stravinsky, Stravinsky)` | `BoS.bach`, `BoS.stravinsky`, `bosU₁`, `bosU₂`, `bosPayoff`, `bos`, `example_15_3` |
| Example 15.3, p. 15 | Story: main concern is to go out together; player 1 prefers Bach, player 2 Stravinsky | `example_15_3_preferences` |
| Example 15.3, p. 15 | "Battle of the Sexes" name, steady-state reading of the two equilibria | listed (verbal) |
| Example 16.1, p. 16 (Fig 16.2) | Coordination game; Nash equilibria exactly `(Mozart, Mozart)`, `(Mahler, Mahler)` | `Coord.mozart`, `Coord.mahler`, `coordinationU`, `coordinationPayoff`, `coordination`, `example_16_1` |
| Claim 2.3 (b), p. 16 | Mutual interest in `(Mozart, Mozart)` (most preferred by both, strictly preferred to `(Mahler, Mahler)`); the inferior `(Mahler, Mahler)` is still a NE | `claim_2_3_b` |
| Example 16.2, p. 16 (Fig 17.1) | Prisoner's Dilemma | `PD.dontConfess`, `PD.confess`, `prisonersDilemmaU₁`, `prisonersDilemmaU₂`, `prisonersDilemmaPayoff`, `prisonersDilemma` |
| Example 16.2, p. 16 | The payoffs are "a convenient payoff representation" of the sentences story (fewer years preferred) | `prisonersDilemmaYears`, `example_16_2_story` |
| Example 16.2, p. 16 | "Whatever one player does, the other prefers Confess" (strict dominance) | `example_16_2_dominance` |
| Example 16.2, p. 16 | Unique Nash equilibrium `(Confess, Confess)` | `example_16_2` |
| Claim 2.3 (c), p. 16 | Gains from cooperation: `(D, D) ≻ᵢ (C, C)` for both players | `claim_2_3_c` |
| Example 16.2 (bridge MWG Fig 8.B.1) | MWG's PD has different payoffs but the same preferences and Nash equilibria | `prisonersDilemma_pref_iff_mwg`, `prisonersDilemma_isNashEquilibrium_iff_mwg` |
| Example 16.3, p. 16 (Fig 17.2) | Hawk–Dove; Nash equilibria exactly `(Dove, Hawk)`, `(Hawk, Dove)` | `HD.dove`, `HD.hawk`, `hawkDoveU₁`, `hawkDoveU₂`, `hawkDovePayoff`, `hawkDove`, `example_16_3` |
| Example 16.3, pp. 16-17 | Verbal ordering (best: hawk vs dove; worst: both hawks; hawkish vs dove, dovish vs hawk) consistent with Fig 17.2 | `example_16_3_ordering` |
| Example 16.3, p. 17 | The two equilibria as two conventions about who yields | listed (verbal) |
| Example 17.1, p. 17 (Fig 17.3) | Matching Pennies; each cares only about money received | `MP.head`, `MP.tail`, `matchingPenniesU₁`, `matchingPenniesU₂`, `matchingPenniesPayoff`, `matchingPenniesGame`, `matchingPenniesPayoff_apply` |
| Example 17.1, p. 17 | Matching Pennies has no Nash equilibrium | `example_17_1` |
| Claim 2.3 (a), p. 17 | Matching Pennies is strictly competitive | `claim_2_3_a` |
| Example 17.1 (bridge MWG Ex 7.B.1) | MWG's `matchingPennies` has the players' roles exchanged (MWG player 1 pays on a match) | `matchingPenniesPayoff_eq_mwg` |
| §2.3, p. 18 | "The notion of a strategic game encompasses situations much more complex" | listed (verbal) |
| §2.3, p. 18 | "auctions, games of timing, and location games" as studied families | listed (verbal) |
| Example 18.1, p. 18 | Sealed-bid auction: players `{1,…,n}` (`Fin n`), valuations `v₁ > ⋯ > vₙ > 0`, bids `Aᵢ = ℝ₊` (`NNReal`) | `IsAuctionValuation`; instance `isAuctionValuation_example` |
| Example 18.1, p. 18 | The object goes to the player with the lowest index among those who submit the highest bid; the winner exists and is unique | `IsWinner`, `isWinner_iff_isLeast`, `IsWinner.unique`, `exists_isWinner`, `example_18_1`, `winner`, `isWinner_winner`, `isWinner_iff_eq_winner`, `isWinner_update_self_iff` |
| Example 18.1, p. 18 | First-price auction: the winner pays his bid (payoff `vᵢ - bᵢ` for the winner, `0` otherwise; payoff not stated in the book) | `firstPriceU`, `firstPricePayoff`, `firstPriceAuction`, `firstPriceU_of_isWinner`, `firstPriceU_of_not_isWinner`, `example_18_1_firstPrice` |
| Claim 2.3 (d), p. 18 | Second-price auction: the winner pays the highest bid among the other players (`max_{j ≠ i} bⱼ`), losers get `0` | `highestOtherBid`, `le_highestOtherBid`, `highestOtherBid_le_iff`, `highestOtherBid_update_self`, `exists_eq_highestOtherBid`, `secondPriceU`, `secondPricePayoff`, `secondPriceAuction`, `secondPriceU_of_isWinner`, `secondPriceU_of_not_isWinner`, `claim_2_3_d` |
| Claim 2.3 (e), p. 18 | If only one player submits the highest bid, the price is the second-highest bid (with a tie at the top, the top bid) | `claim_2_3_e`, `claim_2_3_e_tie` |
| Exercise 18.2 [1], p. 18 | Formulate the first-price auction as a strategic game | `firstPriceAuction`, `exercise_18_2_1_game`, `firstPriceAuction_isNash_iff`, `StrategicGame.isNashEquilibrium_ofPayoff_iff_le` |
| Exercise 18.2 [1], p. 18 | Nash equilibria (`n ≥ 2`): `b` is a NE iff `b₁ = max_{j ≥ 2} bⱼ` and `v₂ ≤ b₁ ≤ v₁` | `exercise_18_2_1`, `exercise_18_2_1_explicit`, `auction_one_le_of_ne_zero`, `auction_pos_of_ne_zero`; instance `exercise_18_2_example` |
| Exercise 18.2 [2], p. 18 | In every equilibrium player 1 obtains the object (`n ≥ 2`) | `exercise_18_2_2` |
| Exercise 18.3 [1], p. 18 | Second price: bidding `vᵢ` is weakly dominant (book's inline sense: `≥` against every profile of others' bids) | `StrategicGame.IsWeaklyDominantAction`, `StrategicGame.isWeaklyDominantAction_iff_update`, `exercise_18_3_1`, `exercise_18_3_1_valuation`, `secondPriceU_update_le`, `secondPriceU_update_truthful`, `secondPriceU_update_of_isWinner` |
| Exercise 18.3 [1], p. 18 (Def 62.1 sense) | With `n ≥ 2`, every other bid is strictly worse than `vᵢ` against some profile | `exercise_18_3_1_strict`; fails for `n = 1`: `exercise_18_3_1_one_bidder_indifferent`, `exercise_18_3_1_strict_one_bidder_false` |
| Exercise 18.3 [2], p. 18 | There are ("inefficient") equilibria in which the winner is not player 1 | `exercise_18_3_2`, `secondPrice_isNash_iff` |
| Exercise 18.3 (bridge MWG Ex 8.B.3) | MWG's `vickrey` (Auctions.lean) uses the same price `(univ.erase i).sup b` (= `highestOtherBid`) but splits ties at the top, and `firstPrice_isNash_iff` is a 2-bidder integer-bid game: not reusable for O&R's lowest-index rule | listed (verbal) |
| Example 18.4, p. 18 | War of attrition: two players, values `vᵢ > 0`, concession times `tᵢ ∈ [0, ∞)`; payoffs `-tᵢ` (concede first), `vᵢ - tⱼ` (other concedes first), `vᵢ/2 - t` (simultaneous) | `attritionU`, `attritionU_of_lt`, `attritionU_of_gt`, `attritionU_self`, `warOfAttritionPayoff`, `warOfAttritionPayoff_zero`, `warOfAttritionPayoff_one`, `example_18_4` |
| Exercise 18.5 [1], p. 18 | Formulate the war of attrition as a strategic game | `warOfAttrition`, `exercise_18_5_1` |
| Exercise 18.5 [2], p. 18 | In every Nash equilibrium one player concedes immediately | `exercise_18_5_2` |
| Exercise 18.5 [2], p. 18 (full set) | NE set `= {(0, t₂) : t₂ ≥ v₁} ∪ {(t₁, 0) : t₁ ≥ v₂}`; `(t, t)` (incl. `(0, 0)`) is never a NE | `exercise_18_5_2_set`, `warOfAttrition_isNash_prof2_iff`, `attritionU_best_iff`, `exercise_18_5_no_tie`; instance `exercise_18_5_example` |
| Example 18.6, p. 18 | `n` people each choose whether to become a candidate and, if so, a position: `Aᵢ = {Out} ∪ [0, 1]` | `LocAction`, `locationGame` |
| Example 18.6, p. 19 | Continuum of citizens; favourite positions distributed with a density `f` on `[0, 1]`, `f(x) > 0` (primitive: the distribution function `F`, continuous, strictly increasing on `[0, 1]`, `F 0 = 0`, `F 1 = 1`; mass = Stieltjes measure of `F`) | `IsCitizenCDF`, `isCitizenCDF_of_density`, `isCitizenCDF_uniform`, `citizenStieltjes`, `citizenStieltjes_coe`, `citizenMeasure`, `citizenMeasure_Ioo`, `citizenMeasure_Icc`, `citizenMeasure_Icc_zero_one` |
| Example 18.6, p. 19 | A candidate attracts the citizens whose favourite positions are closer to his position than to the position of any other candidate; `k` candidates at one position each receive `1/k` of its votes | `locPos`, `mem_locPos`, `mem_locPos_of`, `mem_Icc_of_mem_locPos`, `locRegion`, `locCount`, `locCount_pos`, `locVotes`, `locVotes_of_eq_none`, `locVotes_congr`, `example_18_6` |
| Example 18.6, p. 19 | The attracted region lies between the midpoints with the neighbouring positions; its mass is `F(right end) - F(left end)` | `abs_sub_lt_abs_sub_iff_of_lt`, `abs_sub_lt_abs_sub_iff_of_gt`, `locLo`, `locHi`, `zero_le_locLo`, `mid_le_locLo`, `locLo_le`, `locHi_le_one`, `locHi_le_mid`, `le_locHi`, `locLo_eq_zero`, `locLo_eq_mid`, `locHi_eq_one`, `locHi_eq_mid`, `locLo_le_locLo`, `locHi_le_locHi`, `locLo_le_locLo_of_subset`, `locHi_le_locHi_of_near`, `locLo_le_locHi`, `Ioo_subset_locRegion`, `locRegion_subset_Icc`, `citizenMeasure_locRegion`, `citizenMeasure_locRegion_toReal`, `locVotes_of_eq_some`, `example_18_6` |
| Example 18.6, p. 19 | The winner is the candidate who receives the most votes | `IsLocWinner`, `IsLocUniqueWinner` |
| Example 18.6, p. 19 | Preferences: unique winner ≻ tie for first place ≻ stay out ≻ enter and lose (indifference within each class assumed) | `locRank`, `locRank_of_eq_none`, `locRank_of_isLocUniqueWinner`, `locRank_of_tie`, `locRank_of_lose`, `locRank_le_two`, `locRank_eq_three`, `locRank_eq_two`, `locRank_eq_zero` |
| Exercise 19.1 [1], p. 19 | Formulate the situation as a strategic game (preferences represented by the rank function) | `locationGame`, `exercise_19_1_1`, `locationGame_isNash_iff` |
| Exercise 19.1 [2], p. 19 | `n = 2`: the set of Nash equilibria is `{(m, m)}`, `m` the median (`F m = 1/2`) | `exercise_19_1_2`, `exercise_19_1_2_set`, `exists_citizenMedian`, `citizenMedian_unique`, `exercise_19_1_uniform` |
| Exercise 19.1 [3], p. 19 | `n = 3`: there is no Nash equilibrium | `exercise_19_1_3`, `exercise_19_1_3_set`, `exercise_19_1_uniform` |
| Exercise 19.1 [2]-[3] (lemmas, any finite set of people) | In an equilibrium every candidate wins and all candidates tie; no equilibrium with nobody in, with all candidates at one position and someone out, with all `n ≥ 2` at one position `p` when `n F(p) > 1` or `n F(p) < n - 1` (i.e. unless `n = 2`, `F(p) = 1/2`), with a lone candidate at an extreme position, or (for `n ≤ 3`) with two distinct positions | `isLocWinner_of_isNash`, `locVotes_eq_of_isNash`, `not_isNash_of_forall_none`, `not_isNash_of_common`, `mem_locPos_update_allAt`, `locCount_update_allAt_self`, `locCount_update_allAt_other`, `locVotes_update_allAt_left`, `locVotes_update_allAt_right`, `not_isNash_allAt_of_lt`, `not_isNash_allAt_of_gt`, `not_isNash_leftmost`, `not_isNash_rightmost`, `not_isNash_of_two_positions` |
| Exercise 19.1 (bridge MWG Ex 8.D.5(b)) | MWG's ice-cream game (`IceCream.lean`, `exercise_8_D_5b`) has forced entry and vote-share payoffs: a different model, not reusable | listed (verbal) |

## §2.4 Existence of a Nash equilibrium (pp. 19-21)

| Source | Claim | Lean |
| --- | --- | --- |
| Claim 2.4 (a), p. 19 | Not every strategic game has a Nash equilibrium (Matching Pennies) | `claim_2_4_a` |
| §2.4, p. 19 | Purposes of existence results (steady state, comparative statics) | listed (verbal) |
| Claim 2.4 (b), p. 19 | `B(a) = ×ᵢ Bᵢ(a₋ᵢ)`; `a*` NE iff `a* ∈ B(a*)` | `StrategicGame.bestResponseCorr`, `StrategicGame.mem_bestResponseCorr`, `StrategicGame.claim_2_4_b` |
| Lemma 20.1, p. 20 | Kakutani: `X ⊆ ℝⁿ` nonempty compact convex, `f : X → 2^X` nonempty convex values, closed graph (sequential) ⇒ fixed point (nonemptiness of `X` added) | `SeqClosedGraph`, `seqClosedGraph_iff`, `lemma_20_1`, `lemma_20_1_normed`, `lemma_20_1_instance` |
| Lemma 20.1, p. 20 | Printed statement (no `X ≠ ∅`) false: `X = ∅` | `lemma_20_1_printed_false` |
| Exercise 20.2 (i), p. 20 | Compactness needed: `X = [0, ∞)`, `f(x) = {x + 1}` | `exercise_20_2_i`, `seqClosedGraph_singleton` |
| Exercise 20.2 (ii), p. 20 | Convexity of `X` needed: `X = {0, 1}`, `f(x) = {1 - x}` | `exercise_20_2_ii` |
| Exercise 20.2 (iii), p. 20 | Convex values needed: `X = [0, 1]`, `f = {1}` / `{0, 1}` at `1/2` / `{0}` | `exercise_20_2_iii_corr`, `exercise_20_2_iii` |
| Exercise 20.2 (iv), p. 20 | Closed graph needed: `X = [0, 1]`, `f = {1}` for `x ≤ 1/2`, `{0}` otherwise | `exercise_20_2_iv_corr`, `exercise_20_2_iv` |
| §2.4 setting, p. 20 | Action sets `Aᵢ ⊆` a (Euclidean) real normed space; profiles in `∏ Vᵢ` | `profileVal`, `profileMk`, `profileVal_profileMk`, `profileVal_mem`, `profileVal_injective`, `continuous_profileVal`, `profileVal_update`, `tendsto_profile_iff` |
| Claim 2.4 (c), p. 20 | `≿ᵢ` quasi-concave on `Aᵢ` iff every `{aᵢ ∈ Aᵢ : (a*₋ᵢ, aᵢ) ≿ᵢ a*}` is convex | `StrategicGame.IsQuasiConcaveOn`, `claim_2_4_c`, `StrategicGame.isQuasiConcaveOn_iff_update` |
| Proposition 20.3, p. 20 | Hypotheses bundle | `StrategicGame.SatisfiesProp203` |
| Claim 2.4 (d), p. 20 | (proof) `Aᵢ` compact, `≿ᵢ` continuous ⇒ `Bᵢ(a₋ᵢ) ≠ ∅` | `claim_2_4_d` |
| Claim 2.4 (e), p. 20 | (proof) `≿ᵢ` quasi-concave on `Aᵢ` ⇒ `Bᵢ(a₋ᵢ)` convex | `claim_2_4_e` |
| Claim 2.4 (f), p. 20 | (proof) `≿ᵢ` continuous ⇒ `B` has a closed graph | `bestResponse_seqClosed`, `claim_2_4_f` |
| Proposition 20.3, p. 20 | Existence of a Nash equilibrium (preference form, direct Kakutani on `B`) | `proposition_20_3`, `proposition_20_3_euclidean` |
| Proposition 20.3, p. 20 | Payoff form; bridge to MWG Proposition 8.D.3 (`nash_exists_of_quasiconcave`) | `proposition_20_3_payoff`, `proposition_20_3_payoff_of_pref`, `satisfiesProp203_ofPayoff` |
| Proposition 20.3, p. 20 | Instance of the hypotheses: quadratic game on `[0, 1]`, payoffs `-(aᵢ - aⱼ/2)²` | `quadU`, `quadGame`, `quadGame_satisfiesProp203` |
| Claim 2.4 (g), p. 20 | Existence, not uniqueness: a game can have several equilibria (BoS) | `claim_2_4_g` |
| §2.4, p. 20 | Uniqueness results not discussed | listed (verbal) |
| Claim 2.4 (h), p. 20 | Corrected: Prop 20.3 does not apply if some `Aᵢ` is finite with at least two points | `claim_2_4_h` |
| Claim 2.4 (h), p. 20 | Printed ("finitely many actions") false: one-point action sets satisfy all hypotheses | `pointGame`, `claim_2_4_h_printed_false` |
| Claim 2.4 (i), Exercise 20.4, pp. 20-21 | Symmetric two-player game (`A₁ = A₂`, `(a₁,a₂) ≿₁ (b₁,b₂) ⟺ (a₂,a₁) ≿₂ (b₂,b₁)`) and symmetric equilibrium | `StrategicGame.IsSymmetric`, `StrategicGame.IsSymmetricEquilibrium`, `claim_2_4_i`, `isSymmetric_ofPayoff_payoffTable`, `StrategicGame.IsSymmetric.isNashEquilibrium_swap`; instance `hawkDove_isSymmetric`, non-instance `matchingPenniesGame_not_isSymmetric` |
| Exercise 20.4 [1], pp. 20-21 | Symmetric game satisfying Prop 20.3's hypotheses has a symmetric equilibrium `(a*, a*)` | `exercise_20_4` |
| Exercise 20.4 [1], pp. 20-21 | Instance: the quadratic game is symmetric, `(0, 0)` symmetric equilibrium | `quadGame_isSymmetric`, `zeroIcc`, `quadGame_isSymmetricEquilibrium_zero`, `exercise_20_4_instance` |
| Exercise 20.4 [2], p. 21 | A finite symmetric game with only asymmetric equilibria (Hawk–Dove) | `exercise_20_4_2`, `exercise_20_4_2_hawkDove`, `hawkDoveU₂_eq` |

## §2.5 Strictly competitive games (pp. 21-24)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.5, p. 21 (convention) | Two-player games, `N = {1, 2}` | players `Fin 2` (1 ↦ `0`, 2 ↦ `1`); `prof2`, `prof2_zero`, `prof2_one`, `eq_prof2`, `update_prof2_zero`, `update_prof2_one`, `prof2Equiv`, `StrategicGame.isNashEquilibrium_prof2_iff` |
| §2.5, p. 21 | Two-player payoff games with arbitrary action sets `X`, `Y` (used for restricted games and mixed extensions) | `game2`, `game2_payoff_zero`, `game2_payoff_one`, `isNashEquilibrium_game2_iff` |
| Definition 21.1, p. 21 | Strictly competitive: `a ≿₁ b ⟺ b ≿₂ a` | `StrategicGame.IsStrictlyCompetitive`, `definition_21_1`, `StrategicGame.IsStrictlyCompetitive.strict_iff`; instance `strictlyCompetitive_not_zeroSum` (first part) |
| §2.5, p. 21 | "Sometimes called zerosum": if `u₁` represents `≿₁`, `u₂ = -u₁` represents `≿₂` (and conversely) | `StrategicGame.isStrictlyCompetitive_iff_represents_neg`, `StrategicGame.isStrictlyCompetitive_of_isPayoffRep`, `ofPayoff_isStrictlyCompetitive` (MWG `IsZeroSum2`), `isZeroSum2_iff_isZeroSum` (MWG7 `NormalForm.IsZeroSum`), `strictlyCompetitive_not_zeroSum` (not every representation is zero-sum); `claim_2_5_a` (next row) is the forward direction of `StrategicGame.isStrictlyCompetitive_iff_represents_neg` |
| Claim 2.5 (a), p. 21 | Strictly competitive and `u₁` represents `≿₁` ⇒ `-u₁` represents `≿₂`; the game is the payoff game `(u₁, -u₁)` ("zerosum") | `zeroSumOf`, `isZeroSum2_zeroSumOf`, `claim_2_5_a`, `claim_2_5_a_instance` |
| Claim 2.5 (b), p. 21 | Verbal definition of maxminimizing (formal: Definition 21.2, `claim_2_5_d`) | listed (verbal) |
| Definition 21.2, p. 21 | Maxminimizer for players 1 and 2 (`min_y u₁(x*, y) ≥ min_y u₁(x, y)` ∀ x; same for 2) | `eInf`, `eInf_le`, `le_eInf_iff`, `eInf_eq_of_isLeast`, `securityLevel₁`, `securityLevel₂`, `IsMaxminimizer₁`, `IsMaxminimizer₂`, `definition_21_2` (printed form when minima exist), `isMaxminimizer₁_of_forall_exists_le`, `isMaxminimizer₁_iff_forall_exists_le`; instance `scaledPennies_isMaxminimizer` |
| Claim 2.5 (c), pp. 21-22 | Game with `u₂ = -u₁` possessing a Nash equilibrium: Nash equilibrium ⟺ pair of maxminimizers; all equilibria give the same payoffs | `claim_2_5_c` |
| Claim 2.5 (c), p. 21 | "This property is rarely satisfied in games that are not strictly competitive" | listed (verbal); see `claim_2_5_m` (BoS) |
| Claim 2.5 (d), p. 22 | Security level = greatest guaranteed payoff; maxminimizer ⟺ solves `max_x min_y u₁` (and for player 2) | `claim_2_5_d` |
| Claim 2.5 (e), p. 22 | WLOG `u₂ = -u₁`: maxminimizers are ordinal given attained minima; invariant under strictly increasing transformations; NE and maxminimizers of `G` = those of `(u₁, -u₁)` | `claim_2_5_e`, `isMaxminimizer₂_iff_forall_exists_le`, `claim_2_5_e_strictMono`, `claim_2_5_e_wlog`, `saddlePayoff_pref_instance` |
| Claim 2.5 (e), p. 22 | Attainment cannot be dropped: a strictly increasing transformation can change the maxminimizers | `jumpAtZero`, `unattainedPayoff`, `claim_2_5_e_needs_attainment` |
| Claim 2.5 (f), p. 22 | `min_z(-f(z)) = -max_z f(z)`, `argmin(-f) = argmax f` (sup/inf in `EReal`, attained, solution sets) | `eSup`, `le_eSup`, `eSup_le_iff`, `eSup_eq_of_isGreatest`, `ereal_neg_iSup`, `ereal_neg_iInf`, `claim_2_5_f` |
| Lemma 22.1, p. 22 | `max_y min_x u₂ = -min_y max_x u₁`; `y` solves one iff it solves the other (unconditional, sup/inf) | `ceilingLevel₁`, `IsMinmaximizer₁`, `securityLevel₂_eq_neg_ceilingLevel₁`, `lemma_22_1` |
| Lemma 22.1, p. 22 | Attained version (`M(y) = max_x u₁(x, y)` exists) | `lemma_22_1_attained` |
| Proposition 22.2 (a), p. 22 | NE `(x*, y*)` ⇒ `x*`, `y*` maxminimizers | `isNashEquilibrium_zeroSum_iff`, `proposition_22_2_a` |
| Proposition 22.2 (a), p. 22 | Preference form (strictly competitive `G`, representation with attained minima) | `proposition_22_2_a_pref` |
| Proposition 22.2 (b), p. 22 | NE ⇒ `max_x min_y u₁ = min_y max_x u₁ = u₁(x*, y*)`, outer max/min attained at `x*`/`y*` | `proposition_22_2_b` |
| Proposition 22.2 (b), p. 22 | All Nash equilibria yield the same payoffs (payoff and preference forms) | `proposition_22_2_b_payoffs`, `proposition_22_2_b_pref` |
| Proposition 22.2 (b), p. 22 | Mixed strategies: MWG's `maximin₁`/`minimax₁` (Exercise 8.D.7 (b)) are the levels of (b) for the mixed extension | `mixedExt`, `isMixedNash_iff_mixedExt`, `isZeroSum2_mixedExt`, `proposition_22_2_b_mixed` |
| Proposition 22.2 (c), p. 22 | `sup inf = inf sup`, `x*`, `y*` maxminimizers ⇒ NE (no attainment needed) | `proposition_22_2_c`, `proposition_22_2_c_pref` |
| Proposition 22.2, p. 22 | Instances of the hypotheses: `2 × 2` zero-sum game with saddle point `(0, 0)`, value `2` | `saddleU₁`, `saddlePayoff`, `saddlePayoff_instance` |
| Claim 2.5 (g), p. 23 | NE strategies found by solving `max_x min_y u₁` and `max_y min_x u₂` (= `min_y max_x u₁`): set of NE = pairs of solutions | `claim_2_5_g` |
| Claim 2.5 (g), p. 23 | "Sometimes useful, especially when the players randomize" | listed (verbal) |
| Claim 2.5 (h), p. 23 | Interchangeability of Nash equilibria | `claim_2_5_h` |
| Claim 2.5 (h), p. 23 | Mixed strategies: MWG Exercise 8.D.7 (c) recovered from `claim_2_5_h` | `claim_2_5_h_mixed` |
| Claim 2.5 (i), p. 23 | `max_x min_y u₁ ≤ min_y max_x u₁` in every game (sup/inf in `EReal`), and the book's step via `x₀` | `claim_2_5_i` |
| Claim 2.5 (i), p. 23 | Real form for bounded payoffs (MWG `iSup_iInf_le_iInf_iSup_of_bdd`) | `claim_2_5_i_real` |
| Claim 2.5 (i), p. 23 | "Payoff player 1 can guarantee ≤ amount player 2 can hold her down to"; NE hypothesis essential for `≥` | listed (verbal); see `claim_2_5_j` |
| Claim 2.5 (j), p. 23 | Matching Pennies: `max_x min_y u₁ = -1 < 1 = min_y max_x u₁` | `claim_2_5_j` |
| Claim 2.5 (k), p. 23 | Value of the game; exists iff `sup inf = inf sup`, unique; equals the equilibrium payoff of player 1 | `IsValue`, `claim_2_5_k`, `claim_2_5_k_eqm` |
| Claim 2.5 (l), pp. 23-24 | Equilibrium strategies guarantee the value: `u₁(x*, y) ≥ v*`, `u₂(x, y*) ≥ -v*`, `u₁(x, y*) ≤ v*` | `claim_2_5_l` |
| Claim 2.5 (m), p. 24 | Outside strictly competitive games an equilibrium strategy need not guarantee the equilibrium payoff (BoS) | `claim_2_5_m` |
| Exercise 24.1 (a), p. 24 | Raising player 1's payoffs (`u₁' ≥ u₁`): every NE of `G'` gives her at least `G`'s equilibrium payoff (strict competitiveness of `G'` not needed) | `exercise_24_1_a`, `exercise_24_1_a_pref` |
| Exercise 24.1 (a), p. 24 | Instance of the hypotheses | `saddleU₁'`, `saddlePayoff'`, `exercise_24_1_a_instance` |
| Exercise 24.1 (a), p. 24 | "G′ may have no equilibrium at all" | listed (verbal) |
| Exercise 24.1 (b), p. 24 | Restricting player 1's actions (to any `S`, in particular removing one action `x₀`) cannot raise her equilibrium payoff | `restrict₁`, `exercise_24_1_b`, `exercise_24_1_b_remove` |
| Exercise 24.1 (b), p. 24 | Instance of the hypotheses (remove action `1` from `saddlePayoff`) | `exercise_24_1_b_instance` |
| Exercise 24.1 (c), p. 24 | (a) fails outside strictly competitive games: unique NE payoff `3` in `G`, `2` in `G'` with `u₁' ≥ u₁` | `matchU₂`, `raiseU₁`, `raiseU₁'`, `exercise_24_1_c_a` |
| Exercise 24.1 (c), p. 24 | (b) fails outside strictly competitive games: unique NE payoff `1`, `2` after removing an action | `commitU₁`, `exercise_24_1_c_b` |

## §2.6.1 Bayesian games: definitions (pp. 24-27)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.6.1, p. 24 | Motivation of Bayesian games (uncertainty about others' characteristics) | listed (verbal) |
| Definition 25.1, p. 25 | Bayesian game `⟨N, Ω, (Aᵢ), (Tᵢ), (τᵢ), (pᵢ), (≿ᵢ)⟩` | `BayesianGame` (general: no finiteness), `IsBayesianGameData`, `definition_25_1`, `pmfProb_pos_iff`; instance `coinGame` |
| Claim 2.6 (a), pp. 24-25 | Types `Tᵢ` = values of `τᵢ`; posterior `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` on `τᵢ⁻¹(tᵢ)`, 0 elsewhere, a probability measure | `BayesianGame.typeProb`, `BayesianGame.typeProb_ne_zero`, `BayesianGame.typeProb_ne_top`, `BayesianGame.exists_mem_support`, `BayesianGame.signal_surjective`, `BayesianGame.nonempty_state`, `BayesianGame.posterior`, `BayesianGame.posterior_apply_of_eq`, `BayesianGame.posterior_apply_of_ne`, `BayesianGame.posterior_apply`, `BayesianGame.claim_2_6_a` |
| Claim 2.6 (b), p. 25 | Full information `τᵢ(ω) = ω`: posterior is the point mass | `BayesianGame.claim_2_6_b` (for any one-to-one `τᵢ`, which contains the book's `τᵢ(ω) = ω`) |
| Claim 2.6 (c), p. 25 | Independent signals: `Ω = ×Tᵢ`, product prior, `τᵢ(ω) = ωᵢ`: player `i` learns nothing about the others | `BayesianGame.pmf_map_combine_apply`, `BayesianGame.claim_2_6_c` (prior `ν ⊗ ρ` of `ωᵢ` and `ω₋ᵢ`), `BayesianGame.claim_2_6_c_product` (as printed: `pᵢ(ω) = ∏ⱼ μⱼ(ωⱼ)`, finitely many players) |
| §2.6.1, pp. 25-26 | Different priors allowed; states as preference parameters; "reduced form" in terms of types | listed (verbal) (priors are per player in `BayesianGame.prior`) |
| §2.6.1, p. 26 | Why equilibrium is not defined state by state | listed (verbal) |
| Claim 2.6 (d), p. 26 | Agent form `G*`, lotteries `Lᵢ(a*, tᵢ)`, action profiles `×ⱼ(×_{tⱼ} Aⱼ)` | `BayesianGame.outcome`, `BayesianGame.lottery`, `BayesianGame.agentForm`, `BayesianGame.claim_2_6_d`, `BayesianGame.agentForm_isStrategicGameData`, `BayesianGame.agentForm_not_isStrategicGameData` |
| Definition 26.1, p. 26 | NE of a Bayesian game = NE of `G*`; `Lᵢ(a*, tᵢ)` gives `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to `((a*(j, τⱼ(ω)))ⱼ, ω)` | `BayesianGame.IsNashEquilibrium`, `BayesianGame.definition_26_1`, `BayesianGame.lottery_apply`; instance `coinGame_isNashEquilibrium_iff` |
| §2.6.1, pp. 26-27 | "In brief, each player chooses the best action given his signal and belief" | listed (verbal); expected-payoff form `BayesianGame.pmfExpectation_lottery`, `BayesianGame.pmfExpectation_lottery_own`, `BayesianGame.isNashEquilibrium_ofExpectedPayoff_own` |
| Expected payoffs (§2.6, used in Ex 27.1 ff.) | Preferences given by expected payoffs `uᵢ : A × Ω → ℝ` | `pmfExpectation`, `pmfExpectation_eq_expectedUtility`, `pmfExpectation_map_of_injective`, `pmfExpectation_const`, `pmf_map_apply_of_injective`, `pmf_map_apply_of_notMem_range`, `BayesianGame.ofExpectedPayoff`, `coinGame` |
| Bridge (MWG 8.E) | Common prior on `Ω = ×Θᵢ`, `τᵢ(θ) = θᵢ`: O&R BNE = MWG `IsBNE` | `BayesianGame.isNashEquilibrium_iff_isBNE` (through MWG `proposition_8_E_1`) |
| Claim 2.6 (e), p. 27 | The distribution over `Ω` of `Lᵢ(a*, tᵢ)` is the posterior of `tᵢ`, the same for all `a*`; NE depend only on comparisons of lotteries with the same `Ω`-marginal (games whose preferences agree on such pairs have the same NE) | `BayesianGame.lottery_map_snd`, `claim_2_6_e`, `claim_2_6_e_instance` |
| Claim 2.6 (e), p. 27 | "The specification of the players' preferences contains more information than is necessary" | listed (verbal); formal content in `claim_2_6_e` |
| Claim 2.6 (f), p. 27 | NE depends only on comparisons of `(a₋ᵢ, aᵢ)` with `(a₋ᵢ, bᵢ)` | `StrategicGame.claim_2_6_f` |
| §2.6, pp. 26-28 (tools) | Finite state spaces with expected-payoff preferences: NE and agent-form preferences as comparisons of prior-weighted sums over `τᵢ⁻¹(tᵢ)` | `BayesianGame.sum_posterior_mul`, `BayesianGame.typeProb_toReal_pos`, `BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff`, `BayesianGame.agentForm_pref_ofExpectedPayoff_iff`, `BayesianGame.pmfExpectation_lottery_fintype`, `pmfExpectation_pure`, `pmf_sum_toReal`, `sum_ite_fst_eq`, `sum_ite_snd_eq` |

## §2.6.2 Bayesian games: examples (pp. 27-28)

| Source | Claim | Lean |
| --- | --- | --- |
| Example 27.1, p. 27 | The second-price auction (each bidder knows his own valuation) as a Bayesian game: `N = Fin n`, `Ω = Vⁿ`, `Aᵢ = ℝ₊`, `Tᵢ = V`, `τᵢ(v) = vᵢ`, `pᵢ = π ⊗ ⋯ ⊗ π`, expected `secondPriceU` | `iidPrior`, `iidPrior_apply`, `iidPrior_pos`, `secondPriceBayes` |
| Example 27.1, p. 27 | For every type `(i, vᵢ)`, bidding `vᵢ` is weakly dominant (against every profile of type-contingent bids of the others) | `example_27_1_weaklyDominant` |
| Example 27.1, p. 27 | The truthful profile `a*(i, vᵢ) = vᵢ` is a Nash equilibrium | `example_27_1`, `example_27_1_instance` |
| Exercise 27.2 [1], pp. 27-28 | Model: BoS with two-sided uncertainty about preferences, arbitrary (possibly different) priors on type profiles | `bosSignal`, `bosTypePayoff`, `bosBayes`, `bosState`, `bosBelief`, `bosBelief_nonneg`, `bosBelief_compl`, `bosBelief_le_one`, `bosBayes_signal`, `bosBayes_expectedPayoff`, `bosBayes_isNashEquilibrium_iff` |
| Exercise 27.2 [1], p. 28 | All Nash equilibria for all possible beliefs: all-Bach, all-Stravinsky (always), and the four type-contingent profiles (favourite/favourite, favourite/other, other/favourite, other/other) under explicit inequalities on the posteriors `qᵢ(t)` with thresholds `1/3`, `2/3` | `exercise_27_2_a` |
| Exercise 27.2 [2], p. 28 | There are beliefs (uniform common prior) and an equilibrium (each type goes to its favourite concert) in which the players miscoordinate with positive probability | `bosSignal_bosState`, `bosUniform_pos`, `bosBelief_uniform`, `exercise_27_2_b` |
| Exercise 28.1 [1], p. 28 | Model: the exchange game (prizes in finite `S`, common prior `F ⊗ F`, actions Exchange/Keep, swap iff both exchange, expected prize) | `exchangeSignal`, `exchangePrior`, `exchangePrior_apply`, `exchangePrior_pos`, `exchangeGame`, `exchangeGain`, `exchangeGame_sum`, `exchangeGame_isNashEquilibrium_iff` |
| Exercise 28.1 [2], p. 28 | In every NE the highest prize either player chooses to exchange is `min S` (every type choosing Exchange holds `min S`); hence an exchange occurs only between two prizes equal to `min S` | `exercise_28_1_b`, `exercise_28_1_b_exchange`; instance (exactly the types holding `min S` exchange is an NE) `exercise_28_1_b_attained` |
| Exercise 28.1 [2], p. 28 | Under the weak reading of "willing" (Exchange a best response) the claim is false: all-Keep is an NE in which Exchange is a best response for every type, incl. types above `min S` | `exercise_28_1_weak_reading_false`, `exercise_28_1_instance` |
| Exercise 28.2, p. 28 | More information may hurt: two-player Bayesian game, player 1 fully informed, player 2 not; unique NE with player 2's payoff `15/4`; each complete-information game (player 2 knows player 1's type) has a unique NE with player 2's payoff `1` | `moreInfoType`, `moreInfoSignal`, `moreInfoF`, `moreInfoU`, `moreInfo_pos`, `moreInfoGame`, `moreInfoGame_isNashEquilibrium_iff`, `moreInfoGame_existsUnique`, `moreInfoGame_payoff`, `moreInfoComplete`, `moreInfoComplete_isNashEquilibrium_iff`, `moreInfoComplete_payoff`, `exercise_28_2` |

## §2.6.3 Comments on the model of a Bayesian game (pp. 28-29) and Notes (pp. 29-30)

| Source | Claim | Lean |
| --- | --- | --- |
| §2.6.3, p. 28 | Harsanyi's common-prior assumption; Bayesian games model uncertainty about payoffs | listed (verbal) |
| Claim 2.6 (g), pp. 28-29 | With a common prior it cannot be common knowledge that posteriors of an event are `α ≠ β`; but `α ≠ β` with one player unsure of the other's belief is possible | listed (forward reference to §5.3, Aumann agreement; formalised with Chapter 5) |
| Claim 2.6 (h), p. 29 | Three-state example: at `ω₁` player 2 knows player 1 prefers `b` to `c`; at `ω₂` he knows neither that nor the reverse; at `ω₁` player 1 knows neither "(i) 2 knows she prefers `b`" nor "(ii) 2 is unsure" | `BayesianGame.Knows`, `knowSignal`, `claim_2_6_h`, `knowSignal_pos`, `knowGame`, `claim_2_6_h_instance` |
| Claim 2.6 (i), p. 29 | "Can every situation of uncertainty about knowledge be modeled as a Bayesian game?" — verbal question | listed (verbal) |
| Claim 2.6 (i), p. 29 | Mertens–Zamir (1985): there are sets `Xᵢ ≅ Δ(Θ × X₋ᵢ)` (universal type space); the book omits the argument | OPEN: needs the universal type space construction (projective limits of spaces of probability measures, Kolmogorov extension, measurable isomorphisms); not in Mathlib, out of scope of Ch 2 |
| Notes, pp. 29-30 | Attributions (Borel, von Neumann, Nash, Glicksberg, Nikaidô–Isoda, Harsanyi, Hotelling, …) | listed (verbal) |
