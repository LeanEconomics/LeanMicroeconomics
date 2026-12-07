# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 3,
"Mixed, Correlated, and Evolutionary Equilibrium", pp. 31-52 (chapter body pp. 31-51, Notes
pp. 51-52). Printed pages; Lean names relative to `OR.MixedCorrelatedEvolutionary`; names from
project 01 (`OR.StrategicGames`), MWG and Mathlib are marked as such where they appear. Covered:
the mixed extension of a finite game (Definition 32.1) built on MWG's mixed strategies, with
mixed strategy Nash equilibrium (Definition 32.3), Proposition 33.1 (through MWG's Proposition
8.D.2 and through Proposition 20.3 as in the book), Lemma 33.2 and Definition 44.1; mixed
strategies on infinite action sets as probability measures, with the characterisation of
claim 3.1 (j); every example and exercise of §3.1.2 (BoS, Guess the average, the investment
race, Guessing right, Air strike in all three regimes, Exercise 36.3); the extended and
perturbed games of §3.2.3-§3.2.4 with approachability and Exercise 42.1 (a)-(c); correlated
equilibrium (Definition 45.1), Propositions 45.3, 46.2 and 47.1, Examples 46.1 and 46.3 and
Exercise 48.1; evolutionarily stable strategies (Definition 49.1), Example 49.2, the game of
Figure 50.2 and Exercise 51.1. Every numbered item (5 definitions, 1 lemma, 4 propositions,
4 examples) and every exercise part is formalised. Unnumbered claims are named
`claim_<chapter>_<section>_<letter>` in order of appearance. Items marked **listed (verbal)**
have no mathematical content. Glicksberg's theorem (claim 3.1 (g)) is proved for
compact metrizable action sets through LeanEconomics' Fan–Glicksberg theorem, the agreement
result behind claim 3.3 (g) is proved for finite state spaces, and claim Notes (d) is proved
with an example of our own, and Robinson's theorem (claim Notes (c)) is proved in zero-sum form.
**OPEN:** Harsanyi's Theorems 2 and 7 (claim 3.2 (f); Theorem 5 is proved) and the
non-convergence of fictitious play in Shapley's own game (statements recorded, not proved). Departures from the printed text are in [corrections](corrections.md).

## Chapter opener and §3.1.1 Mixed strategy Nash equilibrium: definitions (pp. 31-34)

| Source | Claim | Lean |
| --- | --- | --- |
| Chapter opener, p. 31 | Two non-deterministic equilibrium notions (mixed, correlated) plus an evolutionary variant | listed (verbal) |
| §3.1.1, p. 31 | Mixed strategy NE models a steady state with probabilistic rules; definitions first, interpretation later | listed (verbal) |
| Claim 3.1 (a), p. 31 | Model `⟨N, (Aᵢ), (uᵢ)⟩`: vNM preferences over lotteries on `A`, represented by the expected value of `uᵢ : A → ℝ`; still called a strategic game | `claim_3_1_a`, `vnmPref`, `expectedUtility_pure` |
| Claim 3.1 (b), p. 32 | `Δ(Aᵢ)`, mixed strategies, support `{x : δ(x) > 0}`; independent `(αⱼ)` induce the distribution `a ↦ Πⱼ αⱼ(aⱼ)` on finite `A`; player `i` evaluates `Σₐ (Πⱼ αⱼ(aⱼ)) uᵢ(a)` | `MixedStrategy`, `MixedProfile`, `mixedSupport`, `mixedSupport_eq_support`, `productLottery`, `productLottery_apply_toReal`, `claim_3_1_b` |
| Def 32.1, p. 32 | Mixed extension `⟨N, (Δ(Aᵢ)), (Uᵢ)⟩`, `Uᵢ(α)` the expected value of `uᵢ` under the lottery induced by `α` (`Σₐ (Πⱼ αⱼ(aⱼ)) uᵢ(a)` for finite `A`) | `mixedExtGame`, `expectedPayoff`, `definition_32_1` (= `StrategicGame.ofPayoff N.mixedExtensionGame`), `mixedExtGame_pref`, `expectedPayoff_degenerate`, `expectedPayoff_degenerate_update` |
| Claim 3.1 (c), p. 32 | Each `Uᵢ` is multilinear: `Uᵢ(α₋ᵢ, λβᵢ + (1 − λ)γᵢ) = λUᵢ(α₋ᵢ, βᵢ) + (1 − λ)Uᵢ(α₋ᵢ, γᵢ)`, `λ ∈ [0, 1]` | `claim_3_1_c` |
| (32.2), p. 32 | `Uᵢ(α) = Σ_{aᵢ} αᵢ(aᵢ) Uᵢ(α₋ᵢ, e(aᵢ))`, `e(aᵢ)` degenerate | `claim_3_1_d`, `expectedPayoff_update_eq_sum`, `degenerate`, `degenerate_injective`, `mixedSupport_degenerate` |
| Def 32.3, p. 32 | A mixed strategy NE is a NE of the mixed extension | `IsMixedNE`, `definition_32_3`, `isMixedNE_iff_update`, `isMixedNE_iff_isMixedNash`, `isMixedNash_iff_isMixedNE`, `isMixedNE_iff_mixedExtensionGame`, `isMixedNE_prof2_iff_mixedExt` |
| §3.1.1, pp. 32-34 (infinite action sets) | Mixed strategies on measurable action sets as probability measures; product lottery; expected payoff; mixed extension; mixed strategy NE (used by claims 3.1 (f), (j) and Exr 35.2) | `MeasMixedProfile`, `profileMeasure`, `measPayoff`, `measMixedExtGame`, `IsMeasMixedNE`, `isMeasMixedNE_iff_update`, `diracPM`, `measDev`, `IsBoundedMeasurablePayoff`; Fubini for a deviation `measPayoff_update_eq_integral`, `measPayoff_eq_integral`, `measDev_eq`, `ia_pi_update_eq_map`, `ia_integral_pi_update` |
| Claim 3.1 (e), pp. 32-33 | `a*` is a NE iff `(e(a*ᵢ))` is a mixed NE; the set of NE is a subset of the set of mixed NE | `claim_3_1_e`, `claim_3_1_e_subset` |
| Claim 3.1 (f), p. 33 | There are games whose set of mixed strategy Nash equilibria is empty (no example in the book; ours: one player, actions `ℕ`, payoff `n/(n+1)`, bounded and measurable) | `claim_3_1_f`, `natPayoff`, `natPayoff_bounded` |
| Prop 33.1, p. 33 | Every finite strategic game has a mixed strategy NE | `proposition_33_1` (via MWG 8.D.2), `proposition_33_1_via_20_3` (book's proof via Prop 20.3), `proposition_33_1_iff`, `proposition_33_1_empty`, `proposition_33_1_printed` |
| §3.1.1, p. 33 | "Essential to this proof is the assumption that the set of actions of each player is finite" | listed (verbal) |
| Claim 3.1 (g), p. 33 | Glicksberg (1952): convex compact action sets in Euclidean space, continuous payoffs ⇒ mixed NE | `claim_3_1_g` (nonempty convex compact `Tᵢ ⊆ ℝ^{mᵢ}`, `uᵢ` continuous on `×ᵢ Tᵢ`, mixed strategies the Borel probability measures; convexity unused), from `glicksberg_compact` (any nonempty compact second countable metrizable action sets); tools `glMix`, `integral_glMix`, `glEmbed`, `continuous_glEmbed`, `glEmbed_injective`, `glEmbed_glMix`, `measPayoff_update_glMix`, `continuous_measPayoff`; finite case `claim_3_1_g_finite` |
| Claim 3.1 (h), p. 33 | (parenthetical) If also each `uᵢ` is quasi-concave in own action, Prop 20.3 gives a pure NE | `claim_3_1_h` |
| Lemma 33.2, pp. 33-34 | `α*` is a mixed NE iff every pure strategy in the support of each `α*ᵢ` is a best response to `α*₋ᵢ` | `lemma_33_2`, `lemma_33_2_pure`, `lemma_33_2_indifference`, `mem_bestResponse_mixedExtGame_iff`, `mem_bestResponse_mixedExtGame_iff_isBestResponse`, `degenerate_mem_bestResponse_iff` |
| Claim 3.1 (i), p. 34 | Every action in the support of an equilibrium mixed strategy yields the same payoff (the equilibrium payoff) | `claim_3_1_i` |
| Claim 3.1 (j), p. 34 | Infinite action sets: `α*` is a mixed NE iff (i) no action `aᵢ` yields more than `Uᵢ(α*)` against `α*₋ᵢ` and (ii) the actions yielding less have `α*ᵢ`-measure zero | `claim_3_1_j` (bounded measurable payoffs, Borel probability measures, any finite set of players), `claim_3_1_j_core` |
| Claim 3.1 (k), p. 34 | These characterisations rely on expected utility; may fail for other decision theories | listed (verbal) |

## §3.1.2 Examples (pp. 34-36)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.1.2, p. 34 | "The following example illustrates how one can find mixed strategy Nash equilibria of finite games" | listed (verbal) |
| Ex 34.1, p. 34 | BoS (Figure 35.1, project 01 `bosPayoff`) with the payoffs read as vNM utilities | listed (verbal); game `bosPayoff` (project 01) |
| Ex 34.1, pp. 34-35 | The mixed strategy Nash equilibria of BoS are exactly `(e(B), e(B))`, `(e(S), e(S))` and `((2/3, 1/3), (1/3, 2/3))` | `example_34_1`, `example_34_1_iff`, `bosMixedNE`, `bos_expectedPayoff`; tools `isMixedNE_payoffTable_iff`, `isMixedNE_iff_degenerate_deviations`, `expectedPayoff_payoffTable`, `expectedPayoff_payoffTable_dev_zero`, `expectedPayoff_payoffTable_dev_one`, `mix2`, `mix2_apply_zero`, `mixedStrategy_fin_two_ext`, `mixedStrategy_fin_two_one`, `mixedProfile_fin_two_eq_iff` |
| Ex 34.1, p. 34 | "the only nondegenerate mixed strategy Nash equilibrium of the game is `((2/3, 1/3), (1/3, 2/3))`" | `example_34_1_nondegenerate` |
| Ex 34.1, p. 34 (used by Ex 46.1, p. 46) | The mixed strategy Nash equilibrium payoff profiles of BoS are exactly `(2, 1)`, `(1, 2)`, `(2/3, 2/3)` | `bos_mixedNE_payoffs` |
| Claim 3.1 (l), pp. 34-35 | Best response functions in the mixed extension of BoS (Figure 35.1): player 1's unique best response has `α₁(B) = 0` if `α₂(B) < 1/3`, `= 1` if `α₂(B) > 1/3`, every strategy if `α₂(B) = 1/3`; player 2 likewise with threshold `α₁(B) = 2/3` | `claim_3_1_l`, `claim_3_1_l_two` |
| Exr 35.1, p. 35 | Guess the average (`n` people, numbers `{1,…,K}`, prize split among those closest to 2/3 of the average): formulation | `gtaGame`, `gtaPayoff`, `gtaWinners`, `gtaDev`, `gtaDev_eq_dist`, `gtaNum`, `gtaTot` |
| Exr 35.1, p. 35 | The game has a unique mixed strategy NE, and each player's strategy in it is pure (everyone announces 1) | `exercise_35_1`, `exercise_35_1_unique`, `exercise_35_1_isMixedNE`, `exercise_35_1_pure` (corrected: `n ≥ 2`, `K ≥ 1`); proof lemmas `gta_copy_wins`, `gta_lower_gains`; `exercise_35_1_printed_false`, `exercise_35_1_one_player`, `exercise_35_1_K_zero` |
| Exr 35.2, pp. 35-36 | Investment race: formulate as a strategic game (all-pay reading) | `irGame`, `irPayoff`, `irWin`, `exercise_35_2_payoff`, `irPayoff_bounded` |
| Exr 35.2, pp. 35-36 | Find its mixed strategy NE: unique, both investors uniform on `[0, 1]`, payoffs `0` | `exercise_35_2`, `exercise_35_2_isMeasMixedNE`, `exercise_35_2_unique`, `exercise_35_2_payoff_zero`, `irUniformProfile`; lemmas `measDev_ir`, `irW`, `integral_irWin`, `irW_cross`, `irW_self`, `irW_volume`, `ir_ae_of_eqm`, `ir_eq_volume_of_bounds` |
| Exr 35.2 note, p. 36 | The payoff functions are discontinuous, so Glicksberg's result does not apply; nevertheless the game has a mixed strategy NE | `exercise_35_2_discontinuous`, `exercise_35_2_isMeasMixedNE` ("Glicksberg does not apply": listed (verbal); its continuity hypothesis fails) |
| Claim 3.1 (m), p. 36 | Proposition 22.2 applied to a strictly competitive mixed extension with a Nash equilibrium: its Nash equilibria are exactly the pairs of maxminimizers | `claim_3_1_m`, `claim_3_1_m_zeroSum` (instance: every finite zero-sum game), `mixedExt_min_attained₁`, `mixedExt_min_attained₂`; guarantee form for tables `isMixedNE_payoffTable_zeroSum_iff`, `expectedPayoff_of_isMixedNE_zeroSum`, `mixed_wsum_le`, `le_mixed_wsum` |
| Claim 3.1 (n), p. 36 | A strictly competitive game need not have a strictly competitive mixed extension (three outcomes, `a₁ ≻₁ a₂ ≻₁ a₃`, `a₃ ≻₂ a₂ ≻₂ a₁`, both prefer `a₂` to `½a₁ + ½a₃`) | `claim_3_1_n` (payoffs `(2, 3/2, 0)`, `(0, 3/2, 2)`: `scMixU₁`, `scMixU₂`, `scMixPayoff`, `halfOneThree`) |
| Exr 36.1, p. 36 | Formulate Guessing right (`{1, …, K}`, player 2 pays 1 on a match) as a (strictly competitive) strategic game | `guessU`, `guessingRight`, `exercise_36_1_strictlyCompetitive` |
| Exr 36.1, p. 36 | Find its mixed strategy Nash equilibria: the unique one is (uniform, uniform), value `1/K` | `exercise_36_1`, `exercise_36_1_value`, `uniformGuess`, `uniformGuess_apply`, `guessingRight_guarantee` |
| Exr 36.2, p. 36 | Formulate Air strike as a (strictly competitive) strategic game | `airStrikeU`, `airStrike`, `exercise_36_2_strictlyCompetitive`, `airStrike_col`, `airStrike_row`, `airStrike_isMixedNE_iff`, `airStrike_value` |
| Exr 36.2, p. 36 | Mixed NE, regime `v₃ < θ = v₁v₂/(v₁ + v₂)`: unique, A `(v₂, v₁, 0)/(v₁ + v₂)`, B `(v₁, v₂, 0)/(v₁ + v₂)`, value `θ` | `exercise_36_2_a`, `exercise_36_2_a_value`, `airStrikeTheta`, `airStrikeLowA`, `airStrikeLowB`, `airStrike_low_p`, `airStrike_low_q`, `isMixedStrategy_airStrikeLowA`, `isMixedStrategy_airStrikeLowB`, `airStrikeTheta_mul` |
| Exr 36.2, p. 36 | Mixed NE, regime `v₃ > θ`: unique, A `pₖ ∝ 1/vₖ`, B `qₖ = 1 - V/vₖ`, value `V = 2/(1/v₁ + 1/v₂ + 1/v₃)` | `exercise_36_2_b`, `exercise_36_2_b_value`, `airStrikeH`, `airStrikeValue`, `airStrikeHighA`, `airStrikeHighB`, `airStrikeValue_lt`, `airStrike_high_guarantee`, `airStrike_high_p`, `airStrike_high_q` |
| Exr 36.2, p. 36 | Mixed NE, boundary `v₃ = θ`: B's strategy unique `(v₁, v₂, 0)/(v₁ + v₂)`; A's strategies exactly `p₁v₁ = p₂v₂ ≥ p₃v₃`; value `θ` | `exercise_36_2_c`, `exercise_36_2_c_value`, `airStrike_mid_p`; helpers `forall_fin_three_iff`, `fin_three_funext_iff`, `mixedStrategy_fin_three_sum` |
| Exr 36.3, p. 36 | For compact convex `X, Y ⊆ ℝᵏ` there are `x* ∈ X`, `y* ∈ Y` with `x*·y ≤ x*·y* ≤ x·y*` for all `x ∈ X`, `y ∈ Y` (nonempty sets; route A, via Proposition 20.3) | `exercise_36_3`; printed statement (no nonemptiness) false: `exercise_36_3_printed_false` |
| Exr 36.3, p. 36 | Hint, route B: dense sequences, `n × n` strictly competitive games, Propositions 33.1 and 22.2, limit | listed (verbal): alternative proof route, not formalised (route A is proved); its sign slip is recorded in corrections |
| Exr 36.3, p. 36 | "which we use in Exercise 64.2" | listed (verbal), forward reference |

## §3.2.1 Mixed strategies as objects of choice (pp. 37-38)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.2.1, p. 37 | Naive reading: a mixed strategy is a deliberate commitment to a random device (poker bluffs, tax audits, random discounts) | listed (verbal) |
| §3.2.1, p. 37 (ar) | Mixed equilibrium does not capture the motive to randomize; randomization in Matching Pennies is "bizarre"; the tax-audit situation should be a sequential game whose pure strategies are randomizations | listed (verbal) |
| Claim 3.2 (a), p. 38 | (mjo) In a mixed NE each player is indifferent among all mixed strategies whose supports are contained in her equilibrium support | `claim_3_2_a` |
| §3.2.1, p. 38 (mjo) | Indifference among strategies with support in the equilibrium support (claim 3.2 (a)) also afflicts sequential and repeated games | listed (verbal) |
| Claim 3.2 (b), p. 38 (mjo) | In strictly competitive games an equilibrium mixed strategy may strictly maximize the guaranteed payoff, e.g. Matching Pennies: `(1/2, 1/2)` is the unique maxminimizer of the mixed extension (security level 0, `-\|2x(H) - 1\|` in general) and the unique mixed equilibrium is `((1/2, 1/2), (1/2, 1/2))` | `claim_3_2_b`, `matchingPennies_pay2` |
| §3.2.1, p. 38 (mjo) | Harsanyi's argument (§3.2.4) provides relief from the indifference | listed (verbal), forward reference to §3.2.4 |
| §3.2.1, p. 38 (mjo) | Matching Pennies against randomly selected opponents: no way to guess, maximize the guaranteed payoff; tax auditing as a simultaneous game gives the same audit probability as the sequential one | listed (verbal) (no model specified) |

## §3.2.2 Mixed strategy Nash equilibrium as a steady state (pp. 38-39)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.2.2, pp. 38-39 | Mixed NE as a stochastic steady state: players know past frequencies, form beliefs, frequencies stay constant and every action used is optimal; theory explains stochastic regularity | listed (verbal) |
| §3.2.2, p. 39 | Large-population variant: n populations, one player drawn from each; mixed strategies as steady-state population frequencies (reduced form) | listed (verbal) |
| §3.2.2, p. 39 | The steady-state interpretation assumes no detected correlation; removing it leads to correlated equilibrium (§3.3) | listed (verbal) |

## §3.2.3 Mixed strategies as pure strategies in an extended game (pp. 39-41)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.2.3, pp. 39-40 | Actions depending on payoff-irrelevant private information appear random; coin-toss analogy; mixed NE as a steady state reflecting elements missing from the game | listed (verbal) |
| Claim 3.2 (c), p. 40 | BoS with three independent equally likely payoff-irrelevant moods per player: player 1 plays B in moods 1, 2 and S in mood 3, player 2 plays B in mood 1 and S in moods 2, 3; this is a pure strategy equilibrium of the Bayesian game corresponding exactly to `((2/3, 1/3), (1/3, 2/3))` | `claim_3_2_c`, `bosMoodPlay_induces`, `bosMoodPlay`, `moodsProfile`, `thirdMood` |
| Claim 3.2 (d), p. 40 | The construction does not depend on three equally likely moods: independent payoff-irrelevant private types rich enough to generate the required distributions suffice; a type-contingent pure profile `(fⱼ)` with `(fⱼ)_* μⱼ = αⱼ` is a Nash equilibrium of the extended Bayesian game iff `α` is a mixed strategy Nash equilibrium | `claim_3_2_d`, `extendedGame`, `purif_sum_prod_comp`, `purif_typeProb_pos` |
| §3.2.3, p. 40 | The requirement that such an informational structure exist limits the interpretation | listed (verbal) |
| §3.2.3, p. 40 (ar, mjo) | First criticism: deliberate behaviour depending on payoff-irrelevant factors; reply: indifference in the support makes this plausible (claim 3.2 (a)) | listed (verbal) |
| §3.2.3, pp. 40-41 (ar, mjo) | Second criticism: fragility (breakfast, price of eggs); reply: for each random structure a pattern yields the same equilibrium; fragility is lack of strict incentives, addressed by Harsanyi | listed (verbal) |
| §3.2.3, p. 41 (ar, mjo) | Third criticism: the exogenous variables must be specified and rich enough to span all mixed NE; reply: players have access to a multitude of random variables | listed (verbal) |

## §3.2.4 Mixed strategies as pure strategies in a perturbed game (pp. 41-43)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.2.4, pp. 41-42 | Harsanyi's rationale: preferences subject to small random payoff-relevant variations; a mixed equilibrium summarises frequencies over time | listed (verbal) |
| Claim 3.2 (e), pp. 41-42 | The perturbed Bayesian game `G(ε)`: perturbations `εᵢ = (εᵢ(a))_a` with range `[-1, 1]`, independent across players, player `i` observes `εᵢ`, payoff `uᵢ(a) + εᵢ(a)`; pure strategy equilibria; strict optimality of each type | `HarsanyiPerturbation`, `perturbCube`, `PerturbedProfile`, `PerturbedProfile.induced`, `perturbedForm`, `perturbedTypePayoff`, `IsPerturbedEq`, `IsStrictPerturbedEq`, `IsEveryTypeStrictPerturbedEq`, `claim_3_2_e`, `expectedPayoff_perturbedForm` (regularity of densities not imposed; see corrections) |
| Claim 3.2 (e), p. 42 | "Each player has infinitely many types" | `claim_3_2_e_infinite` |
| Claim 3.2 (f), p. 42 | Harsanyi (1973, Thms 2, 7): for almost any game `G` and any admissible `ε*`, almost any mixed NE of `G` is the limit of profiles of pure equilibria of `G(γε*)` (each type strictly optimal) as `γ → 0` | OPEN: statement recorded as `HarsanyiTheorems2And7` (with `IsHarsanyiAdmissible`), not proved; needs genericity of regular equilibria (transversality/Sard over payoff space) and an implicit-function argument for the type-cutoff fixed point near a regular equilibrium. Proved special case: BoS and the games of Exr 42.1 (`exercise_42_1_a`, `exercise_42_1_b`, `exercise_42_1_c`) |
| Claim 3.2 (g), p. 42 | Harsanyi (1973, Thm 5): the limit of any convergent sequence of (profiles of) pure equilibria of `G(γₖε)`, `γₖ → 0`, is a mixed strategy Nash equilibrium of `G` | `claim_3_2_g` (every finite game, every perturbation with values in `[-1, 1]`; strictness and density regularity not needed), `isMixedNE_of_isApproachable`, `tendsto_expectedPayoff_update_degenerate` |
| Claim 3.2 (h), p. 42 | Definition: a mixed strategy equilibrium is *approachable under ε\** | `IsApproachable` (almost every type strictly optimal; see corrections) |
| §3.2.4, p. 42 | "Because of the relative mathematical complexity of these results we do not include proofs" | listed (verbal) |
| Exr 42.1, p. 42 | The perturbations: `δ¹, δ²` independent uniform on `[-1, 1]`, `ε₁(a₁, x) - ε₁(b₁, x) = δ¹`, `ε₂(x, a₂) - ε₂(x, b₂) = δ²` | `IsDiffPerturbation`, `uniformPM`, `tailProb`, `exr421Perturbation`, `isDiffPerturbation_exr421`; equilibria of `G(γε)` are cutoff equilibria: `cutoff_of_isPerturbedEq`, `isCutoffFixedPoint_of_isPerturbedEq`, `IsCutoffFixedPoint`, `exists_strictEq_of_cutoff`, `exists_strictEq_of_fixedPoint`, `cutoffProfile` |
| Exr 42.1 (a), p. 42 | All the equilibria of BoS are approachable under `ε` | `exercise_42_1_a`, `exercise_42_1_a_iff` (approachable iff mixed NE), `bos_fixedPoint_bach`, `bos_fixedPoint_stravinsky`, `bos_fixedPoint_mixed` (interior cutoff equilibrium `((γ+2)/(2γ+3), (γ+1)/(2γ+3))`), `exercise_42_1_a_every_type` (literal "each type" reading fails) |
| Exr 42.1 (b), p. 43 | Game with `uᵢ(a₁, a₂) = 1`, other payoffs 0: only the pure equilibrium `(a₁, a₂)` is approachable | `exercise_42_1_b`, `exercise_42_1_b_eq` (unique equilibrium of `G(γε)` for `γ < 1/2`), `coordGame_isMixedNE_iff` (the NE are `(a₁,a₂)`, `(b₁,b₂)`), `coord_fixedPoint_unique`, `coordGame`, `coordU` |
| Exr 42.1 (c), p. 43 | Zero game: only the equilibrium with `αᵢ(aᵢ) = αᵢ(bᵢ) = 1/2` is approachable | `exercise_42_1_c`, `exercise_42_1_c_eq` (every equilibrium of `G(γε)` induces `(1/2, 1/2)`), `zeroTable_isMixedNE`, `zero_fixedPoint`, `halfProfile` |
| Claim 3.2 (h), p. 43 | Exr 42.1 (c), parenthetical: "Other equilibria are approachable under other perturbations" | `claim_3_2_h` (zero game: every mixed profile is approachable under the perturbation with `δⁱ` uniform on `[αᵢ(aᵢ) - 1, αᵢ(aᵢ)]`), `shiftedLaw`, `diffPerturbation` |
| §3.2.4, p. 43 | After Exr 42.1: random payoff variations induce the right frequencies even though no player tries to randomise | listed (verbal); formal content in `exercise_42_1_a` |
| §3.2.4, p. 43 (mjo) | Harsanyi's result answers the indifference criticism: almost any mixed NE is close to a strict pure equilibrium of any small perturbation | listed (verbal); restates claim 3.2 (f) (OPEN) |

## §3.2.5 Mixed strategies as beliefs (pp. 43-44)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.2.5, p. 43 | Mixed NE as a profile of common beliefs, each support action optimal given the others' beliefs; a steady state of beliefs; elaborated in §5.4 | listed (verbal); formalised as Definition 44.1 (`IsMixedNEBeliefs`) |
| Def 44.1, p. 44 | Beliefs form: every action in the support of `α*ᵢ` is a best response to `α*₋ᵢ` | `IsMixedNEBeliefs`, `definition_44_1` |
| Claim 3.2 (i), p. 44 | Def 44.1 is equivalent to Def 32.3 (Lemma 33.2) | `claim_3_2_i` |
| Claim 3.2 (j), p. 44 | Predictive content of the beliefs interpretation is small: the best responses to equilibrium beliefs include every support action and may include actions outside the support | `claim_3_2_j` (all-zero game `zeroTable`); support part: `lemma_33_2` |

## §3.3 Correlated equilibrium (pp. 44-48)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.3 opener, p. 44 | In §3.2.3 the signals are private and independent; what if they are not? | listed (verbal) |
| Claim 3.3 (a), p. 44 | BoS with a public signal `x`/`y` (prob. 1/2 each): Bach on `x`, Stravinsky on `y` is an equilibrium | `claim_3_3_a`, `coinStructure`, `coinStructure_isCE` |
| Claim 3.3 (b), pp. 44-45 | Partitions `{{x},{y,z}}`, `{{x,y},{z}}`: strategies are pairs of actions; player 1 on `{y,z}` faces `a₂` w.p. `η/(η+ζ)`, `b₂` w.p. `ζ/(η+ζ)` (needs `η+ζ > 0`, unstated) | `claim_3_3_b`, `isInfoMeasurable_split12_iff`, `isInfoMeasurable_split01_iff`, `isPartitionOf_split12`, `isPartitionOf_split01` |
| Def 45.1, p. 45 | Correlated equilibrium `⟨(Ω,π),(𝒫ᵢ),(σᵢ)⟩`: finite `Ω`, probability `π`, partitions `𝒫ᵢ` (O&R/project 01 `IsPartitionOf`), `𝒫ᵢ`-measurable `σᵢ`, inequality (45.2) for every `𝒫ᵢ`-measurable `τᵢ`; any players and action sets | `CorrelatedStructure`, `IsInfoMeasurable`, `CorrelatedStructure.IsCE`, `CorrelatedStructure.definition_45_1`, `CorrelatedStructure.payoff`, `CorrelatedStructure.devPayoff`, `CorrelatedStructure.outcome`, `IsCEPayoffProfile`, `CorrelatedStructure.comap`, `CorrelatedStructure.isCE_comap`, `isCEPayoffProfile_of_isCE`, `partition_exists_mem`, `partition_eq_of_mem` |
| Claim 3.3 (c), p. 45 | The probability space and the partitions are part of the equilibrium, not exogenous | listed (verbal) |
| Claim 3.3 (d), p. 45 | (45.2) for player `i` ⟺ at every state `ω` with `π(ω) > 0`, `σᵢ(ω)` maximizes `Σ_{ω' ∈ Pᵢ(ω)} π(ω') uᵢ(σ₋ᵢ(ω'), ·)` (optimal given `i`'s knowledge) | `claim_3_3_d` |
| §3.3, p. 45 (before Prop 45.3) | The set of correlated equilibria contains the set of mixed strategy Nash equilibria | `isCEPayoffProfile_of_isMixedNE` |
| Prop 45.3, pp. 45-46 | For a mixed NE `α` of a finite game: `Ω = A`, `π(a) = Πⱼαⱼ(aⱼ)`, `𝒫ᵢ = {{a : aᵢ = bᵢ}}`, `σᵢ(a) = aᵢ` is a CE, and the distribution induced by `σᵢ` is `αᵢ` (payoffs `Uᵢ(α)`) | `proposition_45_3`, `canonical`, `productDist`, `productDist_apply`, `CorrelatedStructure.marginal`, `sum_filter_prod_mul`, `expectedPayoff_update_degenerate_eq_sum` |
| Ex 46.1, p. 46 | BoS: mixed NE payoff profiles are exactly `(2,1)`, `(1,2)`, `(2/3,2/3)`; the public-coin CE (`Ω = {x,y}`, `π = (1/2,1/2)`, `𝒫₁ = 𝒫₂ = {{x},{y}}`) yields `(3/2,3/2)`, which is not a mixed NE payoff profile | `example_46_1`, `coinStructure`, `coinStructure_info`, `coinStructure_isCE`, `coinStructure_payoff` (uses `bos_mixedNE_payoffs`) |
| Prop 46.2, p. 46 | Any convex combination of CE payoff profiles of any strategic game is a CE payoff profile (`Ω = ⊔ₖΩᵏ`, `π = λₖπᵏ`, `𝒫ᵢ = ∪ₖ𝒫ᵢᵏ`) | `proposition_46_2`, `proposition_46_2_convex`, `CorrelatedStructure.mixture`, `CorrelatedStructure.isCE_mixture`, `CorrelatedStructure.payoff_mixture` |
| §3.3, p. 46 (after Prop 46.2) | Interpretation: a public random device selects which of the `K` correlated equilibria is played | listed (verbal) (the construction is `CorrelatedStructure.mixture`) |
| Ex 46.3 (i), pp. 46-47 | Fig 47.1 game: the NE payoff profiles are exactly `(2,7)`, `(7,2)` (pure), `(14/3,14/3)` (mixed) | `example_46_3_nash`, `fig47_isMixedNE_iff`, `fig47_expectedPayoff`, `fig47`, `fig47U₁`, `fig47U₂` |
| Ex 46.3 (ii), p. 47 | `Ω = {x,y,z}` uniform, `𝒫₁ = {{x},{y,z}}`, `𝒫₂ = {{x,y},{z}}`, `σ₁ = (B,T,T)`, `σ₂ = (L,L,R)` is a CE with payoff `(5,5)` | `example_46_3_ce`, `fig47Structure` |
| Ex 46.3 (iii), p. 47 | `(5,5)` is outside the convex hull of the NE payoff profiles | `example_46_3_outside` |
| Prop 47.1, p. 47 | Finite game: every outcome distribution of a CE is obtained in a CE with `Ω = A`, `𝒫ᵢ = {{a : aᵢ = bᵢ}}`, `σᵢ(a) = aᵢ`, `π' = σ_*π` (incentive argument missing in the book; supplied) | `proposition_47_1`, `obedient_outcomeDist`, `isCE_canonical_iff`, `CorrelatedStructure.outcomeDist`, `CorrelatedStructure.outcomeDist_apply`, `CorrelatedStructure.sum_outcomeDist_mul`, `CorrelatedStructure.payoff_eq_sum_outcomeDist`, `canonical`, `outcomeDist_canonical` |
| Claim 3.3 (e), p. 47 | When computing CE payoffs one may restrict to `Ω = A`: CE payoff profiles of a finite game = payoffs of distributions on `A` satisfying the obedience constraints | `claim_3_3_e`, `IsObedient`, `isCE_canonical_iff` |
| §3.3, p. 47 (after Prop 47.1) | Such canonical equilibria "may have no natural interpretation" | listed (verbal) |
| §3.3, p. 48 | Def 45.1 assumes a common belief `π`; with different beliefs more equilibrium payoff profiles are possible | listed (verbal) (made precise by `claim_3_3_f`, `claim_3_3_f_not_common`) |
| Claim 3.3 (f), p. 48 | Player 1 sure T1 wins, player 2 sure T2 wins: `(B,B)` if T1 wins, `(S,S)` if T2 wins is an equilibrium of BoS with expected payoff 2 to each (own belief); `(2,2)` is not a CE payoff profile with a common prior | `claim_3_3_f`, `teamBayes` (project 01 `BayesianGame`, individual priors), `teamPrior`, `teamPlan`, `claim_3_3_f_not_common` |
| Claim 3.3 (g), p. 48 | With common priors it cannot be common knowledge that beliefs differ this way (§5.3) | `claim_3_3_g` (two players, finite `Ω`, common prior, partitional information: it is never common knowledge (Def 73.1, `IsCommonKnowledgeAt`) that player 1 assigns probability 1 and player 2 probability 0 to an event); general agreement result `claim_3_3_g_agreement` (Prop 75.1 for any set of individuals; prior need not be normalised or of full support), via `condProbFin_tower`; instances `isPartitionalInfo_singleton`, `isCommonKnowledgeAt_univ`, `claim_3_3_g_instance`; no-information case `claim_3_3_g_trivial` |
| Exr 48.1 (a), p. 48 | Fig 48.1: the pure NE payoff profiles are exactly `(1,0,0)`, `(0,1,0)`, `(0,0,0)` | `exercise_48_1_a`, `fig48_isNE_iff`, `fig48_isNE_tuple3_iff`, `fig48`, `fig48Payoff`, `fig48Act`, `tuple3` |
| Exr 48.1 (b), p. 48 | A CE in which player 3 chooses `B` and players 1, 2 play `(T,L)`, `(B,R)` with equal probabilities (payoff `(2,2,2)`) | `exercise_48_1_b`, `fig48Structure`, `fig48Strategy`, `isPartitionOf_univ`, `isInfoMeasurable_univ_iff` |
| Exr 48.1 (c), p. 48 | Player 3 prefers not to have the coordinating information: informed, the profile of (b) is no longer a CE; uninformed she gets 2 > 0 = her payoff in every pure NE | `exercise_48_1_c`; the "explain" part listed (verbal) |

## §3.4 Evolutionary equilibrium (pp. 48-51)

| Source | Claim | Lean |
| --- | --- | --- |
| §3.4 opener, pp. 48-49 | Evolutionary equilibrium: a single population matched pairwise; behaviour inherited or assigned by mutation, not chosen; survival measured by the expectation of `u(a, b)` under the population distribution | listed (verbal) |
| Claim 3.4 (a), p. 49 | The situation is the symmetric two-player game `⟨{1,2},(B,B),(uᵢ)⟩` with `u₁(a,b) = u(a,b)`, `u₂(a,b) = u(b,a)` (any set `B`) | `claim_3_4_a`, `essGame`, `essPayoffTable`, `essGame_eq_of_isPayoffRep`, `essGame_isNashEquilibrium_iff`, `essGame_isNashEquilibrium_diag_iff`, `essGame_isSymmetricEquilibrium_iff` |
| §3.4, p. 49 | Equilibrium as a steady state in which no mutant can invade; mutants with lower payoff die out | listed (verbal) |
| Claim 3.4 (b), p. 49 | With mutant share `ε`, mutant payoff `(1−ε)u(b,b*) + εu(b,b)`, non-mutant payoff `(1−ε)u(b*,b*) + εu(b*,b)` (expectation under the two-point population distribution) | `claim_3_4_b`, `essMutantPayoff`, `essIncumbentPayoff` |
| Claim 3.4 (c), p. 49 | For every `b ≠ b*` the mutant does worse for all sufficiently small `ε > 0` ⟺ for every `b ≠ b*`, `u(b,b*) < u(b*,b*)` or (`u(b,b*) = u(b*,b*)` and `u(b,b) < u(b*,b)`); the bound on `ε` depends on `b` and cannot in general be uniform | `claim_3_4_c`, `essSmallEps_iff`, `essMutant_lt_iff`, `claim_3_4_c_not_uniform`, `essNatU` |
| Claim 3.4 (d), p. 49 | The two-case condition is equivalent to Definition 49.1 | `claim_3_4_d`, `isESS_iff_invasion` |
| Def 49.1, p. 49 | ESS: `b* ∈ B` with `(b*,b*)` a Nash equilibrium of the symmetric game and `u(b,b) < u(b*,b)` for every best response `b ≠ b*` to `b*` (any set `B`, any `u : B → B → ℝ`) | `IsESS`, `definition_49_1`, `definition_49_1_symmetric`, `IsESS.isNE` |
| Claim 3.4 (e), p. 49 | "As in much of the literature" `B` is the set of mixed strategies over a finite set, `u` extended bilinearly; the mixed extension of the symmetric game is the symmetric game over `Δ(X)` | `claim_3_4_e`, `essMixedPayoff`, `essMixedPayoff_degenerate_left`, `essMixedPayoff_degenerate_right`, `essMixedPayoff_eq_sum_left`, `essMixedPayoff_eq_sum_right`, `mixedExtGame_essPayoffTable`, `isMixedNE_essPayoffTable_iff`, `isMixedNE_essPayoffTable_symm_iff`, `essMixedPayoff_degenerate_eq_of_mem_support` |
| Ex 49.2, Fig 50.1, pp. 49-50 | Hawk-Dove game: `u(D,D) = 1/2`, `u(D,H) = 0`, `u(H,D) = 1`, `u(H,H) = (1−c)/2`; `u(p,q) = (1−q_H)/2 + p_H(1−c q_H)/2` | `hawkDoveESSU`, `hawkDoveESS_payoff`, `hawkDoveESS_dev`, `hawkDoveMixedESS`, `hawkDoveMixedESS_one`, `hawkDoveESS_symNE_iff`, `essFinTwo_payoff`, `essFinTwo_ext_one`, `essFinTwo_bounds`, `essHawk_prob_hawk`, `essDove_prob_hawk` |
| Ex 49.2 (i), p. 50 | `c > 1`: unique symmetric mixed NE, each player using `(1 − 1/c, 1/c)` | `example_49_2_i` |
| Ex 49.2 (ii), p. 50 | `c > 1`: this strategy is the only ESS | `example_49_2_ii` |
| Ex 49.2 (iii), p. 50 | `c > 1`: a population exclusively of hawks is not evolutionarily stable | `example_49_2_iii` |
| Ex 49.2 (iv), p. 50 | `c < 1` (`c > 0`): unique mixed NE (symmetric or not), each player using H | `example_49_2_iv` |
| Ex 49.2 (v), p. 50 | `c < 1`: H is the only ESS | `example_49_2_v` |
| Ex 49.2, `c = 1` (omitted), p. 50 | `c = 1`: H is the only ESS and `(H,H)` the only symmetric mixed NE, but `(H,D)` is also a mixed NE | `example_49_2_c_eq_one` |
| Claim 3.4 (f), p. 50 | For `c > 1` the game of Fig 50.1 has the same structure as Fig 17.2: as an O&R game (preferences) it equals project 01's `hawkDove`, with pure NE `(D,H)`, `(H,D)` | `claim_3_4_f` |
| Claim 3.4 (g), p. 50 | A strict symmetric equilibrium strategy (unique best response to itself) is an ESS | `claim_3_4_g`, `claim_3_4_g_bestResponse` |
| Claim 3.4 (h), p. 50 | Nonstrict equilibrium strategies need not be ESSs: two actions, `u ≡ 1`: every `(b,b)` is a NE, no ESS (also over mixed strategies, and for any constant payoff on any set with two elements) | `claim_3_4_h`, `claim_3_4_h_mixed`, `essConst_noESS` |
| Fig 50.2, p. 50 | The game with rows `(γ,1,−1)`, `(−1,γ,1)`, `(1,−1,γ)`, `0 < γ ≤ 1`; caption: each pure strategy yields a mutant more than the symmetric equilibrium strategy | `rpsESSU`, `rpsESS_payoff`, `rpsESS_payoff_degenerate_left`, `rpsESS_payoff_degenerate_right`, `uniformGuess_three_apply`, `rpsESS_payoff_uniform`, `rpsESS_uniform_degenerate`, `rpsESS_uniform_symNE` (caption: `claim_3_4_j`) |
| Claim 3.4 (i), pp. 50-51 | Unique symmetric mixed NE `(1/3,1/3,1/3)`: true for `0 < γ < 1`, FALSE at `γ = 1` (then `(e_k, e_k)` are symmetric NE too) | `claim_3_4_i`, `rpsESS_symNE_iff`, `rpsESS_symNE_real`, `rpsESS_pos_aux`, `rpsESS_full_aux`, `claim_3_4_i_printed_false`, `claim_3_4_i_gamma_one` |
| Claim 3.4 (j), p. 51 | Equilibrium payoff `γ/3`; a pure mutant gets `γ/3` against a non-mutant, `γ` against a mutant; so `(1/3,1/3,1/3)` is not an ESS (any `γ > 0`) | `claim_3_4_j` |
| Claim 3.4 (k), p. 51 | Not every game with a NE has an ESS: for `0 < γ ≤ 1` the game of Fig 50.2 has a NE and no ESS (no strategy at all, not only the uniform one); the bound `γ ≤ 1` is needed | `claim_3_4_k`, `rpsESS_degenerate_not_ess`, `rpsESS_noESS_real`, `claim_3_4_k_gamma_gt_one` |
| Exr 51.1, p. 51 | Every symmetric two-player game with two pure strategies and pairwise distinct payoffs `u(a,a), u(a,b), u(b,a), u(b,b)` has a mixed ESS; it suffices that `u(a,a) ≠ u(b,a)` and `u(a,b) ≠ u(b,b)`; without such a hypothesis an ESS may fail to exist (`claim_3_4_h_mixed`) | `exercise_51_1`, `exercise_51_1_weak` |

## Notes (pp. 51-52)

| Source | Claim | Lean |
| --- | --- | --- |
| Notes, p. 51 | History: Borel (1921-1927), von Neumann (1928), Nash (1950a, 1951), Aumann (1974) | listed (verbal) |
| Claim Notes (a), p. 51 | von Neumann (1928): every finite strictly competitive game has a mixed NE | `claim_3_notes_a` (zero-sum form, with maxmin = minmax) |
| Notes, p. 51 | ESS due to Maynard Smith and Price; extensions in van Damme (1991, Ch. 9) | listed (verbal) |
| Notes, p. 51 | Sources: large-population model Rosenthal (1979); extended and perturbed games Harsanyi (1973); beliefs interpretation Aumann (1987a); criticism Rubinstein (1991); §3.3 examples Aumann (1974) | listed (verbal) |
| Notes, p. 51 | Our proof of Proposition 33.1 (Nash 1950a) uses Proposition 20.3, i.e. Kakutani | listed (verbal); `proposition_33_1_via_20_3` |
| Claim Notes (b), p. 51 | Nash (1951) proves Proposition 33.1 with Brouwer's fixed point theorem instead of Kakutani's | listed (verbal): the result is `proposition_33_1` / `proposition_33_1_via_20_3`; the Brouwer proof route is not formalised |
| Notes, p. 52 | Exercise 35.1 from Moulin (1986); Exercise 36.3 from Arrow, Barankin and Blackwell (1953); non-expected-utility mixed equilibrium: Crawford (1990) | listed (verbal) |
| Notes, p. 52 | Dynamic adjustment not addressed; evolution and learning literature (Battigalli, Gilli and Molinari 1992) | listed (verbal) |
| Claim Notes (c), p. 52 | Robinson (1951): fictitious play converges to mixed NE in every strictly competitive game | `robinson_theorem` (alias `claim_3_notes_c`) proves `RobinsonTheorem`: in a finite two-player zero-sum game every cluster point of the empirical frequencies of a fictitious play is a mixed NE (corrections 29, 33). Robinson's proof: vector systems `FpSys`, the gap bound `fp_main` (`max U L - min V L ≤ C + εL`, induction on the number of rows plus columns via `FpSys.restrict`, all-eligible blocks via `FpSys.exists_le`, `FpSys.row_elig`, `FpSys.col_elig`), fictitious play as a vector system `fp_isFpSys`, `fp_gap`, `fp_clusterPt_le` |
| Claim Notes (c), p. 52 | Robinson (1951): fictitious play converges to mixed NE in every strictly competitive game | OPEN: statement recorded as `RobinsonTheorem` (zero-sum form, cluster points of beliefs are mixed NE), not proved; Robinson's inductive argument on accumulated payoff vectors is long and not attempted |
| Claim Notes (d), p. 52 | Shapley (1964, §5): fictitious play need not converge in games that are not strictly competitive | `claim_3_notes_d`: in `fpGame` (not strictly competitive: player 1 wants to match, player 2 is indifferent) `fpPlay` is a fictitious play (`fpPlay_isFictitiousPlay`) whose empirical frequencies have a cluster point that is not a mixed NE, so Robinson's conclusion fails (lag estimates `fpB_of_mem`, `fp_card_add`, `fpB_odd_block`, `fpB_even_block`, `fpA_lag`, `fp_mem`, `fp_emp_zero`, `fp_emp_one`). Shapley's own game with strict best responses: OPEN, statement `ShapleyNonConvergence` (empirical frequencies do not converge) with `shapleyGame` (`u₁ = I`, `u₂` the cyclic permutation matrix; Fudenberg-Levine 1998 §2.8's table after relabelling player 2's actions `y ↦ y + 1`), not proved; it needs Shapley's analysis of the best-response cycle with run lengths growing geometrically along every fictitious play from a non-equilibrium start |
