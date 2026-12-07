# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.StrategicGames`). Page references are to the printed book. Items marked "not an error"
record modelling decisions and precisions.

1. **p. 7, "strictly convex".** Undefined in the book; `StrictlyQuasiConcavePref`
   uses Mathlib's `StrictConvex` (open segments in the interior). O&R's `x > y` on `ℝⁿ` (all
   coordinates strictly larger, `CoordGt`) is not Mathlib's `<` (`claim_1_7_a_gt_ne_lt`).

2. **p. 7, nondecreasing (no error).** Stated with `x > y` only; it is Mathlib's `Monotone`
   on a partial order (`claim_1_7_b`). O&R's sequential continuity (p. 7) is stated for
   first-countable spaces when identified with a closed graph (`claim_1_7_g`).

3. **p. 7, partition.** The book's wording (disjoint subsets with union `X`) allows `∅` as a
   member; Mathlib's `Setoid.IsPartition` excludes it. `claim_1_7_i` proves the two agree when
   `∅` is excluded, and that adding `∅` keeps an O&R partition.

4. **p. 7, Pareto notions (implicit claim).** "Strongly Pareto efficient ⇒ Pareto efficient"
   needs `N ≠ ∅`: with no players any `y` satisfies "`yᵢ > xᵢ` for all `i`", so no point is
   Pareto efficient while `x ∈ {x}` is strongly efficient (`claim_1_7_k_empty`). Proved for
   nonempty `N` (`claim_1_7_k`); the converse is false (`claim_1_7_k_converse_false`).

5. **p. 7, probability measure on a countable set.** Defined with finite
   additivity only. On a finite set this is exactly a `PMF` (`claim_1_7_l`), but on a countable
   set it is not: the indicator of a free ultrafilter on `ℕ` (`hyperfilterProb`) is nonnegative,
   finitely additive, of total mass one, gives every point probability zero, and comes from no
   `PMF` (`claim_1_7_l_printed_false`). Countable additivity is needed; we use `PMF`.

6. **Definition 11.1, p. 11 (modelling decision, not an error).** `StrategicGame ι A` does not
   carry the finiteness of `N` or the nonemptiness of the `Aᵢ`; these are hypotheses
   (`[Finite ι]`, `[∀ i, Nonempty (A i)]`) where a proof needs them. `IsStrategicGameData` and
   `definition_11_1` state the printed definition with them. The book's "finite game" (every
   `Aᵢ` finite) is `IsFiniteGame`.

7. **p. 13, payoff function.** The book says `uᵢ` represents `≿ᵢ` "in the sense
   that `uᵢ(a) ≥ uᵢ(b)` whenever `a ≿ᵢ b`" (one direction). This is too weak: every constant
   function satisfies it for every relation, yet a constant does not represent `true ≻ false`
   on `Bool` (`claim_2_1_d_printed_false`, with `PrintedPayoffRep`). We use the `Iff` of §1.4,
   p. 4 (`StrategicGame.IsPayoffRep`, `claim_2_1_d`), and prove that for a preference relation
   the printed condition plus its strict counterpart (`a ≻ b ⇒ u(a) > u(b)`) is equivalent to it
   (`claim_2_1_d_corrected`).

8. **Definitions without decidability.** Definition 14.1 and (15.1) are stated without
   `DecidableEq` (`a ≿ᵢ b` for every `b` with `b₋ᵢ = a₋ᵢ`; best responses through all profiles
   with given `-i` part and `i`-th entry), so that they apply to agent forms with players
   `Σ i, Tᵢ` without extra hypotheses; the printed forms with `(a₋ᵢ, aᵢ)` (`combine`) and
   `Function.update` are `definition_14_1`, `claim_2_2_a`, `isNashEquilibrium_iff_update`,
   `mem_bestResponse_iff_update`. Not a departure in content.

9. **Bridges, not book errors.** MWG's Prisoner's Dilemma (Figure 8.B.1) has different payoffs
   from O&R's Figure 17.1 but represents the same preferences
   (`prisonersDilemma_pref_iff_mwg`); MWG's Matching Pennies (Example 7.B.1) has the players'
   roles exchanged (there player 1 pays on a match; `matchingPenniesPayoff_eq_mwg`).

10. **Example 18.1, p. 18: auction payoffs not stated.** The book describes the allocation and
   payment rules but never the players' preferences. We use the reading of Example 27.1: the
   winner gets `vᵢ - payment`, every other player `0` (`firstPriceU`, `secondPriceU`).

11. **Exercises 18.2 and 18.3 [2], p. 18: `n ≥ 2` is implicit.** The characterisation
   `b₁ = max_{j ≥ 2} bⱼ`, `v₂ ≤ b₁ ≤ v₁` and the inefficient equilibrium need a second player;
   these theorems are stated for `Fin (n + 2)` (`exercise_18_2_1`, `exercise_18_2_1_explicit`,
   `exercise_18_2_2`, `exercise_18_3_2`). With `n = 1` player 1 trivially wins. The
   characterisation itself is correct as usually stated under the lowest-index tie rule: the
   condition `b₁ = max_{j ≥ 2} bⱼ` already forces some `j ≥ 2` to match `b₁`
   (`exercise_18_2_1_explicit` spells this out).

12. **Exercise 18.3 [1], p. 18: "weakly dominant".** The book's inline definition ("at least as
   high ... regardless of the actions of the other players") is weaker than Definition 62.1
   (Chapter 4), which also requires a strict improvement against some profile. We formalise the
   inline notion (`StrategicGame.IsWeaklyDominantAction`, `exercise_18_3_1`; it needs only
   `vᵢ ≥ 0`) and prove the Definition 62.1 strengthening for `n ≥ 2`
   (`exercise_18_3_1_strict`). With a single bidder the strict part fails: every bid wins at
   price `0`, so bidding `v₁` is never strictly better than any other bid
   (`exercise_18_3_1_one_bidder_indifferent`), and the `n = 1` form of
   `exercise_18_3_1_strict` is false (`exercise_18_3_1_strict_one_bidder_false`, with `v₁ = 0`,
   `x = 1`); cf. MWG Chapter 8 correction 10 (`exercise_8_B_3_one_bidder`).

13. **Bids and the price with no other bidder.** Bids are `NNReal`; `highestOtherBid b i` is
   `max_{j ≠ i} bⱼ`, defined as `0` when there is no other player (`n = 1`), a case the book
   does not consider.

14. **Exercise 18.5, p. 18.** The printed claim (one player concedes immediately) is true
   (`exercise_18_5_2`). We also prove the full equilibrium set
   `{(0, t₂) : t₂ ≥ v₁} ∪ {(t₁, 0) : t₁ ≥ v₂}` (`exercise_18_5_2_set`); simultaneous concession,
   including `(0, 0)`, is never an equilibrium (`exercise_18_5_no_tie`), since conceding
   slightly later raises the payoff from `vᵢ/2 - t` to `vᵢ - t`. Not an error.

15. **Example 18.6, p. 19: preferences only ranked across four classes.** The book says each
   person prefers being the unique winner to tying for first place, tying to staying out, and
   staying out to entering and losing, but not how he compares outcomes within a class (a tie
   among two vs three winners; losing at different positions or with different vote shares;
   staying out under different profiles). We assume indifference within each class: the
   preferences are represented by the rank `locRank` (`3`, `2`, `1`, `0`), `exercise_19_1_1`.
   The conclusions of Exercise 19.1 do not depend on this assumption: every deviation used in
   the proofs (and every deviation from `(m, m)` when `n = 2`) moves between classes, so the
   same equilibrium sets result for any preferences that refine the four-class ranking.

16. **Example 18.6, p. 19: primitive is the distribution function, not the density.** We work
   with the distribution function `F` of favourite positions (`IsCitizenCDF`: continuous,
   nondecreasing, strictly increasing on `[0, 1]`, `F 0 = 0`, `F 1 = 1`) and measure sets of
   citizens by the Stieltjes measure of `F` (`citizenMeasure`). This is weaker than the book's
   hypothesis: every density `f` that is continuous and positive on `[0, 1]` with total mass `1`
   gives such an `F` (`isCitizenCDF_of_density`); the book does not say that `f` is continuous,
   and the results hold for every `F` with the listed properties (e.g. the uniform case
   `isCitizenCDF_uniform`, `exercise_19_1_uniform`).

17. **Example 18.6, p. 19: citizens equidistant from two positions.** "Closer to his position than
   to the position of any other candidate" leaves citizens exactly halfway between two distinct
   positions unassigned (`locRegion` uses strict inequality). They form a null set (`F` has no
   atoms), so the votes are `F(right end) - F(left end)` of the region between the midpoints
   (`citizenMeasure_locRegion`). Not an error.

18. **Example 18.6: a candidate alone in the race.** With a single candidate he is the unique
   winner (no other candidate to compare with), as the book's definition of the winner implies.
   Not an error.

19. **Lemma 20.1, p. 20: `X ≠ ∅` missing.** The book takes `X` compact convex and `f(x)`
   nonempty for `x ∈ X`; with `X = ∅` all hypotheses hold vacuously and there is no fixed point
   (`lemma_20_1_printed_false`). `lemma_20_1` and `lemma_20_1_normed` add `X.Nonempty`.
   Proposition 20.3 is unaffected (its `Aᵢ` are nonempty).

20. **Lemma 20.1, p. 20: closed graph.** The printed condition quantifies over sequences
   `xₙ → x`, `yₙ → y` with `yₙ ∈ f(xₙ)`; since `f` is defined on `X` only, we read it with
   `xₙ ∈ X` and `x ∈ X` (`SeqClosedGraph`). For closed (in particular compact) `X` this is
   closedness of the graph of `f` over `X` (`seqClosedGraph_iff`). This reading matters only for
   Exercise 20.2 (i), where `X = [0, ∞)` is closed anyway.

21. **Exercise 20.2: setting (not an error).** All four counterexamples are in `ℝ = ℝ¹` (for (ii)
   `X = {0, 1}` rather than a circle; MWG's `circle_rotation_no_fixedPoint` is the circle
   version). Each example satisfies every other hypothesis of Lemma 20.1 including `X ≠ ∅`, and
   the dropped hypothesis is shown to fail.

22. **Proposition 20.3: setting (not an error).** "Subset of a Euclidean space" is generalised to
   a subset `S i` of any real normed space `V i` (`proposition_20_3`); the Euclidean case is
   `proposition_20_3_euclidean`. Continuity of `≿ᵢ` is O&R's sequential continuity on `A` with the
   product of the subspace topologies. The proof is the book's: Kakutani's theorem on `B`, in
   preference form, without a utility representation.

23. **Claim 2.4 (h), p. 20: "Proposition 20.3 does not apply to any game in which some player
   has finitely many actions" is false for one-point action sets.** A singleton is compact and
   convex: `pointGame` (both players' action set `{0} ⊆ ℝ`) satisfies all the hypotheses
   (`claim_2_4_h_printed_false`). Correct: it does not apply when some `Aᵢ` is finite with at
   least two points (`claim_2_4_h`, via MWG's `footnote_8_5`).

24. **Exercise 20.4, p. 20: `A₁ = A₂`.** Equality of action sets is encoded by giving the game
   the constant action family `fun _ : Fin 2 => α` (`StrategicGame.IsSymmetric`,
   `StrategicGame.IsSymmetricEquilibrium`); all games of §2.3 are encoded this way (both players
   choose from `Fin 2`). Not a departure in content.

25. **Exercise 20.4 [2], p. 21: "only asymmetric equilibria".** Read literally, a symmetric game
   with no Nash equilibrium at all would qualify vacuously. We prove the intended statement:
   Hawk–Dove is a finite symmetric game that *has* Nash equilibria, and none of them is
   symmetric (`exercise_20_4_2`, `exercise_20_4_2_hawkDove`). The first sentence of the exercise
   assumes the hypotheses of Proposition 20.3, which no finite game with two or more actions per
   player satisfies (finite sets are not convex); the requested example is, as the book says, a
   finite game, so it lies outside those hypotheses. Not an error, a precision.

26. **p. 21, Definition 21.2: minima presupposed.** The book writes
   `min_{y ∈ A₂} u₁(x, y)` as if every minimum existed. We define the security level
   `securityLevel₁ N x = ⨅_y u₁(x, y)` in `EReal` (always defined; `⊥` if unbounded below, `⊤` if
   `A₂ = ∅`) and `IsMaxminimizer₁`/`IsMaxminimizer₂` by maximal security level. When the minima
   exist this is the printed definition (`definition_21_2`) and the "guarantee" form
   `∀ x y', ∃ y, u₁(x, y) ≤ u₁(x*, y')` (`isMaxminimizer₁_iff_forall_exists_le`); the guarantee
   form implies maxminimization without any attainment (`isMaxminimizer₁_of_forall_exists_le`).
   Definition 21.2 does not need strict competitiveness and is stated for any two-player payoff
   game (MWG `NormalForm (Fin 2) B`).

27. **p. 21, "zerosum" remark.** A strictly competitive game has *some* representation with
   `u₁ + u₂ = 0` (if `u₁` represents `≿₁`, `-u₁` represents `≿₂`:
   `StrategicGame.isStrictlyCompetitive_iff_represents_neg`), but a strictly competitive payoff
   game need not be zero-sum in its given payoffs: `u₂ = -2u₁` (`scaledPennies 2`) is strictly
   competitive and not zero-sum (`strictlyCompetitive_not_zeroSum`). Not an error, a precision.

28. **Definition 21.2, Lemma 22.1, Proposition 22.2, pp. 21-23: `max`/`min` written as if
   attained**. The book says only on p. 23 that `max`/`min` should then be
   read as `sup`/`inf`. We work with `⨆`/`⨅` in `EReal`, unconditionally. Lemma 22.1 holds
   with no attainment (`lemma_22_1`; attained form `lemma_22_1_attained`). In Proposition 22.2
   (b) the expression `max_x min_y u₁(x, y)` presupposes that `min_y u₁(x, y)` exists for every
   `x`, which a Nash equilibrium does not guarantee; what is true is that the outer maximum is
   attained at `x*` (with the inner minimum attained at `y*`) and the outer minimum of
   `sup_x u₁(x, y)` is attained at `y*` (`proposition_22_2_b`). Proposition 22.2 (c) needs no
   attainment of either side (`proposition_22_2_c`, hypothesis `sup inf = inf sup` in `EReal`).

29. **p. 22: "without loss of generality `u₂ = -u₁`"**. Definition 21.2 is
   in payoff form while Definition 21.1 is in preference form. The WLOG needs maxminimizers to be
   ordinal, which holds when the minima are attained (`claim_2_5_e`, `claim_2_5_e_strictMono`,
   `claim_2_5_e_wlog`) and fails otherwise: in `unattainedPayoff` (`A₁ = A₂ = ℕ`,
   `u₁(0, n) = 0`, `u₁(x, n) = 1/(n+1)` for `x ≠ 0`) the action `0` is a maxminimizer, but not
   after the strictly increasing transformation `jumpAtZero` (`t ↦ t` for `t ≤ 0`, `t + 1` for
   `t > 0`) (`claim_2_5_e_needs_attainment`). Nash equilibria are invariant without any
   condition (`claim_2_5_a`: the game *is* the payoff game `(u₁, -u₁)`).

30. **Exercise 24.1 (a), p. 24: "player 1's payoffs increased such that G′ is strictly
   competitive"**. In a strictly competitive game player 2's payoffs change
   with player 1's (`u₂' = -u₁'` up to representation). The result does not need `G'` to be
   strictly competitive at all: it uses only that `G` has `u₂ = -u₁` and an equilibrium, and that
   player 1 best-responds in `G'` (`exercise_24_1_a`, preference form `exercise_24_1_a_pref`).

31. **Exercise 24.1 (b), p. 24: `|A₁| ≥ 2` needed**. Removing an action from
   a one-action set leaves no strategic game. Our statement allows any set `S ⊆ A₁` of permitted
   actions (`exercise_24_1_b`; the printed case `exercise_24_1_b_remove`); for `S = ∅` there is
   no equilibrium and the statement is vacuous.

32. **p. 25, Definition 25.1: finiteness dropped.** The book requires `N`, `Ω`
   and `Tᵢ` finite, but §3.2.4 and the electronic mail game (§5.5) call games with infinitely
   many types "Bayesian games". `BayesianGame` has arbitrary `ι`, `Ω`, `Tᵢ`; priors are
   probability mass functions (`PMF Ω`, countable support, countably additive, as in item
   5) and preferences are on `PMF (Profile A × Ω)`. The printed (finite) definition
   is `IsBayesianGameData` with `definition_25_1` (positivity stated with the real-valued
   `pmfProb`, as in §1.7).

33. **p. 25, Definition 25.1: nonempty action sets.** Definition 25.1 does
   not require `Aᵢ ≠ ∅`, while Definition 11.1 does; the agent form `G*` of Definition 26.1 is a
   strategic game in the sense of Definition 11.1 only if every `Aᵢ` is nonempty. With finite
   players/types and nonempty `Aᵢ` it is (`BayesianGame.agentForm_isStrategicGameData`); if some
   `Aᵢ` is empty it is not (`BayesianGame.agentForm_not_isStrategicGameData`, using that a prior
   forces `Ω ≠ ∅` and positivity makes `τᵢ` onto). As in item 6, `StrategicGame` itself does not
   carry nonemptiness, so `agentForm` is always defined.

34. **p. 25, claim 2.6 (b): full information (generalisation, not an error).** The book's
   example is `τᵢ(ω) = ω` (so `Tᵢ = Ω`). We prove the conclusion for every one-to-one signal
   function, which contains the book's case: the posterior of `τᵢ(ω)` is the point mass at `ω`
   (`BayesianGame.claim_2_6_b`).

35. **p. 25, claim 2.6 (c): "product measure" (generalisation, not an error).** The book takes
   `pᵢ` a product measure on `Ω = ×ⱼ Tⱼ` (over all players, `N` finite). The general version is
   proved for any prior that is the product of a distribution `ν` of `ωᵢ` and a distribution `ρ`
   of `ω₋ᵢ` (`ν.bind fun t => ρ.map (combine · t)`): the posterior of `tᵢ` is `δ_{tᵢ} ⊗ ρ` and
   its marginal on `×_{j≠i} Tⱼ` equals the prior marginal `ρ` (`BayesianGame.claim_2_6_c`).
   The book's case `pᵢ(ω) = ∏ⱼ μⱼ(ωⱼ)` is of this form and is proved as printed
   (`BayesianGame.claim_2_6_c_product`, with `ρ` the prior marginal of `ω₋ᵢ`).

36. **MWG bridge for Bayesian games.** MWG's primitive (Section 8.E) is a common prior on type
   profiles with payoffs `uᵢ(s, θ)`; O&R's is states, signal functions, individual priors and
   preferences on lotteries. The bridge `BayesianGame.isNashEquilibrium_iff_isBNE` covers the
   common-prior case with `Ω = ×ᵢ Θᵢ`, `τᵢ(θ) = θᵢ`, finitely many players and types, every type
   of positive probability, and expected-payoff preferences. Outside this case (different priors,
   preferences not of expected-payoff form, zero-probability types) there is no MWG counterpart.

37. **Example 27.1, p. 27: positivity of `π`**. The book takes the prior
   `pᵢ(v) = ∏ⱼ π(vⱼ)` for "some probability distribution `π` over `V`". Definition 25.1 requires
   `pᵢ(τᵢ⁻¹(tᵢ)) > 0` for every type `tᵢ ∈ Tᵢ = V`, i.e. `π(v) > 0` for every `v ∈ V`; we assume
   it (`secondPriceBayes`, hypothesis `hν`; `iidPrior_pos`). Valuations are given by a map
   `val : V → ℝ≥0` (the book implicitly takes `V ⊆ ℝ₊`, since bidding the valuation must be an
   action in `Aᵢ = ℝ₊`).

38. **Exercise 27.2, p. 28: "find the Nash equilibria for all possible beliefs"**. The book
   leaves the beliefs unspecified and allows different priors. We take arbitrary priors
   `pᵢ` on the type profiles `Bool × Bool` (positivity per Definition 25.1) and state the
   complete equilibrium set in terms of the four posterior beliefs `qᵢ(t)` that the other player
   prefers Bach (`exercise_27_2_a`). Equilibria are in pure type-contingent actions (Definition
   26.1, `Aᵢ = {B, S}`); mixed strategies are not part of the exercise.

39. **Exercise 28.1, p. 28: positivity of `F`**. The common prior `F ⊗ F`
   satisfies the positivity condition of Definition 25.1 only if `F(s) > 0` for every prize
   `s ∈ S`; we assume it (`exchangeGame`, hypothesis `hF`). The hypothesis `S ⊆ [0, 1]` is not
   needed and dropped (`S` is any finite set of reals).

40. **Exercise 28.1, p. 28: "the highest prize that either player is willing to exchange is the
   smallest possible prize"**. Read "willing to exchange" as
   "chooses Exchange in the equilibrium", the printed claim is TRUE and proved as stated:
   every type that chooses Exchange in a Nash equilibrium holds `min S` (`exercise_28_1_b`;
   consequence: an exchange takes place only between two prizes equal to `min S`,
   `exercise_28_1_b_exchange`). In particular a type `sᵢ > min S` cannot choose Exchange in an
   equilibrium even when the other player never exchanges: the lowest type of the other player
   would then gain `F(sᵢ)(sᵢ - min S) > 0` from exchanging (step 1 of the proof of
   `exercise_28_1_b`). Under the weak reading of "willing" (Exchange is a best response,
   possibly with indifference) the claim is false: the all-Keep profile is a Nash equilibrium in
   which Exchange is a best response for every type of every player, in particular for types
   above `min S` (`exercise_28_1_weak_reading_false`; instance `S = {0, 1}`, uniform `F`,
   `exercise_28_1_instance`). We name this `exercise_28_1_weak_reading_false` rather than
   `exercise_28_1_printed_false`, since the printed claim is true under its natural reading.

41. **Exercise 28.2, p. 28: "the related games in which he knows player 1's type"**. We read
   these as the strategic games with complete information `moreInfoComplete ω`, one for each
   type `ω` of player 1 (`exercise_28_2`). Player 2's payoff in the Bayesian equilibrium is his
   expected payoff `15/4` (it is also `15/4` in each state), against `1` in each
   complete-information equilibrium.

42. **Claim 2.6 (i), p. 29 (Mertens–Zamir)**: not formalised (the book omits the argument);
   recorded OPEN in the source map.
