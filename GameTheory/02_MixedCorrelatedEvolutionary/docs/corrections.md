# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative to
`OR.MixedCorrelatedEvolutionary`). Page references are to the printed book (Osborne and Rubinstein,
*A Course in Game Theory*, MIT Press, 1994). Items 7, 12 and 27 are claims false as printed (with
`..._printed_false` theorems), items 6 and 13 are slips, and item 17 shows that a literal reading
fails; the others are departures that make an informal claim precise, supply a missing argument or
state hypotheses explicitly.

1. **p. 32, claim 3.1 (c) and (32.2): stated more generally.** The multilinearity identity and
   (32.2) hold for the payoff of every player `k`, not only for the deviating player `i`
   (`claim_3_1_c`, `claim_3_1_d` take `k`; the book's statements are `k = i`).

2. **p. 33, claim 3.1 (f): example supplied.** The book asserts without an example that some games
   have no mixed strategy Nash equilibrium. We prove it with one player choosing `n ∈ ℕ` with
   payoff `n/(n+1)` (bounded and measurable, so the failure is not an integrability artefact)
   (`claim_3_1_f`).

3. **p. 33, Proposition 33.1: nonempty action sets.** The book's "finite strategic game" includes
   Definition 11.1's nonempty action sets, which our structures (MWG `NormalForm`) do not impose,
   so the hypothesis `[∀ i, Nonempty (A i)]` is explicit in `proposition_33_1` and
   `proposition_33_1_via_20_3`. It is necessary: if some `Aᵢ` is empty there is no mixed strategy
   at all, hence no mixed strategy Nash equilibrium (`proposition_33_1_empty`,
   `isEmpty_mixedStrategy`); `proposition_33_1_iff` states existence iff every `Aᵢ` is nonempty,
   and `proposition_33_1_printed` recovers the printed statement from Definition 11.1
   (`IsStrategicGameData`). Departure of form, not an error.

4. **p. 33, Glicksberg (claim 3.1 (g)) and claim 3.1 (h): nonempty action sets.** Glicksberg's
   theorem and Proposition 20.3 need nonempty action sets (`claim_3_1_h` takes `(T i).Nonempty`, as
   project 01's `proposition_20_3_payoff`); Glicksberg's theorem does not need convexity (compact
   metric action sets suffice). Glicksberg is OPEN; only the finite case is proved
   (`claim_3_1_g_finite`).

5. **p. 34, claim 3.1 (j): hypotheses.** The book states the characterisation for arbitrary
   infinite action sets without conditions. We need the expected payoffs to exist: action sets are
   measurable spaces, mixed strategies are probability measures, and payoffs are bounded and
   measurable (`IsBoundedMeasurablePayoff`); there are finitely many players. Under these
   hypotheses the claim is proved as stated (`claim_3_1_j`). Remark: by Fubini
   (`measPayoff_update_eq_integral`), condition (ii) follows from condition (i)
   (`claim_3_1_j_core`, the reverse direction uses only (i)).

6. **p. 35, Example 34.1 (best response functions): notation slip.** The book writes "if `α₂ = 1/3`
   then ... all of her mixed strategies are best responses"; it means `α₂(B) = 1/3`
   (`claim_3_1_l`). Minor.

7. **p. 35, Exercise 35.1 (Guess the average): `n ≥ 2` and `K ≥ 1`.** The book says "each of n
   people" with no lower bound. With one person she always wins the whole prize, so every mixed
   strategy is a mixed strategy Nash equilibrium (`exercise_35_1_one_player`), and for `K ≥ 2` the
   equilibrium is not unique: `e(1)` and `e(2)` are both equilibria
   (`exercise_35_1_printed_false`). With `K = 0` there is no strategy and no equilibrium
   (`exercise_35_1_K_zero`). The claim is proved for `n ≥ 2`, `K ≥ 1` (`exercise_35_1`,
   `exercise_35_1_unique`, `exercise_35_1_isMixedNE`, `exercise_35_1_pure`). The book gives no
   proof; the naive "lower numbers are always closer" heuristic is false for `n ≥ 3` (nine players
   at 100 and one at 1: the 100s win). Our proof: (a) against any profile of the others, copying
   the other player whose number is closest to `2Σ_{j≠i}aⱼ/(3n-2)` wins (`gta_copy_wins`), so every
   equilibrium support action earns a positive payoff; (b) the highest number `M ≥ 2` in any
   support never wins alone, and lowering it to `M - 1` is weakly better in every realisation and
   makes `i` the sole winner whenever `M` won (`gta_lower_gains`), contradicting Lemma 33.2.
   Existence then follows from Proposition 33.1.

8. **pp. 35-36, Exercise 35.2 (investment race): payoff convention.** The book does not say who
   pays. We use the all-pay reading (both investors lose what they spend, as the "race" intends):
   `uᵢ(x) = 1 - xᵢ` if `xᵢ > xⱼ`, `1/2 - xᵢ` if `xᵢ = xⱼ`, `-xᵢ` if `xᵢ < xⱼ` (`irPayoff`,
   `exercise_35_2_payoff`). Under a "only the winner pays" reading the game is different and is not
   treated. Mixed strategies are Borel probability measures on `[0, 1]`. With this reading the
   answer is complete: the unique mixed strategy Nash equilibrium is (uniform, uniform), payoffs
   `0` (`exercise_35_2`).

9. **p. 36, claim 3.1 (m): setting.** Formalised for finite two-player games with nonempty action
   sets (the setting of the mixed extension, Definition 32.1), with O&R's maxminimizers (Definition
   21.2, project 01) of the mixed extension computed from the expected payoffs `U₁`, `U₂`; the
   minima `min_y Uᵢ` needed to pass from `U₂` to `-U₁` (project 01's `claim_2_5_e_wlog`) are
   attained (`mixedExt_min_attained₁`, `mixedExt_min_attained₂`). Departure of form.

10. **p. 36, Exercise 36.1: `K ≥ 1`.** `{1, …, K}` is formalised as `Fin K` with `[NeZero K]`; for
   `K = 0` there are no strategies. Departure of form.

11. **p. 36, Exercise 36.2: no answer printed.** The book asks to "find its mixed strategy Nash
   equilibria" and prints no answer. With `θ = v₁v₂/(v₁ + v₂)` we prove the full equilibrium set in
   three regimes: `v₃ < θ` (`exercise_36_2_a`: unique, A `(v₂, v₁, 0)/(v₁ + v₂)`, B `(v₁, v₂,
   0)/(v₁ + v₂)`, value `θ`), `v₃ > θ` (`exercise_36_2_b`: unique, A `pₖ ∝ 1/vₖ`, B `qₖ = 1 -
   V/vₖ`, value `V = 2/(1/v₁ + 1/v₂ + 1/v₃)`), and the boundary `v₃ = θ` (`exercise_36_2_c`: B's
   strategy unique, A's equilibrium strategies the segment `p₁v₁ = p₂v₂ ≥ p₃v₃`; value `θ`). The
   derived answer is checked in full by these theorems. Departure of form only.

12. **p. 36, Exercise 36.3: nonempty sets.** The book states the result for "any two compact convex
   subsets `X` and `Y` of `ℝᵏ`". The empty set is compact and convex, and then there is no `x* ∈
   X`, so the printed statement is false (`exercise_36_3_printed_false`, with `X = Y = ∅ ⊆ ℝ¹`).
   True with `X`, `Y` nonempty (`exercise_36_3`, proved by the book's first route: Proposition 20.3
   in MWG's Proposition 8.D.3 form, `nash_exists_of_quasiconcave`).

13. **p. 36, Exercise 36.3, hint (route B): sign.** The hint takes the `n × n` games with `u₁(i, j)
   = xⁱ·yʲ` (player 1 chooses `xⁱ`). An equilibrium `(i*, j*)` of that game satisfies `xⁱ·y^{j*} ≤
   x^{i*}·y^{j*} ≤ x^{i*}·yʲ`, i.e. `x*` *maximizes* `x·y*` and `y*` minimizes `x*·y`, the reverse
   of the required `x*·y ≤ x*·y* ≤ x·y*`. The hint needs `u₁(i, j) = -xⁱ·yʲ` (or player 1 choosing
   from `Y`). Route B is not formalised (route A is); recorded only.

14. **p. 40, claim 3.2 (d).** "Rich enough to create the appropriate random variables" is made
   precise as: independent, payoff-irrelevant types with full-support distributions `μⱼ` and
   type-contingent actions `fⱼ` with `(fⱼ)_* μⱼ = αⱼ`; then `(fⱼ)` is a Nash equilibrium of the
   extended Bayesian game iff `α` is a mixed strategy Nash equilibrium (`claim_3_2_d`). Full
   support is needed for every type to have positive prior probability (Definition 25.1).

15. **p. 41-42, modelling of `G(ε)`.** The Bayesian game with a continuum of types is formalised in
   reduced form: player `i`'s type is the realisation `t ∈ [-1, 1]^A` of `εᵢ`, strategies are
   measurable, and by independence of the `εⱼ` the interim payoff of a type is computed directly
   from the distributions of the others' actions (`perturbedTypePayoff`); project 01's
   `BayesianGame` (PMF priors) cannot carry a continuum of types. Equilibrium requires optimality
   of every type in `[-1, 1]^A` (Definition 26.1).

16. **p. 42, Harsanyi's Theorem 5 (claim 3.2 (g))** holds without the density regularity and
   without strict optimality: `claim_3_2_g` assumes only that the perturbations take values in
   `[-1, 1]` and the profiles are pure equilibria of `G(γₖε)` with `γₖ → 0`. (A generalisation, not
   an error.)

17. **p. 42, "the action chosen by each type is strictly optimal" (claim 3.2 (e)-(h), Exr 42.1
   (a)).** Read literally (every type), the interior mixed equilibrium `((2/3, 1/3), (1/3, 2/3))`
   of BoS is NOT approachable under the perturbation of Exercise 42.1: with a continuum of types
   the cutoff type `δⁱ = τᵢ ∈ [-1, 1]` is indifferent, so in an equilibrium where every type is
   strictly optimal each player's action is pure (`induced_pure_of_everyTypeStrict`,
   `exercise_42_1_a_every_type`). Harsanyi's statement is for almost every type; approachability is
   formalised with strict optimality for almost every type (`IsStrictPerturbedEq`,
   `IsApproachable`), under which Exercise 42.1 (a) holds (`exercise_42_1_a`).

18. **p. 42-43, Exercise 42.1: the perturbation does not satisfy the stated regularity.** `δⁱ`
   uniform on `[-1, 1]` has no continuously differentiable density on ℝ, and the `εᵢ(a)` are
   specified only through the differences `εᵢ(aᵢ, x) - εᵢ(bᵢ, x)`. The perturbation structure
   (`HarsanyiPerturbation`) therefore does not impose the density conditions (they are only needed
   for Harsanyi's Theorems 2 and 7, claim 3.2 (f), OPEN); the exercises are proved for every
   perturbation with the stated differences and arbitrary levels (`IsDiffPerturbation E (fun _ =>
   uniformPM)`), with an instance `exr421Perturbation`.

19. **pp. 44-45, conditional probabilities `η/(η + ζ)`, `ζ/(η + ζ)` (claim 3.3 (b)).** These need
   `η + ζ > 0`, which the book does not state; `claim_3_3_b` assumes it.

20. **pp. 46-47, Examples 46.1 and 46.3: completeness.** "The three mixed strategy Nash equilibrium
   payoff profiles" / "the Nash equilibrium payoff profiles are" assert that these are all of them;
   this is proved (`example_46_1`, via Example 34.1's `bos_mixedNE_payoffs`, and
   `example_46_3_nash`, a new computation of the mixed equilibria of the Figure 47.1 game).

21. **p. 47, Proposition 47.1: missing incentive argument.** The proof only defines the canonical
   structure `Ω' = A`, `π'(a) = π({ω : σ(ω) = a})`, `𝒫'ᵢ = {{a : aᵢ = bᵢ}}`, `σ'ᵢ(a) = aᵢ` and
   asserts that it is a correlated equilibrium. The argument is supplied: apply (45.2) to the
   deviation "play `cᵢ` whenever `σᵢ` says `bᵢ`", which is `𝒫ᵢ`-measurable because `σᵢ` is; this
   gives the obedience constraints for `σ_*π` (`obedient_outcomeDist`), and the canonical structure
   on a distribution is a correlated equilibrium iff the distribution is obedient
   (`isCE_canonical_iff`). Result: `proposition_47_1` (as stated in the book).

22. **p. 47, claim 3.3 (e): obedience form not printed.** The book says one may confine attention
   to equilibria with `Ω = A`; the standard reformulation by obedience constraints `Σ_{a : aᵢ = bᵢ}
   μ(a) uᵢ(a₋ᵢ, cᵢ) ≤ Σ_{a : aᵢ = bᵢ} μ(a) uᵢ(a)` (`IsObedient`) is added and proved equivalent
   (`claim_3_3_e`).

23. **p. 48, claim 3.3 (f): "equilibrium" with different priors is not defined in Chapter 3**
   (Definition 45.1 has a common `π`). It is formalised as a Nash equilibrium (Definition 26.1) of
   a Bayesian game of project 01 with individual priors, in which each player observes the winner
   before acting (actions are plans `winner ↦ action`; types are trivial, which satisfies project
   01's positivity requirement on type probabilities): `claim_3_3_f`. The comparison "additional
   equilibrium payoff profiles" is made precise as `claim_3_3_f_not_common`.

24. **p. 48, claim 3.3 (g)** (with common priors, the beliefs cannot be common knowledge to differ)
   is a forward reference to §5.3; only the special case without individual information is proved
   (`claim_3_3_g_trivial`); the general statement is left to the Chapter 5 project (OPEN here).

25. **p. 49, claim 3.4 (c): the bound on the mutant share depends on the mutant.** "For all values
   of `ε` sufficiently small" is proved with the bound `ε̄` chosen after the mutant `b`
   (`claim_3_4_c`, `isESS_iff_invasion`). A bound that works for all mutants at once need not
   exist: for `essNatU` on `ℕ` the action `0` is an ESS but the bound for the mutant `b` is `1/(b +
   2)` (`claim_3_4_c_not_uniform`). This is a clarification, not an error.

26. **p. 50, Example 49.2: the case `c = 1` is omitted.** The book treats `c > 1` and `c < 1`. At
   `c = 1`, H is weakly dominant: `e(H)` is still the only ESS and `(e(H), e(H))` the only
   symmetric mixed strategy Nash equilibrium. Unlike the case `c < 1`, it is not the only mixed
   strategy Nash equilibrium: `(e(H), e(D))` is another (`example_49_2_c_eq_one`). Part (iv) also
   uses `c > 0` (stated in the example); it is a hypothesis of `example_49_2_iv` and
   `example_49_2_v`.

27. **pp. 50-51, claim 3.4 (i), Figure 50.2 with `0 < γ ≤ 1`.** The book says the game "has a
   unique symmetric mixed strategy Nash equilibrium" `(1/3, 1/3, 1/3)`. This is false at `γ = 1`:
   against `e(k)` the pure payoffs are a permutation of `(γ, −1, 1)`, so for `γ = 1` each `(e(k),
   e(k))` is a symmetric mixed strategy Nash equilibrium (`claim_3_4_i_gamma_one`,
   `claim_3_4_i_printed_false`). The uniqueness holds for `0 < γ < 1` (`claim_3_4_i`). The
   conclusions that `(1/3, 1/3, 1/3)` is not an ESS (`claim_3_4_j`, any `γ > 0`) and that the game
   has no ESS (`claim_3_4_k`) do hold for all `0 < γ ≤ 1`. At `γ = 1` the second needs the extra
   check that no `e(k)` is an ESS (the mutant `e(k − 1)` is a best response to `e(k)` and earns `1
   > −1` against itself), which the book's uniqueness argument skips. For `γ > 1` the pure
   strategies are ESSs (`claim_3_4_k_gamma_gt_one`), so the bound `γ ≤ 1` is needed.

28. **p. 51, Exercise 51.1: hypothesis.** "The payoffs to the four strategy profiles are different"
   is read as `u(a,a)`, `u(a,b)`, `u(b,a)`, `u(b,b)` pairwise distinct (`exercise_51_1`). The proof
   uses only `u(a,a) ≠ u(b,a)` and `u(a,b) ≠ u(b,b)` (`exercise_51_1_weak`). Some hypothesis is
   needed: with a constant payoff there is no ESS (`claim_3_4_h_mixed`).

29. **p. 51, claim Notes (a): "strictly competitive" read as zero-sum.** Von Neumann's theorem is
   formalised for finite two-player zero-sum games (MWG `IsZeroSum2`), with existence of a mixed
   strategy Nash equilibrium and equality of player 1's maxmin and minmax levels over mixed
   strategies (`claim_3_notes_a`). For O&R's Definition 21.1 (strict competitiveness of the
   preferences over pure outcomes) existence is just Proposition 33.1; such a game need not have a
   strictly competitive mixed extension (claim 3.1 (n), `claim_3_1_n`).

30. **p. 33, claim 3.1 (g) (Glicksberg): proved more generally.** The book assumes convex
   compact action sets in a Euclidean space. Convexity is not needed for a mixed strategy
   equilibrium: `glicksberg_compact` proves existence for any nonempty compact second countable
   metrizable action sets with continuous payoffs (mixed strategies the Borel probability
   measures, with the topology of weak convergence), and `claim_3_1_g` states the book's case
   with the convexity hypothesis carried but unused.

31. **p. 48, claim 3.3 (g): the agreement result made precise.** The parenthetical remark refers
   to §5.3 (Proposition 75.1). We prove it for any set of individuals with partitional
   information functions on a finite state space and a common prior `ρ ≥ 0`, which need not be
   normalised or have full support (`claim_3_3_g_agreement`; the conditional probability given
   a null cell is `0`). Common knowledge is Definition 73.1 (membership in every
   `K_{i₁}(⋯K_{i_k}(E)⋯)` with `k ≥ 1`, `IsCommonKnowledgeAt`). The remark itself is
   `claim_3_3_g`: it cannot be common knowledge that player 1 assigns probability 1 and player
   2 probability 0 to the same event.

32. **p. 52, Notes, claim (d) (Shapley): example of our own.** The book cites Shapley (1964,
   §5) for fictitious play failing to approach equilibrium outside strictly competitive games
   and prints no game. We prove the claim with `fpGame` (two actions each, player 1 wants to
   match player 2, player 2 is indifferent) and an explicit fictitious play `fpPlay` whose
   empirical frequencies have a cluster point that is not a mixed strategy Nash equilibrium
   (`claim_3_notes_d`). The example uses player 2's indifference (every action of his is a best
   response); non-convergence in Shapley's game, where best responses are strict, remains OPEN
   (`ShapleyNonConvergence`). `shapleyGame` is `u₁ = I`, `u₂` the cyclic permutation matrix,
   which is Fudenberg and Levine's (1998, §2.8) table after relabelling player 2's actions.

33. **p. 52, Notes, claim (c) (Robinson): "strictly competitive" read as zero-sum.** As in
   correction 29, Robinson's theorem is stated and proved for finite two-player zero-sum games
   (`u₂ = -u₁`; `RobinsonTheorem`, `robinson_theorem`), Robinson's (1951) own setting. Fictitious
   play is read as in `IsFictitiousPlay`: the first actions are arbitrary, and from period 2 on each
   player best-responds to the empirical frequencies of the past play; ties are broken
   arbitrarily. "Converges" is read as: every cluster point of the empirical frequencies is a
   mixed strategy Nash equilibrium (the frequencies themselves need not converge).
