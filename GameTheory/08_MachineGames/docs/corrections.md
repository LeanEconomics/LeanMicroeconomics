# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.MachineGames`). Page references are to the printed book (Osborne and Rubinstein, *A
Course in Game Theory*, MIT Press, 1994), and items are grouped by section in book order.
Claims false as printed, with counterexample theorems: the Derman step of the proof of Lemma
168.2 for infinite action sets (claim 9.3.b, `claim_9_3_b_printed_false`), the set `Aⱼ(q)` as
printed (`claim_9_3_c_book_set_false`), the "only if" of claim 9.3.c at every state
(`claim_9_3_c_printed_false`); Proposition 171.1 as printed (without `ℓ ≥ 1`) is trivially true
(`proposition_171_1_printed_trivial`). The other items make informal claims precise, state
hypotheses explicitly, or give explicit constructions and thresholds for claims the book states
without proof.

Note (no correction). Definition 165.1 requires `≻ᵢ` only when `Uᵢ` rises at equal complexity or
complexity falls at equal `Uᵢ`, while the proof of Lemma 168.2 uses joint monotonicity (`Uᵢ`
weakly up, `c(Mᵢ)` weakly down, one strictly). For a preference ordering on machine profiles the
two are equivalent: any machine can be padded with unreachable states to any larger number of
states without changing anyone's payoff, and the two printed comparisons then chain by
transitivity. The definition is formalised as printed, and Lemmas 168.1, 168.2, 170.1 and
Proposition 171.1 are proved for every machine game satisfying the printed clause
(`printedClause_iff_jointlyMonotone`, `definition_165_1`, `exists_pad`, `pad_act`,
`IsMachineGame.no_better_simpler`).

## §9.2 Complexity and the machine game

1. **"Mᵢ = the set of all finite machines" (p. 165).** Not a set in Lean (state sets range over
   a universe). Departure of form only: `Mᵢ` is `FinMachine A i = Σ n, MMachine A i (Fin n)`,
   with `c = n`; every machine with a finite state set is a `FinMachine` executing the same
   strategy, with complexity its number of states. Theorems: `def_9_2_c`, `relabel_act`,
   `toFinMachine`.

2. **Payoff-only preferences (p. 165).** The book's variant in which "each player cares only
   about his payoff" is not a machine game in the sense of Definition 165.1 (which demands a
   strict preference for fewer states at equal payoff); it is defined separately (`payoffGame`).
   Theorem: `payoffGame_not_isMachineGame`.

3. **Claim 9.2.b (p. 165), the machines implementing the trigger strategies.** The book says the
   conclusion of Proposition 145.2 holds for the payoff-only machine game "since the trigger
   strategies used in the proof of this result can be implemented by finite machines". The
   machine of Exercise 145.1 (project 07 `triggerMachine`) reads whole outcomes, so it is not a
   Chapter 9 machine (whose transitions read only the opponent's action; cf. project 07
   `claim_8_4_d` for grim), and the trigger strategies themselves need not be executable by
   Chapter 9 machines. True: the opponent-reading trigger machines `oppTrigger` (`γ + 1` states)
   generate the same outcome as the trigger strategies against every unilateral deviation, which
   is all the proof needs, so the claim holds as stated (two players, finite action sets).
   Theorems: `claim_9_2_b`, `trigPair_deviation`, `outcome_trigPair`.

4. **Figure 166.1 (p. 166).** Not an error: the Prisoner's Dilemma of Chapter 9 has temptation
   payoff 5, not Chapter 8's 4 (Figure 134.1), so project 07's `pdU` is not reused. Theorems:
   `pd5U`, `figure_166_1` (records the difference), `pd5U_minmax` (minmax 1, re-proved).

5. **Example 166.1 (i) (p. 166), "δ large enough".** Made explicit: the threshold is `1/2`, and
   it is sharp (for `0 ≤ δ < 1/2` always playing `D` gives `5 − 4δ > 3`). The book's statement
   for player 1 is proved for both players. Theorems: `example_166_1_i`,
   `example_166_1_i_sharp`, `example_166_1`.

6. **Example 166.2 (ii)-(iii) (p. 167), the condition on δ.** Not an error: the book's sufficient
   condition `5 + δ + δ² + δ³ < 3 + 3δ + 3δ² + 3δ³` (i.e. `δ + δ² + δ³ > 1`, which holds for
   `δ > 3/5`) is used as the hypothesis. Its strictness is necessary for (iii): when
   `δ + δ² + δ³ = 1` (some `δ ∈ (0, 1)`) the one-state always-`D` machine achieves `Uᵢ(M, M)`,
   so `(M, M)` is not a lexicographic Nash equilibrium. Theorems: `pm_hyp_iff`,
   `example_166_2_ii_delta`, `example_166_2_iii_boundary`.

7. **Example 166.2 (iv) (p. 167), "if the players' preferences do not give too much weight to
   complexity".** Not a precise condition: under Definition 165.1 a preference ordering may
   weight complexity arbitrarily (e.g. additive with large `γ`), so the statement is formalised
   for the two cases the book names: lexicographic preferences, and additive preferences with
   `γ < δ³ · pmGap δ / 3`. Theorems: `example_166_2_iv`, `example_166_2`.

## §9.3 The structure of the equilibria of a machine game

8. **Claim 9.3.b (p. 168), the Derman step of the proof of Lemma 168.2.** The book says that,
   `Mᵢ*` being finite, `max_{sⱼ} Uⱼ(Mᵢ*, sⱼ)` has a solution (Derman 1970), with no restriction
   on the action sets (Chapter 8 allows compact action sets). True for finite action sets of
   `j`: the Bellman operator is a contraction, its fixed point is the value, and an optimal
   stationary policy exists. False in general: with action sets `[0, 1]` (compact), continuous
   payoffs `uₖ(a) = a₀a₁` and a two-state machine that moves to an absorbing state giving `0`
   once player 1 plays `1`, for every `δ ∈ (0, 1)` player 1's payoffs have supremum `1` and no
   strategy attains it. Lemma 168.2 itself is nevertheless true in the book's generality (O&R,
   §8.3, pp. 137-138, to which Chapter 9 refers: compact action sets, continuous preferences,
   payoffs in a bounded set), by a different proof: the equilibrium machines use finitely many
   actions, and in the game restricted to those actions (plus the first `T` actions of any
   deviation) the finite-action argument applies; a deviation gains at most `2Mδᵀ` over its
   truncation, and `T → ∞`. Proved for arbitrary action sets (no topology), `0 ≤ δ < 1`, payoffs
   bounded by `M` (used only for the repeated-game equilibrium; `c(M₁*) = c(M₂*)` needs no bound).
   Theorems: `claim_9_3_b`, `claim_9_3_b_printed_false` (`UI`, `uI`, `trapM`), `lemma_168_2`,
   `lemma_168_2_br`, `lemma_168_2_arbitrary`, `lemma_168_2_arbitrary_complexity`.

9. **The set `Aⱼ(q)` (p. 168).** The book defines `Aⱼ(q)` as the maximisers of
   `uⱼ(fᵢ(q), aⱼ) + δVⱼ(τᵢ(q, aⱼ))` with `Vⱼ(q) = max_{sⱼ} Uⱼ(Mᵢ*(q), sⱼ)`, but `Uⱼ` is
   normalised by `(1 − δ)` (p. 165), so the stage payoff is overweighted. True: `Aⱼ(q)` is the
   argmax of `(1 − δ)uⱼ(fᵢ(q), aⱼ) + δVⱼ(τᵢ(q, aⱼ))` (equivalently of
   `uⱼ + δ/(1 − δ) · Vⱼ∘τᵢ`). Counterexample to the printed set: `δ = 3/4`, player 0's machine
   `bookM` (absorbing punishment unless player 1 plays `1`), payoffs `uB` (`1` for `(0, 0)`,
   `1/2` for `(0, 1)`); the values are `(1/2, 0)`, and the strategy "always `0`" plays from the
   printed `Aⱼ(q)` in every period but is not a best response. Theorems: `brActions`,
   `claim_9_3_c`, `bookObj`, `claim_9_3_c_book_set_false`.

10. **Claim 9.3.c (p. 168), "only if".** The book says a strategy is a best response iff the
    action it plays when player `i`'s machine is in state `q` is in `Aⱼ(q)`. The "only if" holds
    only at the states reached on the strategy's own outcome path, and only for `δ > 0` (for
    `δ = 0` only the first period matters). Counterexample to the printed "only if": in the
    Prisoner's Dilemma of Figure 166.1 with `δ ∈ [1/2, 1)`, "always `C`" is a best response to the
    grim machine, but after a history in which player 1 played `D` the grim machine is in state
    `𝒟` and "always `C`" plays `C ∉ Aⱼ(𝒟) = {D}`. The "if" direction holds for `0 ≤ δ < 1` with
    membership required only along the path. For the same reason the second form of Lemma 168.2
    (`aⱼᵗ ∈ Aⱼ(qᵢᵗ)`) is stated for `δ > 0`. Theorems: `claim_9_3_c`, `claim_9_3_c_if`,
    `claim_9_3_c_printed_false`, `lemma_168_2_br`.

11. **Exercise 169.1 (p. 169), three-player machines.** The book does not define machines or the
    machine game for more than two players. Made precise: a machine of player `i` reads the
    actions of all other players (`NMachine`), and the machine game satisfies the clause of
    Definition 165.1 (`IsNMachineGame`); the example is given for lexicographic preferences
    (`nLexGame`), since under an arbitrary preference ordering satisfying the clause two machines
    with equal payoff and equal complexity may be ranked arbitrarily. Theorem: `exercise_169_1`
    (complexities `(2, 2, 1)`, every `δ ∈ (0, 1)`).

12. **Claim 9.3.f (p. 169), "δ close enough to 1".** Made explicit: for every `k ≥ 2` the pair
    of Figure 169.1 is a Nash equilibrium of the repeated game for every `δ ∈ (9/10, 1)`
    (sufficient, not sharp). Theorems: `claim_9_3_f`, `claim_9_3_f_exists`.

13. **Claim 9.3.h (p. 170), "player 2 can exploit this feature by choosing C in state Q₃".**
    Made precise with an exploiting machine of player 2 (`D` for `k` periods, then `C` for ever;
    `k + 1` states), which against `M₁'` yields `(C, C)` for ever after the introductory phase and
    beats `M₂` for every `δ ∈ (2/3, 1)` (exactly when the cycle value
    `(3 + 3δ + 5δ²)/(1 + δ + δ² + δ³)` is below `3`). Theorem: `claim_9_3_h`.

14. **Lemma 170.1 and Proposition 171.1 (pp. 170-172), arbitrary action sets.** Their proofs
    rest on the Derman step (item 8), which needs finite action sets. They are first proved for
    finite action sets and `0 < δ < 1`, for every machine game of Definition 165.1, and then for
    arbitrary action sets (the book's generality) by reduction: restricted to the finitely many
    actions the equilibrium machines use, the equilibrium is undominated in the sense of
    Definition 165.1, hence a Nash equilibrium of a finite-action machine game (`arbGame`, which
    ranks first whether a profile weakly dominates the equilibrium in `(Uᵢ, c(Mᵢ))`, then
    lexicographically), and the conclusions (states, actions, complexities) carry back. The
    same holds for claims 9.3.k, l and n. Theorems: `lemma_170_1`, `proposition_171_1`,
    `claim_9_3_k`, `claim_9_3_l`, `claim_9_3_n`, `lemma_170_1_arbitrary`,
    `proposition_171_1_arbitrary`, `claim_9_3_k_arbitrary`, `claim_9_3_l_arbitrary`,
    `claim_9_3_n_arbitrary`, `arb_reduce`, `arb_hyp_instance`.

15. **Lemma 170.1 (pp. 170-171), the proof exchanges the players.** The statement is
    "`aᵢᵗ = aᵢˢ` implies `aⱼᵗ = aⱼˢ`"; the proof assumes `aᵢᵗ ≠ aᵢˢ` and `aⱼᵗ = aⱼˢ`, i.e. proves
    the statement with `i` and `j` exchanged (harmless: it is applied to both players). It also
    writes `fⱼ(qᵢᵗ) ∈ Aⱼ(qᵢᵗ)` for `aⱼᵗ ∈ Aⱼ(qᵢᵗ)`, and uses `fⱼ(qᵢˢ)` after `qᵢˢ` is removed.
    Formalised: `lemma_170_1_swapped` (the proof, with the merged machine `strMergeM` playing a
    policy `σ ∈ Aⱼ(·)` that agrees at the two merged states and telling them apart by `i`'s
    action), `lemma_170_1` (the statement). The hypothesis `t ≠ s` is dropped (the case `t = s`
    is trivial).

16. **Claim 9.3.k (p. 171), "two outcomes … form a diagonal pair".** Formalised as: two different
    outcomes on a Nash equilibrium path differ in both players' actions, so with two actions per
    player at most two outcomes appear, and in the Prisoner's Dilemma the path lies in
    `{(C, C), (D, D)}` or in `{(C, D), (D, C)}`. Theorems: `claim_9_3_k`, `claim_9_3_k_pd`.

17. **Proposition 171.1 (p. 171), `ℓ ≥ 1` omitted.** As printed (`ℓ < t*` only) the statement
    holds for every pair of machines (take `t* = 1`, `ℓ = 0`):
    `proposition_171_1_printed_trivial`. True (and what the proof gives): `1 ≤ ℓ < t*`, and
    moreover `c(Mᵢ*) = t* − 1` for both players. Theorem: `proposition_171_1` (Lean
    `T = t* − 1`, `1 ≤ ℓ ≤ T`).

18. **Proposition 171.1, proof of `tⱼ = tᵢ` (p. 172).** The machine omitting `qⱼ^{tᵢ}` "makes a
    transition from `qⱼ^{tᵢ−1}` to `qⱼ^{t*}`", undefined when `tᵢ = 1` (there is no earlier
    state). Fixed: the new machine then starts in `qⱼ^{t*}`. Also made explicit: the omitted
    state is unused because the later player's cycle states recur only among the periods after
    `tᵢ`, and the path repeats with period `t* − tᵢ` from `tᵢ` (by Lemma 170.1). Theorems:
    `str_no_skip`, `str_repeat`, `str_not_nash_of_sim`.

19. **Claim 9.3.n (p. 172), equilibrium after every history.** The refinement is not defined in
    the book; formalised as: for every history `h` the machines started in the states reached
    after `h` form a Nash equilibrium of the machine game (`IsNashAfterEveryHistory`, with the
    instance `strAllD_isNashAfterEveryHistory`). Proved: there is no introductory phase
    (`cycleStart P = 0`). "The set of equilibrium paths is severely restricted" is verbal
    (Exercise 173.2 illustrates it). Theorem: `claim_9_3_n`.

## §9.4 The case of lexicographic preferences

20. **Claims 9.4.b and 9.4.f (pp. 172-173), stated without proof ("it can be shown",
    "precisely"), "δ close to 1".** Proved as stated (preferences lexicographic, the standing
    assumption of §9.4), with explicit machines and thresholds. 9.4.b: for `n_C, n_D ≥ 1` both
    players use a machine with `5(n_C + n_D)` introductory states playing `D`, then the cycle
    `(D, D)^{n_D}(C, C)^{n_C}`, returning to the first state after any deviation; an equilibrium
    for every `δ ∈ (1 − 1/(5(n_C + n_D)), 1)` (the long introductory phase deters deviations from
    `(C, C)`; the book's Figure 173.1 has a shorter one for `n_C = n_D = 1`); `n_C = 0` or
    `n_D = 0` as before. 9.4.f: player 1's machine plays `D` in `n₁` receiving states (restarting
    them when no gift comes) and `C` in `n₂` giving states (no monitoring), player 2's
    symmetrically; an equilibrium for every `δ ∈ (1 − 1/(5(n₁ + n₂)²), 1)`, with no introductory
    phase; the condition `5nᵢ/(n₁ + n₂) > 1` is used to make a receiver prefer to wait for his
    gift. Theorems: `claim_9_4_b` (`lexBP`, `lexBP_isNE`, `lexBP_cycle`, `cyc_isNE_sym`),
    `claim_9_4_f` (`giftGP`, `giftGP_isNE`, `gift_key`); special cases `claim_9_4_b_special`,
    `claim_9_4_f_one_one`.

21. **Exercise 173.1 (a), claims 9.4.d and 9.4.h (p. 173), "δ close enough to 1", "δ large
    enough", "too much weight on complexity".** Made explicit: (a) holds for every
    `δ ∈ (9/10, 1)` (and whenever `1 + δ < δ² + δ³ + δ⁴`); for additive preferences `(M, M)` of
    Figure 173.1 is not an equilibrium for any `γ > 1/2`; the Figure 174.1 pair is an equilibrium
    for every `δ ∈ (1/4, 1)`. Theorems: `exercise_173_1_a`, `lexP_isNE`, `claim_9_4_d`,
    `claim_9_4_h`.

22. **Exercise 173.1 (b) (p. 173), "the transitions in R₁ and R₂ are reversed".** Ambiguous.
    Adopted reading: the labels `C` and `D` of the transitions out of `R₁` and `R₂` are exchanged,
    so `R₁` (now playing `C`) moves to `R₂` on `C` and to `I₁` on `D`, and `R₂` (now playing `D`)
    moves to `R₁` on `D` and to `I₁` on `C` (`lexM2`). Then the pair runs `(D, D)³` followed by
    the cycle `((C, C), (D, D))`, and the one-state machine "always `D`" gives at least the same
    payoff (more for `δ > 0`) with one state, so `(M', M')` is not a Nash equilibrium of any
    machine game of Definition 165.1, for every `δ ∈ [0, 1)` (not only lexicographic, not only δ
    near 1). Theorems: `exercise_173_1_b`, `lexP2_allD`.

23. **Exercise 173.2 (p. 173), scope.** Stated in §9.4 (lexicographic preferences), but proved
    for every machine game of Definition 165.1 with `0 < δ < 1` and finite action sets (the
    proof uses only Lemmas 168.1, 168.2 and claim 9.3.k). Theorem: `exercise_173_2`.

24. **Claim 9.4.g (p. 173).** The hypothesis `n₁ + n₂ > 0` is not needed for the identities
    (division by zero gives `0` on both sides); stated for all `n₁, n₂`. Theorem: `claim_9_4_g`.

25. **Exercise 174.1 (a) (p. 174), preferences.** Not specified in the book; proved for every
    machine game of Definition 165.1, `0 < δ < 1` (via Lemma 170.1). Theorem:
    `exercise_174_1_a`.

26. **Exercise 174.1 (b) (pp. 174-175), "δ large enough".** Proved for every nonempty finite
    sequence over `{(A, A), (B, B)}`, with an explicit threshold: if the sequence contains
    `(A, A)`, both players use a machine with `5p` introductory states playing `B`, then the
    sequence rotated to end in `(A, A)` and cut to its least period `p` (so the machines need all
    their states), returning to the first state after any deviation, for every
    `δ ∈ (1 − 1/(5p), 1)`; otherwise both always play `B`. Theorems: `exercise_174_1_b`,
    `cyc_isNE_sym`, `exercise_174_1_b_special`.

27. **Exercise 174.1 (c) (p. 175), the machine game of the extensive game.** The book does not
    define it. Formalised: machines read the terminal history of each round (`EMachine`, inputs
    `Term174 = Option (Fin 2)`: `B`, or `A` followed by player 2's choice); player 2's output is
    his plan after `A`; preferences lexicographic (the standing assumption of §9.4). "Unique Nash
    equilibrium" holds literally: the unique equilibrium profile is both players' one-state
    machine "always `B`", for every `δ ∈ (0, 1)`. Theorems: `exercise_174_1_c`, `ext_unique`.
