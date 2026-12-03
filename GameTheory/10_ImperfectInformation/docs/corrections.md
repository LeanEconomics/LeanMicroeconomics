# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.ImperfectInformation`). Page references are to the printed book (Osborne and Rubinstein,
*A Course in Game Theory*, MIT Press, 1994), and items are grouped by section in book order.
Claims false as printed, with counterexample theorems: Exercise 217.2 (a)
(`exercise_217_2_a_printed_false`) and the payoff formula for Figure 214.1 on p. 216
(`fig214_1_payoff_weights_printed_false`); misprint without a theorem of its
own: the experience record `X₁((L, A))` on p. 203. Also false as printed: claim 11.2 (n)
(Exercise 208.1 (b) with chance moves, `claim_11_2_n_printed_false`) and, when chance moves are
allowed, Thompson's converse (claim 11.2 (o), `claim_11_2_o_printed_false`). The other items make
informal claims precise, state hypotheses explicitly (inflation-deflation, superfluous moves at
chance histories, interchange of moves), or record the readings and representations used.

## §11.1: extensive games, strategies, experience records, perfect recall

1. **Experience record of Figure 202.1 (p. 203), misprint.** The book prints
   `X₁((L, A)) = (∅, L, {(L, A), (L, B)})`. The first entry is player 1's information set
   `{∅}` (an information set is a set of histories), not the empty history `∅`; checked on the
   page image. Proved: `X₁((L, A)) = ({∅}, L, {(L, A), (L, B)})` (`claim_11_1_f`).

2. **Probability measures (Definition 200.1, p. 200).** `f_c(·|h)` and the lotteries over `Z` on
   which `≿ᵢ` is defined are "probability measures" on possibly uncountable sets, with no
   σ-algebra given. They are formalised as discrete measures (`PMF`, as in project 05's
   `ChanceGameForm`), and the expected-payoff representation uses project 05's `lotteryExpect`.
   Every result of the chapter concerns finite games, where this is no restriction; the bridge
   to MWG (`ImperfectGameForm.toMWG`) and everything derived from it assume `H` finite and a finite type of actions.

3. **Information partitions (Definition 200.1, p. 200), representation.** The partition `𝓘ᵢ` is
   given by the function `info` (the member of `𝓘ᵢ` containing a history of `i`);
   `ImperfectGameForm.definition_200_1` proves that `infoSets i` is a partition of `{h : P(h) = i}` with `A`
   constant on its members, and `ofPartition`/`infoSets_ofPartition` show that every family of
   partitions satisfying the printed conditions (with nonempty members) arises this way.

4. **Experience records (Exercise 203.2, p. 203), made precise.** `Xᵢ(h)` lists, in order, the
   information sets of `i` at the initial segments `p` of `h` with `P(p) = i` (including `h`
   itself when `i` moves after `h`, as in the book's example) and, for `p` a proper initial
   segment, the action `i` took after `p` (`ImperfectGameForm.experience`, recursion `ImperfectGameForm.exercise_203_2`).

5. **Perfect recall versus MWG (Definition 203.3).** O&R's perfect recall (equal experience
   records, sequences) is equivalent to MWG's `PerfectRecall` (footnote 1, p. 224: no
   information set crossed twice, and condition (ii), which compares only the SETS of earlier
   information sets and actions) with no extra hypothesis: under condition (i), condition (ii)
   for every player forces the information sets to occur in the same order along any two
   histories of one information set (`ImperfectGameForm.past_eq_of_recall`, `ImperfectGameForm.hasPerfectRecall_iff`,
   `ImperfectGameForm.hasPerfectRecall_iff_toMWG`). The direction O&R ⇒ MWG also uses that chance's cells are
   singletons in the bridge.

6. **Figure 203.1, middle (p. 203).** The figure gives no probabilities for chance's moves; the
   formalisation uses `½` each (`fig203_1MidBase`). The failure of perfect recall
   (`claim_11_1_i`) does not depend on them.

## §11.2: principles for the equivalence of extensive games, Exercise 208.1

7. **Inflation-deflation (p. 206), which information set.** The book requires that two histories
   `h, h'` in different members of the union "have subhistories that are in the same
   information set of player `i`" without saying in which game. The formalisation takes the
   information set in the finer game `Γ'` (where `i` acts on the refined information): with
   only "the same information set of `Γ`" the two subhistories could themselves lie in
   different members of the union (absent-mindedness) and `i` could act differently there.
   (`IsInflation.separated`, `claim_11_2_j`.) For one-player games without chance moves the
   condition is automatic (`exercise_208_1_a`).

8. **Addition of a superfluous move (pp. 206-207), chance histories.** The third condition
   ("if both `(h, a, h')` and `(h, b, h')` are nonterminal then they are in the same
   information set") says nothing when they are chance histories, which have no information
   sets. The principle is false if chance moves there with different probabilities (the
   letters agree history by history but their probabilities differ, so `i`'s superfluous move
   changes the outcome lottery). Added hypothesis: then `(h, b, h')` is also a chance history
   with the same probabilities (`IsSuperfluous.chance_eq`, `claim_11_2_k`). The book's
   condition "`(h, a, h')` is terminal iff `(h, b, h')` is terminal" follows from the first
   half of its first condition applied to longer `h'`, and is not stated separately.

9. **Interchange of moves (p. 208), well-definedness.** "Every history of the type `(h', a, b)`
   for `h' ∈ H'` is replaced by `(h', b, a)`" is ambiguous when one member of `H'` is a proper
   initial segment of another, and the construction needs `j ≠ i` (otherwise `(h', a)` would be
   both in `Iᵢ` and `Iⱼ`). Added hypotheses: `i ≠ j` and no member of `H'` is a proper initial
   segment of another (`IsInterchange.ne`, `IsInterchange.prefixFree`). Both hold under
   Thompson's standing assumption (no information set contains `h` and a subhistory) for the
   second, and in the book's example. The new information sets `(Iᵢ \ H') ∪ {(h', b)}` and
   `(Iⱼ \ H'') ∪ H'` are read with the other histories relabelled by the interchange
   (`interRep`), as "replaced" requires.

10. **Exercise 208.1(b) (pp. 208-209), the trivial game.** In a game without any move (`H = {∅}`)
   the empty history is terminal, and no transformation creates a move; the result proved is
   that the decision problem has no nonterminal history other than `∅`
   (`exercise_208_1_b`); `∅` is nonterminal in it whenever the original game has a move.

11. **"Equivalent" as a relation.** The book describes each principle as "`Γ` is equivalent to
   the game `Γ'` that differs from `Γ` only in that …". Each principle is formalised as a
   relation that describes `Γ'` exactly through an explicit correspondence of histories
   (`superIns`, `coalExp`, `interSw`/`interRep`, the identity for inflation-deflation), so any
   game isomorphic to the book's `Γ'` qualifies (names of actions do not matter); for
   coalescing the new action `ab` is named `Sum.inr b`. "Equivalent according to the
   principles" is the equivalence relation they generate (`Equivalent`). Departure in form
   only.

12. **Claims 11.2 (n), (o), (p), pp. 209-211.**
   - (n) "The result [Exercise 208.1(b)] holds even for games with chance moves" is false. In
     `chGame` chance chooses `x ∈ {0, 1}` with probability ½ each and the informed player then
     chooses the letter `y` (perfect information, so no information set contains a history and
     a subhistory). With payoff `w(o) = o` the strategies `y ≡ 0`, `y = x`, `y ≡ 1` have
     expected payoffs `0, ½, 1`, while in a game whose only nonterminal history is `∅` every
     strategy yields a sure letter (two values at most) or is the only strategy. So no such game
     has the reduced strategic form of `chGame` (`claim_11_2_n`), and none is equivalent to it
     (`claim_11_2_n_printed_false`). No natural repair in terms of a single nonterminal history
     exists: no principle creates or removes a chance move (`Equivalent.hasChance_iff`).
   - (o) Thompson's converse, as formalised (`ThompsonConverse`, chance moves allowed, the
     principles as O&R state them, none of which acts on chance moves), is false: the fair coin
     toss `coinGame` with one letter and the game `emptyGame` with no move have the same reduced
     strategic form but are not equivalent (`claim_11_2_o_printed_false`). The version for games
     without chance moves (`ThompsonConverseNoChance`) is stated and left OPEN.
   - (p) The book counts thirteen transformations in Figures 210.1 and 211.1, six of them
     "coalescing moves (six times)". Coalescing as defined on p. 208 acts on a whole information
     set; three applications suffice (player 1's two moves; player 2's moves after her first
     action `ℓ`, then after `r`), so the formalised chain has ten steps (`f210_step1`-
     `f210_step8`, `claim_11_2_p`). The "three superfluous moves" are removed one at a time
     (after `(r, r)`, `(ℓ, ℓ)`, `(ℓ, r)`), through the intermediate games `f210G5a`, `f210G5b`.

## §11.3: framing effects

13. **Claim 11.3 (c) (p. 209), reading.** "In the top game the logic of maxminimizing directs
   her towards using the mixed strategy `(1/2, 1/2)` (since she is informed that chance played
   right)" is formalised as maxminimizing in the zero-sum game that remains after `right`, whose
   payoffs are proved to be player 1's expected payoffs from that history (`claim_11_3_c`).
   Departure in reading only.

## §11.4: mixed and behavioral strategies, Proposition 214.1, Exercise 216.1

14. **Payoff formula for Figure 214.1 (p. 216), misprint.** The book writes the payoff of the
   behavioral strategy assigning probability `p` to `a` as `p · 0 + p · (1 − p) · 1 + (1 − p)² · 0`.
   The weights `p` and `(1 − p)²` are not the probabilities of `(a, a)` and `b`, which are `p²` and
   `1 − p` (p. 214; `claim_11_4_h`, `fig214_1_behavOutcome`); for `0 < p < 1` they differ
   (`fig214_1_payoff_weights_printed_false`). Proved: the payoff is
   `p² · 0 + p(1 − p) · 1 + (1 − p) · 0 = p(1 − p)` (`fig214_1_behavPayoff`). The value `p(1 − p)`,
   maximal `1/4` at `p = 1/2`, is unaffected.

15. **Mixed strategies (Definition 212.1), representation.** Following decision 3, a mixed
   strategy of player `i` is MWG's probability vector on the pure strategies of the MWG tree of the
   (finite) game, which correspond bijectively to O&R's pure strategies (`ImperfectGameForm.toMWGStrategy`);
   `definition_212_1_mixed` restates it as a probability on O&R's pure strategies. Behavioral
   strategies are O&R's, `β : Iᵢ → A → ℝ` (a probability vector on `A(Iᵢ)` at each information set,
   `ImperfectGameForm.IsBehavioral`); "independent" has no separate content and is built into the product formula
   for outcomes (`ImperfectGameForm.claim_11_4_d`).

16. **`π_c` (Claim 11.4.c, p. 213), made precise.** The book's formula
   `O(σ)(h) = ∏_{i ∈ N ∪ {c}} πᵢ(h)` uses `π_c` without defining it (`πᵢ` is defined from the mixed
   strategy `σᵢ`, and chance has none). It is read as the product of chance's probabilities
   `f_c(a | h')` along `h` (`ImperfectGameForm.chanceWeight`, `ImperfectGameForm.chanceWeight_append`).

17. **Outcome equivalence (Claim 11.4.e, p. 214), made precise.** "For every collection of pure
   strategies of the other players the two strategies induce the same outcome": the outcome of a
   mixed `σᵢ` against pure `s₋ᵢ` is `∑ₜ σᵢ(t) O(t, s₋ᵢ)` (`ImperfectGameForm.mixedAgainst`), that of a behavioral `βᵢ`
   is `O(βᵢ, s₋ᵢ)` with the others' pure strategies as degenerate behavioral strategies
   (`ImperfectGameForm.OutcomeEquivalent`).

18. **Proposition 214.1, hypothesis.** The proof uses only that player `i` remembers his
   information sets and actions (MWG's condition (ii) for `i`, `RecallFor i`); this weaker
   version is also proved (`ImperfectGameForm.proposition_214_1_of_recallFor`). Not an error.

## §11.5: Nash equilibrium, Exercises 217.1-217.3

19. **Exercise 217.2 (a) is false as printed (p. 217).** Definition 200.1 allows an information set
   to contain a history and a continuation of it (absent-mindedness, `claim_11_1_b`). Take `Γ₂` =
   Figure 214.1 (no chance moves) with payoff `1` after `(a, b)` and `0` otherwise, and let `Γ₁`
   split its information set `{∅, a}` into `{∅}` and `{a}`. Every pure profile of `Γ₂` yields `0`,
   so every one is a pure Nash equilibrium, while every pure Nash equilibrium of `Γ₁` yields `1`
   (play `a` then `b`); in particular "always `a`", read in `Γ₁`, is not an equilibrium, and no
   equilibrium of `Γ₁` has the outcome of an equilibrium of `Γ₂`
   (`exercise_217_2_a_printed_false`). Proved instead (`ImperfectGameForm.exercise_217_2_a`): if no history of the
   split information set is a proper initial segment of another one (true without
   absent-mindedness, e.g. with perfect recall: `ImperfectGameForm.exercise_217_2_a_of_noAbsentMindedness`), every
   pure equilibrium of `Γ₂`, read in `Γ₁` (the same action at every history), is a pure
   equilibrium of `Γ₁` with the same outcome. The general form `ImperfectGameForm.isPureNE_of_refines` covers any
   refinement of the information partitions (any player, any number of split sets).

20. **Exercise 217.2, "correspond" made precise.** A profile of `Γ₂` corresponds to the profile of
   `Γ₁` taking the same action at every history (`ImperfectGameForm.refineStrategy`); the conclusion is a Nash
   equilibrium in pure strategies of `Γ₁` (hence in mixed strategies), with the same outcome.
   The exercise is formalised for finite games (as all results of the chapter, decision on
   finite games) with nonterminal root, payoffs `vᵢ` on terminal histories, and "player 1"
   generalised to any player. Part (b) (`exercise_217_2_b`) shows that with a chance move the
   conclusion fails even when the added hypothesis of part (a) holds.

21. **Claims 11.5.a-c, preferences.** The book compares outcomes with the preference relations
   `≿ᵢ` on lotteries; these are represented by expected payoffs `uᵢ` (Definition 200.1), and the
   equilibrium notions `ImperfectGameForm.IsMixedNE`, `ImperfectGameForm.IsBehavNE` compare `ImperfectGameForm.mixedPayoff`/`ImperfectGameForm.behavPayoff`. Not an error.

22. **Exercise 217.3, the inventory's answer checked.** The computed equilibrium (holding `L`
   player 1 claims `H` with probability `3/5`, player 2 insists with probability `2/5`, value
   `3/5` to player 1) is correct. The inventory's "unique up to the `H`-type's dominated choice"
   is imprecise: announcing `L` holding `H` is strictly dominated and gets probability zero in
   every equilibrium, so the equilibrium is unique, in behavioral strategies (`exercise_217_3_b`)
   and in mixed strategies (`exercise_217_3_b_mixed`: `3/5 (claim, claim) + 2/5 (claim,
   announce)` against `2/5 insist`). Not a book error.

23. **Exercise 217.1, "assures" made precise.** "Player 1's best behavioral strategy assures her a
   payoff of `1` with probability `1/4`" is proved as a maxmin statement over behavioral
   strategies (`exercise_217_1_a`): some behavioral strategy wins with probability at least `1/4`
   against every behavioral strategy of player 2, and against every behavioral strategy of
   player 1 player 2 can hold her to at most `1/4`. Player 1's payoff is her probability of
   winning. Not an error.
