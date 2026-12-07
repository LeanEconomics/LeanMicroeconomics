# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.StableSetsNucleolus`). Page references are to the printed book (Osborne and Rubinstein,
*A Course in Game Theory*, MIT Press, 1994). Items marked "proof error", "gap" or "false as
printed" are errors in the printed text; the others are departures that make an informal claim
precise, state hypotheses explicitly, record a representation choice, supply a missing example or
give the answer to an exercise the book leaves to the reader.

## Representation

1. **Payoff profiles on a universe (representation).** As in ORCore, a TU game lives on a
   `Finset` of players `N` in a universe `U`, with `v ∅ = 0`, and payoff profiles are functions
   `U → ℝ`; values off `N` are unconstrained, so imputations (like ORCore's core points) are
   determined only on `N`. "The nucleolus is a singleton" (Proposition 288.4) is stated as: the
   nucleolus is nonempty and any two of its points agree on `N` (`proposition_288_4`); it is a
   literal singleton when `N` is the whole finite player type (`proposition_288_4_univ`).
   Likewise the compactness in the proof of Proposition 288.1 is applied to the slice of
   imputations vanishing off `N` (`imputationSlice`), and "`X_{2^|N|−1}` is the nucleolus" holds
   within that slice (`nestedArgmin_eq_nucleolus_inter`). "The single imputation" of Exercise
   289.1 is read the same way (`exercise_289_1_unique`).

## §14.2: stable sets

2. **Claim 14.2 b, p. 278: implicit hypothesis.** Book: the core is the set of imputations to
   which there is no objection (stated after "Since ⟨N, v⟩ is cohesive"; cohesiveness is the
   chapter's standing assumption). True: `⊆` always (`core_subset_undominated`); `⊇` needs
   cohesiveness (`claim_14_2_b`). Counterexample without it: `N = {1,2,3}`, `v({1,2}) = 2`,
   `v(N) = 1`, `v = 0` otherwise; `(1/2, 1/2, 0)` is an undominated imputation but is blocked by
   `{1,2}` (`claim_14_2_b_printed_false`, game `basicNoncohesiveGame`).

3. **Proposition 279.2 (b), p. 279: proof error (incomplete justification; theorem unchanged).**
   Book: "This follows from external stability." External stability alone does not give it.
   Proof that settles it: let `Y ⊆ Y'` be stable and suppose `z ∈ Y' \ Y`. External stability of
   `Y` gives `y ∈ Y` and a coalition `S` with `y ≻_S z`. Since `y ∈ Y ⊆ Y'` and `z ∈ Y'`, this
   contradicts the INTERNAL stability of `Y'`. Hence `Y' ⊆ Y`, so `Y = Y'`; both external
   stability of the smaller set and internal stability of the larger set are used.
   `proposition_279_2_b` (and its abstract version `abstract_eq_of_subset`).

4. **Example 279.3 (b), p. 280: generality (not an error).** The book checks external stability
   of `Y_{i,c}` only for `i = 3`; `example_279_3_b` proves it for every `i`.

5. **Exercise 280.1, p. 280: implicit hypothesis.** Book: for a simple game and a minimal winning
   coalition `T`, the imputations giving 0 to every player outside `T` form a stable set
   (cohesiveness enters only through the standing assumption). True with cohesiveness
   (`exercise_280_1`; it gives `v({i}) = 0` for `i ∉ T`). Counterexample without it:
   `N = {1,2,3}`, `v({1}) = v({2,3}) = v(N) = 1`, `v = 0` otherwise: the game is simple, `{2,3}`
   is minimal winning, the only imputation is `(1,0,0)`, so the set is empty and not externally
   stable (`exercise_280_1_printed_false`, game `basicSimpleNoncohesiveGame`).

6. **Exercise 280.3, p. 280: range of β and the answer (scope note, not an error).** Book:
   `v({1,2}) = β < 1` (no lower bound; the market reading has `β ≥ 0`), and asks for the general
   form of a stable set. Answer (not printed): for `0 ≤ β < 1` the core is
   `{(t, 0, 1−t) : β ≤ t ≤ 1}` (`exercise_280_3_core`) and the stable sets are exactly the sets
   `Y_g = core ∪ {(a, g(a), 1−a−g(a)) : 0 ≤ a ≤ β}` with `g(β) = 0`, `g` nonincreasing and
   `a + g(a)` nondecreasing (`exercise_280_3_a`, `exercise_280_3_b`, `exercise_280_3`; infinitely
   many for `β > 0`, `exercise_280_3_infinite`). For `β ≤ 0` the coalition `{1,2}` never objects,
   the game has the same stable sets as the `β = 0` game, and the unique stable set is the core
   `{(t, 0, 1−t) : 0 ≤ t ≤ 1}` (`exercise_280_3_nonpos`, via `sellerBuyers_dominates_nonpos`).

7. **Exercise 280.5 (b), p. 281: generality (not an error).** The book has two goods; the proof
   (and `exercise_280_5_b`) works for any number `ℓ ≥ 1` of goods. It uses continuity of the
   preferences (ORCore's `pref_cont`) to obtain a `≿₁`-maximal allocation among those that both
   agents weakly prefer to a given one (a compact set; MWG's `bb_exists_maximal`).

## §14.3.1-§14.3.2: the bargaining set and the kernel

8. **Example 282.2, p. 282: gap in the argument (theorem unchanged).** Book: from "for all
   players `i, j, h`, `y_h ≤ 1 − x_j` whenever `y_h < 1 − x_i`" it infers `x_j ≤ x_i` for all
   `i, j`. What is true: an objection of `i` against `j` (necessarily via `{i, h}`, with
   `x_h < y_h < 1 − x_i`) exists iff `x_j > 0` (`example_282_2_objection_iff`), and when
   `x_j = 0` the counterobjection `({j}, 0)` answers every objection; so the inference gives
   `x_j ≤ x_i` only when `x_j > 0` (`majority3_bs_le`). The conclusion survives: some player has
   `x_j ≥ 1/3 > 0`, so every player's payoff is at least that, hence all payoffs are positive and
   then equal (`example_282_2`).

9. **Example 282.3, p. 283: imprecision (theorem unchanged).** Book: "Any objection of player 1
   against player 2 to `x` takes the form `(y, {1, j})`". Objections via the three-player
   coalition `{1, 3, 4}` also exist (for `α > 0`); they are answered by `{2, 3, 4}` whenever
   `α ≤ 1/4`, so the bargaining set is unchanged. The book also checks only the binding pairs;
   `aunt_mem_bs` checks every ordered pair and every objection, and `example_282_3_a` proves the
   stated set `{(1 − 3α, α, α, α) : 1/7 ≤ α ≤ 1/5}`.

10. **Exercise 283.1, p. 283: answer verified (no correction).** The printed answer is correct:
    `exercise_283_1_a` proves bargaining set `= {(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}`,
    with explicit unanswered objections at every asymmetric imputation
    (`market_workers_unanswered`, `market_owners_unanswered`); moreover the kernel equals this
    set (`market_kernel_eq`).

11. **Example 285.2, p. 285: direct argument (generality, not an error).** The book assumes
    `x₁ ≥ x₂ ≥ x₃` not all equal; only `x₁ > x₃` is used (`example_285_2_direct`). Membership of
    `(⅓, ⅓, ⅓)` in the kernel is proved directly rather than from nonemptiness
    (`example_285_2`).

12. **Example 285.3, p. 285: gap (membership; theorem unchanged).** The book argues only
    kernel `⊆ {(2/5, 1/5, 1/5, 1/5)}` and gets equality from the nonemptiness of the kernel
    (Corollary 288.3). `example_285_3` proves membership directly: every coalition has excess at
    most `2/5` there, and each pair `i ≠ j` has a coalition of excess `2/5` containing `j` but
    not `i`.

## §14.3.3: the nucleolus

13. **Lemma 286.2, p. 287: proof error (non sequitur in the second half; theorem unchanged).**
    Book: choose `k*` minimal with `B_k(x) = B_k(y)` for `k < k*` and either
    `e_{k*}(y) < e_{k*}(x)` or `e_{k*}(y) = e_{k*}(x)` and `B_{k*}(y) ≠ B_{k*}(x)` "(and hence
    `|B_{k*}(y)| ≠ |B_{k*}(x)|`)". Different cells can have the same size, so the parenthesis
    does not follow, and the case split is not shown to produce an objection. Proof that settles
    it: suppose `y ∈ X` with `E(y) <_lex E(x)`. Then some coalition has `e(S, y) < e(S, x)`
    (otherwise `e(·, y) ≥ e(·, x)` coalitionwise and `E(y) ≥_lex E(x)`); take such an `S` with
    `e(S, x)` maximal. Every coalition `T` with `e(T, y) > e(T, x)` has `e(T, y) ≤ e(S, x)`:
    otherwise, counting coalitions above each level, `E(x) <_lex E(y)` (`lexLt_of_subset`),
    contradicting asymmetry (`lexLt_asymm`). By linearity of the excess (`excess_midpoint`),
    `z = (x + y)/2` is an imputation (`midpoint_mem_imputations`) with `e(S, z) < e(S, x)`, and
    every `T` with `e(T, z) > e(T, x)` has `e(T, z) < e(S, x)`; so `(S, z)` is an objection to
    `x` with no counterobjection and `x` is not in the nucleolus. `lemma_286_2`,
    `mem_nucleolus_iff`.

14. **Lemma 287.1, p. 287: proof error (reversed inequality; theorem unchanged).** Book: for
    `y = x + ε1_i − ε1_j`, "`e(S, x) < e(S, y)` iff `S` contains `i` but not `j`, and
    `e(S, x) > e(S, y)` iff `S` contains `j` but not `i`". This is reversed. Proof that settles
    it: `y(S) = x(S) + ε` when `i ∈ S ∌ j`, so `e(S, y) = e(S, x) − ε` there;
    `y(S) = x(S) − ε` when `j ∈ S ∌ i`, so `e(S, y) = e(S, x) + ε`; and `e(S, y) = e(S, x)`
    otherwise (`excess_shift`, `lemma_287_1_excess_lt_iff`, `lemma_287_1_excess_gt_iff`). The rest
    of the book's proof uses the correct direction. The smallness needed is
    `0 < ε ≤ x_j − v({j})` (so `y` is an imputation) and `ε < s_ij(x) − s_ji(x)` (so the
    raised excesses stay below the lowered maximum `s_ij(x) − ε`); the proof takes
    `ε = min(x_j − v({j}), (s_ij(x) − s_ji(x))/2)` and obtains `E(y) <_lex E(x)`
    (`lemma_287_1_lexLt`), contradicting Lemma 286.2. `lemma_287_1`.

15. **Propositions 288.1, 288.4 and Corollary 288.3, p. 288: "of any coalitional game" (false as
    printed).** Book: the nucleolus of any game is nonempty (288.1) and a singleton (288.4); the
    bargaining set and kernel of any game are nonempty (288.3). True only when the game has
    imputations (`∑_{i∈N} v({i}) ≤ v(N)`), which the chapter's standing cohesiveness assumption
    supplies but the statements do not. Counterexample `nucexEmptyGame`: `N = {1, 2}`,
    `v({1}) = v({2}) = v(N) = 1` has no imputations (`nucexEmptyGame_imputations`), so its
    nucleolus, kernel and bargaining set are empty (`proposition_288_1_printed_false`,
    `corollary_288_3_printed_false`, `proposition_288_4_printed_false`). Proof of the corrected
    statements: with `X ≠ ∅`, the imputations vanishing off `N` form a nonempty compact convex
    set; each `E_k` is continuous by (288.2) (`eq_288_2`, `continuous_excessCoord`), so the
    nested argmins `X_{k+1} = argmin_{X_k} E_{k+1}` are nonempty and compact
    (`nestedArgmin_isCompact_nonempty`) and the last one consists of lexicographic minimisers,
    which lie in the nucleolus by Lemma 286.2 (`nestedArgmin_subset_nucleolus`); the bargaining
    set and kernel then contain the nucleolus by Lemmas 285.1 and 287.1; uniqueness on `N`
    follows from the midpoint argument (`lexLt_midpoint`, `nucleolus_eq_on_N`). Corrected:
    `proposition_288_1`, `corollary_288_3`, `proposition_288_4` (hypothesis
    `(imputations G).Nonempty`), and `proposition_288_1_cohesive`, `corollary_288_3_cohesive`,
    `proposition_288_4_cohesive`.

16. **Claim 14.3 o, p. 288: missing example.** Book: "the same is true of the kernel" (it may
    contain many imputations) without an example. Supplied: the kernel of the market of
    Exercise 283.1 equals its bargaining set and is infinite (`claim_14_3_o`,
    `market_kernel_eq`).

17. **Exercise 289.1, p. 289: hypotheses (departure, not an error).** Stated for `f : ℕ → ℝ` with
    nonincreasing increments and `f(w − 1) ≤ f(w)` (`exercise_289_1`), as ORCore's Exercise
    259.3; the book's `f(0) = 0` is not needed. The book's real form (`f` concave and
    nondecreasing on `ℝ₊`) is `exercise_289_1_concave`. Uniqueness on `N`:
    `exercise_289_1_unique` (item 1).

18. **Exercise 289.2, p. 289: degenerate case `w(N) = 0` (false as printed).** Book: the
    nucleolus of a zerosum homogeneous weighted majority game with `wᵢ = 0` for players in no
    minimal winning coalition consists of `x = w / w(N)`. With one player, `w = 0` and `q = 0`
    all hypotheses hold (`v({1}) = 1`), the nucleolus gives the player `1`, but
    `w / w(N) = 0/0` (`= 0` in Lean) is not an imputation: `exercise_289_2_printed_false`. The
    true statement needs `q > 0` (then `w(N) ≥ q > 0`); `q > 0` is automatic when `|N| ≥ 2`
    (`wm_q_pos`). Corrected: `exercise_289_2` (hypothesis `0 < q`).

19. **Exercise 289.2, p. 289: general case (proof route; not a book error).** With `q > 0` the
    exercise is proved in general (`exercise_289_2`). The key step is the least core condition
    `WMLeastCoreUnique` (every imputation `y` with `y(M) ≥ q / w(N)` for all minimal winning `M`
    equals `x = w / w(N)` on `N`), proved from the hypotheses: `wm_leastCoreUnique`. If
    `yᵢ < xᵢ` for some `i`, take such an `i` of least weight; then `wᵢ > 0`, so `i` is in a
    minimal winning `M`; `N \ (M \ {i})` wins (zerosum) and contains a minimal winning `M'`
    with `M ∩ M' = {i}` (as `N \ M` loses, `w(N) < 2q`); the remaining players
    `K = N \ (M ∪ M')` have total weight `wᵢ - (2q - w(N)) < wᵢ`, so `y ≥ x` on `K`, and
    summing `y(N) = x(N)` over `M`, `M'`, `K` gives `yᵢ ≥ xᵢ`. Then objections are countered as
    in Definition 286.1 (`wm_mem_nucleolus`). Instance: weights `(2, 1, 1, 1)`, quota `3`
    (`exercise_289_2_aunt`), the aunt game (`wmAunt_eq`), giving `aunt_nucleolus` and
    `aunt_nucleolus_eq_kernel`.

20. **Exercise 289.2, p. 289: representation (departure).** `v ∅ = 0` (ORCore's normalisation)
    even if `q ≤ 0`; zerosum is ORCore's `v(S) + v(N \ S) = v(N)`, equivalent for simple games
    to O&R's "either `v(S) = 1` or `v(N \ S) = 1`, but not both" (`isZerosum_iff_of_isSimple`).

21. **MWG bridge (MWG Exercise 22.F.5 vs O&R Definition 286.1).** MWG's `IsNucleolus`
    (`MWG.WelfareBargaining`) lexicographically minimises only the three two-player excesses,
    ignoring the singleton excesses `−uᵢ`; it equals the O&R nucleolus when
    `Σ_k v(N∖{k}) ≥ 2 v(N)` (`isNucleolus_iff_mem_nucleolus`, `nucleolus_ofMWG3_eq`; instance
    `bridgeMajGame`) but not in general: `bridgeFailGame` (`v(N) = 1`,
    `v({2,3}) = v({1,3}) = 1/2`, `v({1,2}) = 1/5`) has MWG nucleolus `(7/30, 7/30, 8/15)` and O&R
    nucleolus `{(1/4, 1/4, 1/2)}` (`isNucleolus_not_mem_nucleolus`, `bridgeFail_nucleolus`).
