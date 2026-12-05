# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.SequentialEquilibrium`). Page references are to the printed book (Osborne and Rubinstein,
*A Course in Game Theory*, MIT Press, 1994), and items are grouped by section in book order.
False as printed, with counterexample theorems: consistency, sequential equilibrium and their
existence when a chance move has probability zero (claim 12.2.k, Proposition 251.2, Corollary
253.2: `proposition_251_2_printed_false`, `corollary_253_2_printed_false`), the consistency
sequence for Figure 220.1 (`claim_12_2_n_printed_false`) and the consistency sequence for
Selten's horse (`example_225_2_printed_false`); misprinted cross-reference: "Proposition 249.1" on
p. 225. The other items make informal claims precise, state hypotheses explicitly or record the
readings and representations used.

## §12.1-§12.2: assessments, sequential rationality, consistency, sequential equilibrium

1. **Chance moves of zero probability (Definition 224.2, p. 224; Definition 225.1, p. 225; claim
   p. 225 "every finite extensive game with perfect recall has a sequential equilibrium").**
   Definition 200.1 allows `f_c(a | h) = 0` for an available action `a`; then an information set
   reached only through such an action has probability zero under every completely mixed `βⁿ`,
   Bayes' rule does not determine `μⁿ` there, and (with the convention `0/0 = 0` used here and in
   MWG) no assessment is consistent. The book implicitly assumes chance moves of full support. We
   add the explicit hypothesis `ChanceFullSupport` (equivalent to MWG's `NatureFullSupport`,
   `chanceFullSupport_iff`) where it is needed: the equivalences with MWG's consistency and
   sequential equilibrium (`definition_224_2`, `definition_225_1`; the direction MWG ⇒ O&R,
   `isConsistentAssessment_of_toMWG`, needs no hypothesis) and existence (`claim_12_2_k`). The
   counterexample to the unrestricted existence claim is the SE part of Corollary 253.2
   (`corollary_253_2_printed_false`). `claim_12_2_l` (SE ⇒ Nash) holds without it.

2. **Cross-reference (p. 225).** "We show later (Proposition 249.1) that every finite extensive
   game with perfect recall has a sequential equilibrium": the result is Corollary 253.2
   (Proposition 249.1 with Proposition 251.2). Wording only; `claim_12_2_k`.

3. **Formula for `O(β, μ | I)` (p. 223).** The product writes `β_{P(a¹,…,aᵏ)}` also at histories of
   chance, where the factor is `f_c(aᵏ⁺¹ | a¹,…,aᵏ)`. Formalised with chance factors
   (`pathProb_append_chance`). `condOutcome` is defined as the sum over the subhistories of `h*`
   in `I`; with perfect recall (indeed with no absent-mindedness, `claim_12_2_e_of_noAbsentMinded`)
   at most one term is nonzero and the book's two-case formula holds (`condOutcome_of_prefix`,
   `condOutcome_of_no_prefix`).

4. **Claims 12.2.e, 12.2.f (p. 223).** "Perfect recall implies at most one subhistory of `h*` in
   `I`" and "the histories `(a¹…aᵏ)`, `L ≤ k < K`, lie in different information sets" need only no
   absent-mindedness (`claim_12_2_e_of_noAbsentMinded`, `claim_12_2_f_of_noAbsentMinded`); the
   printed versions are `claim_12_2_e`, `claim_12_2_f`.

5. **Definition 224.1 (p. 224)** is stated for arbitrary extensive games with preferences on
   lotteries. Formalised for finite games with the expected-payoff representation of Definition
   200.1 (project 10's convention), `IsSeqRational`.


## §12.1-§12.2: Figures 219.1-227.1, Examples 223.1, 225.2, 226.2, Exercise 226.1

6. **Consistency sequence for Figure 220.1 (p. 225, claim 12.2.n).** The book shows that
   `(β₁(L) = 1, β₂(R) = 1, μ({M, R})(M) = α)` is consistent for every `α ∈ [0, 1]` by the sequence
   `β₁ᵉ = (1 - ε, αε, (1 - α)ε)`, `β₂ᵉ = (ε, 1 - ε)`. For `α = 1` (in the range `α ≥ 1/2` of the
   sequential equilibria) and for `α = 0` this sequence gives probability zero to `R`, resp. `M`, so it
   is not completely mixed (`claim_12_2_n_printed_false`; for `0 < α < 1` it works,
   `claim_12_2_n_printed_interior`). The claim is true: `claim_12_2_n`, through the corrected sequence
   `triSeq` (player 1 trembles to `M` and `R` in the ratio `aₑ : 1 - aₑ` with
   `aₑ = (1 - ε) α + ε/2 ∈ (0, 1)`, `aₑ → α`; `tri_isConsistent_iff`). `claim_12_2_o` proves the
   sequential rationality statement as an equivalence (`α ≥ 1/2` is also necessary).

7. **Consistency sequence for Selten's horse (Example 225.2, p. 226).** The book prints
   `β₂ᵉ(C)(c) = 2ε/(1 - ε)`; then `β₂ᵉ(c) → 0`, so the sequence does not converge to an equilibrium of
   the second type (`β₂(c) = 1`) (`example_225_2_printed_false`, for every `ε → 0`). The tremble
   belongs to `d`: `β₂ᵉ(C)(d) = 2ε/(1 - ε)` gives `μᵉ(I)(D) = ε/(ε + 2ε) = 1/3` exactly (as on p. 252
   for Example 252.1). We also need `2ε/(1 - ε) < 1`, i.e. `ε < 1/3` (a tail of the sequence); the
   sequence `horseSeq` uses `δₙ = εₙ/2 ≤ 1/4` (`example_225_2_type2`). The book's
   `β₃ᵉ(R) = β₃(R) - ε` is kept (completely mixed since `β₃(R) ≥ 3/4`).

8. **Example 226.2: coalescing (p. 226).** Project 10's principle of coalescing (`IsCoalescing`)
   produces a game on the actions `A ⊕ A`; `Γ₁` is formalised twice: as `triForm` with payoffs `w227`
   (where its sequential equilibrium is computed, `example_226_2_gamma1`) and as `coalG1Form`, the
   coalesced `Γ₂` (`example_226_2_coalescing`); `example_226_2_iso` shows the two are the same game up
   to renaming the actions. Representation only.

9. **Example 223.1 (p. 223).** Figure 224.1 is a game form without payoffs; `example_223_1` holds for
   every payoff function. "A profile that generates the belief `μ(I)`" is read as: its Bayes beliefs
   (with MWG's convention `0/0 = 0`) give positive probability to `(A, C)` and to `(B, C)`.
   Representation only.

10. **Generalisations (not errors).** `example_225_2_type1` assumes only `β₂(c) ≥ 1/3` and `β₃(L) = 1`
   (not `β₁(D) = 1`); `claim_12_1_c` proves that `L` is strictly better than `R` for every belief.


## §12.2: the one deviation property (Exercise 227.1), perfect information

11. **Chance moves of full support in Exercise 227.1 (p. 227).** Both parts use consistency
   (Definition 224.2), which the book implicitly states for chance moves of full support (see the
   correction on Definition 224.2). `exercise_227_1_a` and `exercise_227_1_b` carry the explicit
   hypothesis `ChanceFullSupport` (it gives positive probability to every history under a
   completely mixed profile, used for the Bayes propagation `mwg_propagate` and for MWG's
   `oneShot_consistent`). Part (a) is proved for every history with a subhistory in `Iᵢ'`, not only
   terminal ones; `Pr(β', μ | Iᵢ)(Iᵢ')` is formalised as `∑_{h' ∈ Iᵢ'} O(β', μ | Iᵢ)(h')`
   (`condReachProb`).

12. **Claim 12.2.m (p. 225), "in an extensive game with perfect information `(β, μ)` is a
   sequential equilibrium iff `β` is a subgame perfect equilibrium".** (i) The direction SPE ⇒ SE
   needs chance moves of full support: if a history of a player is reached only through a chance
   action with `f_c(a | h) = 0`, no assessment is consistent (Bayes beliefs are `0` there along
   every completely mixed sequence, correction on Definition 224.2), while a subgame perfect
   equilibrium exists (project 05's `exercise_102_1_2`). Proved with `ChanceFullSupport`:
   `claim_12_2_m_of_spne`, `claim_12_2_m`, `claim_12_2_m_pure`. The direction SE ⇒ SPE holds with
   no hypothesis on chance (`claim_12_2_m_spne`). (ii) O&R define subgame perfection for pure
   strategies (Definition 97.2, §6.3.1); for a profile of behavioral strategies we use MWG's
   subgame perfect Nash equilibrium (Definition 9.B.2, `IsSPNE`) on the tree of the game, and for
   pure profiles we prove the statement with project 05's `ChanceGame.IsSubgamePerfect`
   (`claim_12_2_m_pure`).


## §12.2: structural consistency, Examples 228.2, 229.2, 230.1, Exercise 229.1

13. **Definition 228.1 (p. 228), representation.** "A strategy profile `β`" is a profile of
   behavioral strategies; "`I` is reached with positive probability under `β`" is
   `0 < ∑_{h ∈ I} O(β)(h)` (`infoReachProb`); `μ(I)` "derived from `β` using Bayes' rule" is
   `μ(I)(h) = bayesBeliefs β I h` for `h ∈ I`. The definition (`IsStructurallyConsistent`) is stated
   for every game form; O&R assume perfect recall, which the definition does not use.

14. **Example 228.2 (p. 229), "an assessment in which `μ(I₃)` takes this form is consistent if and
   only if `γ = 1/2`".** Consistency also fixes player 2's belief: `I₂` is reached, so Bayes' rule
   gives `μ(I₂)(R) = 1`. `example_228_2_consistent` states the equivalence with both conditions
   (`μ(I₃)(L, R) = 1/2` and `μ(I₂)(R) = 1`) for every Nash equilibrium `β`. Generalisations:
   `example_228_2_seqEquilibrium` classifies all sequential equilibria;
   `example_228_2_not_structurallyConsistent` holds for every belief with `μ(I₃)(L, L) = 0` and
   positive probability on `(L, R)` and `(R, L)`.

15. **Exercise 229.1 (p. 229), notation.** The text writes `S`, Figure 229.1 `s`. Actions are encoded
   in `Fin 3` (`s = 0`, `c = e = 1` for players 1 and 3, who cannot take `2`; `ℓ = 0`, `r = 1`,
   `d = 2` for player 2; chance `a = 0`, `b = 1`). "Three sequential equilibria in pure strategies"
   is proved as a classification: a pure profile with some belief system is a sequential
   equilibrium iff it is `(s, d, s)`, `(c, ℓ, e)` or `(c, r, e)`, and then the beliefs are unique
   (`μ₁(a) = 1`, `μ₂(a, c) = 1/2`, `μ₃(b) = 1`) (`exercise_229_1_a`, `exercise_229_1_a_three`).

16. **Example 230.1 (pp. 230-231), unspecified data.** The book specifies neither player 3's actions
   nor the payoffs: player 3 chooses from `{L, M, R}` and the payoffs `u` are arbitrary; all results
   hold for every `u`. The belief system is completed by `μ(I₂)` uniform, `μ` of the remaining
   three reversed histories `1/3` and `1` at `{(a, a)}` (`krBel`). The ratio argument is formalised
   as the polynomial identity `x₁ x₂ x₃ = (1 - x₁)(1 - x₂)(1 - x₃)` for Bayes beliefs, valid for
   every profile (Lean's `x / 0 = 0` included), passed to the limit (`example_230_1_identity`,
   `kr_consistent_identity`); it avoids dividing by the `βᵉ(a)`.

17. **Claim 12.2.t (p. 230)** is verbal; `claim_12_2_t` proves its precise content (any profile that
   justifies player 3's belief at `I₃` has player 1 choosing `L` for sure).


## §12.5 and §12.5.1: trembling hand perfect equilibrium of strategic games

18. **Proposition 249.1 (pp. 249-250), proof.** The book's limit `σ*` of Nash equilibria `σᵏ` of the
   perturbed games is a best response to `σᵏ₋ᵢ` only for all *sufficiently large* `k` (an action in
   the support of `σᵢ*` is played with more than its minimum probability only eventually), while
   Definition 248.1 asks for all `k`. One passes to a tail of the sequence. `claim_12_5_i` proves
   "the limit is trembling hand perfect" for every sequence of perturbations `εᵏ → 0` with this
   tail step (`isTHPE_of_eventually`); `proposition_249_1_book` follows the book's proof and
   `proposition_249_1` is MWG's Exercise 8.F.3 through the bridge `isTHPE_iff_isTHP`. Harmless.

19. **Definition 248.1 (p. 248), representation.** Convergence `σᵏ → σ` is convergence of the
   probability vectors (`mixedVals`); `isTHPE_iff_tendsto` shows it is convergence in the topology of
   the set of mixed strategy profiles. A "best response to `σᵏ₋ᵢ`" is a best response in the mixed
   extension (project 02's `mixedExtGame`), equivalently MWG's `IsBestResponse`.

20. **Claim 12.5.d (p. 248), example.** The book gives no example of a trembling hand perfect
   equilibrium that is not a best response to every completely mixed sequence converging to it; we
   use our own game `thpDGame` (`claim_12_5_d`).

21. **"Weakly dominated" (pp. 248-249).** For mixed strategies the book refers to §4.3; we prove the
   results for MWG's `MixedWeaklyDominated` and for O&R's `IsMixedWeaklyDominated` (Exercise 64.2,
   probability mass functions), which agree (`mixedWeaklyDominated_iff_isMixedWeaklyDominated`), and
   for actions with Definition 62.1 (`claim_12_5_g_action`, `claim_12_5_f`, `claim_12_5_h`).


## §12.5.2: trembling hand perfect equilibrium of extensive games, Corollary 253.2

22. **Proposition 251.2 (p. 251) needs chance moves of full support.** As printed it is false: in
   the finite game with perfect information (hence perfect recall) `pfForm`, chance chooses `0` with
   probability `1` and `1` with probability `0`, after which the player moves. The game has a
   trembling hand perfect equilibrium (Corollary 253.2's first part), but the player's information
   set has probability `0` under every completely mixed profile, so the Bayes beliefs there are `0`
   (`0/0 = 0`) along every sequence and no assessment is consistent
   (`proposition_251_2_printed_false`). Proved with the hypothesis `ChanceFullSupport`:
   `proposition_251_2`.

23. **Corollary 253.2 (p. 253), second part ("and thus also a sequential equilibrium").** False as
   printed by the same game (`corollary_253_2_printed_false`; this also refutes claim 12.2.k as
   printed). The first part (existence of a trembling hand perfect equilibrium) needs no
   hypothesis, not even perfect recall (`corollary_253_2_thp`); the corrected statement is
   `corollary_253_2`.

24. **Example 252.1 (p. 252), the trembles.** `σ₂(d) = 2ε/(1 - ε)` is a probability below one only
   for `ε < 1/3` (`example_252_1_range`), and when `β₃(R) = 1` (so `σ₃(R) = 1 - ε`) player 2's best
   response `c` also needs `4ε ≤ 1`. The sequence must therefore start at small `ε`: we prove the
   best-response properties for `0 < ε ≤ 1/4` (`example_252_1_trembles`) and use `εₙ = 1/(4(n+1))`
   (`example_252_1_type2`). Harmless (a tail).

25. **Claim 12.5.k (p. 250), wording.** The book says `L` is a best response "to any strategy of
   player 1 for which the probability of `(A, a)` is close enough to 1 and the probability of
   `(B, a)` is sufficiently high compared with the probability of `(B, b)`". The exact condition
   is `σ₁(B, b) ≤ 2σ₁(B, a)`; the first requirement is unnecessary (`claim_12_5_k`).

26. **Claim 12.5.o (p. 251), "in a game with simultaneous moves".** Stated in Lean for every finite
   game with perfect recall and chance moves of full support, for Nash equilibria under which every
   information set and every history of chance is reached with positive probability (the property
   of simultaneous-move games used by the argument): `claim_12_5_o`. Instance: `claim_12_5_p`.

27. **Strategic forms (Figures 250.1, 253.1; Exercise 253.1).** Taken as the printed tables
   (`fig250SF`, `fig253SF`); for Mertens' game we compute the table and check it against the
   extensive game (`mertens_strategicForm`).

28. **Definition 251.1 (p. 251), agent payoffs.** The identification of an agent's payoff with its
   owner's expected payoff (claim 12.5.m) uses that no information set contains a history and a
   proper continuation of it (`NoAbsentMindedness`, implied by perfect recall); `isTHPExt_iff_seq`
   and `claim_12_5_m` carry this hypothesis. `IsTHPExt` itself and `definition_251_1` need none.

29. **Claim 12.5.q (p. 252), "almost every sequential equilibrium".** The book does not say in
   which sense. We read "almost every" profile of a sequential equilibrium as "outside a nowhere
   dense subset of the set of such profiles" (`AlmostEverySeqIsTHP`; for the semialgebraic sets
   in question this is the same as "outside a set of lower dimension"), and "almost every game"
   as Lebesgue-almost every payoff vector in `ℝ^{N×Z}` (`KrepsWilsonGenericity`, stated, OPEN).
   Proved: the qualifier on games is needed (`claim_12_5_q_not_every_game`) and a perturbation of
   Figure 248.1 restores the conclusion (`claim_12_5_q_perturbed`, `claim_12_5_q`).
