# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative to
`OR.KnowledgeEquilibrium`). Page references are to the printed book (Osborne and Rubinstein, *A
Course in Game Theory*, MIT Press, 1994), and items are grouped by section in book order. Items 5
(Exercise 71.1 (b) for infinite `Ω`), 8 (Example 73.3, the empty self-evident event), 13 (the
sentence before Proposition 75.1, read literally), 22 (the Aumann–Brandenburger claim in the model
of §5.4) and 27 (the email game without `0 < p` and `ε < 1`) are claims false as printed, with
`..._printed_false` theorems; the others make an informal claim precise, add hypotheses the book
leaves implicit, supply a missing argument or record a generalisation.

## §5.1.1-§5.1.2: information and knowledge functions, Exercises 69.1 and 71.1

1. **Example 68.4, pp. 68-69.** "The first four digits of the decimal expansion" is ambiguous for
   numbers with two expansions (`0.0999… = 0.1`); we use the floor form `⌊10⁴ ω⌋` (`fourDigitInfo`,
   cells `[k/10⁴, (k+1)/10⁴)` in `example_68_4_cell`).

2. **Lemma 68.3 and K4-K6, pp. 68-70 (remarks, not errors).** Nonemptiness is not used in Lemma 68.3
   (`isPartitional_iff` holds for any `P`); K1-K3 need neither P1 nor P2; K4 is equivalent to P1
   (`claim_5_1_j`); K5 and K6 need only P2 (`knowledgeK5_of_p2`, `knowledgeK6_of_p2`); K3 extends to
   arbitrary intersections (`knowledgeFn_sInter`).

3. **Exercise 69.1, p. 69.** "The first two/three questions" presupposes an order on `Q` and at
   least three questions; we take `Q = Fin n` with `3 ≤ n`. The answer ("not necessarily") depends
   on the states: if `ω₂ ∈ P(ω₁)` then `P` is never partitional (`exercise_69_1_i`); otherwise it
   can be partitional (`exercise_69_1_iii`); a non-partitional instance is `exercise_69_1_ii`.

4. **(70.1) and Exercise 71.1 (b), pp. 70-71.** The set `P(ω)` of (70.1) is called an information
   function, but it is empty whenever `ω ∈ K(∅)`, so it is an information function in the sense of
   Definition 68.1 only if `K(∅) = ∅` (`claim_5_1_p_empty`); for finite `Ω` with K1 and K3 this
   condition is also sufficient (`exercise_71_1_b_isInfoFn_iff`), and for infinite `Ω` it is not
   (`exercise_71_1_b_printed_false`). Our `knowledgeFn` accepts any `P : Ω → Set Ω`, so Exercise
   71.1 (b) is proved without assuming nonemptiness.

5. **Exercise 71.1 (b), p. 71.** The book asks to show that for any knowledge function `K`
   satisfying K1, K2 and K3, the knowledge function `K'` derived (69.3) from the information
   function `P` of (70.1) equals `K`. This is false when `Ω` is infinite (the chapter allows
   infinite `Ω`, e.g. Example 68.4): K3 gives only finite intersections, while (70.1) takes an
   arbitrary one. Counterexample `exercise_71_1_b_printed_false`: `Ω = ℕ`, `K(E) = Ω` if `E` is
   cofinite and `∅` otherwise (`cofiniteKnowledge`); K1, K2, K3 and `K(∅) = ∅` hold, but `P(ω) = ∅`
   for every `ω`, so `K'(∅) = Ω ≠ ∅ = K(∅)`. True statements proved: `exercise_71_1_b` (finite `Ω`)
   and `exercise_71_1_b_of_sInter` (any `Ω`, `K` commuting with arbitrary intersections).

## §5.1.2-§5.1.3: Exercise 71.2 and the puzzle of the hats

6. **p. 71, Exercise 71.2.** The measurability condition is printed as "a(ω) = a(ω′) whenever ω ∈
   P(ω) and ω′ ∈ P(ω)"; the first conjunct is vacuous under P1, so `IsAct P a` requires `a ω' = a ω`
   whenever `ω' ∈ P ω`. "The best act" presumes a maximiser exists; the result is stated for given
   maximisers (`IsBestAct`), and existence is proved for finite `Ω` and finite nonempty `A`
   (`exists_isBestAct`). The expectation is a finite sum `∑ ω, prob ω * u (a ω, ω)` (finite `Ω`).
   Partitionality of `P`, `P'` is not needed (`exercise_71_2` holds for any information functions,
   and for any weights `prob`); it is needed for the book's parenthetical equivalence of "coarser"
   with "each cell of `P'` is a union of cells of `P`" (`claim_5_1_q`). Strictness can occur
   (`exercise_71_2_strict`).

7. **p. 72, the hats.** The book defines `Pᵢᵗ` only on states not yet excluded (`c ∉ F¹ ∪ … ∪ Fᵗ⁻¹`)
   and leaves the general claim for `k` white hats as "easy to see". Here `hatInfo t i c` (agree
   with `c` off `i`, at least `t` white hats) is defined on all configurations, and the book's
   recursion `Pᵢᵗ⁺¹ = Pᵢᵗ \ Fᵗ` with `Fᵗ` defined as the states where somebody knows (`hatProcess`,
   `hatRaised`) is proved to equal it (`hatProcess_eq`); on the states not yet excluded `Fᵗ` is `{#W
   = t}` (`hatRaised_hatInfo`), as the book says. The general claim is proved for every `n` and `k ≥
   1` (`claim_5_1_y`, `claim_5_1_y_first`). Stage-2 description: "Pᵢ²(c) = Pᵢ¹(c) unless cⱼ = W for
   exactly one j ≠ i" is, on states with at least two white hats, the condition `#W(c) = 2 ∧ cᵢ = W`
   (`claim_5_1_x`). The book writes `Pⱼ¹(c) ⊆ Eⱼ`; on states not excluded this is equivalent to `c ∈
   Eⱼ` (`hatInfo_subset_hatKnows_iff`). Colours are `Bool` with `true` = white.

## §5.2: common knowledge

8. **Example 73.3, p. 73.** The book says the event `E = {ω₁, ω₂, ω₃, ω₄}` "does not contain any
   event that is self-evident between 1 and 2". The empty event is self-evident and contained in `E`
   (`example_73_3_printed_false`). True statement: `E` contains no *nonempty* self-evident event
   (`example_73_3_no_selfEvident`); the conclusion that `E` is common knowledge in no state
   (Definitions 73.1 and 73.2) is unaffected (`example_73_3_not_commonKnowledge`).

9. **Lemma 74.1, p. 74 (remark).** Proved for any set of individuals; (a) ⇒ (b) needs no hypothesis
   on `P` (`isSelfEvident_of_knowledgeFn_eq`), (b) ⇒ (c) needs only P1 (`IsSelfEvident.eq_sUnion`);
   (c) ⇒ (a) uses partitionality.

10. **Proposition 74.2, p. 74.** The finiteness of `Ω` is not needed. The intersection of the whole
    alternating chain (the set of states at which Definition 73.1 holds) is self-evident when `P₁`,
    `P₂` satisfy P2 and is contained in `E` under P1, so the equivalence holds for arbitrary `Ω`
    (`proposition_74_2_general`; the printed form with `[Finite Ω]` is `proposition_74_2`). The
    direction Definition 73.2 ⇒ Definition 73.1 holds for all information functions
    (`IsCommonKnowledge.alt`).

11. **Proposition 74.2, p. 74 (remark, not an error).** Partitionality is needed for Definition 73.1
    ⇒ Definition 73.2: with `Ω = {0, 1}`, `P₁ = P₂ ≡ {1}` (information functions satisfying P2 but
    not P1) and `E = {1}`, every iterate of knowledge is `Ω`, so `E` is common knowledge at `0` by
    Definition 73.1 (and in the all-words sense) but not by Definition 73.2
    (`proposition_74_2_not_p1`).

12. **Definition 73.1 vs the all-words notion (remark).** Definition 73.1 uses only alternating
    compositions of two knowledge functions; the informal n-individual notion of p. 73 (and project
    02's `IsCommonKnowledgeAt`) uses all words, repetitions allowed. They coincide for partitional
    information (`isCommonKnowledgeAlt_iff_words`, `isCommonKnowledgeAt_iff_alt`); the all-words
    notion equals Definition 73.2 under P1 alone (`isCommonKnowledgeWords_iff`); without
    partitionality Definition 73.1 is strictly weaker (`isCommonKnowledgeAlt_gap`: `Fin 3`, `P₁ ≡
    {0}`, `P₂ = (0 ↦ {0}, 1 ↦ {2}, 2 ↦ {1})`, `E = {0, 1}`, CK at `2` by Definition 73.1 but `2 ∉
    K₂(K₂(E))`).

## §5.3: agreeing to disagree, Exercises 76.1 and 76.2

13. **p. 75, sentence before Proposition 75.1 (Bayesian games).** The book says that with identical
    priors "it cannot be common knowledge between the players that they assign different posterior
    probabilities to the same event". Read literally (the event "the posteriors differ", without
    fixed values) this is false, as Exercise 76.1 itself shows: in the Bayesian game `ex761Game`
    (`Fin 4`, uniform common prior, signals `ex761Signal`) it is common knowledge in every state
    that the two posteriors of `E = {0, 3}` differ (`claim_5_3_b_printed_false`; same model without
    the game: `exercise_76_1_a`). What is true, and what Proposition 75.1 gives, is the statement
    for fixed values: it cannot be common knowledge that player `i` assigns `ηᵢ` and player `j`
    assigns `ηⱼ ≠ ηᵢ` (`claim_5_3_b`; two-player form of project 01's claim 2.6 (g):
    `claim_2_6_g_carried_i`).

14. **pp. 75-76, proof of Proposition 75.1.** "for any nonempty disjoint sets `C` and `D` with
    `ρ(E|C) = ηᵢ` and `ρ(E|D) = ηᵢ`": with the textbook definition `ρ(E|C) = ρ(E ∩ C)/ρ(C)` the
    hypothesis must be that `C` and `D` have positive probability (nonempty null sets have no
    conditional probability). With the convention `ρ(E|C) = 0` when `ρ(C) = 0` (used throughout, as
    in project 02's `condProbFin`) and `ρ ≥ 0`, disjointness alone suffices (`claim_5_3_e`,
    `claim_5_3_e_finset`). **No positivity hypothesis is needed in Proposition 75.1 itself**: under
    the convention it holds as stated (`proposition_75_1`, `agreement`, from project 02's
    `claim_3_3_g_agreement`; if the self-evident event has probability 0 every posterior on it is
    0), and under the textbook convention the event "i assigns `ηᵢ`" only contains states with
    `ρ(Pᵢ(ω)) > 0`. Likewise Exercises 76.1 [2] and 76.2 [1] need no positivity
    (`not_commonKnowledge_condExp_lt`).

15. **Proposition 75.1 (remark, generalisation).** Proved for any set of individuals with Definition
    73.2 (`agreement`), and the prior need only be a nonnegative weight (`ρ : Ω → ℝ`, `0 ≤ ρ`), not
    normalised; the printed two-individual form with Definition 73.1 is `proposition_75_1`.

16. **Exercise 76.2 [2] (remark).** The counterexample is ours: `Fin 4`, uniform prior, `X = (0, 0,
    1, 1)`, `η = 1/2`, `P₁ = (0 ↦ {0,2,3}, 1 ↦ {1,2,3}, 2 ↦ {2}, 3 ↦ {3})`, `P₂ = (0 ↦ {0}, 1 ↦ {1},
    2 ↦ {0,1,2}, 3 ↦ {0,1,3})`; both satisfy P1 (so are information functions with `ω ∈ P(ω)`) but
    not P2 (`exercise_76_2_b`). If P1 may also fail, two states suffice: `P₁ ≡ {0}`, `P₂ ≡ {1}`, `X
    = (1, 0)` (`exercise_76_2_b_two`).

## §5.4: knowledge and solution concepts, Figure 79.1, Exercise 81.1

17. **p. 77, Proposition 77.1 (preference form).** The book fixes a preference-form game `⟨N, (Aᵢ),
    (≿ᵢ)⟩` (Definition 11.1) but condition (c) asks for a best response to the belief `μᵢ(ω)`, which
    needs preferences over lotteries. We prove it in payoff form (`proposition_77_1`, project 03's
    `IsBRToBelief`) and, for a preference-form game, with rationality read as "best response to
    every profile in the support of `μᵢ(ω)`" (`proposition_77_1_pref`,
    `EpistemicModel.IsRationalPref`). Under (a) and (b) the belief is degenerate
    (`EpistemicModel.belief_eq_pure`), and then the two readings agree
    (`isRationalPref_ofPayoff_iff`). Partitionality of the `Pᵢ` is not used.

18. **p. 78, Proposition 78.1 (finite action sets).** Mixed strategy Nash equilibrium (Chapter 3) is
    defined for finite games, while §5.4 allows arbitrary `Aᵢ`; `proposition_78_1` assumes finite
    `Aᵢ`. The book identifies the belief `μᵢ(ω)` on `A₋ᵢ` with a mixed strategy of `j ≠ i`; we take
    its marginal on `Aⱼ` (`beliefMarginal`, a bijective image for two players) and project 03's
    `pmfToVec`. Conditions (b) of Propositions 78.1 and 80.1 are stated with `Aⱼ` as printed;
    `isConsistent_two_iff` shows they are the `A₋ᵢ` condition of Proposition 77.1. Partitionality is
    not used.

19. **p. 78, claim 5.4 (i) (beliefs from a common prior).** "Derived from the common prior" is made
    precise as `μᵢ(ω)(b) = ρ({ω' : a₋ᵢ(ω') = b} | Pᵢ(ω))` (`EpistemicModel.IsBeliefFromPrior`,
    finite `Ω`, weight `ρ`). Consistency with knowledge then holds with no positivity hypothesis
    (`claim_5_4_i`), and `ρ(Pᵢ(ω)) > 0` is itself implied when `ρ ≥ 0`
    (`EpistemicModel.IsBeliefFromPrior.cell_pos`), because `μᵢ(ω)` is a probability measure.

20. **p. 79, Figure 79.1 discussion (claim 5.4 (m)).** The book says player 3's belief is `(D, L)`
    "in the three states γ, δ, and ε". This is true but incomplete: it is `(D, L)` in every state
    other than `α` (also `β` and `ξ`) (`fig79_belief_two_eq_pure`, `claim_5_4_m`). All other numbers
    of the example check (`claim_5_4_j`, `claim_5_4_k`, `claim_5_4_n`).

21. **pp. 79-80, claim 5.4 (n) (thresholds).** The book asserts without computation that neither
    belief about player 3, together with `D` and `L`, is a mixed strategy Nash equilibrium. We prove
    the exact thresholds: with player 3 choosing `A` with probability `q`, `D` is a best response
    iff `q ≤ 3/5` and `L` iff `q ≥ 2/5`, so `(D, L, q)` is an equilibrium iff `2/5 ≤ q ≤ 3/5`
    (`claim_5_4_n_thresholds`, `fig79_isMixedNE_iff`); `1/3 < 2/5` and `2/3 > 3/5` (`claim_5_4_n`).
    The three conditions at `δ` are the n-player analogues of Proposition 78.1 (a)-(c): every player
    knows every other player's belief and rationality, with beliefs on `A₋ᵢ`
    (`claim_5_4_m_conditions`); in fact every player is rational in every state
    (`fig79_isRational`).

22. **p. 80, claim 5.4 (p) (Aumann–Brandenburger theorem).** As printed ("if all players share a
    common prior and in some state rationality is mutual knowledge and the players' beliefs are
    common knowledge then the beliefs at that state form a mixed strategy Nash equilibrium"), read
    in the model of §5.4, where a player need not know his own action, the claim is false:
    `claim_5_4_p_printed_false` gives a three-player game (`abGame`: players 1 and 2 get 0; player 3
    gets 1 from `A` if 1 and 2 coordinate, 0 otherwise, and 3/5 from `B`) and a two-state model
    (`abModel`: uniform common prior, no information, 1 and 2 play `(true, true)` or `(false,
    false)`, 3 plays `A`) in which everyone is rational in every state, beliefs are constant (so
    common knowledge), all beliefs about each player agree, yet the profile `(½, ½, A)` they define
    is not a Nash equilibrium (3's belief is correlated; against the product `A` gives `1/2 < 3/5`).
    The model of §5.4 does not assume that a player knows his own action: a state specifies
    `Pᵢ(ω)`, `aᵢ(ω)` and `μᵢ(ω)` separately (pp. 76-77), the only knowledge assumed is common
    knowledge of the game (p. 77), and Exercise 81.1 (p. 81) lists "`aᵢ(ω') = aᵢ(ω)` for each
    `ω' ∈ Pᵢ(ω)`" as an explicit extra hypothesis; nor does the sentence on p. 80 add it. So the
    counterexample refutes the claim as printed in the book's model. Aumann and Brandenburger's
    model makes each player's action a function of his type (he knows it); with that hypothesis
    (`EpistemicModel.KnowsOwnAction` in every state) and at least two players (otherwise a lone
    player's strategy is unconstrained by any belief) the theorem holds: `claim_5_4_p` (finite
    game and states; conclusion: beliefs about each player agree, and every profile they define
    is a mixed strategy Nash equilibrium; a three-player instance with genuinely mixed beliefs is
    `claim_5_4_p_instance_three`). The proof is A–B's: beliefs are
    conditional distributions given the common-knowledge event (`weight_inter_eq_mul_of_const`),
    these factor into products (`ab_independence`), and each action in the support of `αᵢ` is played
    by a rational `i` with the same belief in `Pⱼ(ω)`. The agreement part needs no knowledge of own
    actions (`claim_5_4_q`, `claim_5_4_q_marginal`).

23. **p. 80, claim 5.4 (q).** Stated as a remark ("by an argument like that in the proof of
    Proposition 75.1"); proved for any players `i`, `j` and third player `k`, with common knowledge
    among all players (Definition 73.2) of the probabilities each assigns to `aₖ = x`, via
    `agreement` applied to `{ω : aₖ(ω) = x}` (`claim_5_4_q`), and for whole marginals
    (`claim_5_4_q_marginal`). In Figure 79.1 the hypothesis fails at `δ`
    (`fig79_not_commonKnowledge`).

24. **p. 80, Proposition 80.1 (remark, generalisation).** Proved for any set of players with
    correlated beliefs (`claim_5_4_s`, as the book's parenthesis says), and with "common knowledge"
    literally as Definition 73.2 (`proposition_80_1_commonKnowledge`); any action sets.

25. **p. 81, Exercise 81.1.** (i) Definition 45.1 needs a finite set of states (unstated):
    `exercise_81_1` assumes `[Fintype Ω]`, with `ρ` a probability vector on `Ω` (project 02's
    `MixedStrategy Ω`). (ii) "Derived from a common prior" is as in item 19. (iii) The printed
    hypothesis `ρ(Pᵢ(ω)) > 0` is omitted from `exercise_81_1` because it follows from (ii)
    (`EpistemicModel.IsBeliefFromPrior.cell_pos`); the theorem is the printed statement. (iv) The
    book's hypothesis `aᵢ(ω') = aᵢ(ω)` for `ω' ∈ Pᵢ(ω)` (`EpistemicModel.KnowsOwnAction`) is what
    makes `aᵢ` measurable with respect to the induced partition
    (`EpistemicModel.toCorrelatedStructure`).

## §5.5: the electronic mail game

26. **p. 81, claim 5.5 (b) (quantified).** "It is risky for him to choose B unless he is
    sufficiently confident that his partner is going to choose B" is made precise: `B` is a best
    response iff the partner plays `B` with probability at least `L/(L + M - 1)`, which exceeds
    `1/2` (`claim_5_5_b`).

27. **pp. 81-83, electronic mail game: unstated hypotheses `0 < p` and `ε < 1`.** Figure 81.1 states
    only `p < 1/2` and the text `ε > 0`. Definition 25.1 requires every type to have positive prior
    probability. For `0 ≤ p < 1` and `0 < ε ≤ 1` (the range in which the weights form a prior) this
    holds iff `0 < p` and `ε < 1` (`claim_5_5_k`); with `p = 0` player 1's type 1 has probability
    zero, and with `ε = 1` player 1's type 2 does (`claim_5_5_k_printed_false` gives the `p = 0`
    instance; the text's "small probability `ε > 0`" informally excludes `ε = 1`, but "`p < 1/2`"
    admits `p = 0`). The weights sum to one only if `ε > 0` (or `p = 0`): with `ε = 0` they sum
    to `1 - p` (`emailPriorR_hasSum_eps_zero`). We assume `0 < p < 1/2`, `0 < ε < 1`, `L > M > 1`
    (`EmailParams`, instance `emailParamsExample`: `p = 1/4`, `ε = 1/10`, `M = 2`, `L = 3`). Claim
    5.5 (c) (no communication) likewise needs `0 < p` (and `p < 1/2`).

28. **p. 82, information functions.** The book prints `P₁` and `P₂` only at the states `(q, q)`;
    their values at `(q + 1, q)` follow from the signals (`P₁(q+1, q) = P₁(q+1, q+1)`, `P₂(q+1, q) =
    P₂(q, q)`) (`claim_5_5_f`).

29. **p. 83, countable state space.** The email game has infinitely many states and types, outside
    the printed (finite) Definition 25.1 (`email_not_isBayesianGameData`); it is an instance of
    project 01's `BayesianGame`, which does not require finiteness (project 01's correction 32).

30. **p. 83, Proposition 83.1: existence not shown.** The book's proof shows that every Nash
    equilibrium has both players choose `A` after every signal, but does not check that this profile
    is an equilibrium. We prove it (`proposition_83_1_exists`) and state the proposition as "a
    profile is an equilibrium iff every type chooses `A`", hence a unique equilibrium
    (`proposition_83_1`). The induction is organised on the signal `q` (player 1 with `q` uses
    player 2 with `q - 1`; player 2 with `q` uses player 1 with `q`), equivalent to the book's
    induction on `Q₁ + Q₂`. The key inequality for a type with signal `q ≥ 1` only needs that the
    state where the partner plays `A` has at least the weight of the other state and `L > M - 1`
    (`email_key_step`), which the book obtains from `z > 1/2` and `L > M`.

31. **Representation (not an error).** The state `(Q₁, Q₂) ∈ Ω` is indexed by `n = Q₁ + Q₂ ∈ ℕ`
    (`emailState n = (⌈n/2⌉, ⌊n/2⌋)`, a bijection onto `Ω`: `emailState_bijective`), so the prior is
    `p(0) = 1 - p`, `p(n) = pε(1 - ε)^{n-1}`, which is the printed prior (`emailPriorR_book`). In
    claims 5.5 (c), (d) the types are the information cells themselves (`Set.range (info i)`),
    matching "the information structures induced by the signal functions".
