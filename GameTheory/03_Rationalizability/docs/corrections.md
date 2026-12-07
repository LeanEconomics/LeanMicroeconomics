# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative to
`OR.Rationalizability`). Page references are to the printed book (Osborne and Rubinstein, *A Course
in Game Theory*, MIT Press, 1994), and items are in book order. Item 8 is a claim false as printed
(with an `..._printed_false` theorem), item 9 corrects a mismatched index (the literal reading is
vacuous), and items 15, 20 and 23 add hypotheses the book leaves implicit; the others make an
informal claim precise, supply a missing argument or record a different proof route.

1. **Beliefs on infinite action sets (pp. 54-57; Exercises 56.4, 57.1).** The book defines a belief
   as a probability measure on `A₋ᵢ` and says finiteness of `Aᵢ` is not needed, but for an
   arbitrary (infinite) `A₋ᵢ` neither the "support" of a measure nor the expected payoff is defined
   without a σ-algebra/topology and integrability. We take beliefs to be probability mass functions
   (`Belief A i := PMF (OthersProfile A i)`, countable support), which covers all finite games
   exactly and suffices for the book's infinite examples (Exercises 56.4, 57.1). The expected
   payoff `beliefValue` is the series `∑' a₋ᵢ, μ(a₋ᵢ) uᵢ(a₋ᵢ, xᵢ)`; it is summable when payoffs are
   bounded (`summable_beliefValue`) and a finite sum in finite games (`beliefValue_eq_sum`). For
   unbounded payoffs a non-summable series has Lean's junk value `0`; results about infinite games
   should assume bounded payoffs (all the book's examples have them). PMF beliefs are the library's
   notion throughout. Exercise 56.4 is also proved with the book's beliefs, Borel probability
   measures on the opponent's action set `[0, 1]` with the support condition `ν(Zₖᶜ) = 0`
   (`IsMeasureRationalizable2`, `exercise_56_4_measure`): the expected payoff is affine in the
   opponent's quantity, so it depends on the mean of the belief only
   (`cournot56_measureBeliefValue`) and the sup/inf argument is the same; the two notions give the
   same set `{1/3}` (`exercise_56_4_measure_eq_rationalizableSet`).

2. **Definition 54.1, conditions (2) and (4) (p. 55).** The printed "`a'ⱼ = aⱼ`" uses `aⱼ` for the
   `j`-th coordinate of `a₋ᵢ` (resp. `a₋ₖ`), clashing with the `aⱼ ∈ Xⱼᵗ` quantified in condition
   (3). Formalised as "`a'ⱼ` is the `j`-th coordinate of a profile in the support"
   (`IsBeliefHierarchy.first_others`, `.later`). The beliefs `μⱼᵗ⁺¹(aⱼ)` are total functions of
   `aⱼ` (only their values on `Xⱼᵗ` are constrained), and the index `t = 0` is unused.

3. **Claim 4.1 (f) (p. 55).** "If `|N| ≥ 3` then `Xᵢ¹` is the only such superfluous set" is read
   as: no other set is forced to be empty, witnessed by an instance (zero payoffs, any nonempty
   action sets, any `xᵢ`) in which every `Xⱼᵗ` other than `Xᵢ¹` is nonempty (`claim_4_1_f_three`).
   The two-player statement is proved for every hierarchy (`claim_4_1_f`).

4. **Claim 4.1 (j) (p. 55).** "The set of profiles of rationalizable actions is the largest set
   `×ⱼ Zⱼ`" holds (`claim_4_1_j`, as `IsGreatest`), but it is better read componentwise (each
   `Zⱼ ⊆ Rⱼ` and `(Rⱼ)` itself satisfies the definition): if some player has no rationalizable
   action the product is empty and loses the other players' rationalizable actions (possible only
   in infinite games, or with an empty action set).

5. **Lemma 56.2 (p. 56), reading of "used with positive probability".** Formalised both as
   `π(ω) > 0` for a state with `σᵢ(ω) = aᵢ` (`lemma_56_2`) and as a positive marginal probability
   `π({ω : σᵢ(ω) = aᵢ}) > 0` (`lemma_56_2_marginal`); "finite strategic game" as
   `[Finite ι] [∀ j, Finite (A j)]`. The book's proof is followed through the canonical outcome
   distribution (project 02's `obedient_outcomeDist`): the conditional distribution of `a₋ᵢ` given
   `aᵢ` is built explicitly and the best-response inequality is the obedience constraint divided by
   `P(aᵢ) > 0`. No change to the statement.

6. **Claim 4.1 (k) (p. 56), proof route.** The book takes `Zⱼ = supp αⱼ` ("clear from Definition
   55.1"). We obtain it from Proposition 45.3 (a mixed equilibrium induces a correlated equilibrium
   on `Ω = A`, project 02's `proposition_45_3`) and Lemma 56.2 in the form
   `isRationalizable_of_isObedient`; the statement is unchanged. The book itself remarks that Lemma
   56.2 extends the claim.

7. **Claim 4.1 (m) (p. 56), proof route.** The book argues that both actions of each player in BoS,
   the coordination game, Hawk-Dove and Matching Pennies are used with positive probability in some
   mixed equilibrium (claim 4.1 (k)). We prove the statement (`claim_4_1_m`: every rationalizable
   set is the whole action set) with `Zⱼ = Aⱼ` and degenerate beliefs (each action is a best
   response to some action of the opponent); the statement is unchanged.

8. **Exercise 56.5 (p. 56): `n ≥ 2` needed.** The exercise refers to the game of Exercise 35.1 with
   "n people". With `n = 1` the single player wins the whole prize whatever she announces, so every
   action is rationalizable (`exercise_56_5_one_player`), and the claim "each player's equilibrium
   action is his unique rationalizable action" is false (`exercise_56_5_printed_false`: `n = 1`,
   `K = 2`, the action announcing `2` is rationalizable). The corrected statement, `exercise_56_5`,
   assumes `n ≥ 2` and `K ≥ 1` (with `K = 0` there are no actions), as project 02's `exercise_35_1`
   does.

9. **Exercise 57.1 (c), support condition (p. 57).** The book asks that "the support of a belief
   that rationalizes a pair `(aᵢ, d)` … be a subset of `{aⱼ − d, aⱼ + d}`": the index is mismatched
   (`aⱼ` is unbound for the pair `(aᵢ, d)`). The intended condition, in the indexing of Definition
   55.1 (each `(aⱼ, d) ∈ Zⱼ` is rationalized by a belief of player `j`), is that the belief about
   the opponent's action is supported in `{aⱼ − d, aⱼ + d}`, i.e. the opponent is at the observed
   distance from the rationalized action. The book leaves the "modified Definition 55.1" informal;
   we take `Zⱼ` to be sets of action–distance pairs and require each support point `b` to satisfy
   `(b, d) ∈ Z₋ⱼ` with the same `d` (the opponent observes the same distance):
   `IsDistRationalizingFamily`, `IsDistRationalizable`. Read literally with `aⱼ` the opponent's
   action at the support point, the condition is unsatisfiable for every belief when `d > 0`
   (`exercise_57_1_literal_vacuous`), so that reading trivialises part (c). Points outside `[0, 1]`
   are excluded automatically (beliefs are on `[0, 1]`). With this reading (c) and (d) hold as
   stated (`exercise_57_1_c`, `exercise_57_1_d`); (c) needs no compactness (infinite descent,
   `location57_descent`).

10. **Claim 4.1 (o), three players (p. 57).** The book says only that the restriction to
   independent beliefs is inconsequential with two players, and gives Figure 58.1 later. We add the
   explicit statement that the two notions differ with three players
   (`claim_4_1_o_three_players_differ`, `claim_4_1_o_three_players_exists`), proved on the game of
   Figure 58.1; the impossibility of `M2` against product beliefs is proved through `ad = bc` for a
   product belief (with `a, b, c, d` the probabilities of `(U, L)`, `(U, R)`, `(D, L)`, `(D, R)`)
   rather than the book's parametrisation `(p, 1 − p) ⊗ (q, 1 − q)`; the conclusion is the same.

11. **Claim 4.1 (r) (p. 58).** The printed inequality is proved unsatisfiable for all real `p, q`
   (not only `p, q ∈ [0, 1]`); the game statement is for every product belief of player 3
   (`fig58_not_isBRToBelief_of_isProductBelief`). No change to the claim.

12. **Definitions 59.2 and 62.1 on infinite action sets (p. 59, p. 62).** The book's mixed
   strategies on an arbitrary `Aᵢ` are probability measures, whose payoff `Uᵢ(a₋ᵢ, αᵢ)` needs a
   σ-algebra and integrability. As for beliefs (item 1) we take mixed strategies to be probability
   mass functions `PMF (A i)` (countable support) and
   `Uᵢ(a₋ᵢ, αᵢ) = mixedValue N i αᵢ a₋ᵢ = ∑' xᵢ, αᵢ(xᵢ) uᵢ(a₋ᵢ, xᵢ)`; for finite action sets these
   are exactly the book's mixed strategies (`isStrictlyDominated_iff_mixedStrictlyDominated`,
   `isWeaklyDominated_iff_mixedWeaklyDominated`). With unbounded payoffs a non-summable series
   takes Lean's value `0`, so the general direction of Lemma 60.1, "strictly dominated ⇒ never-best
   response" (`isNeverBestResponse_of_isStrictlyDominated`, and
   `not_isRationalizable_of_isStrictlyDominated`), assumes bounded payoffs of the player concerned.

13. **Lemma 60.1, proof (p. 60).** The auxiliary strictly competitive game `G'` gives player 1 the
   action set `Aᵢ \ {a*ᵢ}`, which is empty when `|Aᵢ| = 1`; then `G'` is not a strategic game and
   Proposition 33.1 does not apply. The lemma itself holds in that case (`a*ᵢ` is a best response
   to every belief, and the only mixed strategy is `e(a*ᵢ)`, which does not strictly dominate
   `a*ᵢ`; both sides are false). Our proof (`lemma_60_1`) goes through MWG's
   `correlated_iff_not_dominated` (Gordan's alternative) and needs no case split. It also covers
   games where some other player's action set is empty (no beliefs exist and every action of `i` is
   vacuously strictly dominated).

14. **Claim 4.2 (f) (p. 60), made precise.** The book says only that for preferences over
   lotteries that are not of the von Neumann–Morgenstern type, being a never-best response and
   being strictly dominated are "not equivalent in general". We give one instance: player 1
   values every lottery over outcomes by its worst outcome (`worstOutcomeValue`, a preference with
   no expected-utility representation, `worstOutcomeValue_not_expectedUtility`), and Definitions
   59.1 and 59.2 are read with this preference both for beliefs (`worstBeliefValue`) and for mixed
   strategies (`worstMixedValue`). In the game with player 1's payoffs `T = (4, 0)`,
   `M = (2, 0)`, `C = (1, 1)`, the action `M` is a never-best response but not strictly dominated
   (`claim_4_2_f`); with expected utility it is strictly dominated by `½T + ½C`
   (`claim_4_2_f_vNM`). Beliefs here are probability mass functions on player 2's actions.

15. **Nonempty action sets in Definition 60.2 and Proposition 61.2 (pp. 60-61).** The stage games
   `⟨N, (Xᵢᵗ), (uᵢᵗ)⟩` are strategic games only if every `Xᵢᵗ` is nonempty, which holds for
   nonempty `Aᵢ` (`claim_4_2_h_nonempty`). Our definitions apply to any game; Proposition 61.2 in
   the family form (`proposition_61_2_family`) needs only finiteness. In the book's form, where the
   surviving set is a set of outcomes `X = ×ⱼ Xⱼ`, nonempty action sets are needed (they are part
   of O&R's definition of a strategic game): if some `Aₖ` is empty then `X = ∅ = ×ⱼ Yⱼ` for
   arbitrary `Yⱼ`, and the factors are not determined. `proposition_61_2` assumes
   `[∀ j, Nonempty (A j)]`.

16. **Existence of a surviving set (p. 61).** The sentence before Proposition 61.2 says that in a
   finite game a set of outcomes surviving iterated elimination of strictly dominated actions
   *exists*; the book proves only the characterisation (Proposition 61.2). We prove existence
   (`claim_4_2_h`: remove all strictly dominated actions at each stage, `iesdaIter`; the antitone
   sequence of families in a finite type stabilises, `exists_iesdaIter_succ_eq`), nonemptiness of
   every `Xⱼᵗ` along any chain when the action sets are nonempty (`claim_4_2_h_nonempty`), and
   hence that every player of a finite game with nonempty action sets has a rationalizable action
   (`rationalizableSet_nonempty`).

17. **Lemma 60.1 in subgames (pp. 61-62).** The proof of Proposition 61.2 applies Lemma 60.1 to the
   subgames `⟨N, (Xⱼᵗ), (uⱼᵗ)⟩`; we state and prove this form explicitly (`lemma_60_1_in`: for
   `xᵢ ∈ Xᵢ`, `xᵢ` is a best response among `Xᵢ` to a belief supported on `X₋ᵢ` iff it is not
   strictly dominated by a mixed strategy supported on `Xᵢ` against all `a₋ᵢ ∈ X₋ᵢ`). No hypothesis
   that the `Xⱼ` be nonempty is needed: if some `Xₖ` (`k ≠ i`) is empty both sides fail.

18. **Proposition 61.2, proof (p. 62).** The book's second half picks "a value of `t` such that
   `aⱼ` is a best response among the members of `Xⱼᵗ` … but not among the members of `Xⱼᵗ⁻¹`" and
   concludes that some eliminated `bⱼ ∈ Xⱼᵗ⁻¹ \ Xⱼᵗ` is a best response among `Xⱼᵗ⁻¹` to `μⱼ`; this
   uses that the belief `μⱼ` on `X₋ⱼ` is also a belief on `X₋ⱼᵗ⁻¹` (the chain is decreasing) and
   that a maximiser over the finite set `Xⱼᵗ⁻¹` exists. We argue by backward induction on the
   stages with an explicit maximiser (`isRationalizingFamily_of_isIESDAChain`); no change to the
   statement.

19. **Claim 4.3 (b) (p. 62).** The hypothesis "weakly dominated" is not used: by Lemma 60.1 every
   action of a finite game that is not strictly dominated is a best response to some belief
   (`claim_4_3_b` keeps the book's hypothesis; `lemma_60_1_exists_belief` is the general form).

20. **Exercise 63.1, the grid (p. 63).** The book allows any even `m`; for `m = 0` the positions
   `ℓ / m` are undefined. We take `m = 2k` with `k ≥ 1` (`exercise_63_1`, `gridPos`, `gridHalf`,
   hypothesis `0 < k`).

21. **Exercise 63.1, preferences (p. 63).** Example 18.6 gives ordinal preferences over four
   classes of outcomes (unique winner ≻ tie ≻ stay out ≻ enter and lose), while weak domination
   (Definition 62.1) uses mixed strategies and so needs vNM payoffs. We take payoffs `g ∘ locRank`
   (project 01's rank, indifference within each class as in project 01) for an arbitrary strictly
   increasing `g`; the answer `(½, ½)` holds for every such `g` (`exercise_63_1`,
   `locGridGame_payoff_le_iff`), since `½` is weakly dominant and the unique best reply to `½`. A
   round-by-round elimination of extreme positions is not needed: in every order of elimination `½`
   survives, and at the end every other action is weakly dominated by `½`
   (`survivesIEWDA_iff_of_dominant`). The answer is the same with forced entry
   (`exercise_63_1_forced`).

22. **Exercise 63.2, the procedure (p. 63).** "The iterative procedure in which all the weakly
   dominated actions of each player are eliminated at each stage" is formalised as `iewdaIter`
   (weak domination of Definition 62.1, by mixed strategies, in the current subgame), stopped at a
   stage after which nothing changes; the indifference condition does not depend on the stopping
   stage (`isDominanceSolvable_iff`, `iewdaIter_eq_of_succ_eq`). In a finite game the procedure
   always stops (`exists_iewdaIter_succ_eq`).

23. **Exercise 64.2, nonempty action sets (p. 64).** The statement needs the other players' action
   sets to be nonempty (part of the definition of a strategic game): if some `Aₖ`, `k ≠ i`, is
   empty, no belief exists while no mixed strategy of `i` is weakly dominated
   (`exercise_64_2_needs_nonempty`). `exercise_64_2` assumes `[∀ j, Nonempty (A j)]`.

24. **Exercise 64.2, the hint (p. 64).** The hint's limit `ε → 0` of the separating vectors
   `p_ε ≥ ε` from Exercise 36.3 need not be strictly positive without further work ("use also the
   fact that U is a polytope" carries it). We prove the exercise through Stiemke's alternative
   instead (MWG `stiemke_alternative`, applied to player `i`'s actions against `A₋ᵢ`, so any number
   of players), and also the converse (`exercise_64_2_converse`, `exercise_64_2_iff`).
