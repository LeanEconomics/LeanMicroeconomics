# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.PerfectBayesian`). Page references are to the printed book (Osborne and Rubinstein, *A
Course in Game Theory*, MIT Press, 1994). Items marked "typo", "error" or "false" are errors in
the printed text; the others are departures that make an informal claim precise, fill a gap in
an argument or state hypotheses explicitly.

## §12.3: Definitions 231.1 and 232.1, the associated game, Proposition 234.1

1. **Definition 232.1, p. 232: typo.** The book prints "θᵢ ∈ %Thetaᵢ" (a stray LaTeX command in the
   electronic text); it means θᵢ ∈ Θᵢ. Lean: `IsPBE` (types indexed by `Θ i`), `definition_232_1`.

2. **Definition 232.1, p. 233 (sequential rationality): typo.** "is at least good for type θᵢ as"
   should read "is at least as good for type θᵢ as". Lean: `IsPBE.seqRational`.

3. **O_h(s), p. 232 ("see Section 6.2"): definition missing for behavioral strategies.** §6.2 defines
   O_h only for pure strategy profiles of games without simultaneous moves; for a behavioral profile
   of Γ (with simultaneous moves) O_h(s) is a lottery that the book does not define. We define it for
   finite Γ (finitely many histories, finite component sets; the probability of an action vector is
   the product of the movers' probabilities) and prove it is a probability measure on Z:
   `outcomeAt`, `expectFrom`, `claim_12_3_d`, `sum_moveProb`. Departure: Definition 232.1 is
   formalised for finite Γ (the book states it generally); all games of §§12.3-12.4 except Spence's
   model are finite. The finite set of players is also assumed (`[Fintype N]`), needed for the
   product `∏_{j≠i} µⱼ(h)(θⱼ)`.

4. **The compound lottery O(σ₋ᵢ, sᵢ, µ₋ᵢ | h), p. 232: imprecise.** It is described as a lottery
   on the terminal histories of Γ, but type θᵢ's payoff uᵢ((θᵢ, θ₋ᵢ), z) depends on θ₋ᵢ as well as
   on z, so preferences over a lottery on Z alone are not defined when uᵢ depends on the other
   players' types. What is meant (and formalised) is the expected payoff
   `∑_{θ₋ᵢ} ∏_{j≠i} µⱼ(h)(θⱼ) ∑_z O_h((σⱼ(θⱼ))_{j≠i}, sᵢ)(z) uᵢ((θᵢ, θ₋ᵢ), z)`. Lean: `typePayoff`,
   `compOutcome`, `claim_12_3_e` (which also proves that the lottery on Z does not depend on θᵢ).

5. **Domain of the beliefs, pp. 232-233.** Definition 232.1 indexes µᵢ(h) by h ∈ H \ Z, but
   action-determined beliefs and Bayesian updating constrain µᵢ(h, a) also when (h, a) is terminal
   (and Proposition 234.1 indexes by h ∈ H). Harmless: beliefs are functions on all histories,
   required to be probability measures at the nonterminal histories (`IsPBE.beliefs`).

6. **The associated extensive game, p. 232: not covered by the book's definitions; hypotheses
   unstated.** "An extensive game (with imperfect information and simultaneous moves)" is not
   defined in the book (Definition 200.1 has one mover per history). We build the associated game as
   a project-10 `ImperfectGameForm` for game forms Γ with one mover per history (`E.toSimultaneous`;
   every game of the chapter), and prove two properties the book uses silently for Proposition 234.1:
   perfect recall (`assoc_hasPerfectRecall`) and chance moves with full support
   (`assoc_chanceFullSupport`, from pᵢ(θᵢ) > 0). With simultaneous moves the movers would have to be
   sequentialised inside information sets (as project 11's `fig248sForm` does for one game). This
   general construction is now built for every Γ (`sqForm`, AssociatedGeneral): after `(θ, h)` the
   movers in `P(h)` choose their components one after another in the fixed order
   `sqMovers F h = (movers F h).toList`, each later mover's information set
   `I(θᵢ, h, r)` not distinguishing the earlier movers' components (nor others' types), and a
   chance *assembly* step then records the action vector `x ∈ A(h)` (Dirac; `x` is unique by
   `comp_inj`); the assembly step also covers `P(h) = ∅`, where `A(h)` is a singleton. Its
   information sets have `|Θ₋ᵢ| · ∏_{earlier k} |Aₖ(h)|` members (`ncard_info_sq`; `|Θ₋ᵢ|` for the
   first mover, `ncard_info_sq_first`). Perfect recall and full chance support are proved
   (`sq_hasPerfectRecall`, `sq_chanceFullSupport`). For one mover per history the general game
   is the old one with a deterministic chance step after every move (`sq_agrees_assoc`), and its
   sequential equilibria correspond (`isSeqEquilibrium_assoc_iff_sq`). Lean: `assocForm`,
   `claim_12_3_b`, `claim_12_3_c` (one mover); `sqForm`, `claim_12_3_b_general`,
   `claim_12_3_c_general` (general).

7. **Proposition 234.1, p. 234: quantifiers of the product formula.** The book requires
   µ(I(θᵢ, h))(θ, h) = ∏_{j≠i} µⱼ(h)(θⱼ) "for all θ ∈ Θ and h ∈ H", but I(θᵢ, h) exists only for
   nonterminal h with i ∈ P(h), and (θ, h) lies in I(θᵢ, h) only when θ has i-th component θᵢ.
   Formalised for every history (θ, h) of every information set I(θᵢ, h) (equivalently: µ agrees
   with `prodBelief G µ'` on every information set); the µ'ⱼ(h) are probability measures at every
   h ∈ H, as printed. Lean: `proposition_234_1`, `exercise_234_2`, `claim_12_3_i`.

8. **Proposition 234.1, p. 234: class of games.** Stated and proved for Bayesian extensive games
   with observable actions whose game form has one mover per history (`E.toSimultaneous`), the
   class for which the associated game is built in Associated (item 6). The general case is
   `proposition_234_1_general` on `sqForm` (item 27); the old statement is also re-derived from it
   (`proposition_234_1_of_general`). The associated game's perfect recall (not stated by the book)
   enters through `condExpPayoff_assoc` (no absent-mindedness); it is proved, not assumed
   (`assoc_hasPerfectRecall`). Lean: `proposition_234_1`, `claim_12_3_i`.

## §12.3: Examples 234.3 and 236.1, Exercise 237.1

9. **Example 234.3, pp. 234-235: beliefs not printed; "may be a PBE" made precise.** The book
   gives µ₁ only after (C,L), (C,M), (C,R). Bayesian updating forces µ₁(∅) = prior, µ₁(Out) = ½ on
   x and y each, and µ₁(C) = certainty of z (only z chooses C); we use these (`μ234`). "May
   (depending on the payoffs) be a perfect Bayesian equilibrium" is formalised as: for EVERY payoff
   function the pair satisfies all conditions of Definition 232.1 except sequential rationality
   (`example_234_3_a_iff`), and for the payoffs `u234` it is a PBE (`example_234_3_a`). "Not
   consistent" is proved for every belief system agreeing with µ at (y,C,L) and (x,C,M), the only
   beliefs the book's argument uses (`example_234_3_b`). Lean: `example_234_3_a_iff`,
   `example_234_3_a`, `example_234_3_b`, `example_234_3_c`.

10. **Paragraph before Example 236.1, p. 236: PBE versus SE.** The paragraph claims that "in all
    perfect Bayesian equilibria" of the game the no-reversal requirement fails, but Example 236.1
    argues only about sequential equilibria, and PBE is strictly weaker than SE (Example 234.3).
    The claim is true for PBE: proved directly (`example_236_1_pbe`, `claim_12_3_m`); the SE
    version (`example_236_1`, `claim_12_3_n`) follows through Proposition 234.1. Non-vacuity:
    sequential equilibria (hence PBE) exist (`example_236_1_exists`).

11. **Example 236.1, p. 236: gap in "player 1 chooses X after ℓ".** The printed reason ("otherwise
    player 1 chooses C after ℓ and (ℓ,C,C)" when q = β₂(I²)(C) > 1/5) presupposes that player 2
    chooses C at I¹ and leaves the cases q ≤ 1/5 (in particular q = 1/5, where type ℓ is
    indifferent at the start) to the reader. Argument used: if q > 0 then ℓ chooses C after
    (ℓ,C,C); if ℓ had positive probability at I¹, Bayesian updating at (C,C) would make player 2
    sure of ℓ at I², where X is strictly better, contradicting q > 0; if q = 0, C gives ℓ nothing
    while X gives 2. Hence ℓ chooses X at the start, player 2 is sure of r at I¹ and chooses C there,
    q ≤ 1/5, and X at I² (optimal iff µ(ℓ | I²) ≥ 1/11) needs µ(ℓ | I²) ≥ 1/11 > 0. Conclusion as
    printed. Lean: `example_236_1_pbe`, `pbe236_bayes2`, `pbe236_I2`.

12. **Exercise 237.1, p. 237: modelling choices.** The offer set is any finite type `O` with a
    price map (`exercise_237_1`; the book's finite set of prices containing 2 and 5 is
    `exercise_237_1_finset`). No discounting (none stated). Payoffs: sale at p gives player 1 p and
    player 2 (value + 2) − p; no sale gives player 1 her value, player 2 zero. In the equilibrium
    player 2 rejects the price 5 although, being sure that the value is 3, he is indifferent; this
    is needed when 5 is the largest offer (not an error). The sequential
    equilibrium is that of the associated game (claim 12.3.b), with trembles of order ε (value 0),
    ε³ (value 3) and ε (player 2). Lean: `exercise_237_1`, `exercise_237_1_finset`, `bar_isSE`.

## §12.3.1: Example 237.2 and Exercise 238.1

13. **Example 237.2, pp. 237-238: hidden assumptions and the notion of PBE.** The book leaves
    `e ≥ 0` and `θᴸ > 0` implicit (both needed for the payoff `w − e/θ` and for the equivalence
    `θᴸ ≤ w* − e*/θᴸ ⇔ e* ≤ θᴸpᴴ(θᴴ − θᴸ)`), writes the payoff as `w − e/θ` (θ = θ₁), and applies
    Definition 232.1, which (through §6.2's lotteries) is defined only for finite game forms. We
    assume `0 < θᴸ < θᴴ` and full-support priors (`SpenceGame.Valid`) and state the PBE conditions
    for pure strategies directly (`IsSpencePBE`: sequential rationality against pure deviations,
    Bayesian updating; correct initial and action-determined beliefs hold by construction); on
    finite discretisations these are exactly Definition 232.1 (`grid_isPBE_iff`). The pooling
    derivation checks only type θᴸ's deviation (θᴴ's is implied since e*/θᴴ ≤ e*/θᴸ), and its
    "only if" direction uses that every wage is at least θᴸ (the receiver pays E_µθ ≥ θᴸ,
    `claim_12_3_r`); both directions are proved (`example_237_2_pooling`). Results as printed are
    correct. Lean: `SpenceGame.Valid`, `SpenceGame.IsSpencePBE`, `example_237_2_pooling`,
    `example_237_2_separating`, `example_237_2_classify`.

14. **Exercise 238.1, p. 238: sequential equilibrium of a continuum game.** The book asks to
    verify that the PBE of Example 237.2 are sequential equilibria, but sequential equilibrium
    (Definitions 224.2 and 225.1) is defined only for finite games (consistency uses completely
    mixed strategies on finitely many actions), and education and wages are continua. What is
    true and proved: every PBE of the continuum game whose beliefs after educations chosen by no
    type are "type θᴸ" (this covers all the pooling and separating equilibria the book describes),
    restricted to ANY finite grid of educations (injective, nonnegative values) containing the
    educations chosen and any finite set of wages containing the wages paid on the grid, is a PBE
    (Definition 232.1) and its assessment is a sequential equilibrium (Definition 225.1) of the
    associated extensive game; the trembles have type θᴸ and the employer trembling with
    probability εₙ and type θᴴ with εₙ², so off-path posteriors tend to θᴸ. Lean:
    `exercise_238_1`, `exercise_238_1_pooling`, `exercise_238_1_separating`, `exercise_238_1_ex`,
    `grid_isSE`, `grid_isPBE_iff`, `isGridPBE_of_isSpencePBE`.

## §12.3.2: the chain store, Example 239.1 and pp. 240-243

15. **Example 239.1 / p. 241: existence of `k*`.** The book defines `k*` as "the smallest value
    of `k` for which `ε < b^{K−k+1}`", tacitly assuming it exists ("small probability ε"). It
    exists iff `ε < b` (for `K ≥ 1`); if `ε > b` no challenger ever enters on the path.
    Lean: `kwIsKStar` (indexed by `j = k* − 1`), `kw_exists_kstar_iff`, `kw_no_entry_of_lt`.

16. **p. 241: "all challengers through `k* − 1` stay out" (knife edge).** False when
    `ε = b^{K−k*+2}`: challenger `k* − 1` is then on the graph and randomises (`Out` with
    probability `1/a`). Only challenger `k* − 1` can tie. True statement: challengers
    `1, …, k* − 2` stay out for sure, challenger `k* − 1` stays out for sure iff
    `ε ≠ b^{K−k*+2}`. Lean: `claim_12_3_x` (second to fourth conjuncts), `kw_tie_only_last`,
    `claim_12_3_v`, `claim_12_3_af` (hypothesis `ε ≠ b^{K−k*+2}`).

17. **Error, p. 241, parenthetical.** "(If, contrary to its strategy, one of them [challengers
    before `k*`] enters then the regular chain-store, as well as the tough one, responds by
    fighting, after which the beliefs of subsequent challengers that the chain-store is tough are
    also maintained at `ε`.)" is false for challenger `k* − 1` (whenever `k* ≥ 2`): then
    `t(h) = k* − 1` and `µ = ε < b^{K−k*+1} = b^{K−t(h)}`, so the regular chain-store randomises
    (fights with probability `< 1`) and after `F` the belief jumps to `b^{K−k*+1} > ε`. True for
    challengers `1, …, k* − 2` (there `ε ≥ b^{K−k}`). Lean: `claim_12_3_x_printed_false`
    (instance with `k* = 3`: `kwEx_kstar`), corrected statement in `claim_12_3_x` (last
    conjunct). Does not affect Exercise 243.1.

18. **p. 241: "The regular chain-store responds by randomizing" after the entry of `k*`.** Holds
    only if `k* < K` (i.e. `ε < b²`); if `k* = K` the strategy prescribes `C` (`t(h) = K`), so the
    regular chain-store cooperates for sure. Lean: `claim_12_3_x` (sixth and seventh conjuncts).

19. **p. 243: "The number of periods remaining after the first entry (`K − k*`) is independent of
    the length of the game."** Needs `K ≥ n̄`, where `n̄ = max{n ≥ 1 : bⁿ > ε}`; then
    `K − k* = n̄ − 1` and `k* − 1 = K − n̄` periods pass without entry. For `K < n̄`, `k* = 1` and
    `K − k* = K − 1` depends on `K`. Lean: `claim_12_3_ae` (with the qualifier),
    `claim_12_3_ae_printed_false` (`b = 1/2`, `ε = 1/10`: `K − k* = 0` for `K = 1`, `= 2` for
    `K = 4`).

20. **p. 243: "The probability with which the challenger chooses to enter makes the
    chain-store's expected payoff 0 regardless of its future actions."** Imprecise (wording). The
    true statement: at a challenger's history on the graph the regular chain-store's
    continuation value is `(1/a)·a + (1 − 1/a)·0 = 1`, so after the preceding entry fighting
    (`−1 + 1 = 0`) and cooperating (`0 + 0`) give the same payoff: the challenger's mixing makes
    the regular chain-store indifferent. Lean: `claim_12_3_ac`, `claim_12_3_ac_value`
    (Definition 232.1's expected payoff is the payoff so far plus `1`).

21. **Modelling of Example 239.1 (departures of form, not errors).** The game form is project
    05's `chainStoreForm K` with flattened per-period outcomes (`Out ↦ false`, `(In, c) ↦
    [true, c]`, `true` = `C`); challenger `k` of the book is `some (k − 1)`. The challenger's
    strategy is written with `µ` compared to `b^{K−j}` where `j = t(h)` is the number of completed
    periods (the book's `b^{K−k+1}` with `k = j + 1`). The parameters are bundled in `KWParams`
    (`a > 1`, `0 < b < 1`, `0 < ε < 1`; `ε ∈ (0, 1)` is needed for `p_CS` to be a positive
    prior, which Definition 231.1 requires). The comparison with "the unique subgame perfect
    equilibrium of the perfect information game" (pp. 238-240) uses project 05's chain-store game
    of §6.5.1 (Figure 105.1 payoffs, `claim_6_5_e`), which is the game the book refers to; the
    uniqueness of the SPE for the payoffs `a`, `b` of §12.3.2 (same per-period rankings) is not
    re-proved. Lean: `claim_12_3_t`, `claim_12_3_v`.

## §12.4: Examples 244.1, 244.2 and 246.1, Exercise 246.2

22. **Example 244.1, p. 244: "with high probability player 1 chose M".** The sequential
    equilibria with outcome `(L, ℓ)` (pure) are exactly those with belief `µ(M) = α ≥ 1/4`
    (player 2 prefers `ℓ` iff `3α ≥ 1 − α`); `α = 1/4` is not a "high" probability. More
    generally every sequential equilibrium in which player 1 chooses `L` (player 2 possibly
    mixing) has `µ(M) ≥ 1/4`. Lean: `example_244_1_b`, `example_244_1_b_quarter`,
    `claim_12_4_c`.

23. **Example 244.2, pp. 244-245: the two types of sequential equilibrium.** The book says that
    in the first type "player 2 fights if he observes Q" (and symmetrically in the second). When
    player 2's belief that player 1 is weak after the unused breakfast is exactly `1/2`, he may
    also randomise, fighting with any probability in `[1/2, 1]` (the types then do not deviate:
    `3 − 2f ≤ 2` iff `f ≥ 1/2`). With these responses included the classification is exhaustive
    (also among mixed strategies: no separating, hybrid or doubly mixed equilibria). Lean:
    `example_244_2_printed_false` (an SE with fighting probability `1/2` after `Q`), `bq_iff`,
    `bq_scalar`, `example_244_2_pbe`, `example_244_2_se`.

24. **Example 246.1, p. 246: wording and the refinement used.** The example speaks of "the firms"
    (plural), while Example 237.2 has one employer with payoff `−(w − θ₁)²` (the competing firms
    are the motivation only). The refinement is an informal argument "like those in the previous
    example"; we formalise it as the test `FailsIntuitive` (some education `e` is worse for θᴸ
    than her equilibrium payoff even at wage θᴴ, and better for θᴴ at wage θᴴ), which for PBE is
    exactly MWG's intuitive criterion (13.AA.4) in the education game
    (`failsIntuitive_iff_violatesIC`). The existence of the deviation in (a) ("such a value of `e`
    clearly exists") needs `w* < θᴴ`, i.e. `pᴸ > 0` (guaranteed by Definition 231.1); the set of
    such `e` is the open interval `(e* + θᴸ(θᴴ − w*), e* + θᴴ(θᴴ − w*))`. (c) is stated for
    "sequential equilibria", which are undefined here (item 14); we prove it for PBE: every
    surviving PBE is the least-cost separating one and that one survives. Lean:
    `example_246_1_a_interval`, `example_246_1_a`, `example_246_1_b`, `example_246_1_c`,
    `example_246_1_c_exists`, `example_246_1_c_mwg`.

25. **Exercise 246.2, pp. 246-247: the prior is not given.** The probability `q` that player 1
    is negligent is not specified, and the set of sequential equilibria depends on it. We take
    `q ∈ (0, 1)` as a parameter and answer by cases: pooling on `5` (`PT5`) for every `q`;
    pooling on `3` (`PT3`) with `3` accepted if `q < 3/5`, accepted with probability `a₃` and
    `5` with probability `a₅ ≤ 4a₃/3` if `q = 3/5`, and both offers rejected if `q > 3/5`;
    hybrid equilibria (`PTH`) only for `q > 3/5`; no separating equilibria. Also "pay 5 to
    player 2 if he is negligent": "he" is player 1 (pronoun slip). Lean: `ptPrior`, `ptGame`,
    `pt_iff`, `pt_scalar`, `exercise_246_2_b`, `exercise_246_2_b_no_separating`.

26. **Exercise 246.2 (c), p. 246: "suggest a criterion".** Formalised as the D1 criterion
    (Cho–Kreps; for two types Banks–Sobel's universal divinity), `PassesD1`: it eliminates every
    equilibrium pooling on `5` (for every prior) and keeps, for every prior, a sequential
    equilibrium pooling on `3`. The intuitive criterion of Example 244.2 (MWG's (13.AA.4)) is not
    enough here: the pure equilibrium pooling on `5` passes it. Lean: `exercise_246_2_c`,
    `exercise_246_2_c_ic`.

27. **Proposition 234.1, p. 234, with simultaneous moves: beliefs inside the sequentialised
    information sets.** In the sequentialised associated game (item 6) the information set of
    the r-th mover `i` after `h` contains `(θ', h)` followed by every choice of components of the
    earlier movers. Consistency then forces
    `µ(I)(θ, h, a₁, …, a_r) = ∏_{j≠i} µ'ⱼ(h)(θⱼ) · ∏_{k earlier} σₖ(θₖ)(h)(aₖ)` (the earlier
    movers' strategies weight their components), and the book's formula
    `µ(I(θᵢ, h))(θ, h) = ∏_{j≠i} µ'ⱼ(h)(θⱼ)` holds for the marginal on `(θ, h)` (the sum over the
    members with type profile `θ`). Both are proved, with the PBE conclusion, for every finite
    BEGOA. The MWG and Tirole bridges use the same belief system `sqBelief G σ µ`. Lean:
    `sqBelief`, `sum_sqBelief_type`, `proposition_234_1_general`, `exercise_234_2_general`,
    `claim_12_3_i_general`, `isWeakPBE_of_isPBE_general`, `isTPBE_of_isPBE_general`.
