# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.Implementation`). Page references are to the printed book (Osborne and Rubinstein, *A
Course in Game Theory*, MIT Press, 1994), and items are grouped by section in book order.
Claims false as printed, with counterexample theorems: Lemma 181.4 (a) and (b) without nonempty
values (`lemma_181_4_a_printed_false`, `lemma_181_4_b_printed_false`), Proposition 181.2 without
nonempty values (`proposition_181_2_printed_false`), "any selection of `f` is strategy-proof" in
the proof of Proposition 181.2 (`claim_10_3_h_printed_false`), Exercise 185.1 in the literal
Definition 179.2 reading (`exercise_185_1_printed_false`), Lemma 185.2 without nonempty values
(`lemma_185_2_printed_false`), the strict inequality in the proof of Proposition 187.2
(`claim_10_4_i_printed_false`), Example 189.1 (i) and (ii)
(`example_189_1_printed_false`, `example_189_1_ii_printed_false`), claim 10.5.c
(`claim_10_5_c_printed_false`) and Proposition 193.1 (`proposition_193_1_printed_false`). The
other items make informal claims precise, state hypotheses explicitly, record the readings and
bridges used, or construct an example the book asserts without one (claim 10.4.c).

## §10.1-§10.2: choice rules, game forms, implementation

1. **Set-valued choice rules (Defs 179.1, 179.2, p. 179).** The book writes `f : P → C` for a choice
   rule whose values are subsets of `C`. We use `ChoiceRule ι C = PrefProfile ι C → Set C` and
   quantify over `≿ ∈ P`; only the values on `P` matter. No change of content. Names: `ChoiceRule`,
   `SImplements`, `TruthfullySImplements`.

2. **Environment hypotheses (p. 179).** The book's `N` finite with `|N| ≥ 2` are fields of
   `Environment`; the implementation notions (`SImplements`, `SImplementable`,
   `TruthfullySImplements`) and solution sets (`dseSet`, `nashSet`, `speSet`) do not assume them (a
   generalisation, not a strengthening). Solution sets are defined for every profile and agree with
   projects 01 and 05 (`ORStrategicGames`, `ORPerfectInformation`) on preference profiles
   (`mem_dseSet_iff`, `mem_nashSet_iff`, `mem_speSet_iff`).

## §10.3: dominant strategy implementation, Gibbard-Satterthwaite, Groves

3. **Lemma 181.4 (p. 181), nonempty values.** The book's proof chooses a dominant action `aⱼ(≿ⱼ)`
   for every player, which needs `f(≿) ≠ ∅` for `≿ ∈ P`. Without it both parts are false: with two
   players, `P = {≿}` (player 0 prefers `true`, player 1 indifferent) and `f ≡ ∅`, the exclusive-or
   game form `xorForm` has no DSE, so it DSE-implements `f`, but no game form truthfully implements
   `f` and no `G*` has `g*(≿) ∈ f(≿)`. Corrected: `lemma_181_4_a`, `lemma_181_4_b` (hypothesis
   `hne`); counterexamples `lemma_181_4_a_printed_false`, `lemma_181_4_b_printed_false`. Part (b)
   also assumes `C ≠ ∅` (with nonempty values this only excludes `C = P = ∅`, where no game form
   with outcomes in `C` exists). In (b) `aⱼ(≿ⱼ)` is chosen arbitrarily when `≿ⱼ` has no dominant
   action (relations not occurring in `P`). In (a) the book's `g'` uses each player's report about
   himself; we build it directly from `G` (same game form).

4. **Proposition 181.2 (p. 181), nonempty values.** The theorem is false without `f(≿) ≠ ∅`: two
   players vote on `C = {0, 1, 2}` and the outcome is the median of the votes and `1`. The rule it
   DSE-implements satisfies (181.3) (single-peaked unanimous profiles), has a DSE `(0, 2)` with
   outcome `1` at `0 ≻₀ 1 ≻₀ 2`, `2 ≻₁ 1 ≻₁ 0` (nobody's favourite), so it is not dictatorial; its
   value is empty e.g. when both rank `0 ≻ 2 ≻ 1`. Corrected: `proposition_181_2` (hypothesis
   `hne`); counterexample `proposition_181_2_printed_false`.

5. **Proof of Proposition 181.2 (p. 183), claim 10.3.h.** "Any selection `g*` of `f` is
   strategy-proof" is false: for "player 0's favourite outcomes" on `Bool` (implemented by letting
   player 0 choose), the selection picking player 1's reported worst outcome when player 0 is
   indifferent is not strategy-proof (`claim_10_3_h_printed_false`). Also "each selection is
   dictatorial, so `f` is" needs one dictator for all selections. Repair: product selections
   `g((σᵢ(≿ᵢ))ᵢ)` are strategy-proof selections attaining every element of `f(≿)` (`claim_10_3_h`),
   and all have the same dictator (`dictator_eq_of_agree_off`, players changed one at a time); used
   in `proposition_181_2`.

6. **Lemma 182.2 / Proposition 181.2, method.** MWG's Gibbard-Satterthwaite theorem (23.C.3) uses
   real-valued types and strict preferences; weak orders on an arbitrary `C` need not have real
   representations. We bridge to MWG's preference-form Proposition 21.E.2 (the core of 23.C.3) on
   the strict domain and prove the extension to weak orders (tie-breaking refinements, `lexRefine`)
   and to set-valued rules. Finiteness of `N` (the book's environment) is used. No change of
   content.

7. **Claim 10.3.f (p. 182).** The book's "her most preferred action" means "most preferred outcome".
   The argument needs `f(≿) ≠ ∅` on `P` (player `j`'s relation has a second-ranked outcome) and that
   `P` contains the profile in which `j` reports a relation ranking her favourite second; these are
   hypotheses of `claim_10_3_f`, with an instance (`claim_10_3_f_instance`, outcomes `Bool`, all
   strict profiles).

8. **Exercise 183.1 (p. 183).** In the display, `a` is bound (the common strict favourite), not a
   fixed outcome. We assume `N ≠ ∅` (the book has `|N| ≥ 2`); the proof works for every nonempty
   `N`. Exercise 182.1 uses finiteness of `N` (book's environment).

9. **Proposition 184.2 / Exercise 185.1, reading of "truthfully DSE-implemented" (p. 184-185).** The
   book uses own-type announcements `Aᵢ = ℝ`, not Definition 179.2's profile announcements `Aᵢ = P`.
   We prove the own-type reading (`OwnTypeTruthfullyDSE`, equivalent to strategy-proofness:
   `ownTypeTruthfullyDSE_iff`): `proposition_184_2`, `exercise_185_1`. Literal Definition 179.2
   reading: Proposition 184.2 is TRUE (`proposition_184_2_literal`: outcome computed from each
   player's report about himself), Exercise 185.1 is FALSE (`exercise_185_1_printed_false`): with `N
   = {1, 2}`, `γ = 0`, the game form `literalForm` (Groves outcome, but player 1 is additionally
   charged player 2's report of player 1's value) has truth as a DSE, and the induced choice
   function `literalRule`, `m₁(θ) = x(θ)(−θ₂) + θ₁`, `m₂(θ) = x(θ)(−θ₁)`, satisfies `x(θ) = 1 ⇔ θ₁ +
   θ₂ ≥ 0` but has no Groves payments (neither `+hⱼ` nor `−hⱼ` form).

10. **Proposition 184.2 also holds in the sense of Definition 179.1** when `|N| ≥ 2` (not stated in
    the book): truth is the unique dominant action, so the Groves mechanism DSE-implements `f`
    (`proposition_184_2_dse_implements`). Hence in `claim_10_3_j` DSE-implementability (179.1) ⇔
    Groves payments ⇔ own-type truthful DSE-implementability.

11. **Sign of `hⱼ`.** Proposition 184.2 writes `+hⱼ`, Exercise 185.1 writes `−hⱼ`; equivalent
    (`isGrovesRule_iff_neg`). Not an error.

12. **Unused hypothesis.** `γ ≥ 0` (p. 183) is never used and is not assumed. The MWG encoding (cost
    share `γ/n`) assumes `N ≠ ∅` (part of the book's environment, `|N| ≥ 2`).

13. **MWG Green-Laffont bridge.** MWG Proposition 23.C.5 needs every valuation `K → ℝ` to arise for
    some type; O&R's valuations have `v(0) = 0`. We normalise by enlarging the type space to `ℝ × ℝ`
    (adding a type-dependent constant, `grovesValExt`), which changes no incentives, and restrict
    back. (Tirole's bridge `answer_11_3_green_laffont_groves` is the budget-balance result and is
    not used.)

## §10.4: Nash implementation, Maskin, Examples 189.1 and 190.1

14. **Lemma 185.2, nonempty values (p. 185).** The book: a Nash-implementable choice rule is
    truthfully Nash-implementable. True only if `f(≿) ≠ ∅` for every `≿ ∈ P` (the proof picks a Nash
    equilibrium of `⟨G, ≿⟩` with outcome in `f(≿)`). We prove `lemma_185_2` with this hypothesis and
    the equivalence `lemma_185_2_iff` (for Nash-implementable `f`: truthfully Nash-implementable ⇔
    all values nonempty). Counterexample to the printed statement, `lemma_185_2_printed_false`: two
    players, `P = {≿}` with player 0 strictly preferring `true` and player 1 strictly preferring
    `false`; the exclusive-or game form has no Nash equilibrium, so it Nash-implements the empty
    rule, which no game form truthfully Nash-implements.

15. **Proof of Proposition 187.2, strict vs weak (p. 188).** The book: any deviation from `((≿, c,
    0))ᵢ` that affects the outcome yields `c' ≺ⱼ c`. Rule 1 only gives `c ≿ⱼ c'` (the complainant's
    outcome is accepted when `c ≿ⱼ cⱼ`, including indifference). Corrected `claim_10_4_i` (weak);
    `claim_10_4_i_printed_false`: three players, outcomes `Bool`, everyone indifferent, `f(≿) =
    {true, false}` (monotonic, no veto power): player 0's deviation to `(≿, false, 0)` changes the
    outcome to `false`, not strictly worse. The equilibrium claim is unaffected. The undefined `≿'`
    in the third case's deviation `(≿', b, m'')` may be any profile in `P` (we use the true one);
    rule 2's tie-break is a fixed choice; a deviator uses a strictly larger number (`repullo_win`).
    The book's case "all agree on `(≿', c*, m)` with `c* ∉ f(≿')`" falls under rule 2 in our
    formalisation and is covered by the last case of `claim_10_4_j`.

16. **Hypotheses made explicit.** Proposition 186.2 assumes the members of `P` are preference
    profiles (book's environment; only completeness used). Proposition 187.2 is proved for arbitrary
    (non-product) `P` and set-valued `f` with possibly empty values; `claim_10_4_j` needs neither
    preference-profile hypothesis, `claim_10_4_i` uses reflexivity. `claim_10_4_k` assumes `N`
    finite and nonempty (`|N| ≥ 2` in the book); with our "all but possibly `j`" form of no veto
    power (equal to the book's `|N| − 1` form when `N ≠ ∅`, `definition_187_1`).

17. **Claim 10.4.c (p. 186), counterexample constructed.** The book asserts without example that
    own-relation announcements do not suffice for Nash implementation. Solomon's example is not a
    counterexample (not Nash-implementable at all). Ours, `claim_10_4_c`: `N = {0,1,2}`, `C =
    {a,b,d}`, `θ`: `d ≻₀ b ≻₀ a`, `a ≻₁ d ≻₁ b`, `a ≻₂ b ≻₂ d`; `θ'`: `b ≻'₀ d ≻'₀ a`, `d ≻'₁ a ≻'₁
    b`, player 2 unchanged; `f(θ) = {a}`, `f(θ') = {b}` is monotonic with no veto power (so
    Nash-implementable by Proposition 187.2 and truthfully Nash-implementable by Lemma 185.2), but
    in any game form with own-relation actions the announcement `(θ'₀, θ₁, θ₂)` must give `a`
    (player 0's strict worst under `θ`) and `b` (player 1's strict worst under `θ'`).

18. **MWG bridges.** MWG's Maskin theorem (`maskin_fullyImplements`) and Proposition 23.BB.1 are for
    product type spaces with real utilities; O&R's `P` is an arbitrary set of weak-order profiles
    (no utility representation in general). We prove O&R's statements directly and derive the
    type-profile cases from MWG (`proposition_187_2_mwg`, `proposition_186_2_mwg`). Claim 10.4.k is
    obtained from MWG Proposition 21.E.1 (Muller-Satterthwaite) on the domain of all rational
    profiles.

19. **Example 189.1 (i), strict preferences needed (p. 189).** The book: if player `i` is the single
    player who prefers to have the object, the only equilibrium outcome of the Yes/No game is that
    `i` gets it. False: an indifferent player `j < i` saying Yes (others No) gets the object in a
    Nash equilibrium. Counterexample `example_189_1_printed_false`: two players, player 0
    indifferent between all outcomes, player 1 prefers to have the object; (Yes, No) is a NE in
    which 0 gets it. Corrected `example_189_1` / `example_189_1_implements`: every player other than
    `i` strictly prefers not to have the object (`ShunsObject`).

20. **Example 189.1 (ii), "any other action profile is not an equilibrium" (p. 190).** False.
    Counterexample `example_189_1_ii_printed_false`: three players, privileged 0 and 1, player 2
    strictly prefers not to have the object and is indifferent about who gets it; players 0 and 2
    name 0, player 1 names 2: a NE (0 gets the object; 1 cannot break the consensus of 0 and 2; 2
    gets his best). The implementation conclusion survives: every NE gives the object to a
    privileged player (`example_189_1_ii_outcome`) and the form Nash-implements the rule
    (`example_189_1_ii`). Implicit hypotheses made explicit: `|N| ≥ 3` (the `n − 1` consensus is
    unique, `namedByAllBut_unique`), non-privileged players strictly prefer not to have the object,
    and a fixed tie-break for the largest number (our proofs only use a strictly largest number).

21. **Example 189.1, preferences over others' receipt (p. 189).** The book does not say how players
    rank outcomes in which someone else gets the object. Our hypotheses (`WantsObject`: own receipt
    strictly best; `ShunsObject`: own receipt strictly worst) fix only the comparisons used; the
    example profiles (`yesNoProfile`, `privProfile`, `privEx`) make each player indifferent among
    the others' receipt.

22. **Example 190.1, `ε` (p. 190).** The book takes `ε > 0` "small enough"; every `ε > 0` works
    (`example_190_1_nash`, `example_190_1` are stated for all `ε > 0`). The book shows monotonicity
    "for example" in one direction; the other direction uses player 1 with `(1, M, 0)`
    (`claim_10_4_n`, third and fourth parts). `claim_10_4_n` needs only `v_L < v_H`. Not an error.

## §10.5: subgame perfect equilibrium implementation, virtual implementation

23. **Example 191.2, `v_L > 0` (p. 191).** The book assumes `v_L < M < v_H` and `ε > 0`; under `≿`
    player 1's choice between "mine" (payoff `v_H`) and "his" (payoff `0`) needs `v_H > 0`, which
    the example inherits from Example 186.3/190.1 (`v_H > v_L > 0`). We assume `0 < v_L` as in
    `example_190_1` (`example_191_2_spe`, `example_191_2`). Not an error.

24. **Lotteries (192.1).** O&R's lotteries over `C*` are unspecified; we use finitely supported
    probability distributions (`Lottery`, a nonnegative `X →₀ ℝ` of mass one, expectation
    `Finsupp.linearCombination`). All lotteries of the book are finitely supported. Positive affine
    transformations other than translations change the preference on `C` (fines are in money units),
    so only `uᵢ ↦ uᵢ + βᵢ` leaves the induced profile unchanged (`lfProfile_add_const`).

25. **Claim 10.5.c (p. 193).** The book: for any pair of distinct payoff functions in `U` (no
    constant function) there are lotteries `L, L'` with `v(L) > v(L')` and `v'(L') > v'(L)`. False:
    `v' = v + 1` (`claim_10_5_c_printed_false`). True (`claim_10_5_c`) when `v, v'` are nonconstant
    on `C*` ("excludes the constant function" read as "no member constant on `C*`") and `v'` is not
    a positive affine transformation of `v`; three-point lotteries suffice (`sep_arith`).

26. **Proposition 193.1 false as printed (p. 193).** `proposition_193_1_printed_false`: three
    players, `C* = {false, true}`, `U = {v, v + 1}` with `v = 1_true` (finite, no constant member),
    `f(u) = true` iff `u₁ = v`. The profiles `(v, v, v)` and `(v + 1, v, v)` induce the same
    preferences on `C`, hence the same games and SPE, while `f` differs; with `ε = 1/4` the two
    probabilities `≥ 3/4` of `true` and of `false` under one lottery are impossible. Corrected
    `proposition_193_1`: add "no two distinct members of `U` are positive affine transformations of
    each other" (and `C*` nonempty, the book's `c* ∈ C*`). Instance: `proposition_193_1_instance`
    (`U = {1_true, 1_false}`). Sharp version (settled): the hypothesis can be weakened to "no two
    distinct members of `U` differ by a constant" (dropping also "no member constant on `C*`")
    if the stage-`K + 1` lotteries `L*(w, v, v')` are replaced by consequences with fines
    `O*(w, v, v')`: when `v' − v` is not constant, take `x, y` with
    `v(x) − v(y) ≠ v'(x) − v'(y)` and the options `(x, m)`, `(y, 0)` with `m` halfway between
    the two differences (`vspe_exists_fineSep`); the rest of the proof is unchanged
    (`proposition_193_1_sharp`; `VSPEData` carries the stage-`K + 1` menu `piece`, `sfine`, with
    `sfine = 0` and `piece = vspePiece` for the book's construction). This is optimal: if `U`
    contains distinct `v` and `v + β` and `|C*| ≥ 2`, some `f` is not virtually
    SPE-implementable by any game form (`proposition_193_1_sharp_converse`), whence the
    characterisation `proposition_193_1_iff`. Instance with `U = {1_true, 2 · 1_true}`, outside
    the corrected hypothesis: `proposition_193_1_sharp_instance`.

27. **`D` (p. 194).** The book's `D = max{v(c) − v(c')}` over all `c, c' ∈ C*` need not exist for
    unbounded `v`. We take the maximum over the finite set `range(f) ∪ {c*}` (over `Uᴺ`) of
    consequences that stage lotteries can contain (`vspeD`, `le_vspeD`); no boundedness hypothesis
    is needed.

28. **`L*` ties (p. 193).** `L*(u, v, v')` is "the member preferred by `u`"; when `u` is indifferent
    we take `L(v, v')` (`Lstar`). The inequalities of `claim_10_5_d` hold for any tie-break.

29. **The "last player not to announce the truth" argument (pp. 194-195).** The book argues about
    the last liar along an equilibrium; but an SPE must also be truthful off the path, where the
    mover may himself have lied earlier (then deviating to the truth does not save `δ`). We prove,
    by backward induction over all histories (`spe_truthful`), that if all later moves are truthful
    the mover strictly prefers the truth (`pay_firstK`): if all other players of the stage announce
    `u` he saves the odd-player-out fine `δ/K` (lottery unchanged, last-liar fine not increased);
    otherwise he is not the last liar after telling the truth and saves `δ` at a cost of at most `(1
    − ε)D/K + δ/K`. Existence of the SPE (not argued by the book) follows by checking the truthful
    profile with the one-deviation property (`truthProfile_isSubgamePerfect`).

30. **`ε` in the conditions on `δ` (p. 194).** pdftotext drops `ε` in "`εB/|N| > δ`"; the page image
    has it. We use `εB/|N| > δ` (`claim_10_5_g`, `VSPEData.Calibrated`).

31. **Degenerate cases and `ε ≥ 1`.** The construction requires `ε ≤ 1` for the weights `(1 − ε)/K`;
    for arbitrary `ε > 0` we run it with `ε₀ = min(ε, 1/2)` (`exists_calibrated`). When `|U| ≤ 1`
    (`W = ∅`) the stage-`K + 1` lottery of a player is `[c*]` (`vspePiece`), and `B = 1` (`vspeB`);
    no deviation exists in stage `K + 1` then.

32. **Consensus and odd player out (p. 193-194).** "All players except possibly one announce `(uᵢ)`"
    and "the odd player out" are well defined only for `|N| ≥ 3` (`claim_10_5_f`, with the
    two-player counterexample); with `|N| ≥ 3` the consensus profile is unique, so `stageCons`
    (defined by choice) equals `f(p)` for the consensus `p` (`VSPEData.stageCons_eq`).
