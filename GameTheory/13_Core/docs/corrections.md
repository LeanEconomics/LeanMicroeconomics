# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.Core`). Page references are to the printed book (Osborne and Rubinstein, *A Course in
Game Theory*, MIT Press, 1994). Items marked "misprint", "misspelling" or "false as printed" are
errors in the printed text; the others are departures that make an informal claim precise, fill
a gap in an argument, state hypotheses explicitly, record a representation choice or give the
answer to an exercise the book leaves to the reader.

## §13.1-§13.2: TU games, the core, Examples 259.1-260.3, Exercises 259.3-261.3

1. **Definition 257.1, p. 257: domain of v.** The book defines v on nonempty subsets of N only
   (while Exercise 260.4 uses v(∅) = 0). We take `v : Finset U → ℝ` on all finite subsets of a
   universe `U` with `v ∅ = 0`. Values on sets that are not subsets of N are never used: every
   definition quantifies over coalitions (`IsCoalition`), and the injectivity claim is stated on
   coalitions (`claim_13_5_b`). Lean: `TUGame`, `definition_257_1`.

2. **Payoff profiles on a universe (representation).** Profiles are `x : U → ℝ`; "the core
   consists of the single profile (1/2, …, 1/2)" (Example 259.2, and likewise Example 260.1 and
   Exercise 261.3) is stated as core = {x : xᵢ = … for i ∈ N} (coordinates outside N are free),
   and "the core is a singleton" in Exercise 261.3(b) as "all core profiles agree on N".
   Representation only (item 1).

3. **Exercise 259.3, p. 259: w = 0.** The bound f(w) − f(w − 1) is undefined for w = 0 (f is
   defined on ℝ₊), but it is quantified over i ∈ W = ∅, so the printed set is meaningful and
   correct for every w (core = {x : x_c = f(0)}). No departure: `exercise_259_3` and
   `exercise_259_3_concave` hold for every w.

4. **Exercise 259.3, p. 259: hypotheses.** The characterisation needs only (discrete) concavity
   of f; "nondecreasing" and "f(0) = 0" are not used (if f decreases at w the described set and
   the core are both empty). Proved in general form for f : ℕ → ℝ with nonincreasing increments
   (`exercise_259_3`, reused by Exercise 268.1) and in the book's form for f concave on ℝ₊
   (`exercise_259_3_concave`).

5. **Example 260.1, p. 260: L = ∅.** The proof picks a worst-off seller, which needs L ≠ ∅; for
   L = ∅ the claim still holds (x(B) = 0 with x ≥ 0 gives every buyer 0). `example_260_1`
   treats this case separately; the statement is as printed.

6. **Example 260.3, p. 260: hypotheses.** The counting argument needs only n ≥ 2, not n ≥ 3 odd
   (`majorityGame_core_eq_empty`); `example_260_3` keeps the book's hypotheses.

7. **Exercise 261.1(b), p. 261.** The description of the core holds for every simple game,
   whether or not there is a veto player (`TUGame.core_eq_of_isSimple`); with no veto player both
   sides are empty, which gives (a). `exercise_261_1_b` keeps the book's hypothesis.

8. **Exercise 261.3, p. 261 (answer derived; the book prints none).** With
   v(S) = −|S| min{nc, (n − |S|)c + b} and c ≤ b ≤ nc, n ≥ 1: the core is always nonempty (it
   contains (−b, …, −b)); it is a single payoff profile iff b = nc or n = 1; for b < nc, n ≥ 2 a
   transfer of ε = min{nc − b, c} between two factories stays in the core. c ≥ 0 is not assumed
   (c < 0 forces n = 1). Lean: `exercise_261_3_a`, `exercise_261_3_b_nonempty`,
   `exercise_261_3_b_singleton`, `exercise_261_3_b_not_singleton`, `exercise_261_3_b`.

## §13.3: Proposition 262.1 and its proof

9. **Proof of Proposition 262.1, p. 263: inequality (263.1).** The book takes a nonzero
   (α_N, α) with (α_N, α)·y ≥ 0 > (α_N, α)·(1_N, v(N) + ε) for all y in the cone and ε > 0, "by
   Rockafellar (1970, Theorem 11.3)". That theorem gives only proper (weak) separation of the ray
   and the cone, i.e. ≤ 0 on the ray. The argument still works: from weak separation α ≤ 0, and
   α = 0 would give α_N·1_{i} ≥ 0 for every i and α_N·1_N ≤ 0, so α_N = 0, contradicting
   nonzero; hence α < 0, and x = α_N/(−α) satisfies x(S) ≥ v(S) and x(N) ≤ v(N) + ε for every
   ε > 0, so x is in the core. Proved in this corrected form: `claim_13_3_e_core` (hypotheses:
   nonzero, ≥ 0 on the cone, ≤ 0 on the ray). The printed strict separation is nevertheless true
   for balanced games (take (x, −1) for a core member x): `claim_13_3_e_separation`, obtained from
   Proposition 262.1 (MWG's Farkas proof), not from a separation theorem. Disjointness of ray and
   cone: `claim_13_3_e`. Proposition 262.1 itself (`proposition_262_1`) is obtained through MWG's
   `isBalanced_of_core` and `core_nonempty_of_isBalanced` and the bridges.

10. **p. 263: misspelling.** "Rockafeller" for Rockafellar; no mathematical content.

## §13.4: markets with transferable payoff

11. **Definition of a market, p. 264 (representation).** S-allocations (z_i)_{i∈S} are
    represented as profiles on the universe of agents that are 0 off S (`TPMarket.allocSet`);
    this makes the set of S-allocations compact in the product topology, which is what
    `claim_13_4_a` (the maximum in (264.1) is attained) needs. v(S) is defined as a supremum and
    shown to be attained for S ⊆ N. "Nondecreasing" and f_i ≥ 0 are not needed for Proposition
    264.2 (only continuity, for attainment, and concavity); they are kept as fields of
    `TPMarket`.

12. **Exercise 265.2(b), p. 265 (answer derived).** The book asks whether the core predicts that
    the syndicate benefits its members. It does not: in the syndicate game the core gives the
    syndicate x_s ∈ [1, 3] (`exercise_265_2_b_core`), never more than the total 3 its members
    receive in the unique core profile of part (a) (`exercise_265_2_a`), and possibly less
    (`exercise_265_2_b`). The interpretation is verbal.

13. **p. 265, "let p* be the slope of a tangent to the production function at ω*".** A tangent
    (finite supergradient) exists when ω* is interior (ω* ≫ 0): `claim_13_4_d_exists` (concave
    f ≥ 0 on ℝ^ℓ_+, geometric Hahn-Banach). It need not exist at the boundary: for f(z) = √z and
    ω* = 0 there is none (`claim_13_4_d_no_tangent`). Claims 13.4 d-e are proved for any
    supergradient p* (`claim_13_4_d`, `claim_13_4_e`), for any number ℓ of inputs, not only
    ℓ = 1.

14. **p. 266, "max_z (f(z) − p*(z − ω_i)), the solution of which is ω*": false as printed
    (uniqueness).** ω* is *a* solution (`claim_13_4_e`), not necessarily the only one: with
    f(z) = z, ω = 1, p* = 1 every z solves the problem (`claim_13_4_e_printed_false`).

15. **p. 267, "every market with transferable payoff has a competitive equilibrium, as the
    following exercise shows": false as printed.** It fails without the hypothesis Σ_i ω_i ≫ 0 of
    Exercise 267.2: one agent, one input, ω = 0, f(z) = √z has no competitive equilibrium (the
    only allocation is 0, and 0 does not maximise √z − pz for any p ≥ 0):
    `claim_13_4_h_printed_false`. Corrected: if every component of Σ ω_i is positive a
    competitive equilibrium exists and (Proposition 267.1) the core is nonempty: `claim_13_4_h`.

16. **Exercise 267.2, p. 267: false as printed.** (a) Σ_i X_i and {(z, y) : z ≤ Σ z_i*,
    y ≥ Σ f_i(z_i*)} are not disjoint — both contain (Σ z_i*, Σ f_i(z_i*))
    (`exercise_267_2_not_disjoint`) — so a separating hyperplane separates only weakly, and it
    is not unique. (b) A weakly separating hyperplane with positive output coefficient exists
    when Σ ω_i ≫ 0 (Slater): `exercise_267_2_separation`. (c) For every such hyperplane the prices
    p = −(input coefficients)/(output coefficient) are ≥ 0 and each z_i* solves (266.1)
    (`exercise_267_2_prices`), so (p, z*) is a competitive equilibrium when z* is an allocation
    (`exercise_267_2_ce_of_alloc`). (d) But the problem constrains Σ z_i ≤ Σ ω_i while a
    competitive equilibrium needs an allocation (=): if Σ z_i* < Σ ω_i the coefficients of a
    separating hyperplane need not be competitive prices — one agent, one input, ω = 1, f = 0,
    z* = 0 and the hyperplane y − z = 0 give p = 1, which supports no competitive equilibrium:
    `exercise_267_2_printed_false`. Corrected statement: some separating hyperplane (the one
    supporting Σ X_i at (Σ ω_i, Σ f_i(z_i*))) gives prices with p·(Σω − Σz*) = 0, and handing the
    unused endowment to one agent yields a competitive equilibrium (f_i nondecreasing):
    `exercise_267_2`.

17. **Exercise 268.1, p. 268 (representation).** With indivisible inputs the worth (264.1) is a
    maximum over integer allocations (`intWorth268`), a departure from the definition of a market
    (inputs in ℝ^ℓ_+); the assumption f(0, m) = 0 is used for integer m. "The associated
    coalitional game is the same as that in Exercise 259.3" holds with f̂(m) = f(1, m)
    (`intWorth268_eq`, `exercise_268_1_a`); the assumptions of Exercise 259.3 on f̂ (f̂(0) = 0,
    nondecreasing, concave) follow from f(1, 0) = 0 and the market assumptions on f
    (`exercise_268_1_a_fhat`). The limit hypothesis lim_{m→∞} f(1, m) < ∞ is taken literally
    (`Exercise268Hyp.lim`). Players are a capitalist c and a set W of k workers in an arbitrary
    universe rather than {1, …, k+1}.

## §13.5: coalitional games without transferable payoff

18. **Definition 268.2, p. 268: X = ℝ^N.** In the association of a TU game, X = ℝ^N is
    represented by `U → ℝ` (coordinates outside N free, as for TU payoff profiles), and V(S)
    imposes xⱼ = 0 only for j ∈ N \ S, as printed. With this choice the two cores coincide as
    sets (`claim_13_5_c`). Preference relations are required complete and transitive (O&R's
    meaning of "preference relation", Ch. 1). Lean: `TUGame.toNTU`, `CoalitionalGame`.

19. **Definition 268.3, p. 268: order of the tuple.** Written ⟨N, V, X, (≿ᵢ)⟩ against
    Definition 268.2's ⟨N, X, V, (≿ᵢ)⟩ (cosmetic). Lean: `CoalitionalGame.core`.

## §13.6: exchange economies

20. **"Nondecreasing" and "increasing" preference relations (pp. 269-273).** O&R define these
    words only for functions (p. 7, where x > y means every coordinate is larger), and the proof
    of Lemma 272.2 needs more than the standing assumptions. We read them the same way for
    relations: nondecreasing = (x ≫ y ⇒ x ≿ y) (`PrefNondecreasing`), increasing =
    (x ≫ y ⇒ x ≻ y) (MWG's `PrefMonotone`). With the standing continuity, nondecreasing gives
    x ≥ y ⇒ x ≿ y (`ExchangeEconomy.pref_of_le`), and with strict quasi-concavity a nondecreasing
    continuous relation is strongly monotone (x ≥ y, x ≠ y ⇒ x ≻ y;
    `ExchangeEconomy.prefStronglyMonotone_of_strictlyConvex`), so MWG's standing assumptions hold
    (`ExchangeEconomy.toMWG_standing`). Hence `lemma_272_2`, `claim_13_6_n` and
    `proposition_273_1` assume only strict quasi-concavity (weaker than the book's "increasing and
    strictly quasi-concave"; no departure in substance). Proposition 273.1's hypothesis "every
    agent's endowment of every good is positive" is exactly MWG's corrected ωₕ ≫ 0 (MWG's printed
    18.B.3 with ωₕ ≥ 0 is false, MWG's `proposition_18_B_3_false`); O&R state it correctly.

21. **p. 270, existence of competitive equilibrium (cited from Arrow-Hahn).** Proved for the case
    every ω_i ≫ 0 (`claim_13_6_b`) and for utility-represented, strictly quasi-concave, strongly
    monotone preferences with only Σω ≫ 0 (`claim_13_6_b_utility`); with only Σω ≫ 0 also for
    strongly monotone preference relations (`claim_13_6_b_stronglyMonotone`, no utility, no
    strict convexity, agents may own nothing) and for indecomposable economies whose agents are
    strongly monotone in nonempty sets of desired goods (`claim_13_6_b_indecomposable`, MWG
    Exercise 17.BB.2). The general statement as printed (merely increasing, quasi-concave
    relations, only Σω ≫ 0) is recorded OPEN in the source map, not refuted.

22. **MWG's model differs from O&R's (bridge, not a book error).** MWG 18 allows free disposal
    in feasibility and blocking (Y = −ℝ^ℓ_+) and its Walrasian equilibrium has no clause p ≠ 0.
    The cores and equilibria coincide under strong monotonicity
    (`ExchangeEconomy.core_eq_toMWG_core`, `ExchangeEconomy.isCompEq_iff_toMWG`); without it only
    O&R core ⊆ MWG core and O&R competitive equilibrium ⇒ MWG equilibrium hold
    (`ExchangeEconomy.core_subset_toMWG_core`, `ExchangeEconomy.isCompEq_toMWG`).

23. **p. 274, "In any competitive equilibrium of kE all agents of the same type consume the same
    bundle": false as printed.** The book says it for every exchange economy. It is true with
    strictly quasi-concave preferences (via MWG's `replica_walras_equalTreatment`:
    `claim_13_6_p`, and the association with an equilibrium of E at the same prices:
    `claim_13_6_p_assoc`). Counterexample: in 2E of Exercise 274.1 the prices (1, 1) with type-1
    bundles (1, 0), (0, 1) and type-2 bundles (1/2, 1/2) form a competitive equilibrium without
    equal treatment (`claim_13_6_p_printed_false`; agent 1's preferences are not strictly
    quasi-concave: `ex274_not_strictlyConvex`).

24. **Proof of Proposition 273.1, pp. 273-274: gap and misprint.** "If not [every αₜ rational], we
    need to do some approximation" is omitted in the book; the approximation is MWG's
    `exists_rounding` (with `disjoint_improving_trades`), used inside MWG's `proposition_18_B_3`,
    through which `proposition_273_1` is proved. "pwᵢ > 0" (p. 274) is a misprint for pωᵢ > 0
    (`claim_13_6_o_pos`).

25. **Exercise 274.1, p. 274 (answer derived; the book prints none).** Competitive equilibria of
    kE, every k ≥ 1: p₁ = p₂ > 0, type-2 agents (1/2, 1/2), type-1 agent m gets (aₘ, 1 − aₘ),
    aₘ ∈ [0, 1], ∑ aₘ = k/2 (`exercise_274_1_compEq`, `exercise_274_1_compAlloc`; unique for
    k = 1: `exercise_274_1_compAlloc_one`). Core: for k = 1, {((a, a), (1 − a, 1 − a)) :
    a ∈ [1/2, 1]} (`exercise_274_1_core_one`); for k ≥ 2, the set of competitive allocations
    (`exercise_274_1_core`), which contains allocations without equal treatment. The hypotheses
    of Lemma 272.2 and Proposition 273.1 fail here (u₁ not strictly quasi-concave, u₂ not
    increasing, ωᵢ not ≫ 0), yet the core equals the competitive set already at k = 2.

Checked correct as printed: Examples 259.1, 259.2, 260.1 (inequality chain) and 260.3, the
weights of Exercise 263.2, the Jensen step of Proposition 264.2, Propositions 267.1, 272.1 (no
monotonicity needed) and 273.1 (hypotheses), and claims 13.6 g, h and j.
