# Corrections and departures

Each item states what Osborne and Rubinstein print, what is proved, and the Lean names (relative
to `OR.ShapleyValue`). Page references are to the printed book (Osborne and Rubinstein,
*A Course in Game Theory*, MIT Press, 1994). Items marked "imprecise" or "book error" concern the
printed text; the others are departures that make an informal claim precise, state hypotheses
explicitly, record a representation choice or give the answer to an exercise the book leaves to
the reader.

## Representation

1. **Values on games over a universe (representation).** As in ORCore, a TU game lives on a
   `Finset` of players `N` in a universe `U`, with `v ∅ = 0` and `v` defined on all finite sets,
   so the subgame `⟨S, v^S⟩` keeps the worth function and changes only the player set
   (`subgame`). A value is a map `ψ : TUGame U → U → ℝ` on games with every finite player set
   (`IsValue`); its values off `N` are unconstrained, so "the unique value" of Proposition 291.3
   is stated as agreement with `φ` on the players of every game (`proposition_291_3`,
   `proposition_291_3_unique`), and `φ` is `0` off `N` (`shapley_of_notMem`). Orderings of `N`
   are bijections `N ≃ Fin |N|` (`Ordering`). The book's player labels 1, 2, ... are `0`, `1`, ...
   in the examples. Example 295.3 is stated for all `m ≥ 1` (implicit in "a party with m − 1
   seats"), and the capitalist's value in Exercise 295.2 is proved for every `f`, including
   `f(0) ≠ 0` (`exercise_295_2_a_capitalist`; the book's `f(0) = 0` form is
   `exercise_295_2_a_capitalist_book`).

## §14.4.2 An axiomatic characterization

2. **Claim 14.4 o (p. 292), interchangeable players (imprecise).** The book defines
   interchangeability by `Δ_i(S) = Δ_j(S)` "for every coalition S that contains neither i nor j"
   and calls this equivalent to `v((S∖{i})∪{j}) = v(S)` for every coalition `S ∋ i`, `S ∌ j`.
   Coalitions are nonempty in O&R, so the first form omits `S = ∅`, i.e. `v({i}) = v({j})`, which
   the second form (with `S = {i}`) requires. True: the equivalence holds when the first form
   includes `S = ∅` (`claim_14_4_o`; `IsInterchangeable` is defined that way). Counterexample to
   the printed reading: `v_{0}` on `N = {0,1}` (no nonempty `S ⊆ N∖{0,1}`, but
   `v({1}) = 0 ≠ 1 = v({0})`); there the Shapley value `(1, 0)` violates the resulting SYM
   (`claim_14_4_o_printed_false`, `IsInterchangeableNonempty`).

3. **Claim 14.4 u (p. 293), the value of `α v_T` (imprecise).** The book says that "by SYM and
   DUM" `ψ_i(α v_T) = α/|T|` on `T` and `0` off `T`, for `α ≥ 0`. True: it holds for every real
   `α`, but efficiency (ψ is a value) is also needed (`claim_14_4_u`). Without efficiency it
   fails: `dummyOnly` (`v({i})` for dummies, `0` otherwise) satisfies SYM and DUM but gives
   `0 ≠ 1/2` to each member of `T = {p, q}` (`claim_14_4_u_needs_efficiency`).

4. **Claim 14.4 v (p. 294).** The extension of ADD from two to finitely many games is an
   implicit induction (`SatisfiesADD.sum`). In the formalisation a `TUGame` also has worths of
   sets that are not subsets of `N`; the decomposition holds on the subsets of `N`, and DUM + ADD
   show that these extra worths do not affect a value (`value_eq_restrict`, `claim_14_4_v_game`,
   `claim_14_4_v_value`).

5. **MWG's axioms are not O&R's (pp. 292-293).** MWG's dummy axiom (`CoopDummy`) concerns null
   players, which are exactly the O&R dummies with `v({i}) = 0` (`mwg_null_iff_orDummy`,
   `null_iff_isDummy_zero`); O&R's DUM is strictly stronger (`coopDummy_of_mwgORDum`,
   `mwgORDum_strictly_stronger`). MWG's symmetry axioms (anonymity `CoopSymmetric`, MWG 18
   `MWGSymmetric`) imply O&R's SYM but not conversely (`mwgORSym_of_coopSymmetric`,
   `mwgORSym_of_mwgSymmetric`, `mwgORSym_not_symmetric`). So MWG's characterisation theorems
   (`exercise_22_F_4c`, `exercise_18_AA_6`) do not yield Proposition 293.1; its uniqueness part
   is proved from O&R's axioms (`proposition_293_1_unique`).

6. **Exercise 294.2 (p. 294) (imprecise).** The "not SYM / not DUM / not ADD" parts need at
   least two players; with `|N| = 1` efficiency alone forces every value to equal `φ`
   (`exercise_294_2_singleton`). In (c), when every player is a dummy (`D(v) = N`) the first line
   of the formula would divide by `0` but is vacuous; efficiency then needs
   `v(N) = Σ_{j∈N} v({j})`, which holds (`sum_singletons_of_all_dummies`,
   `exercise_294_2_c_value`). SYM in (c) needs the unstated lemma that a player interchangeable
   with a dummy is a dummy (`isDummy_of_interchangeable`). In (a), "player 1" is a designated
   player `p ∈ N`, and the average is taken over the set of orderings with `p` first
   (`exerciseA`), which has `(|N| − 1)!` elements as the book says (`card_firstOrderings`).

7. **Example 294.4 (p. 295), "the fraction of buyers in the set of players who precede any given
   player i is close to b/ℓ > 1" (book error).** A fraction cannot exceed 1. What is meant is the
   ratio of buyers to sellers among the predecessors, ≈ b/ℓ > 1 (the fraction of buyers is
   ≈ b/(b+ℓ) > ½). The precise statements: a seller's marginal contribution is 1 iff her
   predecessors contain more buyers than sellers (`example_294_4_a`, `example_294_4_a_seller`);
   1 − φ_seller is the probability of the complementary event (`lim_one_sub_shapley_seller`),
   bounded by M/|N| + 1/(4Mδ²) with δ ≤ |B|/(|N|−1) − ½ (`example_294_4_b_bound`); the limit is
   `example_294_4_b`, `example_294_4_b_buyer`, `example_294_4_b_tendsto`.

8. **Exercise 295.4 (p. 295), "model this situation as a weighted majority game"
   (imprecise).** The quota is not specified. With the weak quota w(S) ≥ ½ and an even number of
   parties a coalition can hold exactly half of the seats (n = 4: a large and a small party,
   1/3 + 1/6 = ½, `exercise_295_4_tie`), so two disjoint coalitions would both win. We take
   strict majority, w(S) > ½, implemented as project 14's `wmGame` with quota ½ + 1/(6t)
   (`parlGame`, `parlGame_v_eq_one_iff`). Results: `exercise_295_4_formula`,
   `exercise_295_4_even`, `exercise_295_4_odd`, `exercise_295_4_a`, `exercise_295_4_b`.

9. **Exercise 295.4 (b) (p. 295), answer made precise.** Merging is strictly undesirable for the
   small parties only for n ≥ 5 (t ≥ 3 small parties; `exercise_295_4_b`); for n = 3, 4 the
   small parties are indifferent (total exactly 1/3, `exercise_295_4_b_small`); the limit of
   their total is ½ (`exercise_295_4_b_limit`).

10. **Exercise 296.1 (p. 296) (imprecise).** (i) The responders' strategies are not specified;
    we use "accept iff the offer is at least the continuation value ρx^S_j + (1−ρ)x^{S∖{i}}_j"
    (`rejectValue`, `exercise_296_1_a_responder`). (ii) The proposer's optimality uses exactly
    v(S ∪ {i}) ≥ v(S) + v({i}) (the book's hypothesis) and ρ ≤ 1 (`exercise_296_1_a_proposer`);
    the hypothesis v(S) ≥ 0 is not used; superadditivity is necessary for the stationary profile
    (if v(S) < v(S∖{i}) + v({i}) and ρ < 1, a rejected proposal is a profitable deviation,
    `exercise_296_1_a_needs_superadditive`). (iii) The game has chance moves (random proposer,
    random ejection), absent from the extensive games of projects 05/06, so it is modelled in
    `ORShapleyValue.RandomProposerSPE`: histories of periods (`RPEvent`), pure history-dependent
    strategies (`RPStrategy`; within a period an answer does not depend on the earlier answers of
    that period, which against the stationary profile are a function of the proposal), and
    `T`-period expected payoffs with a fallback for unended plays (`rpPay`). Subgame perfection
    (`exercise_296_1_a_spe`, `exercise_296_1_c_spe`) needs ρ < 1 for deviations over infinitely
    many periods (play ends with probability one, `rpTail_tendsto`); the expected payoff of an
    infinite deviation is taken as the limit of its `T`-period payoffs (the measure on infinite
    plays is not constructed). (iv) For (e), see correction 11 (`exercise_296_1_e_unique` is
    the step "every collection meeting (a)'s conditions with ρ < 1 has x^S = φ(S, v)").

11. **Exercise 296.1 (e) (p. 296) (cited claim; hypotheses and the order of answers).** The book
    cites Hart and Mas-Colell (1996): every SPE in which strategies are independent of history has
    the Shapley value as expected payoffs. Hart and Mas-Colell (pp. 359-362) assume monotonicity and
    `0 ∈ V(S)` (for TU games `v(S) ≥ 0`), give a dropped-out proposer `0`, take `0 ≤ ρ < 1`, and
    let the responders answer in sequence. For O&R's variant (an ejected proposer gets `v({i})`)
    we prove (`exercise_296_1_e`, `exercise_296_1_e_stationary`, module
    `RandomProposerStationary`): if `0 ≤ ρ < 1` and `v(S ∪ {i}) ≥ v(S) + v({i})`, then in every
    profile with a history-independent value `V` satisfying the one-shot conditions of subgame
    perfection with the answers given in the fixed order, the outcome at every node `(S, i)` is
    `x^{S,i}` (`rpValueFamily`); a proposal is rejected on the path only if
    `v(S) = v(S∖{i}) + v({i})`, and then the rejection is payoff-equivalent; the values satisfy
    (a)'s conditions; and `V(S) = φ(S, v)` for every `S ⊆ N`, the limit of the expected `T`-period
    payoffs. Monotonicity and `v(S) ≥ 0` are not needed, nor any tie-breaking rule; stationarity is
    not used beyond the history-independence of `V`. The fixed order matters: if the answers are
    read as simultaneous (each responder's answer optimal given the others', as in the model of
    `RandomProposerSPE`), the claim is false: in the three-player unanimity game, everyone
    rejecting every proposal at `N` (and the zero proposal accepted in smaller coalitions) meets all
    the one-shot conditions for every `0 ≤ ρ < 1`, with `V(N) = 0` and `∑ V(N) = 0 < 1 = v(N)`
    (`exercise_296_1_e_simultaneous_false`); with answers in sequence that profile is not an
    equilibrium (`exercise_296_1_e_simultaneous_not_seq`).
