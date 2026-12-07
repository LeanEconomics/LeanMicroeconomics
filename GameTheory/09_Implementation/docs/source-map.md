# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Chapter 10,
"Implementation Theory", pp. 177-196 (chapter body pp. 177-195, Notes pp. 195-196). Printed
pages; Lean names relative to `OR.Implementation`. Covered: choice rules, strategic and extensive
game forms, environments, solution concepts and (truthful) `S`-implementation (§10.1-§10.2,
Definitions 179.1, 179.2, bridged to MWG's full Nash implementation); dominant strategy
equilibrium (Definition 181.1), the revelation principle for DSE (Lemma 181.4 (a), (b)), the
Gibbard-Satterthwaite theorem (Proposition 181.2, Lemma 182.2, via MWG Proposition 21.E.2 and an
extension to weak orders and set-valued rules), Exercises 182.1 and 183.1, the Clarke-Groves
environment, the Groves mechanism (184.1) and Proposition 184.2 (bridged to MWG Proposition 23.C.4
and Tirole Exercise 11.3) and the Green-Laffont Exercise 185.1 (§10.3); the revelation principle
for Nash implementation (Lemma 185.2), monotonicity and no veto power (Definitions 186.1, 187.1),
Propositions 186.2 and 187.2 (Maskin, with Repullo's game form, for arbitrary `P` and set-valued
rules), Solomon's problem (Examples 186.3, 190.1 with Figure 190.1), Example 189.1 (the Yes/No
and name-and-number game forms), Muller-Satterthwaite (claim 10.4.k) and Exercise 191.1 (§10.4);
Example 191.2 (Figure 191.1), lotteries with fines (192.1), virtual SPE-implementation and
Proposition 193.1 with the full multi-stage game form of its proof (§10.5). Every numbered item
(5 definitions, 5 propositions, 3 lemmas, 4 examples, 4 exercises, with the two parts of Lemma
181.4) is formalised. Unnumbered definitions and claims are named `claim_10_<section>_<letter>`
in order of appearance (42 claims, all formalised; their verbal remainders are listed). Items
marked **listed (verbal)** have no mathematical content. No item is OPEN; the cited results of the
Notes (Abreu-Matsushima's dominance version, Moore-Repullo's characterisation) are not
formalised. False as printed, with counterexample theorems: Lemma 181.4 (a), (b), Proposition
181.2 and Lemma 185.2 without nonempty values, claim 10.3.h, Exercise 185.1 in the literal
Definition 179.2 reading, claim 10.4.i (strict), Example 189.1 (i) and (ii), claim 10.5.c and
Proposition 193.1. Beyond the book: Proposition 193.1 under the sharp hypothesis (no two
distinct members of `U` differ by a constant) and its converse. Departures from the printed text are in [corrections](corrections.md).

## §10.1 Introduction (pp. 177-178)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 177, Claim 10.1.a | A game form and a solution concept induce a correspondence ≿ ↦ g(S(G, ≿)); G implements f iff f agrees with it on P | `claim_10_1_a`, `inducedRule`, `sImplements_unique` |
| pp. 177-178, §10.1 | Inverse problem, planner's role, object-assignment story, complete information | listed (verbal) |

## §10.2 The implementation problem (pp. 178-180)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 178, Claim 10.2.a | Choice rule f : P → 2^C; choice function = singleton-valued, i.e. ≿ ↦ {g(≿)} with g : P → C | `claim_10_2_a`, `ChoiceRule`, `IsChoiceFunction` |
| p. 178, §10.2 | Planner's concern that each element of f(≿) be possible; efficient-outcomes example | listed (verbal) |
| pp. 178-179, Claim 10.2.b | Strategic game form ⟨N,(Aᵢ),g⟩ (= MWG `Mechanism`) and a profile induce a strategic game, a ≿'ᵢ b ↔ g(a) ≿ᵢ g(b), a preference relation | `claim_10_2_b`, `StrategicGameForm`, `inducedGame` |
| p. 179, Claim 10.2.c | Extensive game form with perfect information plus g : Z → C and a profile induce an extensive game | `claim_10_2_c`, `ExtGameForm`, `inducedExtGame` |
| p. 179, Claim 10.2.d | Environment ⟨N,C,P,G⟩ (N finite, \|N\| ≥ 2); solution concepts on strategic / extensive forms | `claim_10_2_d`, `Environment`, `GameFormSet`, `SolutionConcept`, `ExtSolutionConcept`, `dse`, `nash`, `spe`, `extNash` |
| p. 179, Definition 179.1 | G S-implements f iff g(S(G, ≿)) = f(≿) for all ≿ ∈ P; f S-implementable | `definition_179_1`, `SImplements`, `SImplementable`, `definition_179_1_ext`, `definition_179_1_const` |
| p. 179, Definition 179.1 (bridge) | With S = Nash on type-induced profiles: = MWG `FullyImplementsInNash` | `sImplements_nash_iff`, `fullyImplementsInNash_iff`, `isNashAt_iff` |
| pp. 179-180, Definition 179.2 | Truthful S-implementation with Aᵢ = P: truth profile in S(G, ≿) and g(truth) ∈ f(≿) | `definition_179_2`, `TruthfullySImplements`, `TruthfullySImplementable` |
| p. 180, Claim 10.2.e | Truthful implementation and implementation differ: truthful but non-truthful solutions outside f; implementation without truthful; unattained outcomes | `claim_10_2_e`, `claim_10_2_e_truthful_not_implements`, `claim_10_2_e_implements_not_truthful`, `claim_10_2_e_unattained` |
| p. 180, §10.2-10.3 | Organisation of the chapter, negative/positive results, folk-theorem analogy; motivation for DSE | listed (verbal) |

## §10.3 Implementation in dominant strategies (pp. 180-185)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 181, Definition 181.1 | a* is a DSE iff (a₋ᵢ, a*ᵢ) ≿ᵢ (a₋ᵢ, aᵢ) for all i and a | `definition_181_1`, `IsDSE`, `isDSE_iff_update`, `isDSE_iff_isWeaklyDominantAction`, `dseSet`, `mem_dseSet_iff` |
| p. 181, Definition 181.1 (bridge) | MWG `IsDominantStrategyEquilibrium` = O&R DSE at every type profile | `isDominantStrategyEquilibrium_iff` |
| p. 181, Claim 10.3.a | Every DSE is a Nash equilibrium (Definition 14.1) | `claim_10_3_a`, `dseSet_subset_nashSet` |
| p. 181, Claim 10.3.b | A DSE action need not dominate (even weakly) the other actions: indifference against every a₋ᵢ | `claim_10_3_b` |
| p. 181, Claim 10.3.c | f dictatorial iff ∃ j ∀ ≿ ∈ P ∀ a ∈ f(≿) ∀ b, a ≿ⱼ b; bridge to MWG Definition 23.C.4 | `claim_10_3_c`, `IsDictatorial`, `isDictatorial_iff_dictatorial` |
| p. 181, verbal | DSE-implementation is strong; motivation for the Gibbard-Satterthwaite theorem | listed (verbal) |
| p. 181, Proposition 181.2 | Gibbard-Satterthwaite: `|C| ≥ 3`, `P` all weak-order profiles, `N` finite; a DSE-implementable choice rule with nonempty values satisfying (181.3) is dictatorial (nonemptiness added) | `proposition_181_2` |
| p. 181, Proposition 181.2 | as printed (without `f(≿) ≠ ∅`) false: the median game form with a phantom voter DSE-implements a non-dictatorial rule satisfying (181.3) | `proposition_181_2_printed_false` |
| p. 181, Proposition 181.2 | non-vacuity: player 0's favourites on three outcomes satisfy every hypothesis | `proposition_181_2_instance` |
| p. 181, Lemma 181.4(a) | DSE-implementable with nonempty values ⇒ truthfully DSE-implementable (actions `P`, self-reports) | `lemma_181_4_a` |
| p. 181, Lemma 181.4(a) | as printed (without nonempty values) false: the empty rule is DSE-implemented by `xorForm` but not truthfully | `lemma_181_4_a_printed_false` |
| p. 181, Lemma 181.4(b) | game form `G*` with actions the preference relations: reporting one's own relation is a DSE with outcome in `f(≿)` (nonempty values, `C ≠ ∅`) | `lemma_181_4_b` |
| p. 181, Lemma 181.4(b) | as printed (without nonempty values) false | `lemma_181_4_b_printed_false` |
| p. 181, Claim 10.3.d | dominant actions of `j` depend only on `≿ⱼ`; DSE = profile of dominant actions | `claim_10_3_d` |
| p. 182, Claim 10.3.e | not truthfully DSE-implementable ⇒ not DSE-implementable (nonempty values) | `claim_10_3_e` |
| p. 182, Claim 10.3.f | strict preferences: "player `j`'s second-ranked outcome" is not DSE-implementable | `claim_10_3_f` |
| p. 182, Claim 10.3.f | non-vacuity: outcomes `Bool`, `P` all strict profiles | `claim_10_3_f_instance` |
| p. 182, Claim 10.3.g | `G*` need not DSE-implement `f`; truthful DSE-implementation does not imply DSE-implementation | `claim_10_3_g` |
| p. 182, Exercise 182.1 | strict preferences, `N` finite: a choice function is truthfully DSE-implementable iff DSE-implementable | `exercise_182_1` |
| p. 182, Exercise 182.1 | key step: with strict preferences all DSE have the same outcome | `dseSet_outcome_eq` |
| p. 182, Lemma 182.2 | `|C| ≥ 3`, all profiles, `N` finite: a strategy-proof choice function satisfying (181.3) is dictatorial (proof omitted in book; via MWG Proposition 21.E.2) | `lemma_182_2` |
| p. 182, Lemma 182.2 | single-valued form (strategy-proof and onto ⇒ dictator on all weak profiles) | `gs_weak` |
| p. 182, Lemma 182.2 | non-vacuity: smallest-label favourite of player `j` | `lemma_182_2_instance` |
| p. 182, verbal | standard proof of Lemma 182.2 via Arrow's theorem (Sen 1986) | listed (verbal) |
| p. 183, Claim 10.3.h | corrected: product selections exist, are strategy-proof selections of `f`, and attain every element of `f(≿)` | `claim_10_3_h` |
| p. 183, Claim 10.3.h | as printed ("any selection of `f` is strategy-proof") false | `claim_10_3_h_printed_false` |
| p. 183, Proof of Proposition 181.2 | repair: product selections differing in one player have the same dictator | `dictator_eq_of_agree_off` |
| p. 183, Exercise 183.1 | "common strict favourite, else `a*`" is not DSE-implementable (`|C| ≥ 3`, all profiles), via Lemma 181.4(b) | `exercise_183_1` |
| p. 183, Claim 10.3.i | Clarke-Groves environment: `P` = profiles with each `≿ᵢ` represented by `θᵢx − mᵢ`; all preference profiles; `θ ↦ ≿(θ)` injective, `P ≅ ℝᴺ` | `claim_10_3_i` |
| p. 183, Claim 10.3.j | not every `f` with `x(θ)=1 ⇔ ∑θᵢ ≥ γ` is DSE-implementable; truthful (own-type) DSE-implementability ⇔ Groves payments; with `|N| ≥ 2` also DSE-implementability (Def 179.1) ⇔ Groves payments; the no-payment rule is not DSE-implementable | `claim_10_3_j` |
| p. 183, verbal | Clarke (1971) / Groves (1973) public-project narrative | listed (verbal) |
| p. 184, (184.1) | the Groves mechanism `Aᵢ = ℝ`, `x(a)=1 ⇔ ∑aᵢ ≥ γ`, `mⱼ(a) = x(a)(γ − ∑_{i≠j}aᵢ) + hⱼ(a₋ⱼ)` | `grovesForm` (def), `grovesUtil_update` |
| p. 184, Claim 10.3.k | `j`'s payment is `hⱼ(a₋ⱼ)`, independent of `aⱼ`, plus the pivot term, also independent of `aⱼ` | `claim_10_3_k` |
| p. 184, verbal | verbal description of the Groves game form | listed (verbal) |
| p. 184, Proposition 184.2 | Groves: `f` with efficient `x` and Groves payments is truthfully DSE-implemented by (184.1) (own-type announcements, E4 reading): truth is a DSE at `≿(θ)` with outcome `f(θ)` | `proposition_184_2` |
| p. 184, Proposition 184.2 | MWG bridge: O&R's environment encoded as MWG quasilinear (`vᵢ(1)=θᵢ−γ/n`, `tᵢ = xγ/n − mᵢ`); efficient (23.C.7), Groves transfers (23.C.8), strategy-proof via MWG Prop 23.C.4 | `proposition_184_2_mwg`, `grovesTransfer_eq`, `grovesVal_efficient`, `qlU_grovesEncode`, `grovesStrategyProof_iff_mwg` |
| p. 184, Proposition 184.2 | Tirole bridge: Groves utility = Tirole `grovesUtility` with `Kⱼ = −hⱼ(b₋ⱼ)`, cost `C(1)=γ`; dominance (the 3-case proof) via Tirole Exercise 11.3 (ii) | `proposition_184_2_tio`, `grovesUtil_eq_grovesUtility`, `grovesTIO_optimal` |
| p. 184, Proposition 184.2 | own-type truthful DSE-implementation ⇔ strategy-proofness; 184.2 in that notation | `ownTypeTruthfullyDSE_iff`, `proposition_184_2_ownType` |
| p. 184, Proposition 184.2 | literal Def 179.2 reading (actions `Aᵢ = P`, outcome from self-reports): truthfully DSE-implements `f` | `proposition_184_2_literal`, `truthfullySImplements_selfReportForm` |
| p. 184, Proposition 184.2 | Def 179.1 reading (`|N| ≥ 2`): truth is the unique dominant action, so (184.1) DSE-implements `f` | `proposition_184_2_dse_implements`, `grovesForm_dseSet_eq` |
| p. 184, Proposition 184.2 | non-vacuity: the Groves outcome with `hⱼ = 0` satisfies every hypothesis | `proposition_184_2_instance` |
| p. 185, Claim 10.3.l | the Groves mechanism does not Nash-implement such `f`: `γ = 2`, `N = {1,2}`, `θ = (1,1)`: `(1,1)` and `(0,0)` are NE, `(0,0)` has no project | `claim_10_3_l` |
| p. 185, Exercise 185.1 | Green-Laffont, own-type reading: truthfully DSE-implementable (strategy-proof) ⇒ `mⱼ(θ) = x(θ)(γ − ∑_{i≠j}θᵢ) − hⱼ(θ₋ⱼ)`; via MWG Prop 23.C.5 on normalised types `ℝ × ℝ` | `exercise_185_1` |
| p. 185, Exercise 185.1 | `+hⱼ` and `−hⱼ` forms are equivalent | `isGrovesRule_iff_neg` |
| p. 185, Exercise 185.1 | literal Def 179.2 reading (profile announcements) false: 2 players, `γ = 0`, `m₁(θ) = x(θ)(−θ₂) + θ₁` truthfully DSE-implemented by `literalForm`, not of Groves form | `exercise_185_1_printed_false` |

## §10.4 Nash implementation (pp. 185-191)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 185, verbal | Nash implementation: outcomes may be any Nash equilibrium of the game form | listed (verbal) |
| p. 185, Claim 10.4.a | interpretation of Lemma 185.2 (boundaries of Nash-implementable rules; simple game for a planner who regards truthful NE as natural); formal part: in the proof's `G*` truth is a NE with outcome in `f(≿)` | `claim_10_4_a`, `nashRevForm` (def), `nashRevForm_update` |
| p. 185, Lemma 185.2 | revelation principle for Nash implementation, corrected: Nash-implementable and `f(≿) ≠ ∅` on `P` ⇒ truthfully Nash-implementable | `lemma_185_2` |
| p. 185, Lemma 185.2 | for a Nash-implementable rule, truthful Nash-implementability ⇔ `f(≿) ≠ ∅` on `P` | `lemma_185_2_iff` |
| p. 185, Lemma 185.2 | as printed false: matching pennies over outcomes Nash-implements the empty rule, which is not truthfully Nash-implementable | `lemma_185_2_printed_false`, `nashSet_xorForm_pennies` |
| p. 186, Claim 10.4.b | `G*` may have non-truthful NE with outcomes outside `f(≿)`: two unanimous profiles over `Bool`, `nashBothForm` implements the common-favourite rule, its `G*` has the NE "both report the other profile" with outcome `false ∉ f(≿)` | `claim_10_4_b`, `nashBothForm_implements` |
| p. 186, Claim 10.4.c | Lemma 185.2 fails with own-relation announcements: 3 players, 3 outcomes, `P = {θ, θ'}`; `f` monotonic with no veto power (Nash-implementable, truthfully Nash-implementable with profile reports) but no game form with actions = preference relations has truthful own reports as NE with outcomes in `f` | `claim_10_4_c` (in Maskin) |
| p. 186, Definition 186.1 | monotonic choice rule | `IsMonotonic` (def), `definition_186_1` |
| p. 186, Definition 186.1 | MWG bridge: on type profiles = MWG `MonotonicSCC` | `isMonotonic_range_iff` |
| p. 186, Claim 10.4.d | reading: `c ∈ f(≿)` and lower contour sets of `c` weakly expand ⇒ `c ∈ f(≿')` | `claim_10_4_d` |
| p. 186, Claim 10.4.e | the weak-Pareto rule is monotonic; = MWG `WeakParetoSet` on type profiles (MWG `weakParetoSet_monotonic`) | `claim_10_4_e`, `weakPareto` (def), `weakPareto_typeProfile` |
| p. 186, Claim 10.4.f | the "favourite of some player" rule is monotonic | `claim_10_4_f`, `someFavourite` (def) |
| p. 186, Claim 10.4.g | proof of 186.2: a NE `a` of `⟨G,≿⟩` with `g(a) = c` is not a NE of `⟨G,≿'⟩` | `claim_10_4_g` |
| p. 186, Proposition 186.2 | Nash-implementable ⇒ monotonic | `proposition_186_2` |
| p. 186, Proposition 186.2 | MWG bridge via `proposition_23_BB_1_correspondence` on type profiles | `proposition_186_2_mwg` |
| p. 186, Example 186.3 | Solomon: `f(θ) = {a}`, `f(θ') = {b}` on non-product `P = {θ, θ'}`; no `i, y` with `a ≿ᵢ y`, `y ≻'ᵢ a`; not monotonic, not Nash-implementable | `example_186_3`, `solomonRule_theta`, `solomonRule_theta'` |
| p. 187, verbal | biblical story: women did not perceive Solomon's instructions as a game form | listed (verbal) |
| p. 187, Definition 187.1 | no veto power ("all but possibly one `j`") | `HasNoVetoPower` (def) |
| p. 187, Definition 187.1 | book's "at least `|N| − 1` players" form (via MWG `nash_allBut_iff_card`) | `definition_187_1` |
| p. 187, Definition 187.1 | MWG bridge: on type profiles = MWG `NoVetoPowerSCC` | `hasNoVetoPower_range_iff` |
| p. 187, Proposition 187.2 | Maskin: `|N| ≥ 3`, monotonic + no veto power ⇒ Nash-implementable (Repullo's game form, arbitrary `P`, set-valued `f`) | `proposition_187_2`, `repulloForm_implements`, `repulloForm` (def), `repulloOutcome` (def) |
| p. 187, Proposition 187.2 | MWG bridge: on type profiles, MWG's Maskin mechanism implements `f` (`maskin_fullyImplements`) | `proposition_187_2_mwg` |
| p. 187, Proposition 187.2 | non-vacuity: the 3-player rule of `claim_10_4_c` | `proposition_187_2_instance` |
| p. 187, Claim 10.4.h | Repullo's outcome function well defined for `|N| ≥ 3` (rule 1 descriptions agree; a largest number exists; consensus gives `c`); rules 1 and 2 | `claim_10_4_h`, `repullo_rule1`, `repullo_rule2`, `repullo_win` |
| p. 188, verbal | the three components of the game form (consensus, complaint, "law of the jungle") | listed (verbal) |
| p. 188, Claim 10.4.i | `((≿, c, 0))ᵢ` is a NE of `⟨G,≿⟩` with outcome `c` when `c ∈ f(≿)`; deviations give `c' ` with `c ≿ⱼ c'` (corrected) | `claim_10_4_i` |
| p. 188, Claim | as printed false: a deviation that changes the outcome need not give `c' ≺ⱼ c` | `claim_10_4_i_printed_false` |
| p. 188, Claim 10.4.j | every NE outcome lies in `f(≿)` (three cases) | `claim_10_4_j` |
| p. 189, verbal | interest depends on reasonableness of the game form; complaints natural, "shouting" less so | listed (verbal) |
| p. 189, Claim 10.4.k | `|C| ≥ 3`, `P` = all profiles: no monotonic choice function has no veto power (Muller-Satterthwaite, via MWG Proposition 21.E.1) | `claim_10_4_k` |
| p. 189, Claim | non-vacuity: constant choice function is monotonic and has veto power | `claim_10_4_k_instance` |
| p. 189, Claim 10.4.l | a monotonic choice function satisfies Muller-Satterthwaite's SPA (= MWG `Monotonic` on `𝓡^I`); conversely | `claim_10_4_l` |
| p. 189, verbal | proposition of interest only for nondegenerate rules or limited domains; specific rules may use simpler game forms | listed (verbal) |
| p. 189, Example 189.1 (i) | Yes/No game form (lowest index saying Yes gets the object, else the last player) | `yesNoForm` (def), `yesNoOutcome` (def), `yesNoForm_outcome`, `yesNoOutcome_eq`, `yesNoOutcome_all_false`, `yesNoOutcome_spec`, `yesNoOutcome_le` |
| p. 189, Example 189.1 (i) | corrected: if `i` prefers to have the object and every other player strictly prefers not to, the only NE outcome is that `i` gets it | `example_189_1` |
| p. 189, Example 189.1 (i) | corrected: the Yes/No form Nash-implements the rule "object to the player who wants it" on such profiles (instance for every `n`, `i`) | `example_189_1_implements`, `wantsRule_eq`, `yesNoProfile_mem` |
| p. 189, Example 189.1 (i) | as printed false: `i` the single player who prefers to have it, an indifferent player 0 gets it in a NE | `example_189_1_printed_false` |
| p. 189, Claim 10.4.m | Example 189.1 (ii): with privileged players 1, 2 the Yes/No game has no NE giving the object to 2 | `claim_10_4_m` |
| p. 189, Claim | Example 189.1 (ii): hence the Yes/No form does not Nash-implement the two-privileged-player rule | `claim_10_4_m_not_implements`, `privProfile_mem` |
| p. 189, Example 189.1 (ii) | name-and-number game form (`n − 1` consensus on `i`: the player `i` names gets it; otherwise largest number, fixed tie-break); well defined for `|N| ≥ 3` | `nameNumberForm` (def), `nameNumberOutcome` (def), `nameNumberForm_outcome`, `namedByAllBut_unique`, `nameNumberOutcome_consensus`, `nameNumberOutcome_number` |
| p. 190, Example 189.1 (ii) | every profile in which all players name the same privileged player is a NE (that player gets it) | `example_189_1_ii_equilibrium` |
| p. 190, Example 189.1 (ii) | surviving part of "any other profile is not an equilibrium": every NE gives the object to a privileged player | `example_189_1_ii_outcome`, `nameNumber_grab` |
| p. 190, Example 189.1 (ii) | the name-and-number form Nash-implements the rule (`|N| ≥ 3`) | `example_189_1_ii` |
| p. 190, Example 189.1 (ii) | as printed false: "any other action profile is not an equilibrium" (n = 3 counterexample) | `example_189_1_ii_printed_false`, `privEx_mem` |
| p. 190, Example 190.1 | Solomon with fines: outcomes `(x, m₁, m₂)`, payoffs, the two profiles, Figure 190.1 | `FineOutcome`, `finePay`, `fineProfile`, `fineTable`, `fineForm`, `fineP`, `fineRule` (defs), `fineProfile_ne`, `fineRule_zero`, `fineRule_one`, `mem_nashSet_fin_two` |
| p. 190, Claim 10.4.n | `(1,0,0) ≻₂ (2,0,M)`, `(2,0,M) ≻'₂ (1,0,0)` (and the implicit symmetric witness for player 1) | `claim_10_4_n` |
| p. 190, Example 190.1 | `f` is monotonic | `example_190_1_monotonic` |
| p. 190, Claim 10.4.o | "Proposition 187.2 does not apply since there are only two players": `|N| ≥ 3` fails; it is the only failing hypothesis (`f` monotonic, and has no veto power vacuously: fines unbounded below, no top outcome) | `claim_10_4_o` |
| p. 190, Example 190.1 | unique NE (Mine, Hers) under `≿`, (His, Mine) under `≿'`, for every `ε > 0` | `example_190_1_nash`, `fine_mem_nashSet_iff` |
| p. 190, Example 190.1 | Figure 190.1 Nash-implements `f` (every `ε > 0`); `f` monotonic and Nash-implementable | `example_190_1` |
| pp. 190-191, verbal | interpretation of "Mine+" as an impudent demand; simplicity, no "shouting" component; forward reference to Example 191.2 | listed (verbal) |
| p. 191, Exercise 191.1 | `f(≿) = a`, `f(≿') = b` is monotonic | `exercise_191_1_monotonic`, `ex191Rule_theta`, `ex191Rule_theta'` |
| p. 191, Exercise 191.1 | monotonic but not Nash-implementable by any strategic game form (arbitrary action types, any universe) | `exercise_191_1` |

## §10.5 Subgame perfect equilibrium implementation (pp. 191-195)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 191, §10.5 opening (verbal) | Motivation: the planner uses extensive game forms with perfect information and SPE as solution concept | listed (verbal); solution concept `spe` (Basic) |
| p. 191, Example 191.2 | Figure 191.1 game form: 1 says his `(2,0,0)` or mine; then 2 says hers `(1,0,0)` or mine `(2,ε,M)`, `v_L < M < v_H` | `solHistories` (def), `solForm` (def), `solOutcome` (def), `solGameForm` (def), `solGame` (def), `sol_mem_H`, `sol_term_his`, `sol_term_mine`, `sol_nt_nil`, `sol_nt_mine`, `sol_mem_nil_append`, `sol_mem_mine_append`, `sol_nonterminal_cases`, `sol_terminal_cases`, `solGame_pref`, `solZhis` (def), `solZmine` (def), `sol_outcomeFrom_mine`, `sol_outcomeFrom_his`, `sol_outcomeFrom_mineNode`, `sol_outcomeFrom_nil`, `sol_no_indiff` |
| p. 192, Example 191.2 | unique SPE (mine, hers) with outcome `(1,0,0)` when 1 is the owner; unique SPE (his, mine) with `(2,0,0)` when 2 is (needs `0 < v_L`, as in 190.1) | `example_191_2_spe`, `sol_spe_outcome` |
| p. 192, Example 191.2 | the game form SPE-implements the choice function of Example 190.1 | `example_191_2` |
| p. 192, Example 191.2 | contrast: Solomon's original rule (186.3) is not Nash-implementable | `example_191_2_contrast` (reuses `example_186_3`) |
| p. 192, after Example 191.2 (verbal) | Key idea of 191.2 (2 is led to tell the truth, then 1); "tricks in the literature are in the same spirit" | listed (verbal) |
| p. 192, (192.1) / Claim 10.5.a | `C = {(L, m)}`: lotteries over `C*` (finitely supported; Mathlib `Finsupp`) and fines; `uᵢ` induces the preference represented by `E_L uᵢ − mᵢ`; identification of profiles with payoff profiles not injective | `Lottery` (structure), `Lottery.expect` (def), `Lottery.expect_eq_sum`, `Lottery.expect_affine`, `Lottery.expect_add_const`, `Lottery.pure` (def), `Lottery.expect_pure`, `Lottery.mix` (def), `Lottery.expect_mix`, `Lottery.dist_mix`, `Lottery.dist_pure_self`, `Lottery.three` (def), `Lottery.expect_three`, `LFOutcome` (def), `lfPay` (def), `lfProfile` (def), `isPrefProfile_lfProfile`, `lfProfile_iff`, `lfProfile_add_const`, `claim_10_5_a`, `lfProfile_not_injective` |
| p. 192, Claim 10.5.b | Definition: `f : P → C*` virtually SPE-implementable (∀ ε > 0 ∃ Γ ∀ u ∈ P: unique SPE, outcome `f(u)` w.p. ≥ 1 − ε) | `profileSet` (def), `IsVirtualSPEOutcome` (def), `VirtuallySPEImplementable` (def), `claim_10_5_b` |
| p. 193, Proposition 193.1 | corrected: `|N| ≥ 3`, `U` finite, no member constant on `C*`, no two distinct members positive affine transformations of each other, `C* ≠ ∅`: every `f` virtually SPE-implementable | `proposition_193_1`, `exists_calibrated` |
| p. 193, Proposition 193.1 | as printed false: `U = {v, v+1}` on `C* = {false, true}`, three players | `proposition_193_1_printed_false`, `vspeIndicator` (def), `Lottery.dist_false_add_true` |
| p. 193, Proposition 193.1 | concrete instance of the corrected hypotheses (`U = {1_true, 1_false}`) | `proposition_193_1_instance`, `vspeIndicator'` (def) |
| p. 193, Proposition 193.1 | sharp version (beyond the book): `|N| ≥ 3`, `U` finite, no two distinct members differ by a constant (constant members and `αv + β`, `α ≠ 1`, allowed), `C* ≠ ∅`: every `f` virtually SPE-implementable; stage `K + 1` uses consequences with fines `O*` instead of lotteries `L*` | `proposition_193_1_sharp`, `exists_calibrated_fines`, `DiffersByConst` (def), `not_differsByConst_of_not_isPosAffine`, `vspeFVal` (def), `vspe_exists_fineSep`, `IsFineSeparating` (def), `exists_isFineSeparating`, `vspeOstar` (def), `vspeOstar_le`, `vspeOstar_lt`, `vspeFPiece` (def), `vspeFFine` (def), `vspeFGain` (def), `vspeFPiece_sub`, `vspeFGain_pos`, `vspeFB` (def), `vspeFB_spec` |
| p. 193, Proposition 193.1 | the sharp hypothesis cannot be weakened: if `U` has distinct `v`, `v + β` and `|C*| ≥ 2`, some `f` is not virtually SPE-implementable (for every game form); characterisation (`|N| ≥ 3`, `U` finite, `|C*| ≥ 2`): every `f` implementable iff no two distinct members differ by a constant | `proposition_193_1_sharp_converse`, `Lottery.dist_add_le_one`, `proposition_193_1_iff` |
| p. 193, Proposition 193.1 | instance of the sharp version not covered by the corrected one: `U = {1_true, 2·1_true}` (positive affine transformations of each other) | `proposition_193_1_sharp_instance`, `vspeIndicatorTwo` (def) |
| p. 193, Claim 10.5.c | corrected: nonconstant `v, v'`, `v'` not a positive affine transformation of `v` ⇒ lotteries `L, L'` with `v(L) > v(L')`, `v'(L') > v'(L)` (three-point lotteries) | `claim_10_5_c`, `sep_arith`, `IsConstantOn` (def), `IsPosAffine` (def), `IsSeparating` (def), `exists_isSeparating` |
| p. 193, Claim 10.5.c | as printed ("distinct" only) false: `v' = v + 1` | `claim_10_5_c_printed_false` |
| p. 193, Claim 10.5.d | `u(L*(u,v,v')) = max{u(L),u(L')} ≥ u(L*(u',v,v'))`; `u(L*(u,u,u')) > u(L*(u',u,u'))` (ties of `L*` broken towards `L`) | `Lstar` (def), `expect_Lstar_self`, `claim_10_5_d` |
| p. 193, Claim 10.5.e | `B` (min over `W` of average gains) is positive and bounds every stage-`K+1` gain | `vspeW` (def), `mem_vspeW`, `vspeGain` (def), `vspePiece_sub`, `vspeGain_pos`, `vspeB` (def), `claim_10_5_e` |
| pp. 193-194, Proposition 193.1 proof | the game form: `K + 1` stages of `n` substages, outcome lottery and fines | `VAct` (def), `VSPEData` (structure), `VSPEData.T` (def), `VSPEData.Valid` (def), `VSPEData.form` (def), `VSPEData.mem_H`, `VSPEData.player_eq`, `VSPEData.e_player`, `VSPEData.append_mem`, `VSPEData.valid_of_append_mem`, `VSPEData.isNonterminal_iff`, `VSPEData.length_lt_of_isNonterminal`, `VSPEData.annP` (def), `VSPEData.annW` (def), `VSPEData.stageProf` (def), `vspeConsSet` (def), `VSPEData.stageCons` (def), `VSPEData.LastLiar` (def), `VSPEData.fine` (def), `VSPEData.comps` (def), `VSPEData.compWeight` (def), `VSPEData.card_eq`, `VSPEData.compWeight_nonneg`, `VSPEData.compWeight_sum`, `VSPEData.compLottery` (def), `VSPEData.lottery` (def), `VSPEData.outcomeFn` (def), `VSPEData.gameForm` (def), `VSPEData.pay` (def), `VSPEData.pay_eq`, `vspePiece` (def), `expect_vspePiece`, `VSPEData.game` (def), `VSPEData.game_form`, `VSPEData.game_pref`, `VSPEData.hasFiniteHorizon` |
| p. 194, Claim 10.5.f | the odd player out (and the consensus profile) well defined for `|N| ≥ 3`, not for `|N| = 2` | `claim_10_5_f`, `NearCons` (def), `OddOut` (def), `VSPEData.stageCons_eq`, `VSPEData.stageCons_mem` |
| p. 194, Claim 10.5.g | `δ`, `K` exist with `εB/|N| > δ` and `(1 − ε)D/K + δ/K < δ`; `D` over `range(f) ∪ {c*}` | `claim_10_5_g`, `vspeS` (def), `mem_vspeS`, `vspeS_nonempty`, `vspeD` (def), `le_vspeD`, `VSPEData.Calibrated` (structure) |
| p. 194, Claim 10.5.h | in every SPE, after every history, each player announces his true payoff function in stage K + 1 (loss ≥ εB/|N| > δ ≥ fine saved) | `claim_10_5_h`, `VSPEData.pay_stageK1` |
| pp. 194-195, Claim 10.5.i | in every SPE all players announce the true profile in the first K stages (both cases of the book, at every history: backward induction) | `claim_10_5_i`, `VSPEData.pay_firstK`, `VSPEData.truth_better`, `VSPEData.spe_truthful`, `VSPEData.outcomeFrom_eq_comp`, `VSPEData.truthAct` (def), `VSPEData.tailFrom` (def), `VSPEData.comp` (def), list lemmas `vspe_getD_mid`, `vspe_getD_mid_self`, `vspe_sum_eq_add_single`, `VSPEData.length_comp`, `VSPEData.getD_comp_ge`, `VSPEData.getD_comp_lt`, `VSPEData.comp_append`, `VSPEData.comp_eq_cons`, `VSPEData.mem_H_iff_getD`, `VSPEData.comp_mem`, `VSPEData.comp_isFiniteTerminal`, `VSPEData.annP_mem`, `VSPEData.nearCons_of_forall_ne`, `VSPEData.pos_eq_iff`, `VSPEData.symm_mod_last`, `VSPEData.length_eq_pos`, `VSPEData.annP_mid_ne`, `VSPEData.annP_mid_self`, `VSPEData.annW_mid_ne`, `VSPEData.annW_mid_self`, `VSPEData.stageCons_congr`, `VSPEData.pos_lt`, `VSPEData.lfPay_outcomeFn`, `VSPEData.U_nonempty` |
| p. 195, Claim 10.5.j | hence the SPE is unique (the truthful profile, which is an SPE) and its outcome gives `f(u)` probability ≥ 1 − ε | `claim_10_5_j`, `VSPEData.truthProfile` (def), `VSPEData.act_truthProfile`, `VSPEData.truthProfile_isSubgamePerfect`, `VSPEData.eq_truthProfile`, `VSPEData.truthProfile_prob`, `Lottery.dist_le_one` |
| p. 195, Claim 10.5.k | the two ideas: truthful payoff announcement strictly dominant in stage K + 1; no player wants to be the last liar | `claim_10_5_k` |
| p. 195, after the proof of 193.1 (verbal) | "The game form constructed in this proof is based on two ideas" (narrative) | listed (verbal); precise content in `claim_10_5_k` |

## Notes (pp. 195-196)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 195-196, Notes | GS theorem: Gibbard (1973), Satterthwaite (1975); alternative proofs Schmeidler-Sonnenschein (1978), Barberá (1983) | listed (verbal) |
| p. 195, Notes | Prop 184.2 Groves-Loeb (1975); Exercise 185.1 Green-Laffont (1977); Prop 187.2 Maskin (1985), proof Repullo (1987) | listed (verbal) |
| p. 195, Notes | §10.5 based on Abreu-Matsushima (1992) (iterated strict dominance in strategic forms, not formalised); variant of Glazer-Perry (1996); Solomon (186.3, 190.1, 191.2) from Glazer-Ma (1989) | listed (verbal) |
| p. 196, Notes | characterisation of SPE-implementable functions: Moore-Repullo (1988) (cited, not proved); Moore (1992) survey, Repullo's lecture notes | listed (verbal) |
