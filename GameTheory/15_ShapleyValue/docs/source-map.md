# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, Chapter 14, "Stable Sets, the
Bargaining Set, and the Shapley Value", Section 14.4, "The Shapley Value", pp. 289-297, with the
sentences of the Notes (pp. 297-298) on §14.4 (Sections 14.1-14.3 are project 14,
`ORStableSetsNucleolus`). Printed pages; Lean names relative to `OR.ShapleyValue`; names of ORCore
(`OR.Core`, O&R Chapter 13), ORStableSetsNucleolus (`OR.StableSetsNucleolus`, project 14) and MWG
declarations are marked as such. Covered: values on all TU games, subgames, objections and
counterobjections and the balanced contributions property (Definition 291.1, claim 14.4 f), the
Shapley value (Definition 291.2) with a bridge to MWG 22's `shapley` and the subset formula,
Proposition 291.3 (uniqueness of the value with balanced contributions) with a bridge to MWG 18's
egalitarian solutions, the axioms SYM, DUM and ADD and Proposition 293.1 (proved from O&R's
axioms, which differ from MWG's), the unanimity basis, Examples 294.1, 294.3, 294.4 (the limit of
the seller's value in a replicated market, with an explicit bound) and 295.3, Exercises 294.2,
295.1, 295.2, 295.4, 295.5 and 296.1 (as a stationary payoff recursion), and cost-sharing
(§14.4.3); for Exercise 296.1 the stochastic game itself is modelled (histories, chance moves,
history-dependent pure strategies, expected payoffs over `T` periods) and the subgame perfection
of the stationary profile is proved, as is the cited part (e) (every stationary SPE, responders
answering in the fixed order, has the Shapley value as expected payoff; false if the answers are
simultaneous). Items marked verbal (also cited) are listed only; nothing is OPEN; departures and
book errors are in [corrections](corrections.md).

## §14.4 and §14.4.1 A Definition in Terms of Objections and Counterobjections (pp. 289-292)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 289-290, §14.4.1 (claim 14.4 a) | Earlier solution concepts refer to single games, the Shapley value to other games as well | verbal (no mathematical content beyond the definitions below) |
| p. 290, §14.4.1 (claim 14.4 b) | A value assigns to every TU game a feasible (efficient) payoff profile | `IsValue`, `claim_14_4_b`; witness `shapley_isValue` |
| p. 290, §14.4.1 (claim 14.4 c) | Subgame ⟨S, v^S⟩ with v^S(T) = v(T) for T ⊆ S | `subgame`, `subgame_N`, `subgame_v`, `claim_14_4_c` |
| p. 290, §14.4.1 (claim 14.4 d) | Objections of i against j to x (two types) and counterobjections of j | `IsObjectionOne`, `IsObjectionTwo`, `IsCounterobjectionOne`, `IsCounterobjectionTwo`, `HasCounterobjections`, `claim_14_4_d` |
| pp. 290-291, §14.4.1 (claim 14.4 e) | Objections refer to outcomes of smaller games given by the value, like stable sets | verbal |
| p. 291, Definition 291.1 | Balanced contributions property (i = j trivial) | `BalancedContributionsAt`, `HasBalancedContributions`, `definition_291_1`, `balancedContributionsAt_self`; witness `hasBalancedContributions_zero` |
| p. 291, §14.4.1 (claim 14.4 f) | Every objection has a counterobjection at x = ψ(N, v) iff balanced contributions (both directions; per game and for all games) | `claim_14_4_f_game`, `claim_14_4_f` |
| p. 291, §14.4.1 (claim 14.4 g) | Marginal contribution Δᵢ(S) = v(S ∪ {i}) − v(S) | `margContrib`, `claim_14_4_g` |
| p. 291, Definition 291.2 | Shapley value φᵢ(N, v) = (1/\|N\|!) ∑_R Δᵢ(Sᵢ(R)) (orderings = bijections N ≃ Fin \|N\|) | `Ordering`, `predecessors`, `mem_predecessors`, `notMem_predecessors`, `card_ordering`, `shapley`, `definition_291_2`, `shapley_of_notMem` |
| p. 291, Definition 291.2 (bridge) | φ equals MWG 22's `WelfareBargaining.shapley` of the relabelled game (via ORCore `TUGame.toMWG`, `labelEmb`) | `orderingEquivPerm`, `map_preds_eq`, `margContrib_toMWG`, `shapley_labelEmb`, `shapley_eq_mwg`, `toMWG_empty`, `toMWG_univ`, `labelEmb_apply`, `sum_eq_sum_labels` |
| pp. 291-292, Definition 291.2 (subset formula) | φᵢ = ∑_{S ⊆ N∖{i}} \|S\|!(\|N\|−\|S\|−1)!/\|N\|! · Δᵢ(S) (via MWG 18 `formula_18_AA_4`) | `shapley_eq_sum_subsets`, `powerset_eq_map_labels` |
| p. 291, §14.4.1 (claim 14.4 h) | φᵢ is the expected marginal contribution under uniformly random orderings | `claim_14_4_h` (as `𝔼 R`, the uniform average over `Ordering G.N`) |
| p. 291, §14.4.1 (claim 14.4 i) | ∑_{i∈N} Δᵢ(Sᵢ(R)) = v(N) for every ordering R, hence φ is a value | `sum_margContrib_ordering`, `shapley_efficient`, `shapley_isValue`, `claim_14_4_i` |
| p. 291, Proposition 291.3 | The unique value with balanced contributions is the Shapley value: ψ is a value with BC iff ψ agrees with φ on the players of every game | `proposition_291_3`, `proposition_291_3_existsUnique` |
| pp. 291-292, Proposition 291.3 (a) | At most one value with BC (induction on \|N\|, summing with efficiency); agreement on N, since values are unconstrained off N | `proposition_291_3_unique` |
| p. 292, Proposition 291.3 (b) | φ satisfies BC (direct proof from claims j-l, as in the book) | `proposition_291_3_shapley` |
| p. 292, proof of Proposition 291.3 | Coefficients α_S = \|S\|!(\|N\|−\|S\|−1)!/\|N\|!, β_S = (\|S\|+1)!(\|N\|−\|S\|−2)!/\|N\|!, γ_S = \|S\|!(\|N\|−\|S\|−2)!/(\|N\|−1)! | `bcAlpha`, `bcBeta`, `bcGamma` |
| p. 292, proof of Proposition 291.3 (claim 14.4 j) | φᵢ(N) − φⱼ(N) = ∑_{S⊆N∖{i,j}} α_S[Δᵢ(S)−Δⱼ(S)] + β_S[Δᵢ(S∪{j})−Δⱼ(S∪{i})] (i, j ∈ N; i = j trivial) | `claim_14_4_j` (via `shapley_eq_sum_split`, `bc_sum_powerset_erase_split`) |
| p. 292, proof of Proposition 291.3 (claim 14.4 k) | φᵢ(N∖{j}) − φⱼ(N∖{i}) = ∑_{S⊆N∖{i,j}} γ_S[Δᵢ(S)−Δⱼ(S)] (i, j ∈ N; i = j trivial) | `claim_14_4_k` |
| p. 292, proof of Proposition 291.3 (claim 14.4 l) | Δᵢ(S)−Δⱼ(S) = Δᵢ(S∪{j})−Δⱼ(S∪{i}) (all S, i, j) and α_S + β_S = γ_S (i ≠ j in N, S ⊆ N∖{i,j}) | `claim_14_4_l`, `claim_14_4_l_delta`, `claim_14_4_l_coef` |
| p. 292, §14.4.1 (claim 14.4 m) | BC links a game only with its subgames: two maps efficient with BC on the subgames of ⟨N, v⟩ agree on ⟨N, v⟩ (and equal φ), via MWG 18 `egalitarian_unique` | `claim_14_4_m`, `claim_14_4_m_shapley`, `IsValueOnSubgames`, `BalancedContributionsOnSubgames`, `IsValue.onSubgames`, `HasBalancedContributions.onSubgames` |
| p. 292 (bridge, BC and MWG 18) | Efficient + BC on the subgames of G ⇒ the relabelled family is an MWG `IsEgalitarianSolution G.toMWG`; φ's family is one | `bcFamily`, `isEgalitarianSolution_bcFamily`, `shapley_bcFamily_isEgalitarian` |
| p. 290 (bridge, subgames and MWG 18) | O&R's subgame removes outsiders, MWG's `subgame v S = T ↦ v(T∩S)` keeps them as dummies; φ of the O&R subgame = MWG `shapleyFamily` = MWG Shapley value of the MWG subgame, on members of S | `shapley_subgame_eq_shapleyFamily`, `shapley_subgame_eq_mwg_subgame`, `subgame_subgame`, `subgame_self` |

## §14.4.2 An Axiomatic Characterization (pp. 292-296)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 292, §14.4.2 | Fixed player set N: a game on N is a `TUGame` with `G.N = N`; a value on N is a map efficient on the games on N; worths of sets not contained in N are irrelevant under DUM + ADD (correction 4) | `IsValueOn`, `value_eq_restrict`, `restrictGame`, `outsideGame`, `tuGame_eq` |
| p. 292, §14.4.2 (claim 14.4 n) | Definitions: dummy (Δᵢ(S) = v({i}) for S ⊆ N∖{i}), interchangeable (Δᵢ(S) = Δⱼ(S) for S ⊆ N∖{i,j}, S = ∅ included), SYM, DUM, ADD, game sum (v+w)(S) = v(S)+w(S) | `claim_14_4_n`, `claim_14_4_n_axioms`, `IsDummy`, `IsInterchangeable`, `SatisfiesSYM`, `SatisfiesDUM`, `SatisfiesADD`, `gameAdd` (also `IsInterchangeable.symm`, `IsInterchangeable.singleton`, `SatisfiesADD.zero`, `SatisfiesADD.sum`, `gameSum`, `zeroGame`) |
| p. 292, §14.4.2 (claim 14.4 o) | For i ∈ N: interchangeable ⇔ v((S∖{i})∪{j}) = v(S) for every S ⊆ N with i ∈ S, j ∉ S | `claim_14_4_o` |
| p. 292, §14.4.2 (claim 14.4 o, printed reading) | With "coalition" = nonempty, the first form misses S = ∅ and is not equivalent to the second; φ then violates SYM (v_{0} on {0,1}: φ = (1, 0)) (correction 2) | `claim_14_4_o_printed_false`, `IsInterchangeableNonempty` |
| pp. 292-293, §14.4.2 (MWG comparison, dummy) | MWG's null player (`CoopDummy`) = O&R dummy with v({i}) = 0; O&R DUM ⇒ `CoopDummy`, not conversely (correction 5) | `mwg_null_iff_orDummy`, `null_iff_isDummy_zero`, `coopDummy_of_mwgORDum`, `mwgORDum_strictly_stronger`, `MWGIsORDummy`, `MWGORDum` |
| pp. 292-293, §14.4.2 (MWG comparison, symmetry) | MWG anonymity (`CoopSymmetric`) and MWG 18 `MWGSymmetric` each imply O&R SYM; O&R SYM implies neither (f(v)ᵢ = v({0}) on 2 players) (correction 5) | `mwgORSym_of_coopSymmetric`, `mwgORSym_of_mwgSymmetric`, `mwgORSym_not_symmetric`, `map_swap_of_mwgIsORInterchangeable`, `MWGIsORInterchangeable`, `MWGORSym` |
| p. 293, §14.4.2 (claim 14.4 p) | SYM and DUM concern single games, ADD links games; Luce-Raiffa's criticism, Myerson's view | verbal |
| p. 293, Proposition 293.1 | A map is a value on N with SYM, DUM, ADD iff it coincides with φ on the games on N | `proposition_293_1` |
| p. 293, Proposition 293.1 (a) | φ satisfies SYM | `proposition_293_1_sym` (via `shapley_eq_of_interchangeable`) |
| p. 293, proof of Proposition 293.1 (claim 14.4 q) | Swapping the positions of interchangeable i, j (R ↦ R′): Δᵢ(Sᵢ(R)) = Δⱼ(Sⱼ(R′)) (i before or after j) | `claim_14_4_q`, `swapOrdering`, `swapOrderingEquiv`, `swapOrdering_apply` |
| p. 293, Proposition 293.1 (b) (claim 14.4 r) | φᵢ = v({i}) for a dummy i ∈ N ("immediate": every marginal contribution is v({i})) | `proposition_293_1_dum`, `claim_14_4_r` |
| p. 293, Proposition 293.1 (c) (claim 14.4 s) | Marginal contributions are additive; φ satisfies ADD | `proposition_293_1_add`, `claim_14_4_s` |
| pp. 293-294, Proposition 293.1 (d) | A value on N with SYM, DUM, ADD equals φ on every game on N (proved from O&R's axioms, not MWG's) | `proposition_293_1_unique`, `shapley_isValueOn` |
| p. 293, proof of Proposition 293.1 (claim 14.4 t) | Unanimity games v_T (T ∈ 𝒞) form a basis: v = ∑ α_T v_T on the subsets of N with α_T the Harsanyi dividends (existence via MWG 22 `sum_dividend` through the relabelling), unique coefficients by the book's minimal-coalition argument | `claim_14_4_t`, `claim_14_4_t_exists`, `claim_14_4_t_game`, `claim_14_4_t_unique`, `claim_14_4_t_linearIndependent`, `unanimityGame`, `harsanyi`, `harsanyi_sum`, `dividend_toMWG`, `nonemptySubsets` |
| p. 293, proof of Proposition 293.1 (claim 14.4 u) | SYM + DUM + efficiency ⇒ ψᵢ(α v_T) = α/\|T\| for i ∈ T, 0 otherwise, for every real α (book: α ≥ 0, "by SYM and DUM") | `claim_14_4_u` |
| p. 293, claim 14.4 u (imprecision) | SYM and DUM alone do not suffice: `dummyOnly` satisfies SYM and DUM but gives 0 ≠ 1/2 in v_{p,q} (correction 3) | `claim_14_4_u_needs_efficiency`, `dummyOnly` |
| p. 294, proof of Proposition 293.1 (claim 14.4 v) | v = ∑_{α_T>0} α_T v_T − ∑_{α_T<0} (−α_T v_T) on subsets of N; as games v + ∑_{α<0}(−α_T v_T) = ∑_{α>0} α_T v_T; so ADD (extended to finite sums) and claim u determine ψ(v) | `claim_14_4_v`, `claim_14_4_v_game`, `claim_14_4_v_value`, `harsanyiPos`, `harsanyiNeg` |
| p. 294, Example 294.1 | Weighted majority game w = (1,1,1,2), q = 3 (players 1-4 = `0`-`3`) | `wm294` (project 14 `wmGame`), `wm294_v` |
| p. 294, Example 294.1 (a) | Player 4's marginal contribution is 0 when first or last, 1 otherwise | `example_294_1_a` (orderings, via `card_predecessors`), `example_294_1_a_subsets` |
| p. 294, Example 294.1 (a) | φ(v) = (1/6, 1/6, 1/6, 1/2) | `example_294_1_shapley` |
| p. 294, Example 294.1 (b) | v = v_{14}+v_{24}+v_{34}+v_{123}−v_{124}−v_{134}−v_{234} | `example_294_1_b` (`ex294Coalition`, `ex294Coef`; game identity via `gameSum`) |
| p. 294, Example 294.1 (c) | Hence φ₄ = 3·½ + 0 − 3·⅓ = ½ (ADD + claim 14.4 u) | `example_294_1_c` |
| p. 294, Exercise 294.2 (a) | ψᵢ = average marginal contribution over the orderings of N with the designated player p ∈ N first: a value on N, DUM, ADD, not SYM (N with p ≠ q; game v_{p,q}: ψ_p = 0, ψ_q = 1); the average is over the set of such orderings, which has (\|N\|−1)! elements (correction 6) | `exercise_294_2_a_value`, `exercise_294_2_a_dum`, `exercise_294_2_a_add`, `exercise_294_2_a_not_sym`, `exerciseA`, `firstOrderings`, `firstOrderings_nonempty`, `card_firstOrderings`, `mem_firstOrderings_iff` |
| p. 294, Exercise 294.2 (b) | ψᵢ = v(N)/\|N\|: a value on N, SYM, ADD, not DUM (v_{p}, q ≠ p: ψ_q = 1/\|N\| ≠ 0) | `exercise_294_2_b_value`, `exercise_294_2_b_sym`, `exercise_294_2_b_add`, `exercise_294_2_b_not_dum`, `exerciseB` |
| p. 294, Exercise 294.2 (c) | ψᵢ = v({i}) on D(v), (v(N) − ∑_{D(v)} v({j}))/\|N∖D(v)\| off it: a value on N, SYM (a player interchangeable with a dummy is a dummy), DUM, not ADD (v_{p,q} + v_{p}: ψ_p = 1 ≠ 1/2 + 1) (correction 6) | `exercise_294_2_c_value`, `exercise_294_2_c_sym`, `exercise_294_2_c_dum`, `exercise_294_2_c_not_add`, `exerciseC`, `dummySet`, `isDummy_of_interchangeable`, `sum_singletons_of_all_dummies`, `exerciseC_two` |
| p. 294, Exercise 294.2 (one player) | With \|N\| = 1 every value equals φ, so the "not" parts need two players (correction 6) | `exercise_294_2_singleton` |
| p. 294, Example 294.3 | Game ⟨{1,2,3}, v⟩, v(123) = v(12) = v(13) = 1, else 0 | `market294`, `example_294_3_worths` |
| p. 294, Example 294.3 | The seller's marginal contribution is 1 iff she is second or third | `example_294_3_seller` |
| p. 294, Example 294.3 (a) | φ = (2/3, 1/6, 1/6) | `example_294_3_a` |
| p. 294, Example 294.3 (b) | Core = {(1, 0, 0)} | `example_294_3_b` |
| p. 294, Example 294.4 | Market of Example 260.1 (b buyers, ℓ < b sellers) replicated k times (kb buyers, kℓ sellers) | ORCore `indivGame B L` with \|B\| = kb, \|L\| = kℓ; concrete replica on ℕ: `marketBuyers`, `marketSellers`, `market_facts` |
| p. 295, Example 294.4 (a) | [heuristic made precise] A seller's marginal contribution is 1 iff her predecessors contain more buyers than sellers, else 0 | `example_294_4_a` (orderings), `example_294_4_a_seller` (sets); buyers symmetrically `example_294_4_a_buyer` |
| p. 295, Example 294.4 (a) | "fraction of buyers … close to b/ℓ > 1" means the ratio buyers : sellers (correction 7); 1 − φ_seller = probability that a random predecessor set has at least as many sellers as buyers | `lim_one_sub_shapley_seller` (exact formula by sample size), `lim_sum_weights`, `lim_choose_mul_weight` |
| p. 295, Example 294.4 (b) | Quantitative estimate: 1 − φ_seller ≤ M/\|N\| + 1/(4Mδ²) for M ≥ 2, δ ≤ \|B\|/(\|N\|−1) − ½; φ_seller ≤ 1 | `example_294_4_b_bound` (Chebyshev for the hypergeometric count: `lim_sum_card_inter`, `lim_sum_card_inter_sq`, `lim_var_bound`, `lim_chebyshev`), `lim_shapley_seller_le_one` |
| p. 295, Example 294.4 (b) | lim_{k→∞} φ_seller = 1 | `example_294_4_b` (ε-K, every replica), `lim_market_eventually`; `example_294_4_b_tendsto` (`Filter.Tendsto`, concrete replica, 1 ≤ ℓ < b) |
| p. 295, Example 294.4 (b) | (and that of a buyer is close to 0) | `example_294_4_b_buyer` (ε-K), `example_294_4_b_tendsto` (second conjunct); `lim_buyers_interchangeable`, `lim_shapley_buyer_nonneg` |
| p. 295, Example 294.4 (c) | Aumann (1975): the Shapley value converges to competitive payoffs as the market grows | verbal (cited general theorem; not formalised) |
| p. 295, Exercise 295.1 | Zamir's game (v(N) = 3; 0 if at most one of {1,2,3}; 2 otherwise) | `zamir`, `zamir_v` |
| p. 295, Exercise 295.1 (a) | Core = {(1, 1, 1, 0)} | `exercise_295_1_a` |
| p. 295, Exercise 295.1 (b) | φ = (11/12, 11/12, 11/12, 1/4) | `exercise_295_1_b` |
| p. 295, Exercise 295.1 (c) | "Explain the difference": verbal; the precise facts: player 4 contributes only to {1,2,3} (as last player), every coalition ≠ N is worth as much without 4, the core gives 4 zero, φ₄ = 1/4 | `exercise_295_1_c` |
| p. 295, Exercise 295.2 (a) | φ_c = (1/(w+1)) ∑_{k=0}^{w} f(k) (any f) | `exercise_295_2_a_capitalist`; the book's f(0) = 0 form `exercise_295_2_a_capitalist_book` |
| p. 295, Exercise 295.2 (a) | Each worker gets (f(w) − φ_c)/w | `exercise_295_2_a_worker`, `exercise_295_2_a` (workers interchangeable: `prodGame_interchangeable`) |
| p. 295, Exercise 295.2 (b) | Contrast with the core: φ ∈ core ⟺ worker payoff ∈ [0, f(w)−f(w−1)] (concave f, w ≥ 1) | `exercise_295_2_b_iff` (via ORCore `exercise_259_3`) |
| p. 295, Exercise 295.2 (b) | φ need not be in the core: w = 2, f = (0,1,1) (meets all the book's assumptions, `prodF_book`), a worker gets 1/6 > 0 = f(2)−f(1) | `exercise_295_2_b`, `prod295_shapley` |
| p. 295, Exercise 295.2 (c) | Contrast with the nucleolus: w = 1 ⇒ nucleolus = φ on N | `shapley_eq_prodNucPoint_one`, `exercise_295_2_c_one` (via project 14 `exercise_289_1`, `exercise_289_1_unique`) |
| p. 295, Exercise 295.2 (c) | They differ in general: w = 2, f = (0,1,1): nucleolus worker 0, Shapley 1/6 | `exercise_295_2_c_differ` |
| p. 295, Example 295.3 | Majority game N = {1, …, m+1}, w₁ = m−1, wᵢ = 1, q = m | `partyGame`, `partyWeight` |
| p. 295, Example 295.3 | The large party's marginal contribution is 1 except when first or last | `example_295_3_ordering`, `example_295_3_margContrib` |
| p. 295, Example 295.3 | There are 2·m! orderings in which it is first or last | `example_295_3_count` |
| p. 295, Example 295.3 | φ₁ = [(m+1)! − 2m!]/(m+1)! = (m−1)/(m+1), all m ≥ 1 | `example_295_3_book`, `example_295_3` |
| p. 295, Example 295.3 | (implicit) each small party gets (1−φ₁)/m = 2/(m(m+1)) | `example_295_3_small` |
| p. 295, Example 295.3 | m = 3 is "My aunt and I": φ = (1/2, 1/6, 1/6, 1/6) | `partyGame_three` (= project 14 `auntGame`), `example_295_3_aunt` |
| p. 295, Example 295.3 (tools) | Integer subset formula; average over predecessor counts; card of predecessors = position; equal weights ⇒ interchangeable | `shapley_eq_intSum`, `shapley_eq_of_intSum_eq`, `shapley_eq_avg_card`, `card_predecessors`, `wmGame_interchangeable`, `sum_eq_sum_univ_ite`, `prodGame_N`, `prodGame_v`, `prodGame_v_N`, `prodGame_v_insert_worker`, `partyWeight_sum` |
| p. 295, Exercise 295.4 | n parties: two with 1/3 of the seats, n − 2 sharing 1/3 equally; a weighted majority game | `parlWeight`, `parlGame` (project 14 `wmGame`, n = t + 2, quota ½ + 1/(6t) = strict majority: `parlGame_v_eq_one_iff`), `parlSmall`, `parlSmall_card` |
| p. 295, Exercise 295.4 | "Majority" unspecified: exact ties w(S) = ½ occur (n = 4) (correction 8) | `exercise_295_4_tie` |
| p. 295, Exercise 295.4 (a) | Exact Shapley value of a large party | `exercise_295_4_formula`, `exercise_295_4_even` ((h+1)/(2(2h+1)) for n = 2h+2), `exercise_295_4_odd` ((h+2)/(2(2h+3)) for n = 2h+3), `exercise_295_4_a_bound` (¼ < φ ≤ ¼ + 1/(4(t+1))) |
| p. 295, Exercise 295.4 (a) | lim_{n→∞} φ_large = 1/4 | `exercise_295_4_a` (party 0), `exercise_295_4_a_one` (party 1, `parl_shapley_one_eq`) |
| p. 295, Exercise 295.4 (b) | Merged: three parties with 1/3 each, φ = 1/3 each | `exercise_295_4_b_merged` |
| p. 295, Exercise 295.4 (b) | Is merging desirable for the small parties? No: unmerged total 1 − 2φ₀ > 1/3 for n ≥ 5; = 1/3 for n = 3, 4; → ½ (correction 9) | `exercise_295_4_b`, `exercise_295_4_b_small`, `exercise_295_4_b_limit`, `parl_sum_small_shapley` |
| p. 295, Exercise 295.5 | In a convex game (Exercise 260.4) the Shapley value is in the core | `exercise_295_5` (via ORCore `core_iff_mem_tuCore`, `shapley_labelEmb`, ORCore `TUGame.isConvexGame_of_isConvex`, MWG 18 `proposition_18_AA_1`) |
| p. 295, §14.4.2 (claim 14.4 y) | The following exercise suggests a complementary interpretation of the Shapley value | verbal (preface to Exercise 296.1) |
| p. 296, Exercise 296.1 | Random-proposer game with ejection: stationary payoffs and continuation values | Stationary recursion: `avgProposal` (x^S), `rejectValue`, `proposerRejectValue`, `proposerPayoff`, `responderPayoff`, `IsHMCFamily` (the book's conditions on (x^{S,i})). The game itself (chance moves modelled in the library, since the extensive games of projects 05/06 have none): `RPEvent` (a period of a history), `RPStrategy` (pure, history-dependent), `rpOutcome`, `rpPay` (expected payoff over `T` periods, fallback for unended plays), `rpStationary`, `rpStatValue`, `rpTail` (cut-off probability bound) (correction 10) |
| p. 296, Exercise 296.1 (a) | Under the conditions there is an SPE in which i proposes x^{S,i} at S | Stationary conditions: `exercise_296_1_a_accepted`, `exercise_296_1_a_responder`, `exercise_296_1_a_proposer`, `exercise_296_1_a_value`, `proposer_payoff_eq`, `sum_avgProposal`. Subgame perfection in the game (0 ≤ ρ < 1): `exercise_296_1_a_spe` — in every period-start subgame (any history, any S ⊆ N) no history-dependent deviation gains over any T periods (`rp_deviation_le`), nor in the limit with any fallback bounded above (`rp_deviation_eventually`, `rp_deviation_eventually_zero`; play ends a.s.: `rpTail_tendsto`, `rpPay_le_of_fallback`, `rpTail_mem`); at proposer and responder nodes (any proposal): `rp_proposer_node`, `rp_responder_node`; on path: `rpPay_stationary`. Superadditivity is necessary (a rejected proposal pays if it fails, `exercise_296_1_a_needs_superadditive`); v(S) ≥ 0 is unused. Not formalised: the measure on infinite plays (payoff of a deviation = limit of T-period payoffs) and mixed strategies |
| p. 296, Exercise 296.1 (b) | There is such a collection with x^S = φ(S, v) for every S | `exercise_296_1_b` (`hmcShapleyFamily`, `hmcShapleyFamily_self`, `avgProposal_hmcShapleyFamily`), via `shapley_hmc_recursion` (the Hart-Mas-Colell recursion from Proposition 291.3) and `shapley_sum_erase` |
| p. 296, Exercise 296.1 (c) | Hence an SPE with expected payoff φᵢ(N, v) | `exercise_296_1_c` (stationary recursion), `exercise_296_1_c_spe` (in the game: subgame perfection as in (a) and expected payoff φₖ(N, v) for every horizon T ≥ 1 and history) |
| p. 296, Exercise 296.1 (d) | For ρ close to 1 every proposal x^{S,i} is close to φ(S, v) | `exercise_296_1_d` (x^{S,i}ⱼ − φⱼ(S) = (1 − ρ)cⱼ), `exercise_296_1_d_tendsto` (ρ → 1) |
| p. 296, Exercise 296.1 (e) | Hart-Mas-Colell: every stationary SPE has this property; Krishna-Serrano: non-stationary equilibria | Stationary SPE in the game model (`RandomProposerStationary`): `IsRPStationary`, value `IsRPValue` (one-period recursion; it is the limit of the `T`-period payoffs, `rpPay_value_const`, `rpPay_tendsto_value`), one-shot conditions `IsRPProposerOptimal`, `IsRPSeqResponderOptimal` (answers in the fixed order `rank`), bundle `IsRPStationarySPE` (instance: `rpStationary_isStationarySPE`). `exercise_296_1_e`: for 0 ≤ ρ < 1 and v(S ∪ {i}) ≥ v(S) + v({i}), at every node the outcome of the actual proposal is x^{S,i} = `rpValueFamily` (a rejection on the path is payoff-equivalent and occurs only if v(S) = v(S∖{i}) + v({i})), the values satisfy (a)'s conditions (`IsHMCFamily`) and V(S) = φ(S, v); `exercise_296_1_e_stationary`: V(N) = φ(N, v) and the limit of expected payoffs is φ(N, v). With simultaneous answers (`IsRPSimResponderOptimal`) the claim is false: `exercise_296_1_e_simultaneous_false`, `exercise_296_1_e_simultaneous_not_seq` (correction 11); the Krishna-Serrano part is a citation (verbal) |

## §14.4.3 Cost-Sharing (pp. 296-297)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 296, §14.4.3 (claim 14.4 w) | Cost-sharing by φ(C) for the cost game ⟨N, C⟩: ∑ᵢ φᵢ(C) = C(N) | `claim_14_4_w` |
| pp. 296-297, §14.4.3 (claim 14.4 x) | Cost readings of the axioms: constant marginal cost c ⇒ φᵢ = c (DUM); equal marginal costs ⇒ equal payments (SYM); payments for two services add (ADD) | `claim_14_4_x_dum`, `claim_14_4_x_sym`, `claim_14_4_x_add` |
| pp. 296-297, §14.4.3 | DUM and SYM as principles of "fairness"; ADD "somewhat more attractive here" than for strategic interaction | verbal |

## Notes (pp. 297-298, §14.4 sentences)

| Source | Claim | Lean |
| --- | --- | --- |
| Notes, p. 297 (claim 14 notes a) | The Shapley value is due to Shapley (1953), who proved Proposition 293.1 | verbal (citation); the result is `proposition_293_1` |
| Notes, p. 297 (claim 14 notes b) | Balanced contributions (Definition 291.1) is due to Myerson (1977, 1980); see also Hart and Mas-Colell (1989) | verbal (citation); `definition_291_1`, `proposition_291_3`; the Hart-Mas-Colell recursion is `shapley_hmc_recursion` |
| Notes, p. 297 (claim 14 notes c) | Cost-sharing application suggested by Shubik (1962), developed by Roth and Verrecchia (1979) and Billera, Heath and Raanan (1978) | verbal (citation) |
| Notes, p. 297 (claim 14 notes d) | Sources: Exercise 295.1 (Zamir, quoted in Aumann 1986), 295.2 (Moulin 1988), 295.4 (Milnor and Shapley 1978), 295.5 (Shapley 1971/72), 296.1 (Hart and Mas-Colell 1996); much of the chapter draws on Aumann's (1989) lecture notes | verbal (citations); the exercises are `exercise_295_1_b`, `exercise_295_2_a`, `exercise_295_4_a`, `exercise_295_5`, `exercise_296_1_b` |
| Notes, p. 298 (claim 14 notes e) | Extensions of the Shapley value to games without transferable payoff: Harsanyi (1963), Shapley (1969), Aumann (1985a), Hart (1985), Maschler and Owen (1989, 1992) | verbal (citation; not formalised) |
| Notes, p. 298 (claim 14 notes f) | Harsanyi (1981), Gul (1989) and Hart and Mas-Colell (1996) study extensive games with equilibria corresponding to the Shapley value | verbal (citation); cf. Exercise 296.1 |
| Notes, p. 298 (claim 14 notes g) | The solution concepts formalise notions of "fairness" (Moulin 1988) | verbal |
