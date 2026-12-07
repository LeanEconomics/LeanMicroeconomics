# Source map

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, Chapter 14, "Stable Sets, the
Bargaining Set, and the Shapley Value", Sections 14.1-14.3, pp. 277-289 (the Shapley value,
§14.4, is not part of this project), with the sentences of the Notes (pp. 297-298) on
§14.2-§14.3. Printed pages; Lean names relative to `OR.StableSetsNucleolus`; names of ORCore
(`OR.Core`, O&R Chapter 13) and MWG declarations are marked as such.
Covered: imputations, domination and the excess (on ORCore's TU games with `v ∅ = 0`), the core
as the undominated imputations, stable sets (Definition 279.1, Proposition 279.2, Example 279.3
and Exercises 280.1-280.5, including the complete classification of the stable sets of
Exercise 280.3 and abstract stable sets for an exchange economy), the bargaining set
(Definition 282.1, Examples 282.2 and 282.3, Exercise 283.1, with an NTU version), the kernel
(Definition 284.1, Lemma 285.1, Examples 285.2 and 285.3), the nucleolus defined by objections
and counterobjections (Definition 286.1) and its equivalence with the lexicographically minimal
sorted excess vector (Lemma 286.2), Lemma 287.1, the nested-argmin characterisation (288.2),
nonemptiness and uniqueness (Propositions 288.1, 288.4, Corollary 288.3) for games with
imputations, Exercises 289.1 and 289.2, and a bridge to MWG Exercise 22.F.5's three-player
nucleolus (`MWGWelfareBargaining.Nucleolus`, reached through ORCore). Items marked VERBAL (also
CITED or GRAPHICAL) are listed only (interpretation, motivation, figure or citation); Lucas's
game without a stable set (claim 14.2 e) is proved, for Lucas's printed game and its
superadditive cover; no item is OPEN. Departures and book errors are in
[corrections](corrections.md).

## §14.1 Two approaches (pp. 277-278)

| Source | Claim | Lean |
| --- | --- | --- |
| §14.1, pp. 277-278 (claim 14.1 a) | Two approaches (stable objections; objection/counterobjection); few persuasive applications | VERBAL (motivation; no mathematical content) |

## §14.2 The stable sets of von Neumann and Morgenstern (pp. 278-281)

| Source | Claim | Lean |
| --- | --- | --- |
| §14.2, p. 278 (definition) | Imputations `X`: feasible `x` with `x_i ≥ v({i})`; nonempty iff `∑ v({i}) ≤ v(N)`, e.g. for cohesive games; core ⊆ `X` | `imputations`, `mem_imputations`, `imputations_nonempty_iff`, `imputations_nonempty_of_cohesive`, `cohesive_sum_singletons_le`, `core_subset_imputations` |
| §14.2, p. 278 (definition) | Objection `x ≻_S y` (domination via `S`) | `Dominates`, `blocks_of_dominates`, `not_dominates_of_mem_core` |
| §14.2, p. 278 (claim 14.2 a) | Cohesive: `S` has an objection to imputation `y` iff some `S`-feasible vector beats `y` on `S` | `claim_14_2_a` (with `cohesive_add_sum_singletons`, `exists_dominates_of_sum_lt`) |
| §14.2, p. 278 (claim 14.2 b) | Core = imputations with no objection (cohesive games) | `claim_14_2_b` (correction 2); `⊆` without cohesiveness `core_subset_undominated`; fails without cohesiveness `claim_14_2_b_printed_false` (game `basicNoncohesiveGame`) |
| Definition 279.1, p. 279 | Stable set: internal and external stability | `IsInternallyStable`, `IsExternallyStable`, `IsStableSet`, `definition_279_1` |
| §14.2, p. 279 (claim 14.2 c) | `D(Y)`; internal ⇔ `Y ⊆ X \ D(Y)`, external ⇔ `Y ⊇ X \ D(Y)`, stable ⇔ `Y = X \ D(Y)` | `domSet`, `claim_14_2_c_internal`, `claim_14_2_c_external`, `claim_14_2_c` |
| Proposition 279.2 (a), p. 279 | Core ⊆ every stable set | `proposition_279_2_a` |
| Proposition 279.2 (b), p. 279 | No stable set is a proper subset of another | `proposition_279_2_b` (proof uses internal stability of the larger set too, correction 3) |
| Proposition 279.2 (c), p. 279 | Core stable ⇒ it is the only stable set | `proposition_279_2_c`; instance `ofWeights_core_isStableSet` (additive game; also `ofWeights_imputations_isStableSet`, `ofWeights_mem_imputations_iff`) |
| §14.2, p. 279 (claim 14.2 d) | A game may have more than one stable set (indeed infinitely many); a stable set may contain many imputations | `claim_14_2_d` (`Y ≠ Y_{3,0}`, both stable), `claim_14_2_d_infinite`, `claim_14_2_d_large` (with `majority3Yic_two_mem`) |
| §14.2, p. 279 (claim 14.2 e) | Some game has no stable set (Lucas 1969, ten-player game) | `claim_14_2_e` (Lucas's game made superadditive by Gillies's cover, `lucasCoverGame`, `lucasCoverGame_isSuperadditive`), `claim_14_2_e_printed` = `lucasGame_not_exists_stableSet` (Lucas's printed game `lucasGame`); Lucas's steps (I) `lucas_step_I`, (II) `lucas_step_II`, (III) `lucas_step_III` (steps (15)-(18) in `lucas_step_III_aux`); transfer `lucas_isStableSet_cover_iff`, `lucasCoverGame_v_eq_of_pos`. Source: Lucas, RAND RM-5543 (1968) = Trans. AMS 137 (1969); its misprints (case (i) coalition printed `{2,4,6,8,10}` for `{1,3,5,7,9}`, `F_135` case `= 0` for `= 1`) and its unproved "Dom G_j(z) ⊇ G_i(z)" are handled in the modules |
| §14.2, p. 279 (claim 14.2 f) | Stable sets as von Neumann–Morgenstern "standards of behavior" | VERBAL (interpretation) |
| Example 279.3, p. 279 (setup) | Three-player majority game (`majority3Game 1`): imputations are the nonnegative profiles summing to 1; domination = two players both gain | `majority3_mem_imputations`, `majority3_dominates_iff` (helpers `stable_fin3_eq_or`, `stable_fin3_others`, `stable_fin3_sum`) |
| Example 279.3 (a), p. 279 | `Y = {(½,½,0), (½,0,½), (0,½,½)}` is a stable set | `majority3Y`, `example_279_3_a` (with `majority3Y_vals`, `majority3Y_zero_unique`, `majority3Y_subset`) |
| Example 279.3 (b), p. 280 | For `c ∈ [0, ½)` and every `i`, `Y_{i,c} = {x ∈ X : x_i = c}` is a stable set | `majority3Yic`, `example_279_3_b` (every `i`, not only `i = 3` as checked in the book; correction 4) |
| §14.2, pp. 279-280 (claim 14.2 g) | Internal stability in Ex 279.3: between two distinct members of `Y` (resp. `Y_{i,c}`) exactly one player prefers one to the other | `claim_14_2_g_a`, `claim_14_2_g_b` |
| Exercise 280.1, p. 280 | Simple game, `T` minimal winning: imputations vanishing off `T` form a stable set | `IsWinning`, `IsMinimalWinning`, `exercise_280_1` (needs cohesiveness, the standing assumption; correction 5); `exercise_280_1_printed_false` (game `basicSimpleNoncohesiveGame`); instance `unanimityGame_minimalWinning` |
| Exercise 280.2, p. 280 | Market for an indivisible good (Example 260.1, `indivGame B L`, `B ∩ L = ∅`), `|B| ≥ |L|`: the equal-treatment imputations form a stable set | `indivEqualTreatment`, `exercise_280_2` (with `indivGame_v_singleton`, `indivGame_mem_imputations`) |
| Exercise 280.2, p. 280 (interpretation) | "interpret it" | VERBAL (interpretation) |
| Exercise 280.3, p. 280 (setup) | Game `v({1,2}) = β`, `v({1,3}) = v(N) = 1`, else 0; imputations; domination; core `{(t,0,1−t) : β ≤ t ≤ 1}` | `sellerBuyersGame`, `sbPt`, `sellerBuyers_mem_imputations`, `sellerBuyers_dominates_iff`, `sellerBuyers_dominates_iff_R`, `exercise_280_3_core` (with `sbPt_mem_core`, `sellerBuyers_core_not_dom_R`, `sellerBuyers_core_dom_out`) |
| Exercise 280.3 (a), p. 280 | For `0 ≤ β < 1` and every `g` with `g(β) = 0`, `g` nonincreasing and `a + g(a)` nondecreasing on `[0, β]`, `Y_g = core ∪ {(a, g(a), 1−a−g(a)) : a ∈ [0, β]}` is stable | `SellerBuyersAdmissible`, `sellerBuyersCurve`, `sellerBuyersY`, `exercise_280_3_a` (correction 6); instances `sellerBuyersAdmissible_zero`, `sellerBuyersAdmissible_linear` |
| Exercise 280.3 (b), p. 280 | Every stable set is some `Y_g` (the "general form of a stable set") | `exercise_280_3_b`; iff form `exercise_280_3`; infinitely many stable sets for `β > 0` `exercise_280_3_infinite`; `β ≤ 0` (unique stable set = core of the `β = 0` game) `exercise_280_3_nonpos` (with `sellerBuyers_dominates_nonpos`) |
| Exercise 280.3 (c), p. 280 | Use of the triangle diagram; market interpretation of the stable sets | VERBAL/GRAPHICAL (the classification it asks for is `exercise_280_3`) |
| §14.2, p. 280 (claim 14.2 h) | Imputations of a three-player game as the points of an equilateral triangle of height `v(N)`, coordinates = distances to the edges | VERBAL/GRAPHICAL (Viviani-type planar geometry not formalised; the imputation simplex itself is `sellerBuyers_mem_imputations` / `majority3_mem_imputations`) |
| Exercise 280.4, p. 280 | A dummy gets `v({i})` in every imputation of every stable set | `IsDummy`, `exercise_280_4`; instance `ofWeights_isDummy` with `ofWeights_imputations_isStableSet` |
| Exercise 280.5 (a), pp. 280-281 | Stable sets for an arbitrary set `X` and relation `D`; Def 279.1 is a special case; Prop 279.2 (a)-(c) in this generality | `IsAbstractStable`, `abstractCore`, `exercise_280_5_a`, `abstractCore_imputations` (cohesive: undominated imputations = core), `abstract_core_subset`, `abstract_eq_of_subset`, `abstract_eq_core` |
| Exercise 280.5 (b), p. 281 | Two-agent exchange economy, `X` = individually rational allocations, `x D y` iff both agents prefer `x`: the core is the only stable set | `exchIR`, `exchDom`, `exch_core_eq_abstractCore`, `exercise_280_5_b_core` (existence, via MWG `bb_exists_maximal`), `exercise_280_5_b` (any number `ℓ` of goods; the book has `ℓ = 2`; correction 7) |

## §14.3.1 The bargaining set (pp. 281-283)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 282.1, pp. 281-282 | Objection `(y, S)` of `i` against `j` to `x`; counterobjection `(z, T)`; bargaining set = imputations at which every objection of a player against another has a counterobjection | `IsBSObjection`, `IsBSCounterobjection`, `bargainingSet`, `definition_282_1`; criteria `bsObjection_exists_iff` (objection iff some `S ∋ i`, `j ∉ S` has `x(S) < v(S)`), `bsCounter_exists_iff`, `bsCounter_exists_iff_of_eq`; counterobjections from a larger excess `bsCounter_of_excess_le` and from `xⱼ = v({j})` `bsCounter_singleton`; sufficient condition `mem_bargainingSet_of_forall_exists_max`; `IsBSObjection.ne`, `bargainingSet_subset_imputations`, `swap_coalition` |
| §14.3.1, p. 282 (claim 14.3 a) | Interpretation of objections ("I get too little ...") and counterobjections ("Your demand is not justified ...") | VERBAL (interpretation) |
| §14.3.1, p. 282 (claim 14.3 b) | The solution's appropriateness depends on whether an unanswered objection is regarded as a reason to change the outcome | VERBAL (interpretation) |
| §14.3.1, p. 282 (claim 14.3 c) | An imputation is in the core iff no player has an objection against any other player; hence core ⊆ bargaining set | `claim_14_3_c`, `core_subset_bargainingSet` |
| §14.3.1, p. 282 (claim 14.3 d) | The bargaining set of every game is nonempty ("we show later", Corollary 288.3) | Pointer: `corollary_288_3` (needs `X ≠ ∅`, correction 15) |
| Example 282.2, p. 282 | Three-player majority game: bargaining set = `{(⅓, ⅓, ⅓)}` | `example_282_2` (with `majority3_bs_le`: in the bargaining set `0 < xⱼ ⇒ xⱼ ≤ xᵢ`; helpers `bs_fin3_subset`, `bs_fin3_third`, `majority3_v_pair`, `majority3_v_singleton`); the book's step needs the objection to exist, i.e. `xⱼ > 0`: `example_282_2_objection_iff` (correction 8) |
| Example 282.3, pp. 282-283 (setup) | "My aunt and I": `v(S) = 1` iff `S ⊇ {2,3,4}` or `S ⊇ {1, i}` (Lean players `0` = aunt, `1, 2, 3`) | `auntGame`, `aunt_N`, `aunt_isSimple`, `aunt_mem_imputations`, `aunt_v_le_one`, `aunt_v_cases`, `fin4_sum`, `aunt_ne_zero_cases` |
| Example 282.3, p. 283 | Bargaining set = `{(1 − 3α, α, α, α) : 1/7 ≤ α ≤ 1/5}` | `example_282_3_a` (steps: equal payoffs of 2, 3, 4 `aunt_bs_le`; `α ≥ 1/7` `aunt_bs_ge`; `α ≤ 1/5` `aunt_bs_le_fifth`; membership, all ordered pairs and all objections, `aunt_mem_bs`) |
| Example 282.3, p. 283 | "By contrast the core is empty" | `example_282_3_b` (via ORCore `exercise_261_1_a`: no veto player) |
| Exercise 283.1 (a), p. 283 | Market of Exercise 265.2: bargaining set = `{(α, α, β, β, β) : 0 ≤ α ≤ 3/2, 2α + 3β = 3}` | `exercise_283_1_a` (verified as printed, correction 10; `⊆`: unanswered objections for unequal second-input owners `market_workers_unanswered` and unequal first-input owners `market_owners_unanswered`; `⊇`: `market_sym_mem_bs` via `market_sym_max`, all `s_ij = α/3`; helpers `market_N`, `market_v_singleton`, `market_v_univ`, `market_mem_imputations`, `MarketCfg`, `MarketCfg.swap`, `MarketCfg.ne`, `fin5_sum`, `market_sum`, `market_v`, `market_sym_sum`) |
| Exercise 283.1 (b), p. 283 | Contrast with the core | `exercise_283_1_b` (core = `{(0,0,1,1,1)}`, the `α = 0` point, a proper subset of the bargaining set, which contains `(3/2, 3/2, 0, 0, 0)`) |
| Exercise 283.1 (c), p. 283 | "give an interpretation" | VERBAL (interpretation) |
| §14.3.1, p. 283 (claim 14.3 e) | The competition of the core (Example 265.1) is muted in the bargaining set | VERBAL; its content is `exercise_283_1_b` |

## §14.3.2 The kernel (pp. 283-285)

| Source | Claim | Lean |
| --- | --- | --- |
| §14.3.2, p. 283 (claim 14.3 f) | Excess `e(S, x) = v(S) − x(S)`; positive = sacrifice, negative = surplus | `excess`, `excess_N_eq_zero` (`e(N, x) = 0` on imputations); interpretation VERBAL |
| Definition 284.1, p. 284 | Kernel objection `S` of `i` against `j` (`i ∈ S`, `j ∉ S`, `xⱼ > v({j})`), counterobjection `T` (`j ∈ T`, `i ∉ T`, `e(T, x) ≥ e(S, x)`), kernel | `IsKObjection`, `IsKCounterobjection`, `kernel`, `definition_284_1`, `kernel_subset_imputations`; sufficient condition `mem_kernel_of_forall_exists_max` |
| §14.3.2, p. 284 (claim 14.3 g) | `s_ij(x) = max {e(S, x) : i ∈ S, j ∉ S}`; kernel = imputations with `s_ji(x) ≥ s_ij(x)` or `xⱼ = v({j})` for all pairs | `maxExcess`, `maxExcess_finite`, `le_maxExcess`, `exists_maxExcess_eq` (attained), `maxExcess_eq_of`, `claim_14_3_g`; negated form `not_mem_kernel_iff` |
| §14.3.2, p. 284 (claim 14.3 h) | Core and bargaining set extend to general coalitional games `⟨N, X, V, (≿ᵢ)⟩`; the core is `{x ∈ V(N) : no S, y ∈ V(S) with y ≻ᵢ x ∀ i ∈ S}` | `claim_14_3_h_core` (ORCore `CoalitionalGame.core`, `definition_268_3`, `claim_13_5_c`); NTU bargaining set `ntuBSObjection`, `ntuBSCounterobjection`, `ntuBargainingSet`, and `claim_14_3_h` (for a TU game: bargaining set = individually rational part of the NTU bargaining set of `G.toNTU`) |
| §14.3.2, p. 284 (claim 14.3 i) | The kernel compares excesses across players and cannot be extended to general coalitional games; appropriate only when payoffs are comparable | VERBAL (a negative, informal claim: no precise statement of "cannot be extended") |
| §14.3.2, p. 285 (claim 14.3 j) | The kernel is nonempty (Corollary 288.3) | Pointer: `corollary_288_3` (needs `X ≠ ∅`, correction 15) |
| Lemma 285.1, p. 285 | Kernel ⊆ bargaining set | `lemma_285_1` (proof steps `bsCounter_singleton`, `bsCounter_of_excess_le`) |
| Example 285.2, p. 285 | Three-player majority game: kernel = `{(⅓, ⅓, ⅓)}` (via 282.2 + 285.1, and directly: `s₃₁ = 1 − x₂ − x₃ > 1 − x₂ − x₁ = s₁₃`, `x₁ > 0`) | `example_285_2` (correction 11; `⊆` by `lemma_285_1` + `example_282_2`; `⊇` proved directly, not via nonemptiness); `majority3_maxExcess` (`s_ij(x) = xⱼ`); `example_285_2_direct` |
| Example 285.3, p. 285 | Aunt game: kernel = `{(2/5, 1/5, 1/5, 1/5)}`; `s₁₂ = 2α`, `s₂₁ = 1 − 3α` | `example_285_3` (both inclusions; membership proved directly, correction 12), `example_285_3_s`, `aunt_v_eq` |

## §14.3.3 The nucleolus (pp. 285-289)

| Source | Claim | Lean |
| --- | --- | --- |
| Definition 286.1, pp. 285-286 | Objection `(S, y)` to `x` (coalition `S`, imputation `y`, `e(S, x) > e(S, y)`, i.e. `y(S) > x(S)`); counterobjection `T` (`e(T, y) > e(T, x)` and `e(T, y) ≥ e(S, x)`); nucleolus = imputations at which every objection has a counterobjection (PRIMARY definition) | `IsNObjection`, `IsNCounterobjection`, `nucleolus`, `definition_286_1`; the "i.e." `excess_lt_excess_iff`; `nucleolus_subset_imputations` |
| §14.3.3, p. 286 (claim 14.3 k) | Excess as dissatisfaction; interpretation of objections/counterobjections; "Put differently": `x` fails to be in the nucleolus iff the excess of some `S` can be reduced without raising any coalition's excess to a level at least the original excess of `S` | `claim_14_3_k` (the "put differently" equivalence, for imputations); interpretation VERBAL |
| §14.3.3, p. 286 (claim 14.3 l) | This (non-standard) definition is equivalent to the standard one | Pointer: `lemma_286_2` |
| §14.3.3, p. 286 (claim 14.3 m) | `E(x)`: the excesses of the `2^\|N\| − 1` coalitions sorted nonincreasingly, independent of the ordering `S₁, …` chosen; cells `B₁(x), …, B_K(x)` partition the coalitions by equal excess, `e₁(x) > ⋯ > e_K(x)` | `sortedExcess`, `sortedExcess_pairwise`, `sortedExcess_coe`, `length_sortedExcess`, `card_coalitions` (ORCore `coalitions`); well defined: `claim_14_3_m`, `claim_14_3_m_exists`; levels and cells `excessLevels`, `excessLevels_pairwise`, `mem_excessLevels`, `excessCell`, `claim_14_3_m_cells`, `excessCell_nonempty` |
| §14.3.3, p. 286 (claim 14.3 n) | "E(x) lexicographically less than E(y)": first differing coordinate smaller, or equivalently (via the cells) first differing (level, cell size) has smaller level, or equal level and smaller cell | `LexLt` (`List.Lex (· < ·)` on `sortedExcess`), `IsLexMin`; `claim_14_3_n` (cell form, via `excessProfile`, `profileCount`, `lex_profile_iff`, `profileCount_excessProfile`); counting form `lexLt_iff_count` (from `lex_lt_iff_countP`, `countP_sortedExcess`, `excessCount`); coordinate form `lexLt_iff_exists_index` (`excessCoord`, `lex_iff_exists_index`); `lexLt_asymm`, `lexLt_irrefl`, `lexLt_trans`, trichotomy `sortedExcess_eq_of_not_lexLt` (`eq_of_not_lex`), `lexLt_of_subset` |
| Lemma 286.2, p. 286 | The nucleolus is the set of imputations `x` with `E(x)` lexicographically minimal | `lemma_286_2`, `mem_nucleolus_iff` (helpers `excess_midpoint`, `midpoint_mem_imputations`, `lexLt_of_subset`); book's second-half step is a non sequitur (correction 13) |
| Lemma 287.1, p. 287 | The nucleolus is a subset of the kernel | `lemma_287_1` (via `lemma_287_1_lexLt` and `lemma_286_2`, with `excess_shift`); corrected sign facts `lemma_287_1_excess_lt_iff`, `lemma_287_1_excess_gt_iff` (correction 14) |
| Proposition 288.1, p. 288 | The nucleolus of any game is nonempty (proof: nested argmins `X_{k+1} = argmin_{X_k} E_{k+1}` nonempty compact; `X_{2^\|N\|−1}` is the nucleolus) | Corrected (correction 15): `proposition_288_1` (hypothesis: imputations nonempty), `proposition_288_1_cohesive`; printed version false: `proposition_288_1_printed_false` (`nucexEmptyGame`, `nucexEmptyGame_imputations`). Proof objects: compact slice `imputationSlice`, `isCompact_imputationSlice`, `excess_indicator`, `sortedExcess_congr`, `indicator_mem_imputationSlice`; `nestedArgmin`, `nestedArgmin_antitone`, `nestedArgmin_isCompact_nonempty`, `nestedArgmin_coord_eq`, `isLexMin_of_mem_nestedArgmin`, `nestedArgmin_subset_nucleolus`, `nestedArgmin_eq_nucleolus_inter` ("`X_{2^\|N\|−1}` is the nucleolus", within the slice) |
| Equation (288.2), p. 288 | `E_k(x) = min_{T ∈ C^{k−1}} max_{S ∈ C \ T} e(S, x)` (`C^0 = {∅}`, `C^k` = collections of `k` coalitions) | `eq_288_2` (0-indexed: `excessCoord G x k` = min over `powersetCard k` of `maxExcessOutside`), halves `eq_288_2_le`, `eq_288_2_attained` (helpers `nucex_countP_ge_getD`, `nucex_countP_gt_getD`, `nucex_countP_lt_sortedExcess`); consequence "each `E_k` is continuous" `continuous_excessCoord` (`continuous_excess`) |
| Corollary 288.3, p. 288 | The bargaining set and kernel of any game are nonempty | Corrected (correction 15): `corollary_288_3`, `corollary_288_3_cohesive`; printed version false: `corollary_288_3_printed_false` |
| §14.3.3, p. 288 (claim 14.3 o) | "The bargaining set of a game may contain many imputations; the same is true of the kernel" | `claim_14_3_o` (correction 16; kernel and bargaining set of the market of Exercise 283.1 are infinite, via `market_kernel_eq`, `exercise_283_1_a`; `nucexMarketPoint`) |
| (not in the book; cf. claim 14.3 o, p. 288) | In the market of Exercise 283.1 the kernel equals the bargaining set (a kernel with infinitely many imputations) | `market_kernel_eq` |
| Proposition 288.4, pp. 288-289 | The nucleolus of any game is a singleton | Corrected (correction 15): `proposition_288_4` (nonempty, any two points agree on `N`; correction 1), `proposition_288_4_univ` (literal singleton when `N = univ`), `proposition_288_4_cohesive`, proof `nucleolus_eq_on_N` (via `lexLt_midpoint`); printed version false: `proposition_288_4_printed_false` |
| Prop. 288.4 proof step, p. 289 | `E(x) = E(y)` and some coalition's excess differs ⇒ `E((x+y)/2) <_lex E(x)` | `lexLt_midpoint`, `excessCount_eq_of_sortedExcess_eq` |
| Exercise 289.1, p. 289 | In the production economy of Exercise 259.3 (`f` concave, nondecreasing, `f(0) = 0`) the single imputation in the nucleolus gives each worker `½[f(w) − f(w − 1)]` | `exercise_289_1` (correction 17; `f : ℕ → ℝ` with nonincreasing increments and `f(w−1) ≤ f(w)`; `f(0) = 0` not needed: candidate `prodNucPoint` is in the nucleolus and every nucleolus point gives each worker `Δ/2`), `exercise_289_1_unique` (every nucleolus point equals `prodNucPoint` on `N`), book form `exercise_289_1_concave` (`f : ℝ → ℝ` concave and monotone on `ℝ₊`), instance `exercise_289_1_example` (`f(m) = m`, two workers: `{(1, 1/2, 1/2)}`); proof via Def 286.1: `prodNuc_excess_le` (all coalitions `≠ N` have excess `≤ −Δ/2`), `prodNuc_mem_imputations`, `prodNuc_mem_nucleolus`; helpers `prodNuc_sum_sub`, `prodNuc_c`, `prodGame_v_N` |
| Exercise 289.2, p. 289 (definitions) | Weighted majority game `v(S) = 1` iff `w(S) ≥ q`; homogeneous; zerosum (`v(S) = 1` or `v(N∖S) = 1`, not both) | `wmGame`, `wm_v`, `wm_v_eq_one_iff`, `wm_v_cases`, `wm_isWinning_iff`, `wm_isSimple_iff`; zerosum = ORCore `TUGame.IsZerosum`, O&R's wording `isZerosum_iff_of_isSimple`; hypothesis bundle `PelegHyp` (nonnegative weights, simple, homogeneous, zerosum, null weight outside minimal winning coalitions) with instance `auntWM_pelegHyp` |
| Exercise 289.2, p. 289 (Peleg 1968) | The nucleolus of a zerosum homogeneous weighted majority game with `wᵢ = 0` off minimal winning coalitions is `{w / w(N)}` | `exercise_289_2` (corrected, `q > 0`; correction 18). Printed version false when `w(N) = 0`: `exercise_289_2_printed_false`; `q > 0` automatic for `\|N\| ≥ 2`: `wm_q_pos`. Steps: `x = w/w(N)` is an imputation `wm_mem_imputations`; least core condition `WMLeastCoreUnique` (every imputation with `y(M) ≥ q/w(N)` for all minimal winning `M` equals `x` on `N`) proved in general: `wm_leastCoreUnique` (correction 19), using `wm_exists_minimalWinning_subset`; `x` in the nucleolus: `wm_mem_nucleolus`. Instance: weights `(2,1,1,1)`, quota 3 (`auntWeightNat`, `auntWeight`, `auntWeight_le_iff`, `auntWeight_sum`, `auntWM_v`, `auntWM_win_iff`, `auntWM_minWin_iff`, `auntWM_pelegHyp`, `exercise_289_2_aunt`) |
| Exercise 289.2 / Examples 282.3, 285.3 (cross-check) | The aunt game is a weighted majority game; its nucleolus | `wmAunt_eq` (aunt game = `(2,1,1,1; 3)`), `aunt_nucleolus` (`= {(2/5, 1/5, 1/5, 1/5)}`), `aunt_nucleolus_eq_kernel` (nucleolus = kernel, with `example_285_3`) |
| Bridge, MWG Exercise 22.F.5 (`MWG.WelfareBargaining.IsNucleolus`) | MWG's 3-player nucleolus (lex-min of the two-player excesses only) vs O&R's nucleolus of the same game on `Fin 3` | Correction 21. `ofMWG3`, `mem_imputations_ofMWG3`, `excess_ofMWG3_erase`, `isCoalition_erase_fin3`; agreement under `Σ_k v(N∖{k}) ≥ 2 v(N)` (+ `NucGame`): `isNucleolus_iff_mem_nucleolus`, `nucleolus_ofMWG3_eq` (= `{nucEqual v}`), `nucEqual_facts`, `lexLt_nucEqual`; hypothesis instance `bridgeMajGame`, `bridgeMajGame_hyp`, `bridgeMajGame_isNucleolus_iff`; failure without it: `isNucleolus_not_mem_nucleolus` (`bridgeFailGame`, `bridgeFailGame_nucGame`, `bridgeFailGame_vals`, `nucbr_finset_fin3`, `bridgeFailMWG` = (7/30, 7/30, 8/15), `bridgeFail_isNucleolus`, `bridgeFail_excess`, `bridgeFailOR`, `bridgeFail_nucleolus` = {(1/4, 1/4, 1/2)}) |

## Notes (pp. 297-298, §14.2-§14.3 sentences)

| Source | Claim | Lean |
| --- | --- | --- |
| Notes, p. 297 (claim 14 notes a) | Attributions: stable sets (vNM 1944), bargaining set (Aumann–Maschler 1964; Davis–Maschler 1963), kernel (Davis–Maschler 1965), nucleolus (Schmeidler 1969), nonemptiness proofs (Davis, Maschler, Peleg), §14.3.3 results other than Lemma 286.2 (Schmeidler), aunt game, Exercises 283.1, 289.1, 289.2 sources; Aumann (1989) lecture notes | VERBAL (citations) |
| Notes, p. 297 (claim 14 notes b) | "Our definition of the nucleolus in terms of objections and counterobjections appears to be new" | VERBAL; its equivalence with Schmeidler's lexicographic definition is Lemma 286.2: `lemma_286_2`, `mem_nucleolus_iff` |
| Notes, p. 298 (claim 14 notes c) | Stable sets and the bargaining set extend straightforwardly to games without transferable payoff (Aumann–Peleg 1960, Peleg 1963a) | CITED / VERBAL (cf. claim 14.3 h) |
| Notes, p. 298 (claim 14 notes d) | Harsanyi (1974): an extensive game with a class of subgame perfect equilibria corresponding to stable sets | CITED, not formalised |
| Notes, p. 298 (claim 14 notes e) | The solution concepts formalise notions of fairness (Moulin 1988); surveys Lucas (1992), Maschler (1992) | VERBAL |
