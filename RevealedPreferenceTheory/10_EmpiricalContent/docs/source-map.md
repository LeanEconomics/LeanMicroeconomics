# Source map: Empirical content and polynomial certificates (Chapter 13, Section 12.1)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), Section 12.1 and Chapter 13 (pp. 175-181, 186-197). Lean names are relative to `CE.EmpiricalContent`
unless qualified. Departures from the book are in [corrections](corrections.md).

## Chapter 12, introduction, and 12.1 Linear inequalities (pp. 175-176)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 175 | A linear system is easy to solve computationally | out of scope (complexity) |
| p. 175 | One can very often solve a revealed preference problem algorithmically | out of scope (complexity) |
| Lemma 1.13 as restated, pp. 175-176 | `Aᵢ · y > 0` is solvable iff `∑ zᵢ Aᵢ ≠ 0` for all integer `z ≥ 0`, `z ≠ 0` | `lemma_1_13_restated`, from `CE.Foundations.lemma_1_13` |
| p. 176 | A single `z` certifies that the system has no solution | `claim_12_1_single_certificate` |
| p. 176 | Existential and universal formulations, verification and falsification | not formalised: discussion |

## 12.1.1 Linear systems from first-order conditions (pp. 176-178)

| Source | Claim | Lean |
| --- | --- | --- |
| (12.1), p. 177 | First-order condition of the consumer at a bundle with positive coordinates | `claim_12_1_first_order_condition` |
| (12.1), p. 177 | It can fail at a corner | `claim_12_1_first_order_corner` |
| (12.2), p. 177 | With concavity: `Uˡ - Uᵏ ≤ λᵏ pᵏ · (xˡ - xᵏ)`, the system of Afriat's Theorem | `claim_12_1_afriat_system`, `claim_12_1_afriat_instance` |
| p. 177 | Lemma 1.13 applied to this system gives GARP | done in project `03_RationalDemand` (Afriat's Theorem, Section 3.1.1) |
| p. 177 | Cournot model: costs, inverse demand, profit maximization, rationalizable data | `IsConvexCost`, `IsInverseDemand`, `MaximizesProfit`, `CournotRationalizable`, `CournotVarying` |
| p. 178 | First-order condition of the firm | `cournot_subgradient` |
| (12.3), p. 178 | `(δⱼᵏ - pᵏ) / qⱼᵏ = (δᵢᵏ - pᵏ) / qᵢᵏ < 0` | `MarginalCostEquations`, `marginalCost_slopes`, `marginalCost_of_slopes` |
| p. 178 | Rationalizable iff such numbers exist, with monotone marginal costs: false as printed | `claim_12_1_cournot_printed_false`, `claim_12_1_cournot_index_printed_false` |
| p. 178 | The test is necessary for the printed definition | `claim_12_1_cournot_necessary`, `cournot_necessity` |
| p. 178, corrected | Demand varies with the observation, costs nondecreasing, `δᵢᵏ ≥ 0`: the test is exact | `claim_12_1_cournot` |
| p. 178, corrected | Demand varies and may be negative, no sign condition: the test is exact | `claim_12_1_cournot_real_prices` |
| p. 178, addition | Nonnegative demand, costs that may decrease, no sign condition: not sufficient | `claim_12_1_cournot_sign_needed` |
| p. 178, addition | Weakly or strictly increasing marginal costs give the same test | `MarginalCostMonotone`, `MarginalCostStrict`, `claim_12_1_cournot_strict_iff_weak` |

## 12.1.2 The existence of a rationalizing utility (pp. 178-180)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 178 | The rows `1ₓ - 1_y` of the matrix `B` | `rankRow`, `rankRow_dotProduct_real` |
| pp. 178-179 | A utility exists iff there is no certificate `z` with `z · B = 0` | `RankCertificate`, `claim_12_1_utility_iff_no_certificate` |
| p. 179 | A certificate yields a cycle of revealed preference | `circulation_cycle`, `claim_12_1_certificate_iff_cycle` |
| p. 179 | No solution iff there is a cycle; the result on acyclicity | `claim_12_1_strict_utility`, `claim_12_1_utility_iff_acyclic` |
| p. 179 | Theorem 2.6 from certificates, finite `X` | `claim_12_1_theorem_2_6` |
| p. 179 | Complete relations are the relations `φ(x, y) ≥ 0` with `φ(x, y) = -φ(y, x)` | `claim_12_1_skew_represents` |
| p. 179 | The system for `φ` and its certificates | `pairRow`, `SkewCertificate`, `claim_12_1_skew_iff_no_certificate`, `claim_12_1_skew_certificate_iff`, `claim_12_1_skew_iff_asymmetric` |
| p. 179 | Theorem 2.8 from certificates, finite `X` | `claim_12_1_theorem_2_8` |
| p. 180 | Theorem 2.16 from certificates, finite `X` | `claim_12_1_theorem_2_16` |
| p. 180 | Theorem 2.17 from certificates, finite `X` | `claim_12_1_theorem_2_17` |
| p. 180 | The equivalent universal statement for sequences `x₁, …, xₙ` | `claim_12_1_universal_form` |

## 12.2 Polynomial inequalities: the Positivstellensatz (pp. 180-181)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 180 | Ideal of finitely many polynomials | `polyIdeal`, `claim_12_2_ideal` |
| p. 180 | Cone: the smallest set with (1), (2), (3) | `IsPolyCone`, `polyCone`, `claim_12_2_cone_least` |
| p. 180 | Elements of the cone are `∑_S g_S ∏_{i ∈ S} fᵢ` | `claim_12_2_cone_form` |
| p. 181 | Multiplicative monoid | `polyMonoid`, `claim_12_2_monoid` |
| Theorem 12.1, p. 181 | As printed, with `f + g + h = 0`: false | `PrintedPolyCertificate`, `theorem_12_1_printed_false` |
| Theorem 12.1, p. 181 | Corrected (`f + g + h² = 0`): a certificate excludes solutions | `PolySolution`, `PolyCertificate`, `theorem_12_1_sufficiency`, `claim_12_2_certificate_instance` |
| Theorem 12.1, p. 181 | Corrected, for homogeneous strict linear systems: equivalence | `theorem_12_1_linear` |
| Theorem 12.1, p. 181 | Corrected, necessity: `(¬ ∃ x, PolySolution f g h x) → PolyCertificate f g h` | not formalised: out of scope (real algebra: orderings of rings, Artin-Lang) |
| p. 181 | From a computational perspective the polynomial problem is clearly harder than the linear one | out of scope (complexity) |
| p. 181 | Finding a falsification is computationally challenging | out of scope (complexity) |
| p. 181 | The search for certificates of bounded degree is a semidefinite program | out of scope (complexity) |
| p. 181 | There are efficient algorithms for that search | out of scope (complexity) |
| p. 181 | Without a certificate of bounded degree nothing can be concluded | not formalised: discussion |
| 12.2.1, pp. 181-185 | Nash bargaining | project `08_Games` |

## Chapter 13, introduction (pp. 186-188)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 186 | The countable order-dense set of Theorem 1.1 is not a falsifiable implication | `claim_13_1_utility_same_content` |
| p. 186 | "All swans are white" can be falsified by one observation | `allWhite`, `claim_13_0_all_white_falsifiable`, `claim_13_0_all_white_content` |
| p. 186 | "There exists a black swan" cannot be falsified | `someBlack`, `claim_13_0_some_black_not_falsifiable` |
| p. 187 | Partial observability | not formalised: discussion |
| (13.1), p. 187 | Acyclicity of the revealed preference pair as a list of UNCAF axioms | `cycleAxiom`, `printedAxioms`, `claim_13_0_display_13_1` |
| (I)-(III), p. 187 | Axioms of a weak order and its strict part | `claim_13_0_axiomatization` |
| p. 187 | This hypothesis has no UNCAF axiomatization | `claim_13_0_not_uncaf` |
| Footnote 1, p. 187 | Concavity is testable if all comparisons are observed | not formalised: no precise statement |
| p. 188 | A violation of transitivity falsifies the theory | `claim_13_0_transitivity_falsifiable` |
| p. 188 | Completeness cannot be falsified | `completeTheory`, `claim_13_0_completeness_not_falsifiable` |
| Footnote 2, p. 188 | Eliaz and Ok on incomplete preferences | not formalised: survey |

## 13.1 A model for observables, data, and theories (pp. 188-190)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 188 | Language, data set | `Language`, `Dataset` |
| p. 189 | Structure, rationalization, isomorphism | `RelStructure`, `Rationalizes`, `Isomorphic`, `claim_13_1_rationalizes_iff_subset` |
| p. 189 | Theory, `T`-rationalizable, falsifies | `Theory`, `Rationalizable`, `Falsifies` |
| p. 188 | The data set `D₁` | `dataOne` |
| p. 189 | The theory of rational choice `T_wo` | `weakOrderTheory` |
| pp. 189-190 | `T_wo` rationalizes `D₁`, by the letters of the alphabet, where `a` is better than `c` | `letterStr`, `claim_13_1_letters`, `claim_13_1_data_one`, `claim_13_1_letters_strict` |
| p. 190 | `D₂` falsifies `T_wo` | `dataTwo`, `claim_13_1_data_two` |
| p. 190 | `T_u` is strictly contained in `T_wo`; it rationalizes `D₁` but not `D₂` | `utilityTheory`, `claim_13_1_utility_ssubset`, `claim_13_1_data_one`, `claim_13_1_data_two` |
| p. 190 | `T_u` and `T_wo` rationalize the same data and have the same empirical content | `claim_13_1_utility_same_data`, `claim_13_1_utility_same_content` |

## 13.1.1 Empirical content (pp. 190-192)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 190 | Empirical content | `ec`, `mem_ec_iff_of_finite` |
| p. 190 | It weakens the theory as much as possible without changing the falsifying data sets | `claim_13_1_subset_ec`, `claim_13_1_ec_same_data`, `claim_13_1_ec_greatest`, `claim_13_1_same_ec_iff`, `ec_mono`, `ec_ec` |
| p. 191 | Atomic formulas, UNCAF axioms, truth in a structure | `Atom`, `atomHolds`, `UncafAxiom`, `UncafAxiom.TrueIn` |
| p. 191 | They are first-order axioms | `UncafAxiom.sentence`, `claim_13_1_uncaf_sentence` |
| p. 191 | The example "weak axiom" in the language of `≽` and `≻` | `claim_13_1_warp_axiom` |
| p. 191 | GARP is UNCAF | `garpAxioms`, `garpAxioms_iff` |
| p. 191 | Congruence is UNCAF | `congruenceAxioms`, `claim_13_1_congruence_uncaf` |
| p. 191 | `T(Σ)`, `uncaf(T)` | `theoryOf`, `uncaf` |
| Theorem 13.1, p. 191 | `ec(T) = T(uncaf(T))`; the book gives no proof | `theorem_13_1`, `exists_uncaf_of_dataset` |
| pp. 188, 192 | GARP is the empirical content of completeness and transitivity | `claim_13_1_garp`, `claim_13_1_garp_iff`, `claim_13_1_garp_order_pair` |
| pp. 187, 192 | With (13.1) as printed this is false for general data sets | `claim_13_0_display_13_1_printed_false` |
| p. 192 | A theory equals its empirical content iff it has an UNCAF axiomatization | `claim_13_1_eq_ec_iff` |

## 13.1.2 Relative theories (p. 192)

| Source | Claim | Lean |
| --- | --- | --- |
| (13.2), p. 192 | Relative empirical content, `ec_{T'}(T) = ec(T) ∩ T'` | `ecRel`, `claim_13_1_display_13_2` |
| Corollary 13.2, p. 192 | `ec_{T'}(T) = T(uncaf(T)) ∩ T'` | `corollary_13_2` |
| p. 192 | It has an UNCAF axiomatization relative to `T'` | `claim_13_1_relative_axiomatized`, `claim_13_1_relative_iff` |
| p. 192 | Continuity and linear spaces as maintained hypotheses | not formalised: discussion |

## 13.2 Application: status quo preferences (pp. 192-194)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 192-193 | The language, `T_csq`, `T_sq` | `statusQuoLang`, `StatusQuoChoice`, `sqStr`, `statusQuoTheory`, `StatusQuoRationalizable`, `statusQuoRational`, `claim_13_2_subtheory` |
| Theorem 13.3, p. 193 | `ec_{T_csq}(T_sq) = T_sq` (corrected) | `theorem_13_3` |
| Theorem 13.3, p. 193 | As printed, `= T_csq`: false | `switchChoice`, `theorem_13_3_printed_false` |
| pp. 193-194, proof | Cycles and the explicit list of UNCAF axioms | `StatusQuoChoice.IsStatusQuoCycle`, `sqAxioms`, `claim_13_2_axioms_iff_no_cycle`, `claim_13_2_axiomatization` |
| p. 193, proof | The condition `xᵢ₊₁ ≠ yᵢ` in the definition of a cycle is not needed | `claim_13_2_cycle_condition` |
| p. 194, proof | In `T_sq` iff there are no cycles | `claim_13_2_rationalizable_iff` |
| p. 194, proof | `Q(d)` must also contain `d` | `claim_13_2_printed_reference_set` |
| Footnote 3, p. 193 | No status quo, through a constant symbol | not formalised: extension without a precise statement |

## 13.3 Choice theory and empirical content (pp. 194-196)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 194 | Congruence characterizes the empirical content of preference maximization | `preferenceChoice`, `claim_13_3_congruence` |
| Example 13.4, pp. 194-195 | The data refute preference maximization | `exampleData`, `example_13_4` |
| p. 195 | The two languages, choice functions as structures, `T_choice`, `T'_choice` | `choiceLang`, `choiceLangSub`, `choiceStr`, `choiceStrSub`, `choiceTheory`, `choiceTheorySub`, `allChoice`, `allChoiceSub` |
| p. 195 | Rich theories, as printed and corrected; condition alpha | `PrintedRich`, `Rich`, `claim_13_3_rich_printed`, `SatisfiesAlpha` |
| Theorem 13.5, p. 195 | Rich (corrected), alpha, no non-falsifiable claims: the weak axiom holds | `theorem_13_5` |
| Theorem 13.5, p. 195 | The weak axiom gives the greatest such theory | `warpTheory`, `theorem_13_5_greatest` |
| Theorem 13.5, p. 195 | With the printed definition of rich: both parts are false | `nestedTheory`, `theorem_13_5_printed_false` |
| p. 196 | The weak axiom is an UNCAF axiom | `warpAxiom`, `claim_13_3_warp_uncaf` |
| p. 196 | `T_R` | `relTheory`, `relTheorySub` |
| Corollary 13.6, p. 196 | Complete relations | `corollary_13_6_complete` |
| Corollary 13.6, p. 196 | Complete and quasitransitive relations | `corollary_13_6_quasitransitive` |
| Corollary 13.6, p. 196 | 2-Pareto rationalizability | `corollary_13_6_pareto` |
| p. 196 | The relation `≽*` and the choice functions in the proof of 13.7 | `starRel`, `starChoice`, `claim_13_3_star_choice`, `starSeen`, `starSeen_not_rationalizable` |
| Proposition 13.7, p. 196 | If `≽* ∈ R` then `ec(T_R) ∩ T'_choice ≠ T_R` (corrected) | `proposition_13_7` |
| Proposition 13.7, p. 196 | As printed, `≠ ec(T_R)`: true for a trivial reason | `proposition_13_7_as_printed` |
| p. 196 | None of the theories of 13.6 equals its empirical content even with set containment | `claim_13_3_star_classes`, `claim_13_3_containment_not_enough` |

## 13.4 Chapter references (pp. 196-197)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 196 | Tarski's theorem on universal axiomatizations uses the axiom of choice, Theorem 13.1 does not | not formalised: remark on the metatheory; the Lean proof of Theorem 13.1 uses classical logic |
| pp. 196-197 | Attributions and survey | not formalised: historical |
