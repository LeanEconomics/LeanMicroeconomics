# Chapter 9 source inventory

Kreps, *Microeconomic Foundations I*, pp. 197–232. This chapter is **in progress**.
The proof audit covers implemented statements only. The inventory includes all
26 numbered items, all 15 problems and the explicit mathematical challenges.
Names below are in `Kreps.CompetitiveFirms`.

| Source | Claim | Lean or remaining obligation |
| --- | --- | --- |
| Section 9.1, pp. 198–199 | Netputs, no free production, shutdown, disposal, returns, recession | `NoFreeLunch`, `InactionPossible`, `FreeDisposal`, `IncreasingReturns`, `DecreasingReturns`, `ConstantReturns`, `RecessionProperty`. The exact book scale endpoints include zero for contractions and constant returns; `decreasingReturns_iff`, `increasingReturns_iff` and `constantReturns_iff_book` give the bridges. Strict-scale notions are explicitly auxiliary. `recession_iff_finitePositiveProfit` proves the recession/finite-profit equivalence. |
| Sections 9.2–9.3, pp. 199–201 | Competitive profit, optimum and extended supremum | `profitFn`, `profit`, `supply`, `mem_supply_iff`. `profit` is used with finiteness or attainment hypotheses. |
| Proposition 9.1, p. 201 | Increasing returns and positive profit imply infinite profit | Complete, `proposition_9_1`. |
| Corollary 9.2, p. 201 | Shutdown yields zero or infinite profit | Complete, `corollary_9_2`. `constantReturns_iff_positive_and_zero` makes the shutdown implication of zero-scale constant returns explicit for nonempty technologies. |
| Proposition 9.3, pp. 202–203 | Homogeneity, convexity, feasible subgradients | Complete in the book's linear supporting-functional convention, `proposition_9_3_homogeneity`, `profitFn_zero`, `proposition_9_3_convex`, `proposition_9_3_subgradient`. The zero-price case assumes nonempty technology. |
| Proposition 9.4, p. 203 | Convex supply correspondence | Complete, `proposition_9_4`. |
| Proposition 9.5, p. 204 | Uniqueness under one improved combination | Complete, `ImprovedCombination`, `proposition_9_5`. |
| Proposition 9.6, p. 204 | Supply homogeneous of degree zero | Complete, `proposition_9_6`. |
| Proposition 9.7, pp. 204–206 | Recession property iff all positive-price optima exist | Complete, `proposition_9_7`; closedness and nonemptiness are primitive assumptions, and technologies can be unbounded. |
| Lemma 9.8, p. 206 | Local bounds and upper semicontinuity of profit upper sections | Complete, `lemma_9_8`. The stronger local-finiteness bound is `locally_bounded_profit_upper_sections_of_locally_finite`. |
| Proposition 9.9, p. 207 | Berge, finite continuous profit and continuous singleton selections | Complete, `proposition_9_9`, `proposition_9_9_singleton`; upper semicontinuity uses the book’s sequential closed-graph convention, with a separate local compact bound. |
| Proposition 9.10, pp. 207–208 | Exact finite-data rationalization and identified-set bounds | Complete for arbitrary index sets, `proposition_9_10`, `proposition_9_10_bounds`. |
| Proposition 9.11, pp. 208–210 | Closed convex disposal rationalizer, recession, minimality | Complete, `proposition_9_11`, `proposition_9_11_minimal`, `proposition_9_11_recession`. The convex disposal hull rationalizes the finite observations and satisfies every stated geometry and recession conclusion. |
| Lemma 9.12, p. 210 | Monotonicity of the netput correspondence | Complete, `lemma_9_12`. |
| Corollary 9.13, p. 210 | Own-price effect for both net outputs and net inputs | Complete, `corollary_9_13`. |
| Proposition 9.14, p. 212 | Convex homogeneous finite profit representation | Complete, `proposition_9_14`. Convexity and degree-one homogeneity alone yield continuity, supporting vectors, attained candidate profit and recession. |
| Definition 9.15, p. 213 | Free-disposal convex hull | Complete, `FreeDisposalHull`, `ClosedFreeDisposalHull`, with convexity, disposal, minimality, sum representation and closure properties. |
| Proposition 9.16, pp. 213–214 | Same closed disposal hull implies same profit | Complete, `proposition_9_16`, including extended-real profits and all nonnegative prices. |
| Proposition 9.17, pp. 214–215 | Converse except for identically infinite profits | Complete, `proposition_9_17`. Different hulls have different positive-price profits, or both profits are identically infinite. |
| Corollary 9.18, pp. 215–216 | Recovery of closed convex disposal technology and subgradient hull | Complete, `corollary_9_18_recovery`, `profitSubgradient_iff_supply`, `corollary_9_18_subgradient_hull`. |
| Corollary 9.19, p. 216 | Nonnegative prices eliminate infinite-profit ambiguity | Complete, `corollary_9_19`; nonnegative-price support identifies the closed disposal hull without a finiteness assumption. |
| Proposition 9.20, pp. 217–218 | General support-function duality and compactness | Complete, `proposition_9_20_a`, `proposition_9_20_b`, `proposition_9_20_c`, together with the extended convexity/homogeneity results of 9.3. Part b uses bounded-above objective values, equivalent to real finite support under the standing nonempty-set convention; it also covers empty sets explicitly. Part c derives a compact convex representation and attainment from convexity and homogeneity on the whole price space. |
| Corollary 9.21, p. 219 | Hotelling derivative and unique optimum | Complete with explicit local finiteness, `proposition_9_21`. Closedness and nonemptiness plus local finite differentiability yield a unique optimum and its derivative. |
| Proposition 9.22, pp. 220–221 | Singleton supply iff differentiability | Complete with the local-finiteness proviso used in the printed proof, `proposition_9_22`, `proposition_9_22_iff`. Neither convexity nor global recession nor uniqueness away from the reference price is assumed. |
| Section 9.8, pp. 219–222 | Symmetry, curvature and integrability criteria | Complete practical criteria: `smooth_profit_iff` and `smooth_supply_iff` prove both directions and construct closed convex disposal technology with recession, actual attained profit and singleton supply. The twice differentiable condition is explicit as differentiability of profit and its gradient; no extra continuous-second-derivative condition is imposed. `convex_of_gradient_derivative_nonnegative` supplies the convexity argument. The preceding discussion of implicit equations points forward to Chapter 11 and is covered there by its separate inventory. |
| Proposition 9.23, p. 224 | Input-requirement geometry and counterexamples | Complete, `proposition_9_23_a` through `proposition_9_23_e`, fiber corollaries, and all three counterexamples in `InputGeometryExamples`. `InputGraph` uses positive input quantities; signing the input coordinate preserves closedness and convexity. Empty fibers outside the feasible-output domain make the ambient closed-graph convention explicit. |
| Proposition 9.24a–f, p. 225 | Nonnegative cost, attainment, convex demand, concavity, homogeneity, feasible supergradients | Complete, `proposition_9_24_a` through `proposition_9_24_f`. `compact_cost_sublevel` supplies actual attainment from closedness and positive prices. |
| Proposition 9.24g–i, pp. 225–226 | Berge, comprehensive hull identification, cost representation | Complete, `proposition_9_24_g`, `proposition_9_24_h_value`, `proposition_9_24_h_identification`, `proposition_9_24_i`. The candidate cost’s nonnegativity yields nonnegative supporting inputs. |
| Proposition 9.24j, pp. 225–226 | Differentiability iff uniqueness and factor-demand symmetry | Complete, `proposition_9_24_j`, `proposition_9_24_j_converse`, `proposition_9_24_j_iff`, `proposition_9_24_j_neighborhood`, `proposition_9_24_j_symmetry`; includes the gradient, symmetric negative semidefinite Hessian and degree-zero derivative identity. |
| Proposition 9.25, p. 227 | Weak and strict cost monotonicity from nesting | Complete, `proposition_9_25_weak`, `proposition_9_25_strong`. |
| Proposition 9.26, p. 228 | Joint lower semicontinuity and continuity in output and prices | Complete, `proposition_9_26_lower`, `proposition_9_26_continuous`. These general parameter-space theorems specialize to the book’s `Y°` and in fact do not require nesting: nonnegative inputs and positive prices bound the relevant minimizing sequences. Both semicontinuity directions and the argmin closed graph are proved separately. |
| p. 226, unnumbered exercise | Afriat analogue for fixed-output input requirements | Complete: `input_data_rationalization` gives exact necessary and sufficient inequalities; `input_data_bounds` identifies every rationalizer; `finite_input_data_rationalization` constructs the closed convex comprehensive hull, whose minimality is `comprehensive_input_data_minimal`. Nonnegative inputs are enforced explicitly, and nonnegative prices suffice for the hull construction. |
| p. 228, challenge 1 | Nesting and an equivalent local input/output improvement condition | Open. |
| p. 228, challenge 2 | Continuity of input requirements reconstructed from cost | Open. |

## Examples and exercises

| Source | Claim | Lean or remaining obligation |
| --- | --- | --- |
| pp. 198–199 | Literal five-coordinate netput example and technology conventions | Complete, `five_commodity_netput`, including the net-input and gross-input/returned-output interpretations of the literal vector. |
| pp. 201–203 | Nonattainment mechanisms, three-plan technology and extra subgradients | Complete: the literal three-plan and extra-subgradient example is in `LiteralTechnologyExamples`. `strictNegative_supply_empty` gives nonclosed finite nonattainment; `leftHalfspace_profit_top` gives infinite profit; `closedUnattained_profit_zero` and `closedUnattained_supply_empty` exhibit finite nonattainment even for a closed technology. See the qualification in corrections. |
| pp. 206–207 | Compact generators up to free disposal imply recession and attainment | Complete, `recession_of_compact_generator`, combined with `proposition_9_7` for closed nonempty technologies. |
| p. 210 | Geometry and recession of the upper identified technology | Complete with dimension qualification: `productionUpperSet_geometry` proves closed convex free-disposal geometry; `productionUpperSet_not_recession` constructs a feasible escaping ray for arbitrary finite strictly positive-price data in dimension at least two. `one_good_upperSet_recession` proves the one-good exception to the unqualified prose. |
| pp. 217–218 | Finite support domain is a cone and conjugate recession directions | Complete: `problem_9_10b`, `negativeFiniteDomainCone_geometry`, `recoveredExtendedTechnology_add_direction`. |
| p. 227 | Jumping input requirements and discontinuous cost | Complete, `jumpRequirements_closed`, `jumpRequirements_nesting`, `jumpRequirements_cost`, `jumpRequirements_cost_discontinuous`; second-branch typo corrected as documented. |
| Problem 9.1, p. 229 | Three-plan profit formula, subgradients, Corollary 9.18 | Complete, literal profit and supply formulas, extra subgradient and hull membership in `LiteralTechnologyExamples`; the general Corollary 9.18 recovery proof is `corollary_9_18_subgradient_hull`. |
| Problem 9.2, p. 230 | Identification of the shutdown option from profit | Complete: `shutdown_iff_nonnegative_profit` identifies shutdown for closed convex disposal technology with finite profit. `problem_9_2_nonidentification` proves that this fails for unrestricted original technologies with identical finite positive-price profits. |
| Problem 9.3, p. 230 | Local Berge under locally finite profits | Complete, `problem_9_3`; local profit finiteness gives nonempty supply, upper hemicontinuity and continuous profit throughout a neighborhood. |
| Problem 9.4, p. 230 | Continuity of a singleton coordinate supply | Complete: `problem_9_4` derives continuity throughout the open positive-price interval from closedness, nonemptiness and recession. `continuousAt_projected_supply` gives the more general continuous-observable statement under local finite profits, without requiring unique full plans. |
| Problem 9.5, p. 230 | Additivity versus increasing returns; profit implications | Complete in `AdditiveProduction`: integer-output and two-axis technologies prove both nonimplications. `problem_9_5b` proves nonpositive or infinite profit; shutdown gives zero or infinity. An additive technology with strictly negative finite profit shows why shutdown cannot be omitted from that strengthening. |
| Problem 9.6, pp. 230–231 | Expanding technologies and time-indexed data | Complete, `problem_9_6`, for arbitrary preordered observation times. |
| Problem 9.7, p. 231 | Infinite-profit counterexample, nonnegative-price duality and boundary-price challenge | Complete for the two requested results: `problem_9_7_infinite_profit` and the full nonnegative-price proof `corollary_9_19`. The optional open-ended boundary-price challenge has the explicit regular recession technology `nonpositiveTechnology_regular` with unbounded zero-price supply, `problem_9_7_zero_price_unbounded_supply`; this illustrates the need for strict positivity rather than claiming an exhaustive boundary-price theory. |
| Problem 9.8, p. 231 | Technology inclusion versus profit dominance | Complete, `problem_9_8_full`: positive-price dominance is equivalent to closed free-disposal hull inclusion or everywhere-infinite dominating profit. `problem_9_7_infinite_profit` witnesses the exceptional case. Original set inclusion implies dominance by `profitFn_mono`; it is not necessary because the recovered object is the hull. |
| Problem 9.9, p. 231 | Proposition 9.20 | Complete via `proposition_9_20_a`, `proposition_9_20_b`, `proposition_9_20_c`. |
| Problem 9.10a, p. 231 | Extended-real support convexity and homogeneity | `proposition_9_3_homogeneity`, `profitFn_zero`, `proposition_9_3_convex`. |
| Problem 9.10b–c, pp. 231–232 | Finite domain cone, continuity, two literal examples | Complete: `ProfitDomainContinuity` proves convex-cone geometry, lower semicontinuity, interior-domain continuity and continuity at infinite-profit prices. `profitFn_univ_finite_domain` and `profitFn_univ_not_continuous_zero` treat the whole-space example. `SqrtProfitExample` proves the literal second domain and formula and failure of continuity even relative to the finite domain at zero. Boundary values can be finite or infinite, as the exact square-root domain shows. |
| Problem 9.11, p. 232 | Proposition 9.23 and its negative-claim examples | Complete, all parts of `InputGeometry` and the three explicit negative-claim examples in `InputGeometryExamples`. |
| Problem 9.12, p. 232 | Proposition 9.24a–i | Complete, the statements and proofs of `proposition_9_24_a` through `proposition_9_24_i`. |
| Problem 9.13, p. 232 | Proposition 9.26 | Complete via `proposition_9_26_lower`, `proposition_9_26_continuous`. |
| Problem 9.14, p. 232 | Convexity of cost in output | Complete, `problem_9_14`: closed convex joint input-output possibilities yield a convex output-cost function at positive prices, on the full feasible output domain. |
| Problem 9.15, p. 232 | Production-function formulation of technology and optimization | Partial prerequisites in `Basic`, `ProfitFOC`, `Cost`; exact Kreps formulation remains open. |

## Foundations and source review

The attributed local support, separation, calculus, topology and optimization modules
are listed in the [notices](../THIRD_PARTY_NOTICES.md). Their inclusion does not claim
complete coverage of Appendix 3, Appendix 4 or Appendix 5. All current copies retain
their source statements and proof bodies under namespace/import substitutions.

Printed pages 198, 201, 203–204, 206, 208, 210, 212–216, 218–220, 222, 224–228, 230 and 232 were checked visually.
The full chapter text was read to establish this inventory. Remaining mathematical
constructions require page-image review before their formalization is marked complete.
