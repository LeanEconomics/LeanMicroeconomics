# Chapter 14 and Appendix 8 source map

Source: David M. Kreps, *Microeconomic Foundations I*, Chapter 14, printed pp. 329–357,
and Appendix 8, pp. 535–542. This is a **partial checkpoint**, not chapter completion.
The local PDF's page index is printed page plus 20; formulas on pp. 339, 342, 345, 348,
349, 351, 354, 355, 356, 357, 536, 537, 538 and 540 were also inspected as rendered pages.

“Proved” refers to the statement in the named Lean declaration. “Open” means that
no result is being claimed for that obligation. Auxiliary analytic results are
included in the same source and axiom audits as the chapter-specific theorems.

## Chapter inventory

| Source | Status | Formalization or remaining obligation |
| --- | --- | --- |
| Economy primitives, pp. 329–330 | Proved definitions | `Basic.Economy` (in namespace `Kreps.GeneralEquilibrium`); general consumption spaces, admissible endowments, nonempty technologies and valid shares. |
| Assumption 14.1 | Explicit hypotheses | Continuity, orthant domains and closed technologies are imposed where required, not on all economy structures; the bounded-domain exception is retained. |
| Definition 14.2 | Proved definition | `WalrasianEquilibrium`: consumer/firm feasibility and optimality, endogenous wealth, inequality clearing; no nonzero-price assumption. |
| Budget feasibility discussion, p. 331 | Proved | `equilibrium_profit_nonneg`, `endowment_affordable` derive feasibility when zero production is available. |
| Constant-returns zero-profit observation, p. 332 | Proved | `constantReturns_equilibrium_profit_zero` derives zero profits from nonnegative ray closure and firm optimality. `positiveConstantReturns_equilibrium_profit_zero` accepts only positive rescalings and derives zero-production feasibility from the standing closedness assumption. |
| Definition 14.3 | Proved definition | `SociallyFeasible`; `WalrasianEquilibrium.sociallyFeasible`. |
| Proposition 14.4(a) | Proved | `proposition_14_4a`, positive price scaling. |
| Proposition 14.4(b) | Proved | `proposition_14_4b`, local-insatiability budget exhaustion at arbitrary real prices. |
| Proposition 14.4(c) | Proved | `proposition_14_4c`, globally insatiable consumers rule out zero prices. |
| Proposition 14.4(d) | Proved | `proposition_14_4d_consumer` and `proposition_14_4d_firm`; the latter also gives the individual-good free-disposal observation. The consumer statement uses monotonicity on the full orthant. |
| Proposition 14.4(e) | Proved | `proposition_14_4e_walras`, `equilibrium_complementarity`, `proposition_14_4e_free_good`. |
| Proposition 14.5, parts 1–2 | Proved | `proposition_14_5_part1` and `proposition_14_5_part2`; the incremental technology condition is quantified over every feasible plan. |
| Section 14.3, Figures 14.1–14.2, pp. 335–338 | Open | Exact no-waste Edgeworth representation; joint budget line; interior tangency and boundary qualifications; excess-demand and efficient equilibrium diagrams; wasteful Pareto improvements. |
| Proposition 14.6 | Proved | `proposition_14_6`, via the fully proved local Kakutani theorem. |
| Definition 14.7 | Formalized parameter form | `strategySet`, `GeneralizedNash`; own-action utility is `u i a b`. Dependence only on the opponents is a special case of the more general full-profile parameter used in the theorem. |
| Heads/tails example, pp. 339–340 | Proved | `headsTails_no_feasible_profile` gives the literal equality/opposite-choice constraints; payoffs cannot repair infeasibility. |
| Proposition 14.8 | Proved parameter form | `proposition_14_8`; heterogeneous finite-dimensional actions, compact convex nonempty sets, nonempty convex constraint values, closed graph and companion sequences, joint `ContinuousOn`, and `QuasiconcaveOn`. Best responses and their product are constructed, not assumed. |
| Proposition 14.9 | Proved | `BoundedEconomyHyp`, `boundedGame_nash_exists`, `boundedGame_isWalrasian`, `proposition_14_9`; compact convex sets, interior endowments, continuous quasi-concave utilities and zero production imply equilibrium. Profit attainment and continuity, budget continuity, all generalized-game hypotheses and market clearing are derived. Positive commodity dimension is explicit; arbitrary compact convex consumption sets include the book's orthant case. `lossActionEconomy_hyp` supplies a witness. |
| Proposition 14.10, pp. 345–346 | Literal domain counterexample; corrected theorem proved | `proposition_14_10_open_consumption_counterexample` and `strictExchange_literal_assumptions` show that convex consumption subsets need not yield existence without closedness. `proposition_14_10_closed_consumption` derives equilibrium from the corrected `ResourceBoundedEconomyHyp`: explicit Euclidean production bound, compact truncated economy, 14.9 and `maximizer_untruncate`. No bounded equilibrium or nonbinding optimum is assumed. The coordinate-norm truncation is bounded using `coordinateNorm_le_euclideanBundleNorm`. `proposition_14_10_pure_exchange` proves the specialization and `oneGood_resourceBoundedHyp` supplies a primitive witness. |
| Reciprocal-production examples, p. 345 | Proved | `conversionRay` gives closed convex constant-returns technologies containing zero. `perpetualMotion_11_tenths` and `perpetualMotion_one_for_one` prove failure of the bound on individual production plans for the literal 1.1-for-one and one-for-one reciprocal technologies, at every nonnegative aggregate endowment. |
| Aggregate excess-demand genesis, pp. 346–347 | Partial | Basic aggregate Walras and scaling results are proved; Chapter 13 provides native pure-exchange aggregation. The full correspondence combining household choices and firm netput choices, including its primitive continuity/convexity qualifications, remains to be assembled locally. |
| Proposition 14.11 (DGKN), pp. 348–349 | Proved | `proposition_14_11`; uniformly bounded, upper-semicontinuous, nonempty convex-valued correspondence on the closed simplex with the weak Walras inequality. The Debreu product correspondence and all Kakutani hypotheses are constructed; the auctioneer argmax is proved equivalent to positive weight only on maximal coordinates. |
| Proposition 14.12, pp. 349–351 | Proved | `proposition_14_12`; the full nonempty convex upper-semicontinuous correspondence on the open simplex, with exact Walras equality, an arbitrary real uniform coordinate lower bound, and `ExcessDemandBoundaryDivergence` over every selected sequence. Euclidean length is explicit. `trimmed_excessDemand_fixedPoint` derives the truncated Kakutani construction; `trimmed_fixedPoint_bound` gives a common bound for small truncations. Joint compactness, exclusion of boundary limits, upper semicontinuity and the auctioneer's optimality give zero demand. `ratioExcessDemand_existence` and `uniformPrice_mem` supply explicit witnesses in every positive dimension. |
| Leontief multiplicity example, p. 352 | Proved | `leontief_every_simplex_price`; literal complementary unit endowments and common minimum utility. Includes the closed-simplex endpoints and distinct boundary prices. |
| Closed equilibrium-set observations, p. 352 | Proved with explicit limit qualification | `excessDemand_zero_set_closed` proves relative closedness of the zero set on the continuous function's domain. `equilibrium_limit_of_strict_budget` proves the full economy-data limit under strict budget feasibility; the unqualified primitive limit claim has the counterexamples below. |
| Proposition 14.13 and Figure 14.3 | Open | Economic realization of an arbitrary closed interior price set with continuous, strictly convex and monotone preferences. Problem 14.10 alone is not this theorem. |
| Proposition 14.14 | Literal claim refuted; qualified corrections proved | `proposition_14_14_unnormalized_counterexample` and `proposition_14_14_normalized_counterexample`; normalization alone does not repair the source's nonnegative-endowment domain. The second example has continuous utility, fixed endowment/allocation, normalized nonzero limit prices and vanishing wealth. `equilibrium_limit_of_strict_budget` derives the full consumer/firm/clearing limit with strict budget feasibility, `proposition_14_14_positive_wealth` specializes to the source's orthant domains, and `proposition_14_14_positive_endowments` derives the wealth condition from strictly positive limiting endowments, zero-production feasibility and nonzero nonnegative limit prices. These extra hypotheses are explicit; see corrections. |

## Problems

| Source | Status | Formalization or remaining obligation |
| --- | --- | --- |
| 14.1(a), p. 355 | Proved | `problem_14_1a_boundary` constructs continuous, strictly increasing, strictly concave utilities on the full orthant, proves the southeast corner efficient, and excludes every no-waste division off the south/east edges by an explicit feasible Pareto-improving swap. `problem_14_1a_mixed` answers the second question affirmatively with a different explicit exponential economy: its southeast corner and the fully interior division `(log 2 / 3, log 2 / 3)` are both efficient. Global supporting inequalities prove efficiency; tangency is not assumed sufficient. `strictConcave_strictPreferenceMix` verifies the exact strict quasi-concavity inequality. |
| 14.1(b), p. 355 | Proved | `specialGoodsEconomy` uses the full orthant, indexed-good utilities and the literal `(10,10)` endowments. `specialGoods_box` and `specialGoods_box_utilities` characterize the twenty-by-twenty box and vertical/horizontal indifference lines. `specialGoods_efficient_iff` and `problem_14_1b_core` prove the southeast corner is the entire efficient set and core, including disposal. `problem_14_1b_equilibrium` proves all equilibria have that allocation and exactly equal strictly positive prices. Coalition blocking uses the same weak-gain/one-strict-gain convention as Chapter 15. |
| 14.2, p. 355 | Proved on the explicit logarithm domain | `aliceBobEconomy` uses the exact weights `(0.4,0.6)` and `(0.5,0.5)`, endowments `(10,10)` and `(5,10)`, and strictly positive consumption where ordinary logarithms are defined. `logShareBundle_unique` derives demands from global optimality. `problem_14_2` proves the complete equilibrium set: prices `t(18,17)` for `t>0`, Alice's allocation `(70/9,210/17)` and Bob's `(65/9,130/17)`. This is the same positive-domain convention used in Chapter 3; no artificial value of `log 0` enters a consumer menu. |
| 14.3, pp. 355–356 | Proved | `problem_14_3` characterizes all equilibria of the literal three-good, two-firm economy: prices `t(4,3,12)`, `t>0`; allocations Alice `(6,12,0)`, Bob `(15/2,10,0)`; production plans `(27/2,0,-9/2)` and `(0,22,-11/2)`. Firm ownership is arbitrary, so original and reversed ownership are both included. `twoOutputUtility_log_order` gives the exact positive-domain logarithmic bridge for the continuous full-orthant representation; positivity of equilibrium output consumption is derived. |
| 14.4, p. 356 | Proved | `problem_14_4` characterizes every equilibrium after both endowments become `(5,5,5)`: the same positive price ray, allocations `(19/2,19,0)` and `(95/8,95/6,0)`, and production plans `(91/8,0,-91/24)` and `(0,149/6,-149/24)`. The primitive family theorem derives activity, unit-cost equalities, unique consumer choices and exact clearing, and proves existence. `linearExample_ownership_invariant` covers all ownership assignments without assuming zero profits. |
| 14.5 | Open | Literal nonlinear technologies and complete equilibrium calculation. |
| 14.6 | Proved | `problem_14_6` proves nonemptiness, convexity and closed graph of the pasted correspondence; the result is used in 14.8. |
| 14.7 | Proved obstruction | `lossActionEconomy_hyp`, `lossAction_original_budget_nonempty`, `problem_14_7_current_profit_budget_empty`; the explicit economy satisfies all 14.9 hypotheses, but the feasible current firm action of minus two makes current-profit wealth minus one and the consumer's constraint empty. Maximized-profit wealth is one. Thus the modified game's constraints need not satisfy 14.8 away from equilibrium; this does not assert absence of equilibrium. |
| 14.8 | Proved | `priceUpdateWeights` is the literal maximum of the old price and old price plus excess demand; `brouwerPriceUpdate` divides by its sum. Continuity on the closed simplex, the self-map property, fixed-point implications under weak Walras, and existence are proved in `problem_14_8`. |
| 14.9 | Proved | `boundaryPriceMap` is the literal piecewise construction: excess-demand-maximizing prices in the interior and `zeroPriceSupport` on the boundary. Nonempty and convex values, full sequential upper semicontinuity, and the implication from fixed points to interior zeros are proved. `problem_14_9` applies Kakutani directly to this map; it is separate from the singleton specialization of 14.12. |
| 14.10 | Proved | `prescribedExcessDemand` is exactly `d(p,Q) * (qᵢ/pᵢ - 1)`; continuity, Walras' law, exact zero set and equivalence to nonpositive excess demand are proved. `euclideanDistanceTo` uses the canonical ℓ² realization, so the distance in the formula is Euclidean, even though coordinate vectors otherwise carry Lean's standard sup norm. |
| 14.11 | Counterexamples and qualified proofs supplied | The unqualified 14.14 fails both without normalization and, with zero wealth, at a normalized nonzero limit. Full corrected proofs with strict-budget, positive-wealth and primitive positive-endowment hypotheses are in `EquilibriumContinuity`; see corrections. |

## Appendix 8 inventory

| Source | Status | Formalization or remaining obligation |
| --- | --- | --- |
| A8.1, p. 535 | Proved | `proposition_A8_1`, the interval result by intermediate values. |
| A8.2, p. 535 | Proved | `proposition_A8_2`, nonempty compact convex subsets of arbitrary finite-dimensional commodity space, with self-map domain the exact subtype. |
| A8.3, p. 535 | Proved | `proposition_A8_3`; the book's sequential upper condition is converted to closed graph and Kakutani is fully proved. |
| Brouwer/Kakutani relationship, pp. 535–536 | Proved | Local proofs derive Kakutani from Brouwer through Schauder and approximate selections. `brouwer_from_singleton_kakutani` and `brouwer_subtype_from_kakutani` construct the reverse singleton-correspondence argument, including every Kakutani hypothesis and the exact subtype-domain wrapper. |
| Figure A8.1 and retraction discussion, p. 536 | Proved literal construction | `ballRayEndpoint` gives the explicit outward quadratic root. `ballRayEndpoint_on_ray`, `ballRayEndpoint_norm`, `ballRayEndpoint_boundary` and `ballRayEndpoint_continuous` establish the construction directly for continuous maps without coincidences. `no_continuous_ball_retraction` derives the obstruction from the independently proved analytic Brouwer foundation, and `figure_A8_1` assembles the literal two-dimensional disk argument. The obstruction is proved, not assumed; this is not claimed as a second independent foundation. |
| A8.4, p. 537 | Proved with explicit nonemptiness | `corollary_A8_4`, arbitrary topological spaces homeomorphic to nonempty compact convex Euclidean subsets. Empty domains require the correction below. |
| A8.5–A8.6, pp. 537–538 | Proved | `IsContraction`, `proposition_A8_6`, `banach_iteration`; arbitrary complete metric spaces, uniqueness, convergence and the geometric error estimate. The real contraction constant need not initially be nonnegative; replacing it by its maximum with zero is proved internally. |
| A8.7–A8.8, p. 538 | Proved | `ContractiveCorrespondence`, `proposition_A8_8`; exact nonempty compact-valued domain, Hausdorff contraction and nearest-point iteration on a complete metric space. `nadler_all_points_fixed` formalizes the loss of uniqueness. |
| A8.9, pp. 538–539 | Standard definitions | Mathlib `PartialOrder`, `IsLUB`, `SemilatticeSup` provide the stated notions with their laws. |
| A8.10, p. 539 | Proved | `proposition_A8_10` uses a bottom and least upper bounds of all nonempty subsets; these imply the book's remaining order hypotheses. Produces a greatest fixed point and proves it is the supremum of all fixed points. |
| Cube and unbounded-domain examples, p. 540 | Proved | `tarski_cube`, `translation_no_fixed_point`, `negative_translation_no_fixed_point`. |
| Rational interval and π/4 construction, p. 540 | Proved | `rationalBracketing_exists` constructs both strict rational sequences from density with initial values zero and one. `nextLower_bracket` and `nextUpper_bracket` prove the literal interval formulas. `piQuarterStep_properties` proves the resulting map is monotone and has no fixed point. `piQuarterCut_no_supremum` proves the specified nonempty rational cut has no least upper bound in the domain. `piQuarter_strict_modification` proves that averaging the step map with the identity gives a strictly increasing fixed-point-free self-map. |
| A8.11, p. 541 | Proved | `proposition_A8_11`; each value contains its supremum and satisfies the specified join condition; monotonicity of the supremum selection is derived. |
| p. 542 | No additional mathematical item | Blank continuation page in the source cache. |

## Verification boundary

The manifest lists all 44 Lean modules; the root imports every one. The verifier and
its 14 tests are unchanged from Chapter 6. The external source fingerprints are in
`fixed-point-provenance.json`; all declarations and proof terms are identical after
namespace normalization and removal of imports/comments, with focused imports replacing
the upstream umbrella import. These files are freshly elaborated and included in the
same transitive-axiom audit; they are not trusted as opaque external results.
`BallRayRetraction` separately adapts quadratic identities from `FixedPoint/BrouwerBall`;
its changed statements and proofs are attributed as excerpts, not counted among the
five normalized full copies. The Appendix 8 inventory is complete with the explicit
nonempty-domain correction to A8.4; the Chapter 14 obligations above remain open.
