# Chapter 15 source map

Source: David M. Kreps, *Microeconomic Foundations I*, Chapter 15,
“General Equilibrium, Efficiency, and the Core,” printed pp. 358–385.
All numbered propositions, exercises and mathematical diagram claims are covered, with
Proposition 15.4 corrected as recorded below. Problem 15.11(c) includes the global uniqueness
assertion, with arbitrary signed prices and transfers initially allowed. The contextual
continuum passage is distinguished from the chapter's fully stated finite-economy results.

The source text was read in full. Rendered pages 360, 362–363, 365, 372–373, 377–379, 382–385 were used to
check price inequalities, the quasi-equilibrium definition, redistribution, averaging,
transfer budgets and the example exercises. In particular, `p ≥ 0` is not replaced by
strict positivity.

## Numbered results and definitions

| Source | Status | Formalization or remaining obligation |
| --- | --- | --- |
| Assumption 15.1, p. 359 | Defined | `Standing`: orthant consumption, continuous utility, closed production; nonempty technologies and valid ownership shares are built into the copied Chapter 14 `Economy` |
| Proposition 15.2, pp. 360–362 | Proved | `proposition_15_2`; explicit technological and Pareto-improvement value inequalities `equation_15_1`, `equation_15_2`; arbitrary finite consumer and firm indices, nonnegative prices, disposal, local insatiability, no convexity |
| Definition 15.3, pp. 362–363 | Defined | `QuasiEquilibrium`, including the printed `p ≠ 0` requirement and all conditions (a)–(d) |
| Proposition 15.4, p. 363 | Corrected and proved | Forward implication requires `p ≠ 0`, derived from one insatiable consumer when available; the printed omission has a continuous-utility counterexample. Individual and aggregate positive-wealth converses use the exact orthant/continuity assumptions |
| Proposition 15.5(a–c), pp. 363–364 | Proved | Individual and aggregate spending inequalities; budgets recovered from nonnegative prices with disposal, or arbitrary prices with exact clearing |
| Proposition 15.6, pp. 364–366 | Proved | `proposition_15_6`: primitive convex preferences, convex technology and local insatiability yield nonzero nonnegative supporting prices, feasible profit-maximizing production and actual redistribution of endowments and ownership shares. Finite nonempty consumer population; no continuity or closedness needed. Uniform ownership weights cover the zero-total-value case |
| Definition 15.7(a–b), p. 367 | Defined and bridged | Pure-exchange coalition feasibility and core; equivalence between the book's contrapositive definition and no weak blocking; core implies Pareto efficiency and individual rationality |
| Proposition 15.8, p. 368 | Proved | `proposition_15_8`, using weak improvement for every coalition member and strict improvement for at least one; no convexity assumed |
| Proposition 15.9(a–b), p. 370 | Proved | All five production-rights rules are explicit. Rules 1, 3 and 5 give core membership; zero-profit CRS technologies cover all five. `proposition_15_9b_all` requires no assumed coalition-value inequality |
| Proposition 15.10, p. 372 | Proved | `proposition_15_10`; exact worst-treated representative coalition and type averages. Only strict convexity and the orthant domain are assumed; no continuity or monotonicity is added |
| Proposition 15.11, pp. 373–377 | Proved | `proposition_15_11`: strictly positive **aggregate** endowment and continuous, nondecreasing strictly convex preferences; all replica cores imply strictly positive-price Walrasian equilibrium. Individual endowments and wealth may be zero; feasibility is derived from the one-replica core |
| Proposition 15.12, p. 377 | Proved | `proposition_15_12`: finite nonempty consumer population, orthant consumption and the standing continuity assumptions; local insatiability and all replica cores give nonnegative nonzero quasi-equilibrium prices, with strict exclusion for consumers whose assigned bundle is strictly positive. No convexity, monotonicity or positive-endowment assumption |
| Proposition 15.13, pp. 382–383 | Proved | `proposition_15_13`; explicit full-plan choice, exact signed bilateral/firm transfer budgets, affine budget continuity, transfer cancellation, and nonnegative-price resource contradiction |

`LindahlEquilibrium` records all firms' profit maximization conditions. The welfare proof
uses consumers' full-plan optimality and cancellation, exactly as on pp. 382–383. A candidate
plan is individually consumption/technology admissible; aggregate market clearing is a separate
feasibility condition. Local insatiability is relative to that activity domain. Utilities may
depend on every consumer's consumption and every firm's production.

## Examples, subsidiary claims and constructions

| Source | Status | Details |
| --- | --- | --- |
| p. 362, exact resource equality removes the sign restriction on prices | Proved | `first_welfare_exact` gives the first welfare theorem on the exact-resource comparison set for arbitrary real prices; 15.5(c) recovers budgets |
| p. 366, quasi-equilibrium need not be equilibrium | Proved | `quasiOnly_quasi` supports the efficient boundary allocation at `(1,0)`; `problem_15_4_no_redistribution` rules out full equilibrium at every real price vector under every redistribution |
| pp. 367, 370, Edgeworth core segment versus equilibrium points | Proved | `twoConsumer_core_iff` identifies the core as the efficient set above both endowment indifference curves for nondecreasing preferences. `core_need_not_be_walrasian` supplies an explicit nonequilibrium core point. Figure 14.2(b) has no numerical utility specification |
| pp. 368–369, weak versus strict blocking and counterobjections | Proved conversion; contextual discussion | `problem_15_6` shrinks a strictly improved member's positive bundle, then uses continuity and local insatiability to make every member strictly better off. Counterobjections/bargaining sets are explanatory discussion, not a theorem stated in this chapter |
| pp. 369–370, the five coalition production rights | Proved | `ruleOne`–`ruleFive` retain their different ownership rules; `coalition_value_bound` derives the needed value inequality from profit maximization |
| p. 371, replica economy and equal-treatment allocation | Defined | `replica`, `EqualTreatment`, `typeAllocation` |
| p. 372, nesting of replica cores | Proved | `replica_blocking_mono` embeds the actual coalition using `Fin.castLE`; `replica_core_antitone` gives core nesting for every larger replica |
| p. 372, equilibrium remains in every replica core | Proved | `replica_equilibrium` and `equilibrium_in_all_replica_cores`, using Chapter 15's exact weak core |
| pp. 373–377, improving net trades and rational approximation | Proved | `ImprovingTrades`, `ImprovingHull` give (15.3)–(15.4). `exists_rounding` constructs integer multiplicities by scaling and floors; strict negativity survives bounded rounding errors. `replica_core_disjoint` builds the actual blocking coalition in a sufficiently large replica, retaining repeated trade occurrences of one type. Separation derives nonzero prices |
| pp. 378–379, differential alternative proof | Proved | `efficient_common_marginals` derives supporting marginal-utility prices from efficiency and primitive assumptions. `differential_large_replica` constructs the coalition excluding one overcompensated copy and its exact allocation; `differential_core_convergence` concludes equilibrium at original endowments |
| pp. 379–380, continuum economies | Contextual sketch | The text refers the nonatomic hypotheses and proofs to external sources and states no complete theorem to formalize here. This chapter does not claim to prove Aumann's nonatomic theorem |
| pp. 380–383, consumption externalities and Lindahl transfers | Proved definitions and theorem | Full activity domain and literal transfers formalized; the historical/political discussion and Coase statement are explanatory, not formal theorem claims |

## Problems

| Problem | Status | Details |
| --- | --- | --- |
| 15.1, p. 383 | Proved | `problem_15_1_feasibility` proves the exact equivalence of allocation feasibility. Restricted aggregate convexity, first-welfare value bounds, and the complete second-welfare conclusion follow. `problem_15_1_negative_normal` shows why an arbitrary restricted-set separator need not have nonnegative coordinates |
| 15.2(a–c), pp. 383–384 | Proved | Literal endowments `(2,0)`, `(1,3)` and printed square-root/cubic utilities. At prices `(1,1)` the unique equilibrium allocation is `(1,1)` for each consumer. Giving Alice `(2,2)` is a strict feasible Pareto improvement. Bob's local insatiability fails |
| 15.3, p. 384 | Proved | `problem_15_3` gives convexity of strict aggregate improvements and equality of their weak supporting bounds with ordinary Pareto improvements, using local insatiability for the limiting implication |
| 15.4, p. 384 | Proved | Explicit two-person, two-good exchange example with utilities `sqrt(x₁) + x₂` and `x₁`, social endowment `(1,1)` and allocation `((0,1),(1,0))`. Continuous convex locally insatiable preferences, Pareto efficiency and quasi-equilibrium are proved; no redistribution makes this allocation Walrasian, even allowing arbitrary real prices |
| 15.5, p. 384 | Proved | The complete value-separation proof of Proposition 15.8 is `equilibrium_inCore` specialized by `proposition_15_8` |
| 15.6, p. 384 | Proved | `problem_15_6`: exact positive-donor-bundle construction, continuity for that donor and local insatiability for every member; `strictBlocks_blocks` supplies the converse implication |
| 15.7, p. 384 | Proved | Proposition 15.9 proof for all stated cases, including zero-profit CRS and explicit five-rule instantiation |
| 15.8, pp. 384–385 | Proved | `identical_budget_unique` and `problem_15_8` use only the two identical consumers' budgets and strict convexity; no coalition argument |
| 15.9, p. 385 | Proved | `problem_15_9` derives strict product-order monotonicity from nondecreasing strictly quasiconcave utility |
| 15.10, p. 385 | Proved | `replica_core_disjoint` labels arbitrary finite convex-combination occurrences separately instead of averaging trades by type; `all_replica_cores_quasi` uses local insatiability for the supporting limit. `proposition_15_12` adds the full interior-consumer exclusion clause |
| 15.11(a), p. 385 | Proved | `problem_15_11a` characterizes the entire efficient set by clipped rational planner formulas, including zero-weight endpoints and ruling out disposal |
| 15.11(b), p. 385 | Proved | `problem_15_11b_equilibria`: all prices are positive multiples of `(1,1)` and both consumers receive `(2,2)`. `problem_15_11b_inefficient` proves this allocation is not efficient |
| 15.11(c), p. 385 | Proved | `problem_15_11c_lindahl` gives exact algebraic prices/transfers and allocation with full-plan global optimization; `problem_15_11c_efficient` proves efficiency. `problem_15_11c_unique` proves global uniqueness up to common positive scaling and irrelevant diagonal self-transfers, deriving price signs, KKT conditions and interiority from arbitrary-price equilibrium |
| 15.12, p. 385 | Interpreted; mathematical identities proved | The author's public student guide identifies the Edgeworth-box/improving-net-trade picture. `CoverGeometry` proves opposite net trades, the zero midpoint and the translated budget hyperplane; the convex-hull separation argument is already formalized in `CoreSeparation`. See [exercise notes](exercise-notes.md) |

## Dependencies and consistency

`GeneralEquilibrium/Basic.lean` is an attributed local copy of Chapter 14's primitives and
elementary equilibrium results, with its source snapshot hash in the header. Seven full local
copies retain the earlier consumer/preference interfaces. All nine mappings are supplied to
the root consistency audit. A ninth full copy preserves Chapter 8's supporting-welfare-weights separation proof. The finite-averaging proofs and proportional-shrink lemma are
selected, attributed MWG proofs, not whole-file copies. Three selected finite-dimensional
separation proofs are also attributed to MWG Chapter 3. The boundary example adapts the
MWG Chapter 16 construction to Kreps's feasibility and arbitrary private endowments.

For Proposition 15.6, local insatiability supplies the limit of strict improvements using
open neighborhoods of the finite-product value functional. This implements the limiting
step on p. 365 without choosing an explicit sequence. Downward comprehensive aggregate
feasibility gives nonnegative prices. The resulting `proportionalEconomy` preserves each
commodity's total endowment, all utility and consumption sets, and all production sets;
its ownership shares and individual wealth are proved, not assumed.

For core convergence, `ReplicaRounding` retains two selected MWG Chapter 18 prerequisites.
The core theorem itself is proved for Kreps's weak-blocking core and inequality feasibility.
A finite convex combination is represented by a finite occurrence type `K`; occurrence `j`
receives `floor(N * a j)` consumers in its own block of a `card K * N` replica. This works
even when different occurrences belong to the same consumer type, so no convexity of
individual improving sets is needed. It replaces normalized rational perturbations with
explicit integer multiplicities and a bounded-error proof of the same strict resource slack.

The nonzero separating price and positive social endowment imply positive aggregate wealth,
so at least one consumer has positive wealth. That consumer's monotonicity and continuity
exclude every zero price via Proposition 15.4. Strictly positive prices then upgrade all
consumers' quasi-equilibrium choices, including consumers with zero wealth. This proves
the exact aggregate-endowment version of 15.11 without importing the stronger MWG theorem.

`locallyInsatiable_of_demand` and `demand_locallyNonsatiated` prove equivalence of the
Chapter 14 metric formulation with the earlier Euclidean demand-theory convention.
These are mathematical bridges rather than an unexplained new insatiability predicate.

The literal externality utility is exactly the printed logarithmic formula, including Bob's
coefficient `1/2` on Alice's first-good consumption. Its efficient frontier is proved using
Chapter 8 supporting weights and unique constrained logarithmic maximization. Boundary
allocations are included by clipping, not discarded through interiority assumptions.
All ordinary equilibrium prices are derived to be strictly positive before using small
feasible budget trades to prove equal relative prices. The exact Lindahl witness verifies
both consumers' optimization over all individually admissible full plans.

For Lindahl uniqueness, the four-coordinate logarithmic budget analysis permits zero utility
weights and initially signed effective prices. Existence of an optimum forces nonnegative
prices on ignored coordinates and positive prices on valued coordinates; ignored coordinates
have zero expenditure. The derived KKT inequalities exclude every boundary allocation, then
budget identities reduce the first consumption coordinate to `35a²−74a−73 = 0`, which has
only one positive root. The first ordinary price is proved positive before normalization.
Thus the global result assumes neither interiority nor the witness's special transfer pattern.
