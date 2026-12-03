# Chapter 9 source inventory

Kreps, *Microeconomic Foundations I*, pp. 197–232. This chapter is **in progress**.
The proof audit covers implemented statements only. The inventory includes all
26 numbered items, all 15 problems and the explicit mathematical challenges.
Names below are in `Kreps.CompetitiveFirms`.

| Source | Claim | Lean or remaining obligation |
| --- | --- | --- |
| Section 9.1, pp. 198–199 | Netputs, no free production, shutdown, disposal, returns, recession | `NoFreeLunch`, `InactionPossible`, `FreeDisposal`, `IncreasingReturns`, `DecreasingReturns`, `PositiveConstantReturns`. The recession definition and its sequence equivalences remain open. The MWG zero-scale convention is separately named `ConstantReturns`. |
| Sections 9.2–9.3, pp. 199–201 | Competitive profit, optimum and extended supremum | `profitFn`, `profit`, `supply`, `mem_supply_iff`. `profit` is used with finiteness or attainment hypotheses. |
| Proposition 9.1, p. 201 | Increasing returns and positive profit imply infinite profit | Complete, `proposition_9_1`. |
| Corollary 9.2, p. 201 | Shutdown yields zero or infinite profit | Complete, `corollary_9_2`. The parenthetical constant-returns remark is subject to the zero-scale convention below. |
| Proposition 9.3, pp. 202–203 | Homogeneity, convexity, feasible subgradients | Complete in the book's linear supporting-functional convention, `proposition_9_3_homogeneity`, `profitFn_zero`, `proposition_9_3_convex`, `proposition_9_3_subgradient`. The zero-price case assumes nonempty technology. |
| Proposition 9.4, p. 203 | Convex supply correspondence | Complete, `proposition_9_4`. |
| Proposition 9.5, p. 204 | Uniqueness under one improved combination | Complete, `ImprovedCombination`, `proposition_9_5`. |
| Proposition 9.6, p. 204 | Supply homogeneous of degree zero | Complete, `proposition_9_6`. |
| Proposition 9.7, pp. 204–206 | Recession property iff all positive-price optima exist | Open. |
| Lemma 9.8, p. 206 | Local bounds and upper semicontinuity of profit upper sections | Open. |
| Proposition 9.9, p. 207 | Berge, finite continuous profit and continuous singleton selections | Open. Attributed `Consumer.CorrespondenceMaximum` supplies the general auxiliary-set maximum theorem. |
| Proposition 9.10, pp. 207–208 | Exact finite-data rationalization and identified-set bounds | Complete for arbitrary index sets, `proposition_9_10`, `proposition_9_10_bounds`. |
| Proposition 9.11, pp. 208–210 | Closed convex disposal rationalizer, recession, minimality | Partial. `proposition_9_11`, `proposition_9_11_minimal` prove rationalization, closedness, convexity, disposal and minimality. The recession conclusion remains open. |
| Lemma 9.12, p. 210 | Monotonicity of the netput correspondence | Complete, `lemma_9_12`. |
| Corollary 9.13, p. 210 | Own-price effect for both net outputs and net inputs | Complete, `corollary_9_13`. |
| Proposition 9.14, p. 212 | Convex homogeneous finite profit representation | Open. |
| Definition 9.15, p. 213 | Free-disposal convex hull | `FreeDisposalHull`, its sum representation, convexity, disposal and minimality. Closure-based duality remains open. |
| Proposition 9.16, pp. 213–214 | Same closed disposal hull implies same profit | Open. |
| Proposition 9.17, pp. 214–215 | Converse except for identically infinite profits | Open. The copied MWG support-duality results retain their exact finiteness conditions. |
| Corollary 9.18, pp. 215–216 | Recovery of closed convex disposal technology and subgradient hull | Open. |
| Corollary 9.19, p. 216 | Nonnegative prices eliminate infinite-profit ambiguity | Open. |
| Proposition 9.20, pp. 217–218 | General support-function duality and compactness | Open. Attributed `ClassicalDemand.halfspace_inter_eq_closure` supplies the general separation identity. |
| Corollary 9.21, p. 219 | Hotelling derivative and unique optimum | Open, including explicit local finiteness assumptions. |
| Proposition 9.22, pp. 220–221 | Singleton supply iff differentiability | Open. Attributed nonconvex envelope and compact support derivative lemmas are available. |
| Section 9.8, pp. 219–222 | Symmetry, curvature and integrability criteria | Partial prerequisite coverage in `SupplySymmetry`; Kreps-specific statements and exact primitive hypotheses remain open. |
| Proposition 9.23, p. 224 | Input-requirement geometry and counterexamples | Open, all five parts and three negative-claim examples. |
| Proposition 9.24a–f, p. 225 | Nonnegative cost, attainment, convex demand, concavity, homogeneity, feasible supergradients | Complete, `proposition_9_24_a` through `proposition_9_24_f`. `compact_cost_sublevel` supplies actual attainment from closedness and positive prices. |
| Proposition 9.24g–i, pp. 225–226 | Berge, comprehensive hull identification, cost representation | Open. |
| Proposition 9.24j, pp. 225–226 | Differentiability iff uniqueness and factor-demand symmetry | Partial, `proposition_9_24_j` proves singleton-to-derivative without convexity. Converse and full neighborhood/symmetry statement remain open. |
| Proposition 9.25, p. 227 | Weak and strict cost monotonicity from nesting | Complete, `proposition_9_25_weak`, `proposition_9_25_strong`. |
| Proposition 9.26, p. 228 | Joint lower semicontinuity and continuity in output and prices | Open. |
| p. 228, challenge 1 | Nesting and an equivalent local input/output improvement condition | Open. |
| p. 228, challenge 2 | Continuity of input requirements reconstructed from cost | Open. |

## Examples and exercises

| Source | Claim | Lean or remaining obligation |
| --- | --- | --- |
| pp. 198–199 | Literal five-coordinate netput example and technology conventions | Definitions above; literal example remains open. |
| pp. 201–203 | Nonattainment mechanisms, three-plan technology and extra subgradients | Open. |
| pp. 206–207 | Compact generators up to free disposal imply recession and attainment | Open. |
| p. 210 | Upper identified technology can violate recession | Open. |
| pp. 217–218 | Finite support domain is a cone and conjugate recession directions | Open. |
| p. 227 | Jumping input requirements and discontinuous cost | Open. Printed cost formula typo recorded in corrections. |
| Problem 9.1, p. 229 | Three-plan profit formula, subgradients, Corollary 9.18 | Open. |
| Problem 9.2, p. 230 | Identification of the shutdown option from profit | Open. |
| Problem 9.3, p. 230 | Local Berge under locally finite profits | Open. |
| Problem 9.4, p. 230 | Continuity of a singleton coordinate supply | Open. |
| Problem 9.5, p. 230 | Additivity versus increasing returns; profit implications | Open. |
| Problem 9.6, pp. 230–231 | Expanding technologies and time-indexed data | Complete, `problem_9_6`, for arbitrary preordered observation times. |
| Problem 9.7, p. 231 | Infinite-profit counterexample, nonnegative-price duality and boundary-price challenge | Open. |
| Problem 9.8, p. 231 | Technology inclusion versus profit dominance | Open. |
| Problem 9.9, p. 231 | Proposition 9.20 | Open. |
| Problem 9.10a, p. 231 | Extended-real support convexity and homogeneity | `proposition_9_3_homogeneity`, `profitFn_zero`, `proposition_9_3_convex`. |
| Problem 9.10b–c, pp. 231–232 | Finite domain cone, continuity, two literal examples | Open. |
| Problem 9.11, p. 232 | Proposition 9.23 and its negative-claim examples | Open. |
| Problem 9.12, p. 232 | Proposition 9.24a–i | Partial, a–f complete, g–i open. |
| Problem 9.13, p. 232 | Proposition 9.26 | Open. |
| Problem 9.14, p. 232 | Convexity of cost in output | Open. |
| Problem 9.15, p. 232 | Production-function formulation of technology and optimization | Partial prerequisites in `Basic`, `ProfitFOC`, `Cost`; exact Kreps formulation remains open. |

## Foundations and source review

The attributed local support, separation, calculus, topology and optimization modules
are listed in the [notices](../THIRD_PARTY_NOTICES.md). Their inclusion does not claim
complete coverage of Appendix 3, Appendix 4 or Appendix 5. All current copies retain
their source statements and proof bodies under namespace/import substitutions.

Printed pages 204, 208, 212, 225 and 227 were checked visually during this checkpoint.
The full chapter text was read to establish this inventory. Remaining mathematical
constructions require page-image review before their formalization is marked complete.
