# Chapter 11 source map

David M. Kreps, *Microeconomic Foundations I*, Chapter 11, printed pp. 258–288,
and Appendix 7, p. 534. **The chapter is not complete.** This inventory records
the entire chapter's numbered items and substantive examples. “Open” means the
source obligation has not been discharged by a theorem in this package; an imported
related theorem does not change that status. The section statements are paraphrased.

## Numbered results and main arguments

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Section 11.1, Roy's identity, pp. 258–259 | `LocalDemand` | Checked: `roys_identity_local` proves the cross-multiplied identity from continuity, local nonsatiation, a unique current optimum and differentiability of indirect utility. The quotient identity additionally requires a nonzero income derivative. |
| Section 11.1, Slutsky equation, pp. 259–261 | `LocalDemand` | Checked: `slutsky_equation_local` identifies the derivative of Hicksian demand with the compensated derivative of Marshallian demand. Singleton correspondences need hold only near the current price-income and price points. The expenditure derivative is proved, not assumed. |
| Figure 11.1 and compensation discussion, pp. 259–261 | — | Open: explicit finite Hicks versus Slutsky compensation, their strict ordering and the Giffen/income/substitution cases represented in the figure. The differential equation alone does not discharge these geometric claims. |
| Proposition 11.1, pp. 262–269 | `IndirectBudgetRepairs`, `IndirectEnvelope` | Checked: `proposition_11_1` derives joint differentiability from C¹ utility on the orthant, local nonsatiation and local unique demand; `proposition_11_1_partials` gives both coordinate formulas for every consumed good. `indirectUtility_differentiableAt_of_unique` starts with locally unique maximizers rather than a preselected demand function. Boundary optima require no ambient utility extension or demand derivative. |
| Corollary 11.2, p. 262 | `IndirectEnvelope` | Checked: `corollary_11_2` identifies every budget multiplier satisfying complementary slackness on consumed goods with the income derivative, deriving that derivative from primitive assumptions. |
| Corollary 11.3, pp. 262–263 | `IndirectEnvelope` | Checked: `corollary_11_3` derives the cross-multiplied Roy identity from primitive assumptions, and its quotient form when the income derivative is nonzero. |
| Degenerate marginal utility and utility transforms, pp. 263–264 | — | Open: literal degeneracy examples, representation changes, and the zero-income discussion. `roys_identity_local` remains valid in cross-multiplied form when the income derivative vanishes. |
| Proposition 11.4, pp. 269–270 | `IndirectProperties` | Checked: `proposition_11_4` assembles continuity and quasiconvexity on the full nonnegative-income domain, strict increase in income, weak and strict price effects, degree-zero homogeneity, equality with origin utility iff zero income, and convergence to the extended-real supremum of primitive utility as income tends to infinity. |
| Proposition 11.5, p. 270 | `IndirectRecovery` | Checked: `proposition_11_5` proves both directions of equality of all indirect utilities iff equality of all comprehensive convex upper contours. Only continuity is assumed; empty contours and zero income are included. |
| Corollary 11.6, p. 270 | `IndirectRecovery` | Checked: `corollary_11_6` applies the actual Chapter 10 `HullUtility` construction, proving continuity, monotonicity, quasiconcavity, identical indirect utility and conditional preservation of local nonsatiation. |
| Proposition 11.7, p. 271 | `IndirectRecovery` | Checked: `proposition_11_7` proves that a continuous, monotone, quasiconcave utility is the attained maximum of targets satisfying all positive-price indirect-utility inequalities. |
| Proposition 11.8, pp. 272–274 | `CandidateInverse`, `CandidateRecovery` | Checked: `proposition_11_8` derives the income inverse, constructs the literal contour sets and attained maximum (11.6), proves closed convex comprehensive contours, upper semicontinuity, monotonicity and quasiconcavity, and proves attainment and equality of the resulting indirect utility. Normalization and unboundedness are primitive hypotheses. |
| Continuity failure recalled from Chapter 10, p. 274 | — | Open: transport the literal contour-set counterexample to the indirect-utility construction. |
| Proposition 11.9, p. 274 | `CandidateRecovery` | Checked: `proposition_11_9_necessary` proves exact condition (11.7) from continuous primitive utility; `proposition_11_9` proves necessity and sufficiency for continuity of candidate recovery. The condition includes target zero and its strict final inequality. |
| Proposition 11.10, pp. 275–279 | `ImplicitFunction` | Partial foundation only: Proposition A7.1 is checked. Deriving differentiability of Marshallian demand from the nonsingular bordered Hessian and locally fixed active goods remains open. |
| Motivating logarithmic example, p. 275 | — | Open: the exact utility `log(x₁+1)+log(x₂+10)`, unit prices, the demand switch at income 9, and failure of differentiability at the switch. |
| Definition 11.11 and Hessian discussion, p. 280 | `ClassicalDemand.RelationsBasic`, `Slutsky` | Partial: the copied `NegSemidef` definition encodes the printed quadratic inequality, and the demand derivative is proved symmetric. The general Hessian concavity characterization and strict second-order discussion are not separately covered. |
| Proposition 11.12, pp. 280–281 | `Slutsky` | Checked: `proposition_11_12` proves negative semidefiniteness and symmetry at every positive-price, positive-income point with locally singleton CP/EMP correspondences and differentiable Marshallian demand. It derives the Hicksian derivative, so the printed differentiability assumptions imply the encoded hypotheses. No global convexity or global uniqueness is added. |
| Informal integrability theorem and recovery, pp. 281–283 | — | Open: construct the income-compensation differential equation, prove existence and path independence under a precisely stated set of technical conditions, recover preferences on the demand range, and extend utility beyond that range. The book states this theorem informally; negative semidefiniteness and symmetry prove only its necessity. |
| Section 11.6, pp. 283–284 | `Slutsky` | Partial: `compensated_substitutes_symmetric` and `compensated_complements_symmetric` show that either sign of a compensated cross effect is symmetric when the matrix is symmetric. Formal definitions using Hicksian demand and the comparisons with uncompensated effects remain open. |
| Corollary 11.13, p. 284 | `RevealedDemand` | Checked: `corollary_11_13` proves the Chapter 4 matrix GARP condition for every family of locally nonsatiated utility-maximizing observations, including every finite sample. |
| WARP, SARP and unique rationalization, pp. 284–285 | `RevealedDemand` | Checked: explicit demand-system revealed preference, WARP and finite-chain SARP; unique utility maximization implies SARP, and SARP implies WARP. |
| Satiation counterexample and homogeneity, p. 285 | `RevealedDemand`, `SatiationExample` | Checked: feasible SARP demand is degree-zero homogeneous, including zero income. The one-good globally satiated strictly convex preference represented by `-x` has unique zero demand, satisfies SARP and violates Walras’ law at every positive income. The printed enlargement of direct revealed preference forces budget exhaustion through exclusion of self-loops. |
| WARP and the Slutsky inequality, pp. 285–286 | `RevealedDemand` | Checked: demand-system WARP is bridged to the existing compensated law and negative-semidefinite Slutsky theorem under feasibility, Walras’ law and differentiability, without assuming utility rationalization; positivity of compensated income is derived for every new positive price, and the finite inequality is strict when demand changes. |
| Richter result quoted without proof, p. 286 | — | Open: rationalization from SARP, Walras' law and coverage of the entire consumption domain. |

## Problems

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Problem 11.1, p. 287 | — | Open: literal three-good logarithmic utility, prices `(1,2,3)`, demand across the income threshold, multiplier, indirect utility and its derivative. |
| Problem 11.2, p. 287 | — | Open: relative differentiability at zero income, a one-good nondifferentiable-utility example, and joint differentiability of expenditure in prices and utility. |
| Problem 11.3, p. 287 | `ImplicitFunction` | Partial foundation only: the implicit-function theorem is available, but its application to smooth indirect utility with positive income derivative remains open. |
| Problem 11.4, p. 287 | `CandidateRecovery` | Checked: both directions of Proposition 11.9, with exact strict and zero-inclusive condition (11.7). |
| Problem 11.5, p. 287 | `CandidateCorrespondence` | Checked: recovery has local nonsatiation, normalization, exact nonnegative unbounded range and the original indirect utility. In the reverse direction, a continuous monotone quasiconcave locally nonsatiated normalized unbounded utility generates a candidate satisfying (11.7), and recovery returns that original utility. |
| Problem 11.6, p. 288 | — | Open: an EMP calculus theorem and differentiability of Hicksian demand under primitive utility and appropriate nonsingularity assumptions. |
| Problem 11.7, p. 288 | `LiteralDemand` | Checked: `problem_11_7` proves exact singleton demand `(y/(p₁+2p₂),2y/(p₁+2p₂))` from `min(x₁,x₂/2)`. `problem117_alternative_demand` proves the same demand from that utility minus `abs(x₂−2x₁)`. Both utilities are continuous and locally nonsatiated, and they order the actual nonnegative bundles `(2,0)` and `(0,0)` differently. Thus the literal demand is rationalizable but does not identify all preferences. The proof also covers zero income. |

## Appendix 7 and prerequisites

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Proposition A7.1, p. 534 | `ImplicitFunction` | Checked: `proposition_A7_1` constructs open subsets of the original parameter and unknown domains, a continuously differentiable implicit function, the original base-point value, its defining equation and uniqueness throughout the smaller product neighborhood. Invertibility of the partial continuous linear map is the basis-independent nonsingularity condition. |
| Nonconvex envelope argument | `NonconvexEnvelope`, `LocalDemand` | Checked prerequisite: uniqueness of Hicksian demand gives differentiability of expenditure without convexity. The five general envelope proofs are attributed selected copies from MWG Production; the expenditure specialization is new. |
| Earlier demand, preferences, duality and calculus | 53 attributed local modules | Checked prerequisites, including Chapter 10 candidate recovery and Chapter 4 finite-chain GARP. See the [complete provenance table](../THIRD_PARTY_NOTICES.md) and [library map](../README.md). |

The chapter text was inventoried from printed pp. 258–288. The displayed statements
of numbered results 11.1–11.9, 11.12–11.13, Problems 11.4–11.5 and 11.7, and
Proposition A7.1 were checked against rendered book pages. Open rows record prospective source obligations rather than
claims that their complete formal statements have already been independently checked.
