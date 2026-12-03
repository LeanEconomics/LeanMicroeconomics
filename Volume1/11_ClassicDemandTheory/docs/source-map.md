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
| Proposition 11.1, pp. 262–269 | — | Open: derive continuous differentiability of indirect utility from continuously differentiable primitive utility and local uniqueness; prove the coordinate formulas using a consumed good. The current Roy theorem assumes the derivative and does not stand in for this proposition. |
| Corollary 11.2, p. 262 | — | Open: identify the budget multiplier with the income derivative under the primitive hypotheses of Proposition 11.1. |
| Corollary 11.3, pp. 262–263 | `LocalDemand` | Partial: the local Roy identity and its nondegenerate ratio are checked. Deriving its differentiability premise from Proposition 11.1 remains open. |
| Degenerate marginal utility and utility transforms, pp. 263–264 | — | Open: literal degeneracy examples, representation changes, and the zero-income discussion. `roys_identity_local` remains valid in cross-multiplied form when the income derivative vanishes. |
| Proposition 11.4, pp. 269–270 | `IndirectProperties` | Checked: `proposition_11_4` assembles continuity and quasiconvexity on the full nonnegative-income domain, strict increase in income, weak and strict price effects, degree-zero homogeneity, equality with origin utility iff zero income, and convergence to the extended-real supremum of primitive utility as income tends to infinity. |
| Proposition 11.5, p. 270 | `IndirectRecovery` | Checked: `proposition_11_5` proves both directions of equality of all indirect utilities iff equality of all comprehensive convex upper contours. Only continuity is assumed; empty contours and zero income are included. |
| Corollary 11.6, p. 270 | `IndirectRecovery` | Checked: `corollary_11_6` applies the actual Chapter 10 `HullUtility` construction, proving continuity, monotonicity, quasiconcavity, identical indirect utility and conditional preservation of local nonsatiation. |
| Proposition 11.7, p. 271 | `IndirectRecovery` | Checked: `proposition_11_7` proves that a continuous, monotone, quasiconcave utility is the attained maximum of targets satisfying all positive-price indirect-utility inequalities. |
| Proposition 11.8, pp. 272–274 | — | Open: construct utility from a candidate indirect utility, prove upper semicontinuity, monotonicity and quasiconcavity, and recover the original indirect utility. The normalization, range and unboundedness conditions must be explicit. |
| Continuity failure recalled from Chapter 10, p. 274 | — | Open: transport the literal contour-set counterexample to the indirect-utility construction. |
| Proposition 11.9, p. 274 | — | Open: the additional condition (11.7), including necessity and its sufficiency for continuity of reconstructed utility; also Problem 11.4. |
| Proposition 11.10, pp. 275–279 | `ImplicitFunction` | Partial foundation only: Proposition A7.1 is checked. Deriving differentiability of Marshallian demand from the nonsingular bordered Hessian and locally fixed active goods remains open. |
| Motivating logarithmic example, p. 275 | — | Open: the exact utility `log(x₁+1)+log(x₂+10)`, unit prices, the demand switch at income 9, and failure of differentiability at the switch. |
| Definition 11.11 and Hessian discussion, p. 280 | `ClassicalDemand.RelationsBasic`, `Slutsky` | Partial: the copied `NegSemidef` definition encodes the printed quadratic inequality, and the demand derivative is proved symmetric. The general Hessian concavity characterization and strict second-order discussion are not separately covered. |
| Proposition 11.12, pp. 280–281 | `Slutsky` | Checked: `proposition_11_12` proves negative semidefiniteness and symmetry at every positive-price, positive-income point with locally singleton CP/EMP correspondences and differentiable Marshallian demand. It derives the Hicksian derivative, so the printed differentiability assumptions imply the encoded hypotheses. No global convexity or global uniqueness is added. |
| Informal integrability theorem and recovery, pp. 281–283 | — | Open: construct the income-compensation differential equation, prove existence and path independence under a precisely stated set of technical conditions, recover preferences on the demand range, and extend utility beyond that range. The book states this theorem informally; negative semidefiniteness and symmetry prove only its necessity. |
| Section 11.6, pp. 283–284 | `Slutsky` | Partial: `compensated_substitutes_symmetric` and `compensated_complements_symmetric` show that either sign of a compensated cross effect is symmetric when the matrix is symmetric. Formal definitions using Hicksian demand and the comparisons with uncompensated effects remain open. |
| Corollary 11.13, p. 284 | — | Open: utility-maximizing demand must satisfy GARP in every finite selection of observations. This is a corollary, not a separately numbered Proposition 11.13. |
| WARP, SARP and unique rationalization, pp. 284–285 | — | Open: the chapter's demand-system versions of revealed preference and the necessity arguments. |
| Satiation counterexample and homogeneity, p. 285 | — | Open: a strictly convex globally satiated preference satisfies SARP while violating Walras' law; SARP forces degree-zero homogeneity. |
| WARP and the Slutsky inequality, pp. 285–286 | — | Open: derive compensated revealed-preference inequalities and negative semidefiniteness from WARP, Walras' law, homogeneity and differentiability alone. The utility-based proof of Proposition 11.12 uses different hypotheses. |
| Richter result quoted without proof, p. 286 | — | Open: rationalization from SARP, Walras' law and coverage of the entire consumption domain. |

## Problems

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Problem 11.1, p. 287 | — | Open: literal three-good logarithmic utility, prices `(1,2,3)`, demand across the income threshold, multiplier, indirect utility and its derivative. |
| Problem 11.2, p. 287 | — | Open: relative differentiability at zero income, a one-good nondifferentiable-utility example, and joint differentiability of expenditure in prices and utility. |
| Problem 11.3, p. 287 | `ImplicitFunction` | Partial foundation only: the implicit-function theorem is available, but its application to smooth indirect utility with positive income derivative remains open. |
| Problem 11.4, p. 287 | — | Open: prove Proposition 11.9 in full. |
| Problem 11.5, p. 287 | — | Open: repair the missing range and behavioral conditions in the claimed utility/indirect-utility correspondence and prove the missing implication. |
| Problem 11.6, p. 288 | — | Open: an EMP calculus theorem and differentiability of Hicksian demand under primitive utility and appropriate nonsingularity assumptions. |
| Problem 11.7, p. 288 | `LiteralDemand` | Checked: `problem_11_7` proves exact singleton demand `(y/(p₁+2p₂),2y/(p₁+2p₂))` from `min(x₁,x₂/2)`. `problem117_alternative_demand` proves the same demand from that utility minus `abs(x₂−2x₁)`. Both utilities are continuous and locally nonsatiated, and they order the actual nonnegative bundles `(2,0)` and `(0,0)` differently. Thus the literal demand is rationalizable but does not identify all preferences. The proof also covers zero income. |

## Appendix 7 and prerequisites

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Proposition A7.1, p. 534 | `ImplicitFunction` | Checked: `proposition_A7_1` constructs open subsets of the original parameter and unknown domains, a continuously differentiable implicit function, the original base-point value, its defining equation and uniqueness throughout the smaller product neighborhood. Invertibility of the partial continuous linear map is the basis-independent nonsingularity condition. |
| Nonconvex envelope argument | `NonconvexEnvelope`, `LocalDemand` | Checked prerequisite: uniqueness of Hicksian demand gives differentiability of expenditure without convexity. The five general envelope proofs are attributed selected copies from MWG Production; the expenditure specialization is new. |
| Earlier demand, preferences, duality and calculus | 45 attributed local modules | Checked prerequisites, including the Chapter 10 closed-hull and recovery construction. See the [complete provenance table](../THIRD_PARTY_NOTICES.md) and [library map](../README.md). |

The chapter text was inventoried from printed pp. 258–288. The displayed statements
of Propositions 11.4–11.7 and 11.12, Problem 11.7 and Proposition A7.1 were checked against
rendered book pages. Open rows record prospective source obligations rather than
claims that their complete formal statements have already been independently checked.
