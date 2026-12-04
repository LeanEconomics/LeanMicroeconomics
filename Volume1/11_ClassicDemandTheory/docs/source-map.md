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
| Figure 11.1 and compensation discussion, pp. 259–261 | `FiniteCompensation` | Checked: exact Slutsky compensated wealth and full demand correspondence; weak utility improvement and strict improvement exactly when the old bundle ceases to be optimal; weak Hicks-versus-Slutsky expenditure ordering with exact strictness criteria. `figure_11_1` proves the A–B indifference, strict C preference and strict budget separation for actual optimal bundles. A smooth locally nonsatiated witness realizes this configuration after a rise in the second price. The two compensated derivatives agree at the original point. The rendered figure contains no additional Giffen case; the former inventory incorrectly included one in this row. |
| Proposition 11.1, pp. 262–269 | `IndirectBudgetRepairs`, `IndirectEnvelope` | Checked: `proposition_11_1` derives joint differentiability from C¹ utility on the orthant, local nonsatiation and local unique demand; `proposition_11_1_partials` gives both coordinate formulas for every consumed good. `indirectUtility_differentiableAt_of_unique` starts with locally unique maximizers rather than a preselected demand function. Boundary optima require no ambient utility extension or demand derivative. |
| Corollary 11.2, p. 262 | `IndirectEnvelope` | Checked: `corollary_11_2` identifies every budget multiplier satisfying complementary slackness on consumed goods with the income derivative, deriving that derivative from primitive assumptions. |
| Corollary 11.3, pp. 262–263 | `IndirectEnvelope` | Checked: `corollary_11_3` derives the cross-multiplied Roy identity from primitive assumptions, and its quotient form when the income derivative is nonzero. |
| Zero marginal income value and zero-income discussion, pp. 263–264 | `IndirectEnvelope`, `ZeroIncomeEnvelope` | Checked: `corollary_11_3` gives the cross-multiplied Roy identity, so a zero income derivative forces all price derivatives to vanish. `problem_11_2_zeroIncome` covers the origin discussed on p. 264. Source review confirms these pages contain no additional literal utility-transform example; the former inventory entry overstated the source obligation. |
| Proposition 11.4, pp. 269–270 | `IndirectProperties` | Checked: `proposition_11_4` assembles continuity and quasiconvexity on the full nonnegative-income domain, strict increase in income, weak and strict price effects, degree-zero homogeneity, equality with origin utility iff zero income, and convergence to the extended-real supremum of primitive utility as income tends to infinity. |
| Proposition 11.5, p. 270 | `IndirectRecovery` | Checked: `proposition_11_5` proves both directions of equality of all indirect utilities iff equality of all comprehensive convex upper contours. Only continuity is assumed; empty contours and zero income are included. |
| Corollary 11.6, p. 270 | `IndirectRecovery` | Checked: `corollary_11_6` applies the actual Chapter 10 `HullUtility` construction, proving continuity, monotonicity, quasiconcavity, identical indirect utility and conditional preservation of local nonsatiation. |
| Proposition 11.7, p. 271 | `IndirectRecovery` | Checked: `proposition_11_7` proves that a continuous, monotone, quasiconcave utility is the attained maximum of targets satisfying all positive-price indirect-utility inequalities. |
| Proposition 11.8, pp. 272–274 | `CandidateInverse`, `CandidateRecovery` | Checked: `proposition_11_8` derives the income inverse, constructs the literal contour sets and attained maximum (11.6), proves closed convex comprehensive contours, upper semicontinuity, monotonicity and quasiconcavity, and proves attainment and equality of the resulting indirect utility. Normalization and unboundedness are primitive hypotheses. |
| Continuity failure recalled from Chapter 10, p. 274 | `ExpenditureInverse`, `FigureIndirect`, `Expenditure/FigureUtility` | Checked: exact original Figure 10.2 construction, all candidate indirect-utility hypotheses, joint continuity including zero income, equality of both recovery constructions, failure of lower semicontinuity at (1,0), exclusion from all positive-price consumer optima, and invariance of indirect utility when its point value is reassigned in [2,4]. |
| Proposition 11.9, p. 274 | `CandidateRecovery` | Checked: `proposition_11_9_necessary` proves exact condition (11.7) from continuous primitive utility; `proposition_11_9` proves necessity and sufficiency for continuity of candidate recovery. The condition includes target zero and its strict final inequality. |
| Proposition 11.10, pp. 275–279 | `SmoothDemand`, `ImplicitFunction` | Checked: `proposition_11_10` proves C¹ actual demand on an open neighborhood from C² utility on the orthant, local nonsatiation, local unique optima, locally fixed active goods and the printed bordered-Hessian nonsingularity. The active-face embedding preserves budgets and actual optimality; marginal derivatives agree with the original within-orthant derivatives. Berge supplies demand continuity, Kuhn–Tucker supplies the multiplier, and its continuous ratio plus implicit-branch uniqueness identifies actual demand. The row/column scaling and bordered columns are proved. No ambient utility extension or demand derivative is assumed. |
| Motivating logarithmic example, p. 275 | `LiteralLogDemand` | Checked: the literal utility is Cⁿ for every n and strictly concave on the orthant. The complete singleton demand has the printed unit-price income branches, including zero and income 9. Holding income 9 and first price 1 gives the exact demand for every positive second price. Absolute-value identities prove non-differentiability at income 9 and second price 1. Global supporting inequalities compare every feasible bundle, including boundary bundles. |
| Definition 11.11 and Hessian discussion, p. 280 | `HessianConcavity` | Checked: `utilityHessian` is the actual second-derivative matrix; primitive C² utility on an open domain gives symmetry. On an open convex domain, concavity is equivalent to negative semidefiniteness everywhere, and negative definiteness implies strict concavity. The existing attributed `neg_pow_four_strictConcave` shows the strict condition is not necessary. `open_domain_needs_convexity` explains why the domain condition must be stated. Seven supporting calculus proofs and the matrix definition are attributed selected excerpts; the C² wrappers and domain witness are new. |
| Proposition 11.12, pp. 280–281 | `Slutsky` | Checked: `proposition_11_12` proves negative semidefiniteness and symmetry at every positive-price, positive-income point with locally singleton CP/EMP correspondences and differentiable Marshallian demand. It derives the Hicksian derivative, so the printed differentiability assumptions imply the encoded hypotheses. No global convexity or global uniqueness is added. |
| Informal integrability theorem and recovery, pp. 281–283 | — | Open: construct the income-compensation differential equation, prove existence and path independence under a precisely stated set of technical conditions, recover preferences on the demand range, and extend utility beyond that range. The book states this theorem informally; negative semidefiniteness and symmetry prove only its necessity. |
| Section 11.6, pp. 283–284 | `CrossPriceEffects`, `AsymmetricCrossEffects` | Checked: definitions use actual Hicksian and Marshallian derivatives. Local Hicksian uniqueness yields equality of cross-derivative magnitudes and symmetric substitution/complementarity signs. The Slutsky equation gives the exact difference in uncompensated cross effects and the income-effect threshold for each gross sign. A smooth locally nonsatiated exponential utility has unique globally optimal demand throughout a full positive price-income neighborhood, with opposite uncompensated cross-price signs. This witness is constructed for the discussion, not presented as a formula printed in the book. |
| Corollary 11.13, p. 284 | `RevealedDemand` | Checked: `corollary_11_13` proves the Chapter 4 matrix GARP condition for every family of locally nonsatiated utility-maximizing observations, including every finite sample. |
| WARP, SARP and unique rationalization, pp. 284–285 | `RevealedDemand` | Checked: explicit demand-system revealed preference, WARP and finite-chain SARP; unique utility maximization implies SARP, and SARP implies WARP. |
| Satiation counterexample and homogeneity, p. 285 | `RevealedDemand`, `SatiationExample` | Checked: feasible SARP demand is degree-zero homogeneous, including zero income. The one-good globally satiated strictly convex preference represented by `-x` has unique zero demand, satisfies SARP and violates Walras’ law at every positive income. The printed enlargement of direct revealed preference forces budget exhaustion through exclusion of self-loops. |
| WARP and the Slutsky inequality, pp. 285–286 | `RevealedDemand` | Checked: demand-system WARP is bridged to the existing compensated law and negative-semidefinite Slutsky theorem under feasibility, Walras’ law and differentiability, without assuming utility rationalization; positivity of compensated income is derived for every new positive price, and the finite inequality is strict when demand changes. |
| Richter result quoted without proof, p. 286 | — | Open: rationalization from SARP, Walras' law and coverage of the entire consumption domain. |

## Problems

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Problem 11.1, p. 287 | `ThreeGoodLogIncome` | Checked: literal utility and prices `(1,2,3)`; exact complete singleton demand for every positive income; third-good entry at income 120; actual utility derivative and budget multiplier/complementarity conditions; attained indirect utility and direct verification of its income derivative equaling the multiplier, including the threshold by matching one-sided derivatives. The ordinary-log domain requires positive first and second quantities and permits zero third quantity; zero income has an empty menu. |
| Problem 11.2, p. 287 | `ZeroIncomeEnvelope`, `ContinuousEnvelope`, `NonsmoothUtility` | Checked: primitive C¹ utility yields a joint derivative within positive prices and nonnegative income at zero wealth, without uniqueness or local nonsatiation. Its income coefficient is the maximum of zero and marginal utility/price ratios; price components vanish. The constructed one-good continuous strictly increasing utility has unique actual demand at every positive price and nonnegative income, but actual indirect utility has both price and income kinks at unit price and income. C¹ primitive utility, local nonsatiation, locally unique demand and nonzero marginal utility on a consumed good yield jointly C¹ actual expenditure through the derived continuous envelope derivative and implicit income inverse. |
| Problem 11.3, p. 287 | `SmoothExpenditure` | Checked: `problem_11_3` proves C¹ expenditure in prices from C¹ actual indirect utility with positive income derivative. The explicit scalar Jacobian inverse supplies the implicit income branch; positivity and exact duality identify it with actual expenditure. `problem_11_3_joint` proves the stronger joint price-target conclusion under a nonzero income derivative. Expenditure continuity is derived, not assumed. |
| Problem 11.4, p. 287 | `CandidateRecovery` | Checked: both directions of Proposition 11.9, with exact strict and zero-inclusive condition (11.7). |
| Problem 11.5, p. 287 | `CandidateCorrespondence` | Checked: recovery has local nonsatiation, normalization, exact nonnegative unbounded range and the original indirect utility. In the reverse direction, a continuous monotone quasiconcave locally nonsatiated normalized unbounded utility generates a candidate satisfying (11.7), and recovery returns that original utility. |
| Problem 11.6, p. 288 | `SmoothHicksian` | Checked, with explicit interior scope: necessary EMP conditions use a nonzero marginal utility on a consumed good; supporting gradients give sufficiency, specialized to concave utility. `problem_11_6` derives local unique, jointly C¹ Hicksian demand from C² utility on the orthant, local insatiability, locally unique Marshallian optima, an interior current optimum and the nonsingular bordered Hessian. It derives smooth Marshallian demand, smooth indirect utility and positive marginal income value before applying the implicit income inverse and exact duality. It makes no claim across active-set changes. |
| Problem 11.7, p. 288 | `LiteralDemand` | Checked: `problem_11_7` proves exact singleton demand `(y/(p₁+2p₂),2y/(p₁+2p₂))` from `min(x₁,x₂/2)`. `problem117_alternative_demand` proves the same demand from that utility minus `abs(x₂−2x₁)`. Both utilities are continuous and locally nonsatiated, and they order the actual nonnegative bundles `(2,0)` and `(0,0)` differently. Thus the literal demand is rationalizable but does not identify all preferences. The proof also covers zero income. |

## Appendix 7 and prerequisites

| Source | Lean module | Status and checked result |
| --- | --- | --- |
| Proposition A7.1, p. 534 | `ImplicitFunction` | Checked: `proposition_A7_1` constructs open subsets of the original parameter and unknown domains, a continuously differentiable implicit function, the original base-point value, its defining equation and uniqueness throughout the smaller product neighborhood. Invertibility of the partial continuous linear map is the basis-independent nonsingularity condition. |
| Nonconvex envelope argument | `NonconvexEnvelope`, `LocalDemand` | Checked prerequisite: uniqueness of Hicksian demand gives differentiability of expenditure without convexity. The five general envelope proofs are attributed selected copies from MWG Production; the expenditure specialization is new. |
| Earlier demand, preferences, duality and calculus | 56 attributed local modules | Checked prerequisites, including Chapter 10 candidate recovery and Chapter 4 finite-chain GARP. See the [complete provenance table](../THIRD_PARTY_NOTICES.md) and [library map](../README.md). |

The chapter text was inventoried from printed pp. 258–288. The displayed statements
of numbered results 11.1–11.13, Problems 11.1–11.7, and
Proposition A7.1 were checked against rendered book pages. Open rows record prospective source obligations rather than
claims that their complete formal statements have already been independently checked.

The literal logarithmic examples were checked against rendered pp. 275 and 287,
including the second-price variation and the exact ordinary-log consumption domain.

Figure 11.1 was reviewed on rendered p. 260; the compensation statements and
first-order comparison were checked on pp. 259–261.

## The literal continuity counterexample

The Chapter 10 `ParabolicContours`, `FigureExpenditure` and `FigureUtility`
modules are whole-file copies with recorded source commits and copy checks.
`ExpenditureInverse` works for every existing candidate expenditure system on
[0,infinity): inverse attainment, joint continuity including zero income, all
candidate indirect-utility properties, exact all-price contours and equality of
the two recovered utilities are proved. No continuity of recovered primitive
utility is assumed.

For the original Figure 10.2, recovery assigns four to (1,0), while horizontal
approaches from the left tend to two. The point fails lower semicontinuity and
is never a consumer optimum at any positive price. Each nonnegative-income
budget has a maximizing bundle avoiding it. Assigning any value in [2,4] at the
point leaves both expenditure (the copied result) and indirect utility unchanged.
The literal Chapter 11 construction therefore retains the original discontinuity.
