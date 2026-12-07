# Chapter 10 source map

All numbered results, mathematical examples and Problems 10.1–10.9 have implementations.
The table identifies the precise source interpretation; the regularity table below separates
sufficient assumptions from explicit failures. Supporting copies retain their source citations.
The final fresh compilation and axiom audit record is in `verification/verification.json`.

| Source | Claim | Lean status |
| --- | --- | --- |
| 10.1, pp. 233–234 | Continuous globally insatiable utility, expenditure problem and target domain | `Basic.lean`, verified |
| 10.2(a–d), p. 235 | Price homogeneity, attainment, convexity, unique solution, binding utility | `Basic.lean`, verified |
| 10.3(a), pp. 236–237 | Fixed-target continuity, nonempty upper semicontinuous locally bounded demand | Full value and correspondence conclusions in `DemandContinuity.lean`, verified without local insatiability |
| 10.3(b), pp. 236–237 | Joint continuity under local insatiability | Value in `Basic.lean` and full correspondence in `DemandContinuity.lean`, verified |
| 10.3(c), pp. 236–237 | Strict quasiconcavity gives a continuous Hicksian demand function | `proposition_10_3c` and the global-to-local-insatiability proof in `DemandContinuity.lean`, verified |
| 10.4(a–e), pp. 238–239 | Homogeneity, zero and positive costs, monotonicity, concavity, unboundedness | `Basic.lean`, verified |
| 10.5, p. 239 | Supporting supergradient and differentiability imply unique minimizing bundle | Supporting inequality in `Basic.lean` and full gradient conclusion in `Shephard.lean`, verified |
| 10.6, pp. 239–240 | Unique minimizer implies differentiability, including nonconvex preferences | Full result `proposition_10_6` in `Shephard.lean`, verified using `CostSupport.lean` |
| 10.7–10.8, pp. 240–241 | Comprehensive convex hull and its finite-mixture formula | `ComprehensiveHull.lean`, verified |
| 10.9, pp. 241–242 | Comprehensive convex hull of a closed nonnegative set is closed | `ClosedHull.lean`, verified for arbitrary closed subsets of the nonnegative orthant, including unbounded and empty sets |
| 10.10, p. 242 | Comprehensive convex upper contours characterize monotone quasiconcave utility | `proposition_10_10` in `ComprehensiveHull.lean`, verified |
| 10.11–10.12, pp. 242–244 | Expenditure equivalence exactly characterizes comprehensive convex hulls | Both directions in `Recovery.lean` and `ClosedHull.lean`, verified; extended-real expenditure handles empty contours explicitly |
| 10.13, pp. 245–247 | Continuous monotone quasiconcave expenditure-equivalent utility, attainment and local insatiability | `HullUtility.lean` and `UtilityRecovery.lean`, verified: finite attained construction, exact contours, continuity, monotonicity, quasiconcavity, expenditure equivalence, uniqueness and preservation of local insatiability |
| 10.14, pp. 247–248 | Recover upper contours and utility from all strictly positive prices | `Recovery.lean` and `UtilityRecovery.lean`, verified for the constructed equivalent utility, including the attained maximum formula |
| 10.15, pp. 249–250 | Candidate expenditure generates nested closed convex comprehensive contour sets and attained costs | `CandidateExpenditure.lean`, all stated conclusions verified with the price-section assumptions explicit |
| 10.16, pp. 250–251 | Recovered utility is finite, upper semicontinuous, quasiconcave, monotone and locally insatiable | `CandidateUtility.lean` and `proposition_10_16` in `JacksonRecovery.lean`, all conclusions verified from primitive expenditure assumptions, including finite open upper utility bounds and boundary consumption bundles |
| Figure 10.2, pp. 251–252 | Continuous expenditure can recover discontinuous utility | Complete in `ParabolicContours`, `FigureExpenditure` and `FigureUtility`: explicit parabolas realize the marked levels and horizontal tangents; all candidate-expenditure assumptions, strict coordinate monotonicity, quasiconcavity, upper semicontinuity and the jump from 2 to 4 are proved. Every minimizing bundle avoids the exceptional point; all assignments there in [2,4] preserve expenditure and recovery restores 4. |
| 10.17 and (10.7), pp. 253–254 | Jackson's extra condition characterizes continuous recovered utility | `JacksonRecovery.lean`, verified in both directions: primitive utility generates candidate expenditure and Jackson's condition; candidate expenditure generates a unique normalized continuous regular utility with exactly the original target range and expenditure. Both inverse identities are proved |
| 10.18, pp. 254–255 | Both expenditure/indirect-utility identities and both demand identities | `ConsumerDuality.lean`, verified, including both lower endpoints |
| Problem 10.1, p. 255 | Full proof of 10.2 | `Basic.lean`, verified |
| Problem 10.2, p. 255 | Two failures of closedness without the required hull/domain hypotheses | Both explicit hyperbola counterexamples, closedness proofs and missing-limit witnesses in `ClosedHullCounterexamples.lean`, verified |
| Problem 10.3, p. 256 | Upper semicontinuous utility gives price continuity and joint lower semicontinuity | `problem_10_3` in `Semicontinuity.lean`, verified on the full normalized target domain; supporting results cover all feasible targets |
| Problem 10.4, p. 256 | Continuity and insatiability dependencies | Complete in `RegularityDependencies`, `RegularityExamples`, `Semicontinuity` and the existing basic results. The dependency table below records every part of 10.2–10.4 and explicit failures. |
| Problem 10.5, p. 256 | Jackson's monotonicity convention and local insatiability | `problem_10_5` in `MonotonicityConvention.lean`, verified from the Chapter 2 equivalence |
| Problem 10.6, p. 256 | Weakened duality under the three relaxed regularity combinations | Complete: `Semicontinuity` gives the weak value inequalities and the upper-semicontinuous locally-insatiable consumer pair; `ConsumerDuality` gives the continuity-only expenditure pair; `WeakenedDuality` proves both weak demand inclusions and explicit failures of each missing equality. |
| Problem 10.7, p. 256 | Normal and Hicks-normal goods, with correspondence quantifiers | `Normality.lean` proves normal implies Hicks-normal with continuity alone, and equivalence with local insatiability. Zero income and zero-bundle utility are included |
| Problem 10.8, pp. 256–257 | Modified problems, equivalence and failures without extra hypotheses | Continuity-only forward implication, constant-utility counterexample to the converse, and equivalence under local insatiability in `ConsumerDuality.lean`, verified |
| Problem 10.9, p. 257 | Modified expenditure function with a reference bundle | Complete in `ModifiedExpenditure`: attainment, homogeneity, concavity and monotonicity in prices; joint continuity; exact ordinal representation and invariance; reference-bundle monotonicity and quasiconcavity; zero, optimality equality, contour recovery and the unique-minimizer gradient. |

## Problem 10.4: sufficient regularity and failures

The normalized, globally unbounded setup of Problem 10.3 is retained. The more general
Lean statements explicitly require feasibility where a finite expenditure is used.
“None” below means no continuity or local-insatiability assumption; positivity of prices,
target/domain hypotheses, and the indicated convexity assumptions still apply.

| Source conclusion | Sufficient continuity/insatiability assumptions | Checked implementation |
| --- | --- | --- |
| 10.2(a): price scaling | None | `proposition_10_2a` |
| 10.2(b): nonempty solution set | Upper semicontinuity | `upperSemicontinuous_expenditure_attained` |
| 10.2(c): convex solutions | Quasiconcavity; no continuity | `proposition_10_2c_convex` |
| 10.2(c): at most one solution | Strict quasiconcavity and lower semicontinuity | `lowerSemicontinuous_strictlyQuasiconcave_unique` |
| 10.2(d): binding utility | Lower semicontinuity | `lowerSemicontinuous_binding` |
| 10.3(a): price continuity | None | `proposition_10_3a_value` |
| 10.3(a): nonempty, upper semicontinuous, locally bounded demand | Upper semicontinuity | `upperSemicontinuous_fixed_target_demand` |
| 10.3(b): joint lower semicontinuity of expenditure | Upper semicontinuity of utility | `Semicontinuity` |
| 10.3(b): joint upper semicontinuity of expenditure | Local insatiability | `Semicontinuity` |
| 10.3(b): joint value continuity and correspondence conclusions | Upper semicontinuity plus local insatiability | `upperSemicontinuous_joint_demand` and `upperSemicontinuous_locallyNonsatiated_expenditure_continuous` |
| 10.3(c): continuous unique demand | Strict quasiconcavity, global insatiability and continuity; local insatiability follows without using continuity | `proposition_10_3c`, `strictlyQuasiconcave_locallyNonsatiated` |
| 10.4(a): degree-one price homogeneity | None | `proposition_10_4a` |
| 10.4(b): zero cost at zero-bundle utility | None | `proposition_10_4b_zero` |
| 10.4(b): positive cost above zero-bundle utility | Upper semicontinuity | `upperSemicontinuous_expenditure_pos` |
| 10.4(c): nondecreasing in prices | None | `proposition_10_4c_prices` |
| 10.4(c): strictly increasing in targets | Lower semicontinuity and attainment at the higher target; upper semicontinuity supplies attainment | `lowerSemicontinuous_expenditure_strict` |
| 10.4(d): price concavity | None | `proposition_10_4d` |
| 10.4(e): expenditure unbounded | Upper semicontinuity and global insatiability | `upperSemicontinuous_expenditure_unbounded` |

`LowerJumpUtility` is normalized, lower semicontinuous and unbounded, but a positive
target has zero expenditure and no minimizer. `JumpUtility` is normalized, upper
semicontinuous, locally insatiable and unbounded, but binding utility and strict target
increase fail. `FlatUtility` is continuous, normalized and unbounded; without local
insatiability, expenditure is discontinuous at the lower target endpoint. These are
proved failures, not a claim that every sufficient assumption above is logically necessary
for every individual utility.

## Figure and narrative boundaries

Figure 10.2 supplies qualitative curve geometry, not an analytic formula. The explicit
parabolas realize those properties at the source's marked utility levels. The utility
jump, horizontal tangents, translated outer curves and cost-invariant exceptional point
are all formalized; the drawing is not treated as a numerical dataset. The surrounding
remarks motivate expenditure equivalence and duality and add no separate unproved
mathematical obligation to the numbered inventory.
