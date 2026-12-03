# Chapter 10 source map

The chapter is in progress. Entries marked pending identify obligations to complete
before reporting the chapter as fully formalized. The checkpoint passed a full build, fresh compilation and all 892 declaration axiom
checks on 2026-12-03. All 14 verifier regression tests passed. Supporting copies retain
their source citations and are listed separately in the module inventory.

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
| Figure 10.2, pp. 251–252 | Continuous expenditure can recover discontinuous utility | Pending |
| 10.17 and (10.7), pp. 253–254 | Jackson's extra condition characterizes continuous recovered utility | `JacksonRecovery.lean`, verified in both directions: primitive utility generates candidate expenditure and Jackson's condition; candidate expenditure generates a unique normalized continuous regular utility with exactly the original target range and expenditure. Both inverse identities are proved |
| 10.18, pp. 254–255 | Both expenditure/indirect-utility identities and both demand identities | `ConsumerDuality.lean`, verified, including both lower endpoints |
| Problem 10.1, p. 255 | Full proof of 10.2 | `Basic.lean`, verified |
| Problem 10.2, p. 255 | Two failures of closedness without the required hull/domain hypotheses | Both explicit hyperbola counterexamples, closedness proofs and missing-limit witnesses in `ClosedHullCounterexamples.lean`, verified |
| Problem 10.3, p. 256 | Upper semicontinuous utility gives price continuity and joint lower semicontinuity | `problem_10_3` in `Semicontinuity.lean`, verified on the full normalized target domain; supporting results cover all feasible targets |
| Problem 10.4, p. 256 | Exact continuity/insatiability dependencies | Partial: upper semicontinuity gives attainment and joint lower semicontinuity; local insatiability alone gives joint upper semicontinuity; together they give continuous expenditure. `DiscontinuousUtility.lean` proves binding utility and strict target increase can still fail. Remaining correspondence/strict-convexity dependencies are pending |
| Problem 10.5, p. 256 | Jackson's monotonicity convention and local insatiability | `problem_10_5` in `MonotonicityConvention.lean`, verified from the Chapter 2 equivalence |
| Problem 10.6, p. 256 | Weakened duality under the three relaxed regularity combinations | Continuous expenditure-to-consumer pair in `ConsumerDuality.lean`; upper semicontinuous utility gives both weak value inequalities, and adding local insatiability gives the full consumer-to-expenditure pair, in `Semicontinuity.lean`. The jump example disproves the reverse value identity even with local insatiability. Remaining demand-correspondence inclusions and failures are pending |
| Problem 10.7, p. 256 | Normal and Hicks-normal goods, with correspondence quantifiers | `Normality.lean` proves normal implies Hicks-normal with continuity alone, and equivalence with local insatiability. Zero income and zero-bundle utility are included |
| Problem 10.8, pp. 256–257 | Modified problems, equivalence and failures without extra hypotheses | Continuity-only forward implication, constant-utility counterexample to the converse, and equivalence under local insatiability in `ConsumerDuality.lean`, verified |
| Problem 10.9, p. 257 | Modified expenditure function with a reference bundle | Pending |
