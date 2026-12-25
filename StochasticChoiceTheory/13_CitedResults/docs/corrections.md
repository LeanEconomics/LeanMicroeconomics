# Corrections and departures: Random beliefs and learning (Section 5.3), and open cited results

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Definition 5.15, p. 76.** The book says that the definition is not well defined if there are
   ties. Read literally, it cannot be satisfied at all if there are at least three prizes: two
   different lotteries with the same expected utility would both be chosen with probability one
   (`definition_5_15_printed_false`). With two prizes it can be satisfied
   (`definition_5_15_instance`).
2. **Convention on ties, p. 76.** The book refers to Lu (2016) for the treatment of ties. The
   convention used here is **ours**, not the one of Lu. In `AARep` the probability of `f` lies
   between the probability that `f` is the unique best act and the probability that it is a best
   act, and the utility is not constant. In `AATieRep` ties are broken by an independent stochastic
   choice function (`IsTieBreaker`) that satisfies the axioms and never chooses the worse of two
   constant acts. The second representation implies the first (`AATieRep.aaRep`).
3. **Theorem 5.18, p. 76, as printed.** The equivalence is true for finite sets of states and
   prizes with Definition 5.15 as printed (`theorem_5_18_printed`). With at least three prizes both
   sides are false: Axiom 4.16 together with the other axioms excludes ties, so the listed axioms
   are inconsistent (`theorem_5_18_printed_empty`). The uniqueness needs at least two prizes
   (`theorem_5_18_printed_unique`).
4. **Theorem 5.18, p. 76, with our convention.** Mixture Continuity (Axiom 4.18) replaces
   Continuity (Axiom 4.16), and there are finitely many, at least two, prizes. The axioms imply a
   representation modulo ties, with a countably additive distribution over posteriors
   (`theorem_5_18_sufficiency`). They are shown to be necessary for representations with a
   tie-breaker (`theorem_5_18_necessity`), not for every representation modulo ties: how ties are
   broken is not restricted there. Uniqueness holds for all representations modulo ties and for any
   set of prizes (`theorem_5_18_unique`). The proofs are ours, not those of Lu (2016).
5. **Theorem 5.14, p. 75.** The set of states is not empty. "Nontrivial" means that some act is not
   weakly preferred to some other act.
6. **Random linear utility, p. 76.** The probability over state-dependent utilities is finitely
   additive, as in Theorem 4.19 (i), and the set of prizes is finite (`claim_5_3_random_linear`).
   A countably additive version holds modulo ties (`exists_normalized_measure`).
7. **Condition 5.20, p. 77.** Supports are finite, as the book assumes for simplicity, so a belief
   is in the support if it has positive probability. Bayes Consistency for every experiment needs a
   prior with full support (`condition_5_20_necessary`).
8. **Proposition 5.21, p. 77.** "Modulo ties" has the meaning of `AARep`: `ρ^s(f, A)` lies between
   the probabilities of the messages for which `f` is the unique best act and for which it is a best
   act. The set of prizes is finite, with at least two elements.
9. **"More random", p. 79.** With the definition of second-order stochastic dominance on p. 50 the
   order of the test functions has to be reversed: `ρ` is more random than `ρ'` if the test
   functions of `ρ'` second-order stochastically dominate the test functions of `ρ`. As printed,
   the order says that `μ'` is more informative than `μ` (`theorem_5_23_printed_reversed`), and the
   equivalence in Theorem 5.23 is false: compare full information with no information
   (`theorem_5_23_printed_false`). The corrected statement is `theorem_5_23`.
10. **Theorem 5.23, p. 79.** The hypothesis that `μ` and `μ'` have the same mean is not needed: it
    follows from either side of the equivalence (`theorem_5_23_mean`). We assume that there are a
    best and a worst prize, which the definition of the test functions needs. "More informative" is
    defined with integrals of convex continuous functions, because `μ` and `μ'` may have infinite
    support; for finite support this is Definition A.6.2 (`moreInformative_iff_isDilation`).
11. **Test functions, p. 79.** The test function is a distribution function only modulo ties, as the
    book says: it lies between `μ{h > 1 - α}` and `μ{h ≥ 1 - α}`, where `h` is the value of the
    menu (`AARep.testFunction_bounds`).
12. **Example 5.24, p. 79.** The formula for the approval probability holds up to the tie
    `q(0) = 1 - α` (`example_5_24`).
