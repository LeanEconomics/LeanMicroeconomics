# Corrections and departures: Case-based beliefs and similarity-weighted frequencies (Chapters 19 and 20)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **Example B, p. 245, kernel estimation.** The text says that the rankings by an estimated
   density satisfy the axioms. They satisfy A1, A2 and A3 for every kernel
   (`claim_19_2_kernel_axioms`), but Diversity can fail, for instance for the normal density as a
   kernel that ignores the data (`claim_19_2_kernel_axioms_printed_false`). Diversity holds if the
   kernel is continuous in the data point, also integrates to one over it, and has no row that is
   an affine combination of three others (`claim_19_2_kernel_diversity`), and so for every Gaussian
   kernel (`claim_19_2_gaussian_kernel`).
2. **Example D, pp. 246-247, maximum likelihood.** The text says on p. 247 that the four techniques
   satisfy the axioms. For the mean of a normal distribution with known variance Diversity fails,
   because the log-likelihood is a concave function of the mean
   (`claim_19_2_likelihood_axioms_printed_false`). It does hold for some models
   (`claim_19_2_likelihood_diverse`).
3. **Example D, p. 246, the logarithm of the density.** This needs positive densities, which is
   added as a hypothesis (`claim_19_2_maximum_likelihood`). If a density can be zero, the ranking by
   likelihood can violate the strict part of Combination and the Archimedean axiom, and then no
   matrix represents it (`claim_19_2_likelihood_zero_density`).
4. **Example C, p. 246, kernel classification.** With at least two classes, Diversity holds exactly
   when the similarity to the new point is not identically zero
   (`claim_19_2_classification_diversity`).
5. **p. 248, the physician's similarity function.** The axioms alone do not give a function of the
   patient that is summed over survivors and over deaths: a death may count twice as much as a
   survival (`claim_19_3_physician_needs_symmetry`). The conclusion holds if, in addition,
   exchanging the outcomes of all cases reverses the ranking and a single survival does not speak
   for death (`claim_19_3_physician`).
6. **p. 258, the empirical similarity.** The text calls the choice of the weights that minimise the
   sum of squared errors a well-defined question. With the text's own family of similarity functions
   a minimiser over all nonnegative weights need not exist: with two pairs of identical cases a
   larger weight is always better (`claim_20_4_minimizer_printed_false`). A minimiser exists over
   every nonempty compact set of weights if there are at least two cases
   (`claim_20_4_minimizer_compact`).
7. **Misprints.** p. 243: the uniqueness part of Theorem 10 refers to (3) and means (27). p. 244:
   the second indicator in the display of Example A is printed as `1{a=b}` and should be `1{x=b}`.
   p. 246: the display of Example C writes `s(z)` for the similarity `s(w, z)` to the new point.
   p. 255: Theorem 11 names the Combination axiom and means Concatenation.
8. **Diversity in Theorem 10, p. 243.** The axiom cannot be dropped: four alternatives and two types
   of observations can have rankings that satisfy A1, A2 and A3 and that no matrix represents
   (`claim_19_1_diversity_needed`).
9. **Empty database.** In (27) the empty database makes all alternatives equivalent. The estimate of
   Example B is not defined for an empty sample, so `claim_19_2_kernel_estimation` is stated for
   nonempty ones.
10. **Theorem 11, number of states.** The text assumes at least three states. This is implied by the
   condition that the beliefs are not collinear (`claim_20_3_three_states`) and is not a separate
   hypothesis. With two states Invariance and Concatenation do not give (∗)
   (`claim_20_3_two_states_fail`).
11. **p. 256, from (∗) to (28).** The text leaves the two further assumptions open. Here they are: a
   database with one case gives probability one to its outcome, and in a database of two cases with
   the same characteristics and different outcomes both outcomes have probability one half
   (`claim_20_3_similarity_frequencies`). The equivalence is stated for at least three outcomes.
12. **p. 252, indicator similarity.** If no case has the characteristics of the new one, both
   sides of `claim_20_2_indicator` have denominator zero, and the equation holds only by the
   convention that division by zero gives zero.
