# Corrections and departures: Savage's theorem (Chapter 11)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **Section 11.5, p. 156, "The boundedness of `u` follows from P3".** False for the axioms. On
   every infinite set of states and every infinite set of outcomes there is a relation that
   satisfies P1-P6, hence P3, and is expected utility with an unbounded utility on the acts with
   finitely many values (`claim_11_5_bounded_printed_false`). Every utility that represents it on
   these acts is unbounded. P1-P7 together do imply that the utility is bounded
   (`claim_11_5_utility_bounded`), so Theorem 6 is right as printed. The argument of the text is
   right for a relation that ranks all acts by expected utility in `[0, ∞]`: this violates P3 if
   the utility is unbounded (`claim_11_5_extended_not_P3`). It is proved for utilities that are
   nonnegative, so that the extended expectation is defined for every act.
2. **Section 11.3.9, p. 150, Savage's example.** The text only cites it. The example here is our own
   construction (`claim_11_3_P7_needed`): `V(f) = ∑ u(x) μ(f = x)`, with a non-atomic `μ` that is
   concentrated on a countable set and gives probability zero to every value of some act. It
   exists on every infinite set of states with every infinite set of outcomes. Its utility is
   bounded, so without P7 there may be no representation even then.
3. **Theorems 5 and 6, pp. 155-156, "unique up to positive linear transformations".** The
   transformations are `v = a u + b` with `a > 0`: positive affine ones, as p. 147 also says. The
   uniqueness of `μ` is proved among all finitely additive probabilities, not only the non-atomic
   ones, and among all utilities, not only the bounded ones.
4. **Theorem 6, p. 156, the integral.** The integral of project 03 is defined for bounded functions
   and finitely additive probabilities on all subsets. In both directions of the theorem the
   utility is bounded, so nothing is lost.
5. **Section 11.7, pp. 160-161, the proof.** Savage's route through the theorem of von Neumann and
   Morgenstern is replaced by a direct one: each act with finitely many values is equivalent to a
   bet on two outcomes, whose probability is an affine function of the distribution. The steps
   named in the text, that acts with the same distribution are equivalent and that the relation on
   distributions satisfies the axioms of von Neumann and Morgenstern, are proved as consequences of
   the representation (`claim_11_7_same_distribution`, `claim_11_7_lottery_relation`).
6. **Section 11.3.7, p. 147, the theorem without P5.** With six axioms the probability has to be
   non-atomic only if the utility is not constant, since the trivial relation exists also on finite
   sets of states. The set of states has to be nonempty, or there is no probability
   (`claim_11_3_without_P5`).
7. **Section 11.3.7, p. 147, the probability of the trivial relation.** It is not unique if there
   are at least two states (`claim_11_3_trivial_not_unique`).
8. **Section 11.3.8, p. 149, unions of null events.** The text derives this from P2. With project
   03's definition, in which the common part off the event is arbitrary, P1 suffices.
9. **Section 11.3.8, pp. 149-150, the extension by coin tosses.** The extension of preferences to
   the product space is proved for relations with an expected utility representation whose
   probability may have atoms. The text gives no conditions, and calls the existence of an
   extension a non-trivial requirement.
10. **Footnote 81, p. 149.** Proved for tosses that are independent with a given bias for which Head
    and Tail both have positive probability. The result does not depend on the bias. For a coin
    that always shows the same side the conditioning event has probability zero, not one.
11. **Section 11.6, p. 157, quantiles.** The median rule is formalised for two outcomes with a given
    non-atomic probability. This is enough to show that a probabilistically sophisticated relation
    need not be expected utility (`claim_11_6_median`). Rostek's axiomatisation is not formalised.
12. **Section 13.2.1, p. 180, "the contradiction `A ≻_{x,y} B` and `B ≻_{z,w} A`".** By the
    definition on the same page the bet `x_A^y`, which pays the umbrella `y` in rain, ranks events
    by `≿_{y,x}`, and this needs `y ≻ x` for sure. The text leaves the preference between the two
    sure outcomes open. If `y ≻ x`, P4 is violated (`claim_13_2_P4_violation`). If `x ≻ y`, the same
    bets say that no rain is more likely, in agreement with the neutral prizes
    (`claim_13_2_matching_no_violation`).
13. **Section 13.2.1, pp. 179-180, the numbers.** The text gives none. `claim_13_2_swimsuit` uses
    probability 2/5 for rain, utility 4 for the umbrella in rain, 1 for the swimsuit without rain,
    0 for the mismatches, and 1 and 0 for the two amounts of money.
14. **Formula (22), p. 182.** Formalised as the finite sum that the text uses on pp. 182-183. The
    results on Mr. Jones, on the loss of uniqueness and on the casualties use the integral on an
    infinite set of states.
15. **Section 13.2.3, p. 183, "the only agreement that is guaranteed to hold ... zero probability
    events".** Not guaranteed if the utility may be constant in some state
    (`claim_13_2_zero_events_printed_false`). Added hypothesis: neither utility is constant in any
    state (`claim_13_2_zero_events`). For the rescaling by `λᵢ > 0` the agreement is immediate.
16. **Section 13.2.4, pp. 184-185, Mr. Jones "satisfies all of Savage's axioms".** The two states of
    the example cannot satisfy P6. The claim is proved on an infinite set of states with a
    non-atomic belief that gives probability one half to the death, for the amounts from 0 to 3000
    dollars (`claim_13_2_jones`); `jones_instance` gives such beliefs.
17. **Section 13.2.4, p. 185, the casualties.** The text argues informally. The formal version has a
    utility `t m - c` on the event and `m - c` off it, with `t > 0`, `t ≠ 1`, a non-atomic belief,
    and outcomes that differ only in `m` or only in `c`. It proves that P4 fails
    (`claim_13_2_casualties`). `casualties_instance` satisfies the hypotheses.
