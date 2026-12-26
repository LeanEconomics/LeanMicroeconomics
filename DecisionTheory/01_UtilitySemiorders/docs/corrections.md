# Corrections and departures: Utility and semi-orders (Chapter 7)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **Theorem 1, uniqueness (p. 77).** "Unique up to increasing transformations" is read as: strictly
   increasing on the range of the utility (`theorem_1_unique`). An increasing function on the whole
   real line need not exist: `x / (x + 1)` and `x` represent the same order of the nonnegative
   numbers, and no increasing real function maps the first to the second
   (`theorem_1_unique_range_needed`).
2. **Proof of Theorem 1, p. 80.** The book chooses, for each rational number `q`, a sequence of
   alternatives whose utilities decrease to the infimum of the utilities above `q`, and one whose
   utilities increase to the supremum of those below `q`, and says that their union satisfies C3.
   A sequence may converge to an infimum that is attained without containing an alternative that
   attains it. Then the union can miss both end points of a gap in the range
   (`claim_7_2_sequences_printed_false`, with the utilities outside the open interval from zero to
   one). The argument is right once a least preferred alternative above `q` is added for every `q`
   for which there is one; the sequences from below are not needed
   (`claim_7_2_sequences_corrected`). The theorem itself is right (`theorem_1`).
3. **The dialogue on p. 90.** The analyst says that deciding and avoiding cycles of preference is
   enough for maximising a utility. This is true on a finite set when no two alternatives are
   equivalent (`claim_7_3_no_cycles`). With equivalences it is not: indifference may be
   intransitive although strict preference has no cycle (`claim_7_3_no_cycles_printed_false`).
4. **Comment 1 on Theorem 2 (pp. 97-98).** The book derives L4 from L2 and L3, and L3 from L2 and
   L4. L2 is not needed: L3 and L4 are equivalent for every irreflexive relation
   (`claim_7_4_L3_iff_L4`).
5. **Probability of detection (p. 95) and formula (13).** The text defines a discerned difference by
   a probability of at least `p`. In a model with continuous probabilities this gives a weak
   inequality between utilities; the strict inequality of (13) corresponds to a probability above
   `p`. Both are in `claim_7_4_fechner_family`.
6. **Uniqueness with many just noticeable differences (p. 100).** The text says that two utilities
   representing the family of semi-orders are identical when the just noticeable differences tend
   to zero. If the differences belong to the representation this is false: `u` with `δ` and `2 u`
   with `2 δ` represent the same family (`claim_7_4_family_printed_false`). The utility is then
   unique up to positive affine transformations, with the differences rescaled by the same factor
   (`claim_7_4_family_unique`). If both utilities use the same differences they differ by a
   constant, and they are identical when normalized at one alternative
   (`claim_7_4_family_identical`).
7. **Hypotheses added for the uniqueness results (pp. 99-101).** Full range of both utilities,
   assumed on p. 99, is also assumed for the difference between three and four on p. 100, which
   fails without it (`claim_7_4_three_four_needs_range`), and for the family of semi-orders. The
   just noticeable differences of the first utility in the family are taken to be positive, for
   probabilities between one half and one. The hypothesis that the utilities also represent `Q` is
   omitted, because it follows from full range (`claim_7_4_Q_of_full_range`).
8. **Counting just noticeable differences of money (p. 101).** Under a continuous strictly concave
   utility the difference of utility between 200 and 100 dollars is strictly smaller than that
   between 100 and 0. The number of whole steps is only shown to be no larger, since both numbers
   can be equal when the steps are coarse (`claim_7_4_fewer_jnds`).
9. **Theorem 2 and comment 3 (pp. 97-99).** The book refers to the literature for the proof. The
   proof here is direct and gives more: the utility represents `Q` as well, and no two utilities
   differ by exactly one (`theorem_2_indirect`). Not every L-representation represents `Q`
   (`claim_7_4_Q_not_automatic`).
10. **Formula (12), p. 79.** The separating set is given as the range of a sequence, which may
   repeat elements, so that finite and infinite sets are treated together. If the separating set
   is empty the utility is constant.
