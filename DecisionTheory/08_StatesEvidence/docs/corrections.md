# Corrections and departures: Indifference, frequencies, evidence and states (Chapters 4, 5, 6 and 12)

Page and item numbers refer to Itzhak Gilboa, *Theory of Decision under Uncertainty* (lecture-notes draft of 22 July 2008).

1. **P. 23, "any desired probability".** Counting cells of a finite partition gives exactly the
   rational probabilities (`claim_4_any_rational_probability`, `claim_4_never_irrational`). These
   are dense, which is the sense of the book's "practically any"
   (`claim_4_practically_any_probability`).
2. **P. 26, the sets `A_p` and `A_q`.** They are printed as disjoint for all `p ≠ q`. As subsets of
   `[0, 1]` the sets `A_0` and `A_1` have the binary rationals of `(0, 1)` in common, because these
   have two expansions (`claim_4_1_2_disjoint_printed_false`, `claim_4_1_2_zero_inter_one`). Every
   other pair is disjoint (`claim_4_1_2_disjoint`), and so are all the corresponding sets of
   sequences (`claim_4_1_2_disjoint_sequences`). The conclusion `λ_p (A_q) = 0` holds for every
   pair.
3. **P. 29, the roulette wheel.** The bounded derivative is not needed for the limit, which holds
   for every integrable density (`claim_4_2_2_odd_holes_tendsto`). It gives a rate
   (`claim_4_2_2_bounded_derivative`).
4. **P. 29, the coin.** That the distribution of the number of rotations has its mass on large
   numbers is not sufficient by itself (`claim_4_2_2_large_numbers_not_enough`). What matters is the
   smoothness, measured by the sum of the differences between consecutive probabilities
   (`claim_4_2_2_rotations`).
5. **P. 40, the compiler inequality.** The bound `m + c` for the complexity in the second language,
   with `c` the length of a compiler, does not follow for arbitrary languages
   (`claim_5_2_3_compiler_printed_false`). The argument needs that a program and a compiler can be
   joined into one program at a cost that does not depend on the program. This is a field of
   `ProgrammingLanguage`, and the constant is the cost of joining
   (`claim_5_2_3_compiler`). A universal language has the property
   (`claim_5_2_3_universal_programming_language`), and the invariance theorem is proved for
   universal languages without a further hypothesis (`claim_5_2_3_universal_languages_agree`).
6. **P. 40, "sufficiently simpler".** This is made precise as a difference of more than twice the
   constant (`claim_5_2_3_sufficiently_simpler`).
7. **P. 43, footnote 19.** The languages compared are arbitrary maps from finite strings of bits to
   sequences in which green has a description. No equivalence with PASCAL is needed
   (`claim_5_2_4_grue_more_complex`).
8. **P. 51, footnote 22.** The `n - 1` variables are used together with a constant, as in a linear
   regression. The variables have independent values with laws without atoms; with atoms the
   probability of a perfect fit can be smaller than one. In Lean the numbers are `n + 1` and `n`
   (`claim_5_2_5_overfitting`).
9. **P. 59, the interval of probabilities.** The text says that the probability that God does *not*
   exist is in `(0, ε̄)`, while the argument is about small probabilities that he exists. The
   conclusion holds in both readings (`claim_6_2_set_of_priors`).
10. **P. 62, the unique joint measure.** Conditional distributions given `p` are determined only
    outside a set of prior probability zero, and uniqueness is stated in this sense
    (`claim_6_3_1_unique_joint`).
11. **P. 63, the unknown wheel.** The probability of red rises strictly after a run of reds if the
    prior is not concentrated in one point (`claim_6_3_2_strict_learning`). Otherwise it is
    constant.
12. **P. 66, the 68%.** This is a rounded number. The coverage probability is between .6824 and
    .6828 (`claim_6_3_4_confidence_level`).
13. **P. 164, the name of a causal state.** Outcomes are reduced, as in the text, to whether the
    million is found. A state `(g, m)` is a function on the acts, with `true` for Greedy and `false`
    for Modest.
14. **P. 168, strict confirmation.** The text says that the inequality is strict only if
    `P(C_i) < 1`. This is correct as a necessary condition. It is not sufficient: the rule must also
    have positive prior probability (`claim_12_2_3_confirmation`).
15. **P. 170, footnote 91.** The original numbers of Good are not in the text. The version with
    three objects is constructed here (`claim_12_2_5_not_vacuous`).
16. **P. 172, footnote 92.** The rules of the game are only sketched in the text. Here the moderator
    chooses the probabilities of opening a door after a right and after a wrong guess, and the
    contestant the probabilities of switching when a door is opened and when none is
    (`montyGame`).
17. **P. 174, the number `α`.** It is introduced as the probability that B is opened in case the
    prize is behind A, but it is the joint probability of the two events, as the range `[0, 1/3]`
    and the matrix show. The conditional probability is `3α` (`montyPrior`, `claim_12_3_marginals`).
18. **P. 174, "a higher probability of winning by switching".** Given the opened door this is strict
    only if the moderator uses both doors with positive probability. In general the conditional
    probability is at least 1/2 (`claim_12_3_switching`), with equality in the case `α = 1/3` of
    p. 175 (`claim_12_3_extreme_rule`).
