# Corrections and departures: Fechnerian models and stochastic transitivity (Sections 3.2.2, 3.6 and 3.7)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **P. 37, "when `X` is finite, all Fechnerian models can be written this way"** (as i.i.d. ARU
   with a positive density). False. With three alternatives, `ρ(x, y) = ρ(y, z) = 0.51` and
   `ρ(x, z) = 0.9` is Fechnerian, all probabilities are strictly between zero and one, and there is
   no i.i.d. ARU representation with any density (`claim_3_6_finite_printed_false`). The reason: two
   independent copies of a random variable are within distance `d` of each other at least one fifth
   as often as within distance `2d` (`difference_concentration`). The claim is true for two
   alternatives and `0 < ρ(x, y) < 1` (`claim_3_6_two_options`).
2. **Theorem 3.23 (Scott), p. 39.** The statement does not say that `X` is finite; the text before
   Axiom 3.22 does. For infinite `X` it is false, also for countable `X`: on `ℤ × ℤ` with the
   lexicographic order let `ρ(x, y)` be a strictly increasing function of `x - y`
   (`theorem_3_23_printed_false`). It is proved here for finite `X` (`theorem_3_23`).
3. **Theorem 3.23, redundant axiom.** Acyclicity implies the Quadruple condition for every set `X`
   (`claim_3_6_acyclicity_quadruple`), so for finite `X` Acyclicity alone characterizes the
   Fechnerian model (`theorem_3_23_acyclicity`).
4. **P. 38, "this condition [Richness] implies that `X` is infinite".** Not if `ρ(x, y) = 1/2` for
   all pairs (`claim_3_6_richness_infinite_printed_false`). True if `ρ(x, y) ≠ 1/2` for some pair
   (`claim_3_6_richness_infinite`).
5. **Theorem 3.21, p. 38.** The uniqueness part holds for all Fechnerian representations; they need
   not be assumed continuous, and under Richness they always are (`theorem_3_21_unique`,
   `FechnerRep.continuousOn`). "Continuous representation" is read as continuity of `F` on its domain
   `D`; no topology on `X` is involved.
6. **Appendix A.3.3, pp. 169-170, departure.** The four cases of the continuity proof are not
   needed (`claim_A_3_3_interval`). The existence of `v` and its uniqueness, which the book takes
   from Debreu (1958), are proved by counting steps of equal size (`StandardSequences`,
   `claim_A_3_3_debreu`, `claim_A_3_3_debreu_unique`).
7. **Proposition 3.10, p. 32.** The range of `v₁` has to be an interval; nontriviality is not needed
   for the statement, only for the uniqueness of `α` and `β` (`proposition_3_10`,
   `proposition_3_10_scale`). "Positive density" is read as a positive density of the common
   distribution of the shocks; for finite `X` this is the notion of p. 16 for their joint
   distribution (`hasPositiveDensity_iff_law`).
8. **Appendix A.3.2, p. 168.** The "weaker results in the finite `X` case" hold for every set `X`
   (`claim_A_3_2_same_shocks`, `claim_A_3_2_same_utility`).
9. **Example 3.17, p. 37.** `F` is not defined at `±δ`; here `F(±δ) = 1/2` (`jndF`). That the models
   of Examples 3.17 and 3.18 are not Fechnerian for any other choice of `v` and `F` needs enough
   variation in `v`: three alternatives such that `x` cannot be told from `y` and `y` not from `z`,
   but `x` can be told from `z` (`example_3_17`), or three utility levels (`example_3_18`). Without
   it the models can be Fechnerian (`example_3_17_degenerate`, `example_3_18_two_levels`).
10. **Example 3.18, p. 37.** The error probability is `π` in the formula and `p` in the text; it is
   `p` here (`constantErrorF`).
11. **P. 37, S-shaped psychometric functions.** "An S-shaped `F` leads to an S-shaped psychometric
   function" is proved for linear `v` (`claim_3_6_s_shape`). For a general increasing `v` it is false
   (`RandomUtility.example_1_15_s_shape_printed_false`).
12. **P. 32, footnote 4.** The book cites an example of Feller of two symmetric distributions of the
   shocks with the same `F` and does not know one with full support. There is one, with everywhere
   positive densities (`claim_3_2_not_identified`). Feller's own example is not reproduced.
13. **Example A.2, pp. 168-169.** The argument of the book uses the uniqueness part of Theorem 3.21,
   which is about strictly increasing `F`. The distribution function of a difference of i.i.d.
   shocks can have flat pieces when their density vanishes somewhere. The example is proved for all
   densities; the additional step is `differenceRep_of_iid`.
14. **Example 3.25** (p. 39, intransitive dice). The book prints `ρ(x, y) = ρ(y, z) = ρ(z, x) = 2/3`.
   The probabilities are `5/9`: for instance die `x` with sides `2, 4, 9` beats die `y` with sides
   `1, 6, 8` in five of the nine equally likely cases. Weak stochastic transitivity still fails.
   Lean: `example_3_25`, `example_3_25_printed_false`.
15. **Section 3.7, extensions with Regularity** (p. 41). The book, citing Sprumont, says that every
   `ρ` that satisfies Triangle has an extension to all menus that satisfies Regularity. This is
   false as stated, already for six alternatives and positive probabilities. Take
   `a₁, a₂, a₃, b₁, b₂, b₃` with `ρ(aᵢ, bᵢ) = 1/2`, `ρ(aᵢ, bⱼ) = 1/20` for `i ≠ j`, and `1/2` for
   pairs with the same letter. Triangle holds. In the menu `{a₁, a₂, a₃, bᵢ}` Regularity allows at
   most `1/2` for `bᵢ` and at most `1/20` for each `aⱼ`, `j ≠ i`, so `aᵢ` gets at least `2/5`, and
   hence at least `2/5` in the menu `{a₁, a₂, a₃}`; but three such numbers have a sum above one.
   True for every `X`: there is an
   extension that satisfies Regularity on all menus with at most three elements. The statement was
   checked as the book prints it, not against the wording of the cited paper. Lean:
   `claim_3_7_regular_extension_printed_false`, `claim_3_7_regular_extension`.
16. **Proposition 3.30** (p. 40). The assumption of Positivity is not needed, and `X` is arbitrary.
   In Axioms 3.28 and 3.29 the alternatives may coincide, with `ρ(x, x) = 1/2`; the proof uses this
   with `w = y`. Lean: `proposition_3_30`.
17. **Moderate utility** (p. 40). The formula `ρ(x, y) = F((v(x) - v(y))/d(x, y))` has the form `0/0`
   for `x = y`. We require it for `x ≠ y`, and take the set of all ratios with `x ≠ y` as the
   "appropriate domain" of `F`. In Proposition 3.32 it can be had for all `x, y` with `0/0 = 0`
   (`proposition_3_32_sufficient`). With positive binary choice probabilities `F` can be continuous
   and strictly increasing on the whole real line (`proposition_3_32_positive`); with a binary
   probability equal to one it cannot (`claim_3_7_domain_needed`).
18. **Proposition 3.32** (p. 41). The book cites the result without a proof; the proof here is our
   own. Necessity of MST⁺ holds for every set `X` (`proposition_3_32_necessary`). Sufficiency fails
   for some infinite `X`, even under strong transitivity (`proposition_3_32_infinite_fails`).
