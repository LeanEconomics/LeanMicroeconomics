# Corrections and departures: Dynamic random utility (Chapter 7)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Independence over time (p. 102).** The text says that `U_t` is independent over time iff the
   joint choice probabilities are the product of the marginals. For a given representation only
   "implies" is true: `claim_7_1_independent`, `claim_7_1_independence_converse_false`. A product
   that has a dynamic random utility representation has one with independent utilities:
   `claim_7_1_independent_iff`.
2. **Axiom 7.4 (p. 102), misprint.** The axiom is printed as a formula without a statement. It says
   that the sum `∑_{x₁ ∈ A₁} ρ₂(x₂, A₂ | x₁, A₁) ρ₁(x₁, A₁)` does not depend on `A₁`:
   `MarginalConsistency`.
3. **Supermodularity after each history (p. 102).** The text says that Axiom 7.6 implies
   Supermodularity conditional on each history, including the empty one. This is false, also
   together with Axiom 7.5: `claim_7_2_conditional_supermodularity_printed_false`, with two
   alternatives in period 1 and four in period 2. What the two axioms imply is Regularity after
   each history and in each period, if the other period has at least two alternatives:
   `claim_7_2_conditional_regularity`, `claim_7_2_marginal_regularity`.
4. **Proposition 7.7 (p. 102).** With one alternative in one period and three in the other, Axioms
   7.5 and 7.6 say nothing about the choices from the three alternatives, and the proposition is
   false: `proposition_7_7_printed_false`. It is true for all other sets with at most three
   alternatives: `proposition_7_7`. With Regularity after each choice as an additional condition it
   is true in all cases: `proposition_7_7_regular`.
5. **Results of Chambers, Masatlioglu and Turansick, and of Li (pp. 102-103).** The book cites them
   without proof. The proofs of `claim_7_2_three_or_three`, `claim_7_2_unique_marginal` and
   `claim_7_2_joint_arsp` and the example `claim_7_2_four_by_four` are our own.
6. **Axioms 7.10, 7.11, 7.12 and 7.19 (pp. 104, 110).** The axioms use conditional probabilities, so
   the conditioning events must have positive probability. For Axiom 7.10 this is
   `ρ₁(x₁, A₁) > 0` and `ρ₁(x₁, B₁) > 0`; for Axioms 7.11 and 7.12 it includes the choice of the
   mixture; for Axiom 7.19 it is `ρ₁(p₁, A₁) > 0`, and `p₁` must give positive probability to
   `(z₁, A₂)` and to `(z₁', A₂)`, not only to `z₁` and `z₁'`.
7. **Axiom 7.12 (p. 104).** The book does not say what mixing with a menu means. In
   `StrongLinearHistoryIndependence` the event is that one of the lotteries `λ p₁ + (1 - λ) b`,
   `b ∈ B₁`, is chosen from `λ A₁ + (1 - λ) B₁`. With this reading the axiom implies Axiom 7.4 if
   `ρ₁` satisfies Linearity, `claim_7_3_strong_implies_marginal`, but not in general,
   `claim_7_3_strong_not_marginal`.
8. **Dynamic random expected utility (p. 104).** `DREURep` has no ties, as Definition 7.3 requires.
   The book uses discrete distributions with tiebreakers; they are not formalised.
9. **State-dependent utility (p. 105), misprint.** On the left side of the formula the history is
   printed as `(x₁, A₂)`; it is `(x₁, A₁)`: `claim_7_4_conditional`.
10. **Example 7.1 (pp. 99-100).** The example is verbal. `example_7_1_persistent` has two types with
   independent choices given the type, and `example_7_1_habit` a first choice that is independent of
   the utilities of period 2.
11. **Example 7.16 (pp. 106-107).** The assumption `α > 0.5` is not needed: the optimal strategies
   are the same for `0 < α < 1`, `example_7_16_optimal`, and the inequality in (7.2) needs only
   `α > 1/3`, `example_7_16`.
12. **Example 7.20 (pp. 110-111).** Without the lottery the figure restricts the share of parents at
   school 1 who would choose home without the basic option to the interval from 10 to 70 percent,
   and no further: `example_7_20_limited`. The menus of decision trees are nonempty.
13. **Appendix A.7 (p. 173), misprints.** The result is printed as "Definition A.7.1"; it is a
   proposition. In the proof the event `E` is `N(x₂, A₂)`, not `N(x₂, A₁)`: `proposition_A_7_1`.
14. **Misprints.** P. 104: "linar" for "linear". P. 105, Theorems 7.13 and 7.14: "if and only it
   satisfies" for "if and only if it satisfies".
