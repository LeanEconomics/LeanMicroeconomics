# Corrections and departures: Logit, mixed logit and nested logit (Chapter 3, first part)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **P. 30, footnote 2.** Printed: Luce's IIA and the choice axiom are equivalent with or without
   positivity. With Axiom 3.3 read as printed ("whenever the probabilities are positive") this is
   false: the deterministic rule that chooses `x` from `{x, y}` and `y` from `{x, y, z}` satisfies
   it and violates the choice axiom (`claim_3_1_footnote_2_printed_false`). With the products
   `ρ(x, A) ρ(y, B) = ρ(y, A) ρ(x, B)` instead of the ratios the two axioms are equivalent without
   positivity (`claim_3_1_axioms_equivalent`); under positivity the two forms of IIA agree
   (`luceIIA_iff_cross`).
2. **Proposition 3.6 and (3.2), p. 31.** Printed: `V(A) = lam log ∑ exp(v(x)/lam)`. TIEV shocks have
   expectation `γ` (Euler's constant), so the surplus is `lam log ∑ exp(v(x)/lam) + lam γ`
   (`proposition_3_6`, `proposition_3_6_printed_false`). The printed formula holds if the shocks are
   centred (`proposition_3_6_centred`).
3. **P. 31, consumer welfare.** "As we increase the number of goods, the consumer welfare grows
   without bound" needs utilities that do not fall too fast. It holds if `v` is bounded below
   (`claim_3_1_welfare_unbounded`) and fails for `v(n) = -n log 2`
   (`claim_3_1_welfare_printed_false`).
4. **Theorem 3.8, p. 31.** The book gives no richness condition (dagger). `IsRich` is our own:
   for every menu `A`, finite set `F` and `δ` in `(0, 1)` there is a menu disjoint from `F` and `A`
   against which `A` is chosen with probability `δ`. It is used only for "axiom implies Luce".
   Without any condition this direction is false (`theorem_3_8_richness_needed`).
5. **Definition 3.9, p. 31, departure.** "`ε(x)` and `ε(y)` are i.i.d. for every `x ≠ y`" is read as
   joint independence of all shocks (`IIDShocks`). Example 3.11 needs this for three alternatives.
6. **Interchangeability, p. 33.** The book assumes a positive density. Any density is enough
   (`claim_3_2_interchangeability`).
7. **Example 3.13, p. 33.** The shocks `±10`, `±1`, `0` are discrete, so they do not define an
   additive random utility in the sense of Definition 1.11, which asks for a density. They do give
   the stated probabilities (`example_3_13_printed`). Small smooth perturbations of them give an
   additive random utility model with the same probabilities (`example_3_13_independent`).
8. **P. 34, "`v` is not an RU representation of this `ρ`".** True in general (`claim_3_3_not_ru`)
   but not always: if `v` is `(1, 0)` or `(0, 1)` with equal probabilities, it is one
   (`claim_3_3_not_ru_printed_false`).
9. **P. 34, mixtures of deterministic rules.** The identity with random utility is proved for finite
   `X` and finite mixtures (`claim_3_3_sen`).
10. **P. 35, inclusive value.** The display omits `lam γ`, as (3.2) does. For nested logit this is
   harmless, because the same constant is added for all nests (`claim_3_4_constant`).
11. **P. 35, footnote 5.** "Nested logit is consistent with RU iff `lam₁ ≥ lam₂`". "If" is true for
   every `v` and `X`. "Only if" is true for the model with all utilities `v`, if some nest has two
   elements and there is another nest (`footnote_5`). For one `v` it is false: with `v = 0`, nests
   `{0, 1}` and `{2}`, `lam₁ = 1` and `lam₂ = 2` there is a random utility representation
   (`footnote_5_printed_false`).
12. **Appendix A.3.1, p. 167, signs.** The mixed partial derivatives of `H` are required to be
   positive for odd and negative for even order. With strict signs this excludes logit and nested
   logit with two nests, where some of them are zero (`claim_A_3_1_signs_printed_false`). The
   condition has to be "nonnegative for odd, nonpositive for even order"; it then holds for nested
   logit with `α₁ ≤ α₂` (`claim_A_3_1_signs`) and fails for `α₁ > α₂` (`claim_A_3_1_reversed`).
13. **Appendix A.3.1, p. 168, consumer surplus.** Printed: `V(X) = log H(e^v)`. True:
   `V(X) = (log H(e^v) + γ)/α` (`claim_A_3_1_surplus`, `claim_A_3_1_surplus_printed_false`). The
   factor `1/α` is needed for the choice formula of the same page: the gradient of `log H(e^v)` is
   `α ρ(x, X)` (`claim_A_3_1_printed_gradient`). The choice formula itself is correct
   (`claim_A_3_1_choice`).
14. **Appendix A.3.1, departure.** The surplus and the choice formula are proved for shocks that
   have the distribution function `exp(-H(e^{-ε}))`. That this is a distribution function with a
   density for every admissible `H` is not proved. For logit and nested logit the shocks are constructed
   (`claim_A_3_1_nested`), from positive stable distributions (`exists_stable`).
15. **Definition 3.35, p. 41, departure.** Probability vectors have finite support, so Proposition
   3.36 is proved for every set `X`; for finite `X` the entropy is the sum in the book
   (`entropy_eq_sum`).
