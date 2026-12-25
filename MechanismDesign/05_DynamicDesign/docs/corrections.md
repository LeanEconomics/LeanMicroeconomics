# Corrections and departures: Dynamic mechanism design (Chapter 11)

Page and item numbers refer to Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory of
Mechanism Design* (Oxford University Press, 2015).

1. **Section 11.2.1, assumptions (p. 205).** The book assumes that `F` and `f` are continuously
   differentiable in `τ` with bounded derivatives. Most results need less: `SeqModel.IsSmooth`
   asks that `F` is differentiable in `τ` with a bounded nonpositive derivative. The conditional
   distributions are given for all real `τ`; only `τ` in the support matters.
2. **Proposition 11.1 (p. 207), proof.** The proof prints `σ₁(τ, θ, τ)`; it should be
   `σ₂(τ, θ, τ)`. The mechanism is formalised as a two-stage decision problem in which the buyer's
   actions lead to a winning probability and an expected payment.
3. **Proposition 11.2 (p. 209), proof.** The labels of the two directions are exchanged. The
   statement is correct (`proposition_11_2`).
4. **Proposition 11.3 (p. 210).** As in Lemma 2.2, the equation `∂u/∂θ = q` holds at interior
   points of differentiability; at the two ends it can fail
   (`Borgers.Screening.lemma_2_2_printed_false`).
5. **Equation (11.3) (p. 211).** Printed: `Û(τ'|τ) = ∫ q(τ', θ)[1 - F(θ|τ)] dθ`. The term
   `u(τ', θ̲)` is missing (`claim_11_2_equation_11_3`,
   `claim_11_2_equation_11_3_printed_false`). The later proofs use only differences in which it
   cancels, so no result is affected.
6. **Proposition 11.4(i) (pp. 212-213).** The proof shows differentiability almost everywhere, but
   the statement says "except in at most countably many points". The statement is true, by another
   argument that uses the continuity of `∂F/∂τ` in `τ` (`proposition_11_4_i_countable`); without
   this continuity `proposition_11_4_i_ae`. The formula holds at interior points; at the lowest ex
   ante type it can fail for the one-sided derivative
   (`proposition_11_4_i_printed_false_at_end`).
7. **Proof of Proposition 11.4 (pp. 212-213).** The proof appeals to the "boundedness of
   `F`"; what is needed is the boundedness of `∂F/∂τ`. The limits of the difference quotients in
   (11.6) and (11.7) have the wrong sign.
8. **Proposition 11.6 (p. 215).** The converse is false: an incentive compatible mechanism can have
   an allocation that is decreasing in `τ` for many `θ` (`claim_11_2_not_monotone`). The exact
   condition is `claim_11_2_ic_iff`.
9. **Continuity of `ψ` (p. 217).** The book says that its assumptions guarantee it. They do not:
   `g` and `f(·|τ)` need not be continuous (`claim_11_2_psi_continuous_printed_false`). With
   these two added hypotheses it is true (`claim_11_2_psi_continuous`). Proposition 11.8 needs only
   continuity in `θ`.
10. **Definition of the cut-off (p. 217).** The arguments of `ψ` are printed in the wrong order.
   The minimum is over `θ` with `ψ(τ, θ) ≥ 0`. If no `θ` satisfies this (impossible without an
   opportunity cost) the cut-off is not defined, hence the hypothesis `c ≤ θ̄`.
11. **Proposition 11.8, "only if" (pp. 217-218).** Printed: a mechanism is optimal if and only if
   (11.10)-(11.12) hold for all types. This is false for two reasons. An optimal rule can be
   changed at the cut-off type (`proposition_11_8_printed_false`) or on a set of ex ante types
   of probability zero. And under the weak monotonicity of Assumption 11.1 the types with
   `ψ = 0` can have positive probability; then there are optimal mechanisms that differ with
   positive probability (`proposition_11_8_ties_printed_false`). True:
   `proposition_11_8_iff`, and for `ψ` strictly increasing in `θ` `proposition_11_8_only_if`.
12. **Optimality results (pp. 216-218).** The allocation rule is assumed to be measurable in both
   types, which the book leaves implicit and which holds if it is increasing in both. The results
   are stated with an opportunity cost `c`, as needed in Problem (a)(iii); the book has `c = 0`.
13. **Problem (a) (p. 233).** The density `f(θ|τ) = 1 + τ(2θ - 1)` is zero at `τ = 1`, `θ = 0`, so
   the model does not satisfy the assumption `f > 0` of p. 205. `problemModel` has another value
   of the density at this point; neither `F` nor `ψ` changes.
14. **Problem (b) (p. 233).** The printed characterisation of incentive compatible deterministic
   mechanisms is false in both directions. "Only if": the type who is indifferent at the
   cut-off can be served for low `τ` and not for high `τ`, so `q` need not be increasing in `τ`
   at this `θ` (`problem_11_b_only_if_printed_false`); it is increasing for all `θ` but at most
   one for each pair of ex ante types (`problem_11_b_monotone`). "If": Proposition 11.4(ii)
   fixes only the expected transfer of each ex ante type, so the transfers can violate incentive
   compatibility with respect to `θ` (`problem_11_b_if_printed_false`). True, with strict
   stochastic dominance for interior `θ`: a decreasing cut-off and the transfers of
   Proposition 11.5 (`problem_11_b`).
15. **Section 11.2.2, the derivative of the quantile (pp. 220-221).** The book differentiates
   `F(F⁻¹(γ|τ)|τ) = γ` by the chain rule for every `γ`. This is proved for every `τ` and almost
   every `γ` (`claim_11_2_quantile_deriv`), which is what the integrals need. The envelope results
   of this section also use that `f(θ|τ)` is Lipschitz in `τ`, which follows from the bounded
   derivatives assumed on p. 205 (`SeqModel.IsPrinted.isLipDens`).
16. **Proposition 11.9 (pp. 221-222), proof.** The proof concludes that `U` is differentiable. This
   is false: `U` has a kink where `q̃(·, γ)` jumps (`proposition_11_9_proof_printed_false`). The two
   inequalities of the proof bound the right derivative from below and the left derivative from
   above, and do not make them equal. The integral formula of the proposition is correct, because
   `U` is Lipschitz (`proposition_11_9`). The formula for `U'(τ)` holds at every interior point of
   differentiability, so almost everywhere (`proposition_11_9_deriv`).
17. **Text before Proposition 11.9 (p. 221).** "The incentive compatibility constraints pin down the
   seller's utility": it should be the buyer's utility.
18. **Text after Proposition 11.10 (p. 223).** The book says without an example that the result may
   fail if Assumption 11.1 is violated. This is correct: `claim_11_2_extension_fails` gives a model
   that satisfies all other assumptions.
19. **Proposition 11.11 (pp. 226-227), "only if".** The book requires (i) for all `(τ, θ)`. An
   optimal mechanism can violate (i) on a set of probability zero
   (`proposition_11_11_printed_false`). The correct statement has "with probability one"
   (`SeqAuction.proposition_11_11`).
20. **Proposition 11.11 (pp. 226-227), "if".** If "increasing" in Assumption 11.2 is read weakly,
   ties `ψ_i = ψ_j > 0` can have a positive probability, and the printed rule, which keeps the good
   in case of a tie, is not optimal (`proposition_11_11_ties_printed_false`). The proposition holds
   if every `ψ_i(τ_i, ·)` is strictly increasing (`SeqAuction.proposition_11_11`); in the general
   case the optimal mechanisms are those of `SeqAuction.proposition_11_11_iff`.
21. **Proposition 11.11(ii) (p. 227).** In the formula for `T_i0(τ_i)` two upper limits lack a bar:
   the inner integral of the first double integral and the outer integral of the second one run up
   to the highest type `θ̄`, as in Proposition 11.5.
22. **The handicap auction (p. 227).** The special case in which `(∂F_i/∂τ_i)/f_i` does not depend on
   `θ_i` is empty under the assumptions of p. 224: with a support that does not depend on `τ_i` the
   derivative `∂F_i/∂τ_i` vanishes at both ends (`claim_11_2_handicap_printed_false`). The case
   occurs if the support moves with `τ_i`, for example `θ_i = a_i(τ_i) + ω_i` with an independent
   shock `ω_i`. The claims of the book are proved for these models
   (`HandicapBuyer.claim_11_2_handicap_virtual`, `claim_11_2_handicap_equilibrium`,
   `claim_11_2_handicap_optimal`).
23. **The handicap auction (p. 227), second round.** "Without reserve price" must mean that bids
   below zero do not win, so that the reserve price is zero. Otherwise the good would be sold to a
   buyer with a negative virtual valuation, against Proposition 11.11.
24. **Definition of a dynamic direct mechanism (pp. 228-229).** The definition has no number; the
    next one is Definition 11.5.
25. **Section 11.3 (p. 231), raising the price.** The book says that a purchase at `p*` "makes it
    profitable for the seller to raise the price a little bit". This is false: `p*` maximises
    `p (1 - F(p))`, so it also maximises `p (1 - F(p))/(1 - F(p*))` over the prices `p ≥ p*`
    (`claim_11_3_raise_printed_false`). The remark on lowering the price after a refusal is
    correct (`claim_11_3_lower_after_refusal`).
26. **Section 11.3 (pp. 230-231), "any mechanism that responds to the buyer's buying behavior is
    suboptimal".** This needs that the optimal price is unique and `δ > 0`
    (`claim_11_3_no_response`). With `δ = 0` the later periods do not matter, and with several
    optimal prices different prices can be used in different periods (`proposition_11_12_general`).
    Even with a unique optimal price only the present value of the payments is determined.
27. **Section 11.3 (p. 231), several buyers.** The optimal mechanism repeats the optimal static
    auction (`claim_11_3_many_repeat`). This is a second-price auction with a reserve price if the
    types are identically distributed with an increasing virtual valuation
    (`claim_11_3_many_second_price`), but not in general: with types uniform on `[0, 1]` and on
    `[0, 2]` no common reserve price is optimal (`claim_11_3_many_printed_false`).
28. **Section 11.4 (p. 232).** "Our exposition in Section 11.2 is a modified version of the argument
    in (Laffont and Tirole 1993)": it should be Section 11.3.
29. **Problem (c) (p. 233).** Printed: `F(θ|τ_H) = θ` and `F(θ|τ_L) = θ`. With these distributions
    parts (ii) and (iii) are false (`problem_11_c_printed_false`). All numbers of the problem are
    right for `F(θ|τ_L) = √θ`, which is used here.
30. **Problem (c)(ii) (p. 233).** The optimal allocation is unique only up to probability zero.
31. **Problem (d)(ii) (p. 234).** Printed: `q₁₁ = 1`. Every optimal mechanism has `q₁₁ = 0`
    (`problem_11_d_ii`, `problem_11_d_ii_printed_false`): selling to the lowest type raises the
    surplus by `(2 - 1/2)/4`, but the rent of type `τ = 3` by `1`, which has the weight `1/2`. The
    answer to part (iv) uses `q₁₁ = 0` as well.
