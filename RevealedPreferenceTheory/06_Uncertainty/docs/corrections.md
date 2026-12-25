# Corrections and departures: Choice under uncertainty (Chapter 8)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **SARSEU and Theorem 8.6 (pp. 122-123).** The axiom is printed for all sequences of pairs. It
   must be restricted to doubly balanced sequences, which the book defines just before and does not
   use. As printed the theorem is false: the single observation `x = (2, 1)`, `p = (2, 1)` is SEU
   rationalizable, with probabilities `(2/3, 1/3)`, and violates the printed axiom. It also violates
   the axiom for balanced sequences (`theorem_8_6_printed_false`). Corrected: `theorem_8_6`.
2. **Theorem 8.6 (p. 123), proof.** The book gives none and mentions an approximation argument. The
   proof here has no approximation: a system with a rational matrix and real constants has integer
   certificates of infeasibility (`integer_real_affine`), and these are doubly balanced sequences.
   `Ω` is assumed nonempty, since otherwise there is no probability measure.
3. **Theorem 8.6 (II) (p. 123).** The words "for all `k` there exist `λ^k > 0` and `π`" are read
   with one measure `π` for all observations. In (I) states of probability zero are allowed; the
   theorem shows that the measure can be chosen with full support (`claim_8_5_exists_known`).
4. **Proof of Theorem 8.3 (p. 119), the multipliers.** Setting `λ^l = 1` for every observation that
   reaches the largest quantity `y_n` does not solve the system (8.1)-(8.2). With probabilities
   `(1/2, 1/2)`, the observations `x = (5, 5)`, `p = (5, 5)` and `x = (5, 3)`, `p = (1/2, 1)` are a
   counterexample (`claim_8_1_multipliers_printed_false`). The construction is correct when `λ^l`
   is, for every `l`, the largest product of the bounds `η` over all sequences that end at `l`, from
   any starting point, with the empty product included (`claim_8_1_multipliers`). The
   theorem is true.
5. **Proof of Theorem 8.3 (p. 120), zero consumption.** The proof uses an element of the
   superdifferential of `u` at zero, which can be empty, for instance for `u = √`
   (`claim_8_1_no_supergradient_at_zero`). The multipliers are taken here from the left derivatives
   at the positive quantities, and a zero bundle gets a large multiplier (`first_multipliers`).
6. **Proof of Theorem 8.3 (p. 121), misprint.** `p^k_ω / π_ω = v^k_ω ∈ ∂u(v^k_ω)` should read
   `λ^k p^k_ω / π_ω = v^k_ω ∈ ∂u(x^k_ω)`.
7. **Proof of Theorem 8.2 (p. 116), misprint.** The sum `∑ (p_i - q_i) = 0` lacks the weights `λ_i`.
8. **Subjective expected utility as an additively separable model (p. 122).** Section 4.2.2 defines
   additive separability with the same function `u` for all components. Then the claim is false:
   risk neutrality with probabilities `(2/3, 1/3)` is a counterexample
   (`claim_8_2_additive_printed_false`). It holds for functions that depend on the state, and for
   equal probabilities (`claim_8_2_seu_additive`).
9. **Probabilistic sophistication (p. 121).** The definition quantifies over `x, y ∈ ℝ^Ω`, but the
   preference is defined on `ℝ₊^Ω`; nonnegative bundles are meant. Strict dominance is not defined
   in the book; it is taken as dominance without dominance in the other direction.
10. **Theorem 8.3, standing assumption.** The probability measure has full support, as the book
    supposes on p. 116.
11. **Allais' paradox (p. 127).** The book does not list the lotteries. The usual ones are used.
12. **Theorem 8.7, p. 124.** The book does not say that there is a state. Without states the
   hypotheses can hold, but there is no probability measure, hence no subjective expected utility
   preference (`theorem_8_7_no_states`). `theorem_8_7` assumes a nonempty state space. Finiteness of
   `F` is not needed (`theorem_8_7_infinite`), and the set of payoffs is arbitrary.
13. **Theorem 8.7, proof, p. 124.** The existence of a state that is not null needs an act in `F`
   other than `f*`. If `F = {f*}` all states may be null, and the theorem is trivial.
14. **Theorem 8.7, proof, pp. 124-125.** The induction hypothesis must provide a prior of full
   support. If the prior on the states outside `Ω*` vanishes in the state where an act of `G*` is
   worse than `X*`, no `ε` and `δ` work (`claim_8_3_zero_prior_printed_false`). For the same reason
   the prior in the last step cannot be "arbitrary" (`claim_8_3_arbitrary_prior_printed_false`). The
   act `g*` itself has to be excluded in "there is no `g ∈ G \ G*`". The statement with full support
   is `claim_8_3_induction_hypothesis`. The proof here is a direct construction: the utility is an
   exponential transform of a rank of payoffs, with prior weights inverse to it along `f*`.
15. **Proposition 8.8, proof, p. 125.** The book extends to a preference on `F` only and calls it
   monotonic, but monotonicity and null states are defined on the set of all acts. The preference
   here is on all acts and monotonic there (`exists_monotone_extension`, `proposition_8_8`). `F`
   need not be finite (`proposition_8_8_infinite`).
16. **Maxmin expected utility, p. 126.** Inside the `arg min` the prior should be the variable of
   minimisation, not `π_f`. For an arbitrary set of priors the `arg min` can be empty
   (`claim_8_4_maxmin_needs_closed`); it is not for a nonempty compact set
   (`claim_8_4_maxmin_selection_exists`).
17. **Proposition 8.9, p. 126.** A state is needed (`proposition_8_9_no_states`). With infinitely
   many acts uniform monotonicity is not sufficient (`proposition_8_9_finite_needed`); the extra
   condition is that the preference has a utility function (`proposition_8_9_general`). In the last
   display of the proof `u(f(ω))π_g({ω})` should be `u(g(ω))π_g({ω})`.
18. **Theorem 8.10, p. 127.** States and payoffs need not be finite. Certainty inclusiveness includes
   the budgets `{x, x} = {x}`, which make `≽ᶜ` reflexive on constant acts; the theorem also holds
   when only the pairs of distinct constant acts are budgets (`theorem_8_10_distinct`). Without
   these pairs it fails (`theorem_8_10_needs_certainty`).
19. **References, p. 128.** The remark that in Theorem 8.7 the expected utility preference can have
   the same null states and the same ranking of constant acts can fail for uncountable sets of
   payoffs, e.g. lexicographic ones (`claim_8_5_same_constants_printed_false`). The null states can
   always be kept, without reversing any comparison of constant acts (`claim_8_5_same_null_states`).
   The ranking of constant acts can be kept as well iff it has a utility function
   (`claim_8_5_same_constants_iff`), so always for countable sets of payoffs
   (`claim_8_5_same_constants`).
