# Corrections and departures: Random consideration and dynamic discrete choice (Chapters 11 and 12)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **Definition 11.7 (p. 153).** The Luce formula `m_A(C) = α_C / ∑_{C' ⊆ A} α_{C'}` is printed for
   each `C ∈ 𝒜ᵒ`. It can only hold for `C ⊆ A`; other sets have probability zero, but the formula
   gives a positive number: `definition_11_7_printed_false`. `LuceLaw` has the condition `C ⊆ A`.
2. **Proposition 11.6, first half (p. 152).** False as printed. Definition 11.2 puts no restriction
   on the joint distribution of utility and consideration, so utility can be correlated with
   consideration in a way that depends on the menu; with three alternatives and `γ x = 1/2` there is
   a `ρ` with an IRC representation, but without a CRC and without an RU representation:
   `proposition_11_6_printed_false`. It is also false for infinite `X`, even with a deterministic
   utility, because the random set would have to be infinite: `proposition_11_6_infinite_false`.
   True for a finite `X` if utility is independent of consideration (for example deterministic),
   `proposition_11_6_irc_crc`, and for every `X` if the random set may be infinite,
   `proposition_11_6_irc_crc_set`.
3. **Proposition 11.6, second half (p. 152).** True for every `X`, also with correlated utility
   (`proposition_11_6_crc_ru`, `proposition_11_6_crc_ru_set`). The random utility representation is
   a representation on the menus that contain the status quo; for a finite `X` it extends to all
   menus (`hasDefaultRU_iff`).
4. **Definition 11.3 and Proposition 11.8 (pp. 152-153).** The numbers `γ x` are "between zero and
   one". If `γ x = 1` is allowed for some `x ≠ o`, then Proposition 11.8 is false, because in a Luce
   representation the status quo is chosen with positive probability:
   `proposition_11_8_one_false`. Proposition 11.8 is proved for `0 < γ x < 1`, a finite `X` and
   deterministic utilities that rank the status quo last (the book has the last assumption only in
   Proposition 11.9): `proposition_11_8`. The direction "if" holds for every `X`:
   `proposition_11_8_if`.
5. **Proposition 11.9 (i) (p. 153).** The probabilities `γ` are always unique. The utility is
   ordinally unique only if all `γ x > 0`; `γ x = 1` is allowed: `proposition_11_9_i`,
   `proposition_11_9_i_zero_false`. The menus `{o, x}` and `{o, x, y}` are sufficient, so that the
   book's sets of the form `{x, y, z, o}` are not needed: `proposition_11_9_i_domain`.
6. **Proposition 11.9 (ii) (p. 153).** False as printed: if the random set is `{o, x}` or `{o, y}`
   with probability `1/2` each, then `x` and `y` are never considered together and their ranking is
   not determined: `proposition_11_9_ii_printed_false`. The distribution of the random set is unique
   and the utilities agree on all pairs that are considered together with positive probability:
   `proposition_11_9_ii`, `proposition_11_9_ii_finite`. The statement writes `C` with a tilde for
   the set that is `B` with a tilde in Definition 11.5.
7. **Proposition 11.9 (iii) (p. 153).** "The distribution `α` is unique" means unique up to a common
   factor: `proposition_11_9_iii`. On a smaller domain only the weights of the menus in the domain
   are unique: `proposition_11_9_iii_domain`, `claim_11_2_domain_weights`.
8. **Revealed preference under monotone consideration (p. 154).** The book says that `x ≻* y` iff
   the utility of `x` is above that of `y` in all monotone representations. "If" is false: with
   three alternatives, `0 ≻* 1` and `1 ≻* 2` can hold without `0 ≻* 2`
   (`claim_11_2_mrc_identified_printed_false`). The correct relation is the transitive closure of
   `≻*`: `claim_11_2_mrc_identified`. The characterisation by acyclicity is correct
   (`claim_11_2_mrc_iff_acyclic`). Both are proved for a finite `X`, all nonempty menus, nonempty
   consideration sets and strict preferences.
9. **Definition 11.12 (p. 154).** The formula omits the condition `x ∈ Γ(ξ)`, which Definition 11.2
   has. Without it the probabilities need not sum to one: `definition_11_12_printed_false`.
   `RCAttributesRep` has the condition.
10. **Elimination by aspects (p. 156).** Described by its recursion on the menu, where only aspects
   that some but not all remaining alternatives have are drawn, with probability proportional to
   positive weights. Drawing other aspects eliminates nothing, or everything, so they are skipped.
   `X` and the set of aspects are finite.
11. **Example 12.1 (p. 159).** The mileage is an element of `[0, ∞)`; the book writes `[0, ∞]`. The
   maintenance cost is assumed to be measurable and bounded below, and `0 ≤ δ < 1`.
12. **Example 12.2 (p. 160).** The book says that the optimal thresholds form a decreasing sequence.
   This is false: with independent rewards that are uniform on `[0, 1]`, the constant cost `1/2`,
   two periods and no discounting the thresholds are `3/8` and `1/2`
   (`example_12_2_decreasing_printed_false`). If the cost does not fall over time and the process of
   the rewards is the same in all periods, then the thresholds never decrease over time
   (`example_12_2_thresholds_increase`).
13. **Example 12.2 (p. 160).** That the decision has a threshold needs an assumption that is not
   stated: a higher reward today must make high rewards tomorrow more likely
   (`example_12_2_threshold`). Without it there may be no threshold (`example_12_2_no_threshold`).
   Added also: rewards with a mean that grows at most linearly in the current reward. Which decision
   is taken at the threshold itself is left open.
14. **Figure 12.1 (p. 160).** The figure puts the shock of the period on the branch on which the
   patent lapses. By the text and the formulas of Example 12.2 the reward is received when the
   patent is renewed. The formulas of the text are used.
15. **Identification of `δ` (p. 160).** The payoffs `v̂ = v + δ E[max U]` with `δ̂ = 0` are a
   special case: every other discount factor `δ'` is also possible, with the payoffs
   `v + (δ - δ') E[max U]`:
   `claim_12_4_delta_not_identified`.
16. **Axiom 12.3 (p. 162).** The claim that it holds for all i.i.d. representations with unbounded
   support needs `δ > 0`, but the book allows `δ = 0` on p. 161, where the probability is one half:
   `claim_12_5_weak_flexibility`, `axiom_12_3_delta_zero_false`. The shocks need a mean. Support
   that is unbounded on one side is sufficient.
17. **Axiom 12.4 (p. 162).** Dynamic logit satisfies it for `δ > 0`; for `δ = 0` it fails:
   `claim_12_5_logit_recursivity`, `axiom_12_4_delta_zero_false`.
18. **Identification in dynamic logit (p. 162).** "The parameters `v` and `δ` are identified" means
   the discount factor, and the payoffs of every period up to a constant. The stationarity
   assumption is not needed. The author's conjecture that the result extends to i.i.d. models is
   correct for a known distribution of the shocks with a mean and full support, if there are two
   payoffs: `claim_12_5_identified`, `claim_12_5_logit_identified`.
19. **Proposition 12.5 (p. 163).** Needs `δ > 0` and shocks with a mean and full support:
   `proposition_12_5`. For `δ = 0` the probability is always one half
   (`proposition_12_5_delta_zero_false`); for uniform shocks and payoffs that are far apart it is
   zero for two different scales (`proposition_12_5_bounded_false`).
20. **Proposition 12.6 (p. 165).** Printed for `δ < 1`. The bounds need `0 < δ < 1` and shocks with
   a mean and unbounded support: `proposition_12_6`. For `δ = 0` the probability is one half
   (`proposition_12_6_boundary`), also for `δ = 1/2`, uniform shocks and payoffs that are far apart
   (`proposition_12_6_bounded_false`). The strict comparison for different scales is proved for full
   support and different payoffs of the two objects (`proposition_12_6_scale`); for equal payoffs
   the probability does not depend on the scale (`proposition_12_6_ties`).
21. **Displayed formula after Proposition 12.6 (p. 165).** The value of packing late omits the term
   `δ E ε` of the choice from the menu with one element in period 2, and the value of packing early
   omits `δ² E ε`. This is correct for shocks with mean zero, which is an assumption of
   `claim_12_6_early_max`; `early_late_value` has the general formulas.
22. **Departures.** Periods on decision trees are counted from the end (`Node Z n` has `n` further
   periods). The shocks of a period are one random function on the possibly infinite set of all
   actions. In `MDP` the menu, the transition probabilities and the distribution of the shocks do
   not depend on time; the payoffs may, in `finiteValue`. The value function is the expected maximum
   before the shocks are known.
