# Corrections and departures: Non-verifiability (Chapter 6)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **Problem (P), p. 234.** Printed: maximise `(S(q) - t)(t - θ q)` over `(q, t)`. Without the
   constraints `S(q) - t ≥ 0`, `t - θ q ≥ 0` the product is unbounded, because both factors can be
   negative and large (`equation_6_1_printed_false`). With these constraints, which belong to the
   Nash bargaining solution, (6.1) and (6.2) give the only solution (`equation_6_1_2`). Trade is
   assumed valuable in the state considered.
2. **Cross-reference, p. 235.** "Sections 2.12.1 and 6.2.1": there is no Section 6.2.1; Section 6.2
   is meant.
3. **Section 6.3, p. 236.** Printed: the efficiency of ex ante contracting generalises to several
   types and costs `C(q, θ)` "only if the Spence-Mirrlees condition `C_θq > 0` is satisfied". False
   when the principal's surplus is `S(q)`: the nonlinear price `S(q) - F` implements the first best
   for any finite number of types and any cost function (`claim_6_residual_claimant`). In
   `claim_6_spenceMirrlees_printed_false` the derivative is `C_θq = -1` everywhere. The condition is
   not sufficient either when the surplus depends on the state: under non-responsiveness
   `C(q, θ) = θ q` has `C_θq = 1` and the first best is not implementable (`claim_6_nonresponsive`).
   What matters is whether the first-best outputs are implementable; for two types this is one
   inequality (`claim_6_implementable_two_types`).
4. **Footnote 3, p. 237.** Printed: restricting attention to pure strategies is "without loss of
   generality". This is right for implementation (`footnote_6_3`), but not for unique implementation
   as in Definition 6.5: a mechanism can have one pure equilibrium, with the right allocation, and
   another equilibrium in mixed strategies (`footnote_6_3_unique_printed_false`). The mechanisms of
   Proposition 6.2 have no mixed equilibrium besides the truthful one (`proposition_6_2_mixed`).
5. **Proposition 6.2, p. 242.** The statement does not repeat the assumption that trade is valuable
   in both states, made on p. 240; it is the hypothesis `0 < M.qH`. The punishment `(t̂1, q̂1)`
   exists iff it holds (`claim_6_E_nonempty_iff`). The proof in the book is a picture; here
   punishments with positive outputs and nonnegative transfers are found analytically.
6. **Region D, p. 243.** The book says that in the case drawn all of `D` satisfies the principal's
   constraint (6.11). This holds in every case (`claim_6_D_subset`).
7. **Definition 6.6, p. 244.** "For any `θ` such that `a(θ) ≠ a(θ')` for some `θ'`" must be read for
   all pairs of states with different allocations (`Monotonic`). If the condition is asked for only
   one such `θ'` (`WeaklyMonotonic`), the example of Section 6.5 is monotonic, contrary to p. 247
   (`BidimModel.claim_6_weak_reading`). The formulas (P) and (A) are correct as printed.
8. **Text after Proposition 6.3, p. 245.** Printed: a mechanism that uniquely implements `a` must
   include an allocation which is worse than `a(θ)` for both agents in state `θ` but better for at
   least one in state `θ'`. False: it must be weakly worse in state `θ` and better in state `θ'` for
   the same party, and the other party may prefer it in state `θ`. In every standard model with
   valuable trade in both states there is a box satisfying (6.11)-(6.16) without an allocation as
   printed (`claim_6_worse_for_both_printed_false`). The correct statement is
   `proposition_6_3_full`.
9. **Positivity of the outputs, p. 246.** Under `μ - λ = θ_ + θ̄` the first-best outputs are
   `(λ + θ̄)/(λ + θ_)`, 1 and `(λ + θ_)/(λ + θ̄)`, so the positivity which the book assumes follows
   (`BidimModel.claim_6_figure_6_7`). The printed condition itself is right, and also necessary
   (`BidimModel.claim_6_balance_iff`).
10. **Tangency, p. 247.** Printed: the indifference curve of a `(θ_, θ̄)` agent through `C*` "is
   tangent to that of a `(θ_, θ̄)`". The second type should be `(θ̄, θ_)`
   (`BidimModel.claim_6_tangency`).
11. **Notation, p. 249.** In (6.26) and the text before it, `t*_1` is the transfer written `t̂*_1`
   elsewhere.
12. **The remaining states, p. 248.** The book asserts without proof that the states `(θ_, θ_)` and
   `(θ̄, θ̄)` cause no difficulty. `BidimModel.claim_6_spe_four_states` proves this with a different
   mechanism: every announcement can be challenged, and the off-path allocations have output 0 or a
   small output `δ`. Their transfers may be negative.
13. **Figure number, p. 251.** "In Figure 6.9 we have represented the out-of-equilibrium contracts":
   Figure 6.10 is meant.
14. **Sets E and F, p. 252.** Left to the reader. They are nonempty (`equations_6_29_to_6_34`). In
   general first-best outputs with utilities `UL`, `UH` of the agent can be implemented by a box
   with (6.11)-(6.16) iff `UH - UL` is less than the first-best surplus in state `θH`
   (`box_split_iff`).
15. **Conventions.** The two states are indexed by `Bool`, `true` for the low cost, as in Chapter 2.
   Allocations are written `(q, t)`. Unique implementation in subgame perfect equilibrium
   (`SPEUniquelyImplements`) concerns pure strategies of an extensive game form in the sense of
   Osborne and Rubinstein, and asks for a unique strategy profile, not only a unique outcome.
