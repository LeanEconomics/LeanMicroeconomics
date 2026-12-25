# Corrections and departures: Perturbed utility and single-crossing random utility (Sections 3.8 and 3.9)

Page and item numbers refer to Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025).

1. **P. 42, additive representation.** Printed: `ρ` satisfies APU with steep costs iff the relation
   `≽*` on item-menu pairs has an additive representation. Positivity is missing: the choice from
   two alternatives that takes the first one whenever it is available has an additive representation
   and is not APU with steep cost (`claim_3_8_additive_printed_false`). For a finite set `X`, APU
   with steep cost is equivalent to Positivity and an additive representation
   (`claim_3_8_additive`). The book writes `ρ*` for `≽*` in this sentence, a misprint.
2. **P. 42, first-order condition.** `v(x) + l(A) = φ'(ρ(x, A))` is stated for menus with at least
   two alternatives (`claim_3_8_foc`). For `A = {x}` the probability is `1`, and Definition 3.37
   gives `φ` a derivative on `(0, 1)` only.
3. **Definition 3.37, departure in form.** The cost `∑_{x ∈ A} φ(p(x))` is a sum over the menu, so
   it is not a function of `p` alone when `φ(0) ≠ 0`; for `φ(t) = -log t` a sum over `X` would be
   infinite on every menu `A ≠ X`. `MenuPURep` therefore allows a cost that depends on the menu. The
   function `φ` has values in `EReal`; only its values on `[0, 1]` matter, and no continuity at `0`
   and `1` is assumed. The existence of a maximiser needs lower semicontinuity (`claim_3_8_exists`).
4. **Axiom 3.38, form.** The pairs are indexed by `0, …, n` instead of `1, …, n`. For a single pair
   the premise cannot hold.
5. **Theorem 3.39, additions.** Necessity of Acyclicity holds for every set `X`. Under Positivity
   the steepness of the cost is not a restriction (`theorem_3_39_not_steep`).
6. **P. 43, "Positivity can be dropped by weakening Acyclicity".** The book does not give the weaker
   axiom. `WeakAcyclicity` is our own: a weak step with equal probabilities counts only if the
   probabilities are in `(0, 1)`. For a finite `X` it is equivalent to APU, with steep cost or not
   (`claim_3_8_without_positivity`).
7. **P. 43, binary menus.** The book asks for Positivity and unnamed technical conditions. For a
   finite `X` neither is needed for "Acyclicity on binary menus iff a Fechnerian representation"
   (`claim_3_8_binary_acyclicity`).
8. **Theorem 3.41, hypotheses.** `X` is finite, which the book does not repeat here. "`μ` is unique"
   means unique among single-crossing representations: the same `ρ` can have other random utility
   representations (`claim_3_9_other_representation`, with the distributions of Example 2.14).
9. **P. 43, single-peaked preferences.** The set `X` is assumed to be nonempty, since a
   single-peaked preference has a peak (`claim_3_9_single_peaked`).
