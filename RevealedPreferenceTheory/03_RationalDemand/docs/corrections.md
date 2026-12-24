# Corrections and departures: Rational demand (Chapter 3)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **p. 43 and p. 47, proofs of Afriat's Theorem and Theorem 3.8.** The text chooses weights with
   the minimum number of zero entries. The step on p. 44 produces weights with more zeros, which
   is a contradiction only if the number of zeros was maximal. `claim_3_1_1_maximum_zeros` is the
   corrected step; `claim_3_1_1_minimum_zeros_printed_false` gives three observations of two goods
   and weights with the minimum number of zeros that carry a cycle of equalities.
2. **p. 36, equivalence with the axiom of Chapter 2.** WARP for demand data is equivalent to the
   weak axiom for the revealed preference pair of §2.3 (`Dataset.claim_3_1_warp_iff_section_2_3`).
   The weak axiom of p. 19, stated with the strict relation "`y` is available and not chosen", is
   stronger: it implies WARP (`Dataset.claim_3_1_warp_of_weakAxiom`), but two bundles of three
   goods that cost the same at both price vectors satisfy WARP and violate it
   (`Dataset.claim_3_1_weakAxiom_printed_false`).
3. **p. 39, proof of Theorem 3.4.** The theorem is true. The proof does not treat an `x^{k+2}` to
   the right of `x^k` when `x^{k+1}` is to the left of `x^k`. `theorem_3_4` uses another
   argument for a cycle of minimal length, at the member with the least amount of good 1.
4. **p. 42, Remark 3.7.** The printed prices have zero entries, so the data are not a dataset in the
   sense of p. 35. `remark_3_7` proves the claims for the printed vectors, and `remark_3_7_positive`
   for the same bundles at the prices `(10,1,1)`, `(1,10,1)`, `(1,1,10)`.
5. **p. 45, recursion.** The numbers `U` of the recursion need not be positive; a constant has to be
   added, as on p. 42 (`exists_afriatNumbers_of_ineq`). The multipliers in (3.5) are strictly
   positive, as (III) requires, and not only nonnegative (`afriat_algorithm`).
6. **p. 46, the example with two goods.** The budget sets are the convex and comprehensive hulls of
   the text, but the observed bundles cannot be the three points: then no strict
   comparison exists and GARP holds (`claim_3_1_3_three_points`). `hullData` has the bundles
   `(0,3)`, `(3/2,2)`, `(5/2,1/2)`.
7. **Added hypothesis: at least one good.** Theorem 3.1, Remark 3.2 and Afriat's Theorem assume that
   the set of goods is nonempty; without goods no preference is monotonic or locally nonsatiated
   (`theorem_3_1_needs_goods`, `afriat_theorem_needs_goods`).
8. **More general than printed.** Theorem 3.1, Remark 3.2 and Theorem 3.4 hold for any number of
   observations, and Theorem 3.4 for any set of bundles. The equivalence of (I)-(IV) in Theorem 3.8
   does not need convexity of `X`. The Afriat inequalities are solved for arbitrary matrices over an
   ordered field, without a condition on the diagonal.
9. **p. 50, Theorem 3.13.** Condition (2) is printed as `xᵏ = xˡ` iff `pᵏ = pˡ`. It is not
   necessary: the same prices go with different bundles when incomes differ
   (`theorem_3_13_printed_false`), and equal bundles only need proportional prices. With
   incomes equal to one it is still not necessary when bundles lie on the boundary
   (`theorem_3_13_printed_false_boundary`). `theorem_3_13` has the
   correct condition, that equal bundles have proportional prices, for convex `X` and interior
   bundles. `theorem_3_13_normalized` has the printed condition for incomes equal to one. The
   printed conditions are sufficient (`theorem_3_13_if`).
10. **p. 50, requirement (II) on budget sets.** Printed "then `y ∉ z`"; it must be `y ∉ Bᵏ`. That the
   chosen bundle belongs to its budget is not said; it is a field of `StrongBudgetData`.
11. **p. 51, budgets given by functions.** The functions `gᵏ` are printed as convex. Then the
   complement of the budget need not be convex, as (I) requires
   (`claim_3_2_2_convex_printed_false`). With concave functions the requirements
   hold (`claim_3_2_2_budget_functions`).
12. **p. 51, Theorem 3.14.** It is false for an arbitrary convex and bounded `X`. If the lower edge
   of `X` is slanted, two budgets can cut it at the midpoint of the two chosen bundles, and SARP
   holds although no strictly concave utility rationalizes the data (`theorem_3_14_printed_false`).
   `theorem_3_14` proves the theorem when `X` is a product of intervals; then bounded budgets are
   enough. The book gives no proof.
13. **p. 51, Theorem 3.15.** The condition is printed for strictly positive vectors `x` only.
   Consumption may be zero, and if the last good is never consumed the condition is empty while the
   data violate GARP (`theorem_3_15_printed_false`). `theorem_3_15` has all nonnegative vectors.
14. **p. 54, Theorem 3.18.** Printed for any `X ⊆ ℝⁿ₊` with `n ≥ 2`. On a ray of `ℝ²₊` neither graph
   is possible for two observations (`theorem_3_18_printed_false`). `theorem_3_18_interior` needs an
   interior point of `X`; `theorem_3_18` is the case of the nonnegative orthant.
15. **p. 56, the stronger result of Forges and Minelli.** The text says that for quasiconvex and
   differentiable `gᵏ` a concave rationalization exists if there is a rationalization. Two bundles
   with elliptic budgets have a continuous and strictly increasing rationalization but no concave
   and strictly increasing one (`claim_3_4_concave_printed_false`). A concave utility rationalizes
   the data iff it rationalizes the linear budgets tangent at the observed bundles
   (`claim_3_4_linearized`), so the condition is on the linearized data
   (`claim_3_4_concave_iff_linearized`).
16. **p. 56, Reny's theorem.** A quasiconcave rationalization alone is no restriction, since constant
   utilities rationalize all data. `claim_3_4_reny` asks for a weakly increasing utility that gives
   an observed bundle strictly more than every bundle that costs less.
17. **Added hypothesis: at least one good.** Theorem 3.12 needs a good for local nonsatiation in (I);
   Theorem 3.15 needs a good with an observed price.
18. **Omitted proof.** The proof of Lemma 3.11, omitted in the book, is in `lemma_3_11`.
19. **Other proofs.** The numbers in Theorem 3.12 (III) are constructed, without the Theorem of the
    Alternative. The perturbation `h` is `√(1 + t²) - 1`, summed over the goods; the function of
    footnote 5 has the required properties too (`claim_3_2_footnote_5`). The missing prices in
    Theorem 3.15 are multiples of the gradient of a strictly concave function, not of one vector.
    The missing consumption in Theorem 3.16 is a large multiple of the rank. The bundles for
    Theorem 3.18 are on a parabola near an interior point; the constructions of the book are
    `claim_3_3_sphere` and `claim_3_3_product`.
20. **More general than printed.** Theorem 3.9, Remark 3.10 and Lemma 3.11 hold for any number of
    observations and any set of bundles. The implication from (II) to (IV) in Theorem 3.12 does not
    need convexity of `X`, and the utility is defined on all of `ℝⁿ`
    (`theorem_3_12_whole_space`); the same holds for `theorem_3_13_sufficiency`.
