# Corrections and departures: Topics in demand, violations of rationality, production (Chapters 4-6)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **Theorem 4.4 (III), p. 64.** Printed: the rationalization is separable in `X₁`. The inequalities
   (4.2) concern the second group of goods, so it must be separable in `X₂`. With one good in the
   first group every strictly increasing utility is separable in `X₁`, and there are data for which
   the printed (III) holds while (I) and (II) fail: `theorem_4_4_printed_false`. Corrected theorem
   with proof (the book gives none): `theorem_4_4`.
2. **Theorem 4.4 (III), meaning of concave.** `theorem_4_4` takes `u (x₁, x₂) = g x₁ (f x₂)` with
   both `f` and `g` concave; then `u` is concave (`SeparableRationalizes.concave`). The book only
   says that `u` is concave. That also suffices for (I): `CE.CitedResults.theorem_4_4_concave_utility`
   in `../11_CitedResults`. Here only the subutility is shown to be concave
   (`separableSecond_subutility`). The theorem is stated for the product of
   two convex consumption spaces with at least one good; the bundles may lie on the boundary.
3. **Remark 4.3, p. 63, condition (III).** Strictly positive `U k` are impossible when one observed
   bundle is zero and another is not, although the data may have a homothetic rationalization:
   `remark_4_3_printed_false`. The correct condition is `U k ≥ 0`, with `U k > 0` exactly when
   `x k ≠ 0`: `remark_4_3`.
4. **Remark 4.3, p. 63, the axiom.** Printed factors `p^{k_1} · x^{k_{i+1}}` must be
   `p^{k_i} · x^{k_{i+1}}`: `remark_4_3_axiom_printed_false`, `GeneralHARP`.
5. **Proof of Theorem 4.6, p. 66.** The sequences must end at the fixed observation, not start
   there: `theorem_4_6_potential`, `theorem_4_6_potential_printed_false`. The last term must be
   `p^{k_M} · (x^{k_{M-1}} - x^{k_M})`, and the base point must be an observed bundle.
6. **Remark 4.7, p. 66.** The observed numeraire consumption must be strictly positive for (IV) to
   imply (II); the printed choice of income with `I - p · x ≥ 0` allows zero, for which the
   implication fails: `remark_4_7_needs_positive`, `remark_4_7`.
7. **Page 64.** The sums over periods in the definition of additive separability start at `t = 1`,
   not at `t = 0`.
8. **Theorem 4.1, departures.** `theorem_4_1` reads "lattice" as closed under componentwise joins
   and meets, as in Figure 4.1. `theorem_4_1_lattice` shows that the theorem also holds for every
   `X` that is a lattice in its own order, with the joins and meets of `X`. The utility `g` counts
   affordable bundles instead of bundles in the box `X_M`, which need not lie in `X`.
9. **Proposition 4.5.** The assumption `x ≫ 0` is not needed and is omitted.
10. **Quasilinear budget problem, p. 65.** The equivalence does not need local nonsatiation of `u`:
   `claim_4_2_quasilinear_budget`.
11. **Added hypotheses.** Theorem 4.6 and Remark 4.3 need at least one good, since otherwise no
   preference is locally nonsatiated. The homothetic revealed preference pair is defined on `X`.
12. **Page 67, rational demand.** The book defines a rational demand function twice, through a
   locally nonsatiated preference (p. 66) and through a monotonic one (p. 67). The definitions
   are equivalent, also with a strictly monotonic preference: `claim_4_2_4_rational_iff`.
13. **Theorem 4.8, p. 68.** True as printed; the book has no proof. The proof here is our own and
   does not need finiteness of the data. "Demand function" means a function on all strictly positive
   prices at income one.
14. **Theorem 4.9, p. 69.** True as printed, including the direction of the inequality; the book has
   no proof, and the proof here is our own. "Increases" is read as weakly increases, as in the
   definition of gross complements, and "smooth" as infinitely often differentiable on the
   strictly positive prices. Rationality need not be required: it follows from gross substitutes
   and the budget identity (`gross_substitutes_rational`).
15. **Pages 71 and 74, nested budgets.** The text says that when two budget sets are nested no
   choices violate GARP. That is false if the smaller budget touches the larger budget line on an
   axis:
   prices `(1, 1)` and `(1, 1/2)`, incomes one, bundles `(0, 1)` and `(1, 0)` violate WARP
   (`claim_5_2_nested_printed_false`). It is true if the lines do not meet, as in Figure 5.3(a)
   (`claim_5_2_nested`), and for strictly positive bundles (`claim_5_2_nested_interior`). With two
   goods such violations have probability zero (`claim_5_2_1_nested_two_goods`).
16. **Pages 72-73, the efficiency indices.** GARP implies `AEI = 1` and `VEI = 0`, but not
   conversely, and the supremum and infimum need not be attained: `claim_5_1_1_one_not_garp`. The
   relations are acyclic for small positive `e` when the data are finite (`claim_5_1_1_small`).
   The norm in Varian's index is the Euclidean norm.
17. **Page 74, the money pump.** The text says that for data violating WARP both `p · (x - x')` and
   `p' · (x' - x)` are positive. One of them can be zero (`claim_5_1_3_two_printed_false`); the
   sum is always positive, and both are if each bundle is strictly inside the other budget, as in
   the figures (`claim_5_1_3_two`).
18. **Page 75, Bronars' index.** The uniform distribution on a budget line is the normalised
   Hausdorff measure of dimension `n - 1`. Its description through uniform budget shares is proved
   for two
   goods.
19. **Section 5.2.2, pp. 76-77.** The Engel curves are assumed to have nonnegative values on
   nonnegative incomes, as the notation of the book says. Proposition 5.1 is stated for the last
   element as
   the distinguished one; it holds for every distinguished element (`proposition_5_1_any`).
   "`x^{k+l}`" in the displayed chain on p. 77 should be `x^{k_l}`.
20. **Remark 6.8, p. 90.** The remark says that each of the results of the section could be proved
   with infinite datasets. This is true for Theorems 6.4, 6.6, 6.7, 6.9 and Corollaries 6.5 and
   6.12, which are stated here for any number of observations. If it is read as covering all of
   §6.2, it is false for Theorem 6.10: with countably many observations the condition, imposed on
   every finite set of observations, is necessary but not sufficient
   (`PartialData.remark_6_8_theorem_6_10_necessary`,
   `PartialData.remark_6_8_theorem_6_10_printed_false`). Corollary 6.11 holds for countably many
   observations and fails for uncountably many
   (`PartialData.remark_6_8_corollary_6_11_countable`,
   `PartialData.remark_6_8_corollary_6_11_printed_false`).
21. **Proofs of Theorems 6.4 and 6.7 with infinite datasets, pp. 88 and 90.** The convex and
   comprehensive hull of the data, used in the proof of 6.4, is closed for finitely many
   observations (`claim_6_2_hull_closed`) but not in general
   (`ProductionData.remark_6_8_lower_not_closed`). The theorems are proved with the upper production
   set, which is always closed.
22. **Proof of Corollary 6.5, p. 88.** The set should be the convex and comprehensive hull of the
   data and the origin, not the convex hull, which need not be comprehensive
   (`ProductionData.corollary_6_5_hull`, `ProductionData.corollary_6_5_hull_printed_false`).
23. **Corollary 6.12, p. 93.** There must be at least one unobserved good. Without one the cyclic
   condition is too weak (`PartialData.corollary_6_12_needs_goods`). The sequence is closed: the
   index after the last one is the first one, which the book does not say.
24. **Varian's measure, p. 93.** The ratio minus one is the percentage gain in profit only if the
   observed profit is positive (`ProductionData.claim_6_2_2_varian`). At a loss every violation has
   a negative measure, and at zero profit there is no percentage
   (`ProductionData.claim_6_2_2_varian_loss`, `ProductionData.claim_6_2_2_varian_zero`,
   `ProductionData.claim_6_2_2_varian_printed_false`).
25. **Misprints without consequences.** P. 85, example: the second observation should have the price
   `p²`, not `p¹`. P. 86, proof of 6.3: the weight of the origin is `1 - ∑ α^j`, not
   `1 - ∑ α^j x^j`. P. 87, proof of 6.3: the sum over `j` should be
   `∑ η^j (- y^j) + ∑ α^(j,k) (y^k - y^j)`. P. 88, proof of 6.4: `p^j · y^k ≥ p^k · y` should be
   `p^j · y^j ≥ p^j · y`. P. 90, proof of 6.7: the weights are in `ℝ^K`, not `ℝⁿ`.
26. **Departures.** Production functions are functions on all of `ℝⁿ` whose properties are required
   on the nonnegative orthant. "Monotonic" is proved in the strict sense `StrictMonoOn`, as in the
   book's proofs. The numbers `U` in Theorem 6.1 are strictly positive as well. A sum over the
   observations `j ≠ k` in Theorems 6.2 and 6.3 is a sum over all observations with `α k = 0`, and
   the theorems show that this restriction is immaterial. Empty datasets are allowed throughout.
