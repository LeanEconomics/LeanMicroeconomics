# Corrections and departures: Results cited without proof (Chapters 3, 4 and 9)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **P. 55, Gale (1960).** The book does not give Gale's function. `claim_3_4_gale` proves the
   quoted properties for another explicit function, `galeDemand`: at prices `p` and income `m` the
   expenditure shares are `(1 + s) / 3`, `(1 - s) / 3` and `1 / 3` with `s = p₂ / (200 (m + p₂))`.
   It is infinitely often differentiable at all strictly positive prices and incomes, not only
   almost everywhere.
2. **P. 55, Shafer (1977).** The book does not give Shafer's functions. `claim_3_4_shafer` uses the
   family `shaferDemand`, which contains `galeDemand`. The book speaks of cycles of length `n`; the
   theorem excludes all cycles of length at most `n`. The links are weak comparisons and the two
   bundles of the closing link are distinct (cycles of the strong pair), which includes the cycles
   with a strict closing link (cycles of the pair of GARP).
3. **P. 55, the natural conjecture.** The conjecture that for `n` goods the absence of cycles of
   length `n` is sufficient is false for demand functions for every `n ≥ 3`
   (`claim_3_4_natural_conjecture_false`), and true for `n = 2` (`claim_3_4_conjecture_two_goods`).
4. **Convention.** A demand function is defined at strictly positive prices and strictly positive
   incomes, and "not rationalizable" means that no complete and transitive locally nonsatiated
   preference has the demanded bundle as its unique maximal element in every budget
   (`IncomeRational`). GARP fails as well, which is stronger than the failure of SARP.
5. **Section 4.2.2, Theorem 4.4 (III), p. 64.** The rationalization must be separable in `X₂`, not
   in `X₁` (`theorem_4_4_printed_false` in `04_DemandProduction`). With this correction the theorem
   holds with "concave" read as concavity of `u` alone: no concavity of the aggregator has to be
   assumed (`theorem_4_4_concave_utility`). This settles the item left open in
   `04_DemandProduction`. We assume that `X₁` and `X₂` are convex, that there is at least one
   observation and at least one good, and that `u` is continuous and monotonic. The proof is our
   own.
6. **Sections 9.1 and 9.5, pp. 132 and 141, the theorem of Mas-Colell.** The book says "any compact
   set in the interior of the price sphere". The empty set must be excluded: the economies in
   question have an equilibrium price (`mas_colell_empty_false`). For nonempty compact sets the
   claim is true (`mas_colell_equilibrium_set`), and these are the only equilibrium price sets
   (`mas_colell_iff`). The book gives no proof; ours is not claimed to be that of Mas-Colell.
7. **Section 9.5, pp. 141-142, the fixed point theorem and equilibrium existence.** The book says
   that the SMD Theorem implies the equivalence. The theorem stated on p. 130 gives less: it
   prescribes excess demand on a compact subset of `int S` and leaves open whether there are other
   equilibrium prices outside it (`uzawa_smd_compact`). Our proof of the equivalence uses a
   strengthening in which excess demand is controlled up to the boundary
   (`excess_demand_everywhere`, `uzawa_smd_equivalence`). The equivalence needs `n ≥ 1`
   (`uzawa_smd_zero_goods`).
8. **Section 9.5, p. 141, "the zeroes".** On the closed simplex the statement must be the
   free-disposal one, `z(p) ≤ 0` for some `p` (`ExcessZeros`). For the functions used to derive
   Brouwer's theorem this is the same as `z(p) = 0` (`uzawaZ_nonpos_iff`). No homogeneity is
   needed, because prices are normalized to the simplex.
