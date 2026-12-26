# Source map: Results cited without proof (Chapters 3, 4 and 9)

Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016), pp. 55, 64, 70, 132 and 141-142. Lean names are relative to `CE.CitedResults`
unless qualified. Departures from the book are in [corrections](corrections.md).

## 3.4 Chapter references: demand functions with short-cycle axioms (p. 55)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 55 | demand functions of all strictly positive prices and incomes, and all their demands as an infinite dataset | `positivePriceIncome`, `IsIncomeDemand`, `incomeDemandData`, `incomeDemandData_revealed`, `incomeDemandData_strictlyRevealed` |
| Supplement to p. 55 | such a function is rational iff the dataset satisfies SARP; a violation of GARP excludes rationality | `IncomeRational`, `incomeRational_iff_sarp`, `incomeRational_iff_rationalDemand`, `not_incomeRational_of_not_garp` |
| p. 55 | Gale (1960): a well-defined, continuous, almost everywhere differentiable demand function with WARP and without GARP | `claim_3_4_gale`, `galeDemand`, `galeDemand_isIncomeDemand` (another function than Gale's, which is not given; it is smooth) |
| p. 55 | Hicks (1956), pp. 110-111, and the theory of such functions in Kihlstrom, Mas-Colell and Sonnenschein (1976) | not formalised: no statement is given |
| p. 55 | WARP is the absence of cycles of length two | `shafer_warp_of_no_cycle` for demand functions; for data `CE.RationalDemand.Dataset.claim_3_1_warp_iff` |
| p. 55 | the natural conjecture: absence of cycles of length `n` suffices for `n` goods | false for demand functions with three or more goods: `claim_3_4_natural_conjecture_false`; true for two goods: `claim_3_4_conjecture_two_goods` |
| p. 55 | Kamiya (1963): finite data of three goods, no cycles of length two or three, not rationalizable | `CE.RationalDemand.claim_3_4_kamiya` |
| p. 55 | Shafer (1977): three goods, for every `n` a demand function without cycles of length `n` that is not rationalizable | `claim_3_4_shafer` (no cycles of any length up to `n`; other functions than Shafer's, which are not given) |
| p. 55 | the functions used: twisted expenditure shares | `shaferDemand`, `shaferDemand_isIncomeDemand`, `shaferDemand_contDiffOn`, `shaferDemand_zero_rational` |
| p. 55 | the twist `ε` excludes cycles of length `L` when `32 ε N L < 1` | `shafer_cycle_constant`, `shaferDemand_no_cycle` |
| p. 55 | every twist `0 < ε ≤ 1` violates GARP | `shaferDemand_not_garp`, `shafer_horizontal` |
| p. 55 | more than three commodities (Peters and Wakker, 1994, 1996) | `claim_3_4_shafer_goods`: the result for every finite number of goods from three on; the papers' own statements are not given in the book |

## Section 4.2.2 and Section 4.3: Separability (pp. 64, 70)

| Source | Claim | Lean |
| --- | --- | --- |
| Theorem 4.4 (III), p. 64 | rationalization by a separable concave `u`, with no concavity of the aggregator, is equivalent to (I) and to a rationalization `g x₁ (f x₂)` with concave parts; separable in `X₂`, see the corrections of `04_DemandProduction` | `UtilitySeparableInSecond`, `ConcaveSeparable`, `theorem_4_4_concave_utility`, `concaveSeparable_instance` |
| Theorem 4.4 (III), p. 64 | the inequalities (I) from a separable concave `u` | `ConcaveSeparable.exists_multipliers`, `ConcaveSeparable.exists_numbers` |
| not in the book; used for p. 64 | the least concave representation of a concave function between two levels (after Debreu, 1976) | `NormalizedConcave`, `LevelPair`, `levelPair_instance`, `leastConcave`, `LevelPair.least_normalized`, `leastConcave_transform`, `leastConcave_joint` |
| p. 70 | Quah: separable data with no concave separable rationalization, for every form of the aggregator | `claim_4_3_quah_concave` |

## Section 9.1: Equilibrium price sets (pp. 132, 141)

| Source | Claim | Lean |
| --- | --- | --- |
| pp. 132, 141 | Mas-Colell (1977): every nonempty compact subset of `int S` is exactly the equilibrium price set in `S` of an economy with `n` regular consumers | `mas_colell_equilibrium_set`, `mas_colell_instance`, `equilibrium_set_simplex` |
| pp. 132, 141 | the boundary of `S`: no consumer has a best bundle at a price there | last part of `mas_colell_equilibrium_set`, `demandSet_empty_of_free` |
| pp. 132, 141 | as printed, for any compact set: false for the empty set | `mas_colell_empty_false` |
| pp. 132, 141 | converse: equilibrium price sets are compact subsets of `int S`; exact characterization | `equilibrium_set_isCompact`, `mas_colell_iff` |
| p. 141 | the strengthening of the SMD Theorem that gives this: excess demand prescribed on all of `int Δ`, up to a scale factor and a Cobb-Douglas term | `excess_demand_everywhere`, `excess_demand_everywhere_instance` |
| not in the book; used for p. 141 | dual consumers and shifted utilities | `DualConsumer`, `cobbDouglas_dual`, `mantel_support_simplex`, `mixed_dual`, `shiftedDual_regular`, `shiftedDual_excess` |
| not in the book; used for pp. 141-142 | excess demand is unbounded near the boundary | `excess_unbounded` |
| pp. 132, 141 | Mas-Colell: index theorem for finite sets of odd cardinality, at least three goods | Not formalised: cited result, no proof in the book |

## Chapter references for Section 9.1: Brouwer's theorem (pp. 141-142)

| Source | Claim | Lean |
| --- | --- | --- |
| p. 141 | Uzawa (1960): Brouwer's theorem for the simplex is equivalent to the existence of zeros of continuous functions with Walras' law | `BrouwerSimplex`, `ExcessZeros`, `uzawaZ`, `uzawaZ_nonpos_iff`, `uzawa_equivalence` |
| pp. 141-142 | with a strengthening of the SMD Theorem: both are equivalent to equilibrium existence, for `n ≥ 1` | `EquilibriumExistence`, `equilibriumExistence_of_excessZeros`, `brouwer_of_equilibriumExistence`, `uzawa_smd_equivalence` |
| pp. 141-142 | the equivalence with equilibrium existence fails for `n = 0` | `uzawa_smd_zero_goods` |
| pp. 141-142 | what the SMD Theorem of p. 130 gives by itself: fixed points in a compact `K ⊆ int Δ` | `uzawa_smd_compact` |
| pp. 141-142 | the three statements are true for `n ≥ 1` | `uzawa_all_true`, `equilibrium_of_excessZeros` |
