# CEGeneralEquilibrium

A Lean formalisation of Chapter 9 of Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016): the Sonnenschein-Mantel-Debreu theorem with strictly convex
preferences and the number of consumers it needs; decomposition into functions that satisfy the
strong axiom; Mantel's theorem for homothetic consumers; the test of Brown and Matzkin for
equilibrium data; quantifier elimination for Afriat's inequalities; and the theorem of Bossert
and Sprumont on the core correspondence.

The library has **242 theorems** (377 declarations). It depends on Mathlib, `../01_Foundations`,
`../03_RationalDemand` and `../../MicroeconomicTheory/17_PositiveEquilibriumTheory`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [StrictRationalization](CEGeneralEquilibrium/StrictRationalization.lean) | 15 | Continuous strictly convex and monotonic utilities that rationalize a smooth-price demand on a compact set (own proof, used for the SMD theorem) |
| [ExcessDemand](CEGeneralEquilibrium/ExcessDemand.lean) | 34 | Introduction and §9.1: economies, demand, excess demand, homogeneity, Walras' law, continuity, WARP and SARP, the price sets `S` and `Δ` |
| [SonnenscheinMantelDebreu](CEGeneralEquilibrium/SonnenscheinMantelDebreu.lean) | 23 | §9.1 and §9.1.1: the functions `Z̃ⁱ`, the decomposition, the SMD theorem with strictly convex preferences, Corollary 9.3 and its counterexample |
| [StrictPriceCone](CEGeneralEquilibrium/StrictPriceCone.lean) | 1 | Proposition 17.E.3 of Mas-Colell, Whinston and Green with strictly convex preferences |
| [NumberOfConsumers](CEGeneralEquilibrium/NumberOfConsumers.lean) | 9 | §9.1: Proposition 9.1, fewer than `n` consumers are not enough; the case `n = 1` |
| [SARPDecomposition](CEGeneralEquilibrium/SARPDecomposition.lean) | 8 | §9.1: Theorem 9.2, decomposition on the whole sphere into functions with the strong axiom |
| [HomotheticDual](CEGeneralEquilibrium/HomotheticDual.lean) | 8 | §9.2: the consumer dual to an indirect utility function, properties of `uⁱ`, demand |
| [HomotheticEstimates](CEGeneralEquilibrium/HomotheticEstimates.lean) | 19 | §9.2: the functions `gⁱ`, their convexity for large `m` |
| [HomotheticMantel](CEGeneralEquilibrium/HomotheticMantel.lean) | 19 | §9.2: Theorem 9.4 (Mantel), general endowments, the conditions on `A`, Remark 9.5 corrected |
| [HomotheticRepresentative](CEGeneralEquilibrium/HomotheticRepresentative.lean) | 3 | References, p. 141: proportional endowments and the representative consumer |
| [WalrasRationalizability](CEGeneralEquilibrium/WalrasRationalizability.lean) | 12 | §9.3: Walrasian equilibrium, economy-wide datasets, incomes versus endowments, Theorem 9.6 (Brown-Matzkin), Figure 9.1 |
| [QuantifierElimination](CEGeneralEquilibrium/QuantifierElimination.lean) | 15 | §9.3: polynomial systems, the quadratic equation, GARP by distinct observations, Afriat's Theorem as quantifier elimination |
| [CoreDefinitions](CEGeneralEquilibrium/CoreDefinitions.lean) | 16 | §9.4: Edgeworth box, core, weak and strong Pareto optimality, persistence, the conditions of Theorem 9.9 |
| [CorePathOrder](CEGeneralEquilibrium/CorePathOrder.lean) | 23 | the linear order of an arc given by its path connected subsets |
| [CoreNecessity](CEGeneralEquilibrium/CoreNecessity.lean) | 17 | Theorem 9.9, necessity: the Pareto set as a curve and the properties of the core correspondence |
| [CoreBossertSprumont](CEGeneralEquilibrium/CoreBossertSprumont.lean) | 10 | Theorem 9.9 corrected: sufficiency and the equivalence |
| [CoreExamples](CEGeneralEquilibrium/CoreExamples.lean) | 10 | Theorem 9.9 as printed is false; the utility `∑ √xᵢ`, one good, two goods |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
