# StrzaleckiFechnerTransitivity

A Lean formalisation of Sections 3.2.2, 3.6 and 3.7 of Tomasz Strzalecki, *Stochastic Choice
Theory* (2025): identification of utility with independent shocks; Fechnerian models, with
complete proofs of Debreu's theorem (Theorem 3.21) and of its finite version (Theorem 3.23);
degrees of stochastic transitivity; simple scalability; the moderate utility theorem of He and
Natenzon (Proposition 3.32); and the triangle axiom.

The library has **198 theorems** (261 declarations). It depends on Mathlib,
`../01_RandomUtility`, `../02_LogitMixtures`, `../05_StochasticRisk`,
`../../RevealedPreferenceTheory/01_Foundations` and
`../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Fechnerian](StrzaleckiFechnerTransitivity/Fechnerian.lean) | 25 | binary choice probabilities, Definition 3.16, its ordinal form (A.1), the Quadruple condition, Richness, Acyclicity |
| [StandardSequences](StrzaleckiFechnerTransitivity/StandardSequences.lean) | 21 | counting steps of a given size under the Quadruple condition and Richness; the Archimedean property |
| [DebreuTheorem](StrzaleckiFechnerTransitivity/DebreuTheorem.lean) | 14 | Theorem 3.21: existence, uniqueness and continuity of Fechnerian representations under Richness |
| [ScottTheorem](StrzaleckiFechnerTransitivity/ScottTheorem.lean) | 10 | Theorem 3.23 for finite sets, Acyclicity implies the Quadruple condition, the infinite counterexample |
| [IdentificationIID](StrzaleckiFechnerTransitivity/IdentificationIID.lean) | 23 | Proposition 3.10, Appendix A.3.2, positive densities, i.i.d. ARU is Fechnerian |
| [FechnerExamples](StrzaleckiFechnerTransitivity/FechnerExamples.lean) | 24 | Examples 3.17 and 3.18, semiorders, Richness and the size of `X`, RU that is not Fechnerian, finite Fechnerian models that are not i.i.d. ARU |
| [DifferenceDecomposition](StrzaleckiFechnerTransitivity/DifferenceDecomposition.lean) | 11 | characteristic function of the difference of two shocks, footnote 7, Example A.2, normal shocks |
| [SameDifferences](StrzaleckiFechnerTransitivity/SameDifferences.lean) | 4 | two symmetric shock distributions with positive densities and the same distribution of differences (footnote 4) |
| [StochasticTransitivity](StrzaleckiFechnerTransitivity/StochasticTransitivity.lean) | 21 | weak, moderate and strong stochastic transitivity, SST⁺ and MST⁺, their implications and counterexamples, the Condorcet paradox, the intransitive dice |
| [SimpleScalability](StrzaleckiFechnerTransitivity/SimpleScalability.lean) | 11 | Definition 3.26, Axioms 3.27-3.29, Proposition 3.30, Fechnerian models as a special case, a simply scalable model that is not Fechnerian |
| [ModerateUtility](StrzaleckiFechnerTransitivity/ModerateUtility.lean) | 23 | moderate utility, Proposition 3.32 for finite sets, the domain of `F`, an infinite counterexample, weak transitivity and semimetrics |
| [TriangleAxiom](StrzaleckiFechnerTransitivity/TriangleAxiom.lean) | 11 | Axiom 3.33, necessity, a six-alternative counterexample to random utility and to extensions with Regularity, what is true for menus with three elements |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
