# BorgersDynamicDesign

A Lean formalisation of Chapter 11 of Tilman Börgers, *An Introduction to the Theory of
Mechanism Design* (2015), written by Daniel Krähmer and Roland Strausz: sequential screening of
a buyer who learns the valuation in two steps; the irrelevance of the privacy of the second
signal under regularity, with an example in which it fails; sequential auctions with many buyers
and the handicap auction; the repetition of the static optimum when the type is constant; and
Problems (a)-(d).

The library has **497 theorems** (815 declarations). It depends on Mathlib, `../01_Screening`
and `../../MicroeconomicTheory/23_MechanismDesign`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [SequentialSetup](BorgersDynamicDesign/SequentialSetup.lean) | 46 | The sequential screening model, direct mechanisms, Definitions 11.1-11.3, Proposition 11.2, the model `linModel` |
| [SeqLaw](BorgersDynamicDesign/SeqLaw.lean) | 16 | The joint law of the two types; measurability and integrability |
| [SeqEnvelopeTools](BorgersDynamicDesign/SeqEnvelopeTools.lean) | 4 | Envelope theorems: countable exceptions, integral of the derivative |
| [SeqEnvelope](BorgersDynamicDesign/SeqEnvelope.lean) | 34 | Propositions 11.3, 11.4, 11.5, 11.7, Lemma 11.1, equation (11.3) |
| [SeqImplement](BorgersDynamicDesign/SeqImplement.lean) | 19 | Proposition 11.6, the exact condition for incentive compatibility, a rule that is not increasing in `τ` |
| [SeqRevelation](BorgersDynamicDesign/SeqRevelation.lean) | 11 | Proposition 11.1, the dynamic revelation principle |
| [SeqVirtual](BorgersDynamicDesign/SeqVirtual.lean) | 17 | Equation (11.8), the function `ψ`, Assumption 11.1, the cut-off |
| [SeqOptimal](BorgersDynamicDesign/SeqOptimal.lean) | 18 | Proposition 11.8 and the menu of option contracts |
| [SeqExamples](BorgersDynamicDesign/SeqExamples.lean) | 22 | `linModel` satisfies Assumption 11.1; a model with ties; counterexamples to Proposition 11.8 as printed |
| [SequentialProblems](BorgersDynamicDesign/SequentialProblems.lean) | 14 | Problems 11.5(a) and (b) |
| [SeqStatic](BorgersDynamicDesign/SeqStatic.lean) | 5 | Sequential against static screening |
| [SeqSignals](BorgersDynamicDesign/SeqSignals.lean) | 4 | A payoff-relevant first signal |
| [InformationSignal](BorgersDynamicDesign/InformationSignal.lean) | 22 | The model with an independent, publicly observable signal: feasibility, envelope formula, maximal profit |
| [InformationQuantile](BorgersDynamicDesign/InformationQuantile.lean) | 36 | The signal `γ = F(θ\|τ)`: uniform, independent of `τ`; the quantile function and its derivative |
| [InformationModel](BorgersDynamicDesign/InformationModel.lean) | 20 | The model in terms of `(τ, γ)`, equations (11.13)-(11.17) |
| [Information](BorgersDynamicDesign/Information.lean) | 15 | Propositions 11.9 and 11.10, equations (11.18), (11.19), the text claims on pp. 223-224 |
| [InformationFailure](BorgersDynamicDesign/InformationFailure.lean) | 24 | A model without Assumption 11.1 in which Proposition 11.10 fails |
| [SeqAuctionModel](BorgersDynamicDesign/SeqAuctionModel.lean) | 17 | Sequential mechanisms with several buyers, expected payments, revenue, revelation principle |
| [SeqAuction](BorgersDynamicDesign/SeqAuction.lean) | 21 | Assumption 11.2 and Proposition 11.11 |
| [SeqAuctionExamples](BorgersDynamicDesign/SeqAuctionExamples.lean) | 14 | Instances and counterexamples for Proposition 11.11; the special case of p. 227 is empty |
| [SeqAuctionSignal](BorgersDynamicDesign/SeqAuctionSignal.lean) | 8 | Several buyers with independent signals and supports that may depend on the first type |
| [SeqAuctionHandicap](BorgersDynamicDesign/SeqAuctionHandicap.lean) | 37 | The handicap auction |
| [Repeated](BorgersDynamicDesign/Repeated.lean) | 17 | Section 11.3: definitions, Proposition 11.12, commitment, endnote 1 |
| [RepeatedAuction](BorgersDynamicDesign/RepeatedAuction.lean) | 20 | Section 11.3 with several buyers; second-price auctions with reserve prices |
| [InformationProblemC](BorgersDynamicDesign/InformationProblemC.lean) | 26 | Problem (c): two ex ante types |
| [InformationProblemD](BorgersDynamicDesign/InformationProblemD.lean) | 10 | Problem (d): a private signal that hurts the buyer |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
