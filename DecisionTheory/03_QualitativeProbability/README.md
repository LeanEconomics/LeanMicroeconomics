# GilboaQualitativeProbability

A Lean formalisation of Sections 11.4.1, 11.4.2 and 11.7 of Itzhak Gilboa, *Theory of Decision
under Uncertainty*. The source is the lecture-notes draft of 22 July 2008, not the edition
published in 2009; page numbers are those of the draft. The project contains finitely additive
probabilities on all subsets of a set, the three notions of non-atomicity, Savage's theorem that
a qualitative probability with small partitions is represented by a unique non-atomic finitely
additive probability, and de Finetti's conjecture: true for at most four states, false for five.

The library has **236 theorems** (326 declarations). It depends on Mathlib and on
`../../Volume1/05_ChoiceUnderUncertainty` and `../../RevealedPreferenceTheory/01_Foundations`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Charges](GilboaQualitativeProbability/Charges.lean) | 19 | Finitely additive probabilities, σ-additivity, σ-algebras; σ-additivity as continuity along increasing sequences; comparison with the definition in Kreps |
| [NonAtomicity](GilboaQualitativeProbability/NonAtomicity.lean) | 16 | The three definitions of non-atomicity, all implications between them, partitions with prescribed probabilities, Sierpinski's theorem for σ-additive probabilities |
| [UltrafilterDensity](GilboaQualitativeProbability/UltrafilterDensity.lean) | 13 | A finitely additive, non-atomic probability on all subsets of the natural numbers (density along an ultrafilter); such a probability exists on `S` iff `S` is infinite |
| [NonAtomicExamples](GilboaQualitativeProbability/NonAtomicExamples.lean) | 7 | Counterexamples: the three definitions of non-atomicity differ under finite additivity |
| [LebesgueMeasures](GilboaQualitativeProbability/LebesgueMeasures.lean) | 10 | Vitali's impossibility, Lebesgue measure, finitely additive extension to all subsets and its non-atomicity |
| [FiniteIntegral](GilboaQualitativeProbability/FiniteIntegral.lean) | 27 | Integral of bounded functions for a finitely additive probability, its properties, and the failure of Fubini's theorem |
| [DescribableEvents](GilboaQualitativeProbability/DescribableEvents.lean) | 3 | Events described by countable or finite combinations of propositions are not all subsets of the state space |
| [QualitativeBasics](GilboaQualitativeProbability/QualitativeBasics.lean) | 23 | Qualitative probability, representation (20), almost agreement (21), P6 for events, fineness, tightness and their calculus |
| [SavageRepresentation](GilboaQualitativeProbability/SavageRepresentation.lean) | 35 | The representation theorem: a qualitative probability with P6 has a unique representing probability, and it is non-atomic; converse |
| [RepresentationStrategy](GilboaQualitativeProbability/RepresentationStrategy.lean) | 18 | The steps of the book's proof sketch: equivalent halves, dyadic partitions, unions of k cells, brackets and the unique value μ(B) |
| [LexicographicExamples](GilboaQualitativeProbability/LexicographicExamples.lean) | 12 | Qualitative probabilities with a unique almost agreeing probability and no representation: fine not tight, tight not fine, neither |
| [SavageAxioms](GilboaQualitativeProbability/SavageAxioms.lean) | 19 | Axioms P1-P7, bets, the qualitative probability of bets, and the equivalences for two outcomes |
| [FourStates](GilboaQualitativeProbability/FourStates.lean) | 14 | Every qualitative probability on at most four states has a representing probability |
| [FiveStates](GilboaQualitativeProbability/FiveStates.lean) | 7 | A qualitative probability on five states without a representing probability; exact scope of de Finetti's conjecture |
| [FiniteStates](GilboaQualitativeProbability/FiniteStates.lean) | 11 | Necessary and sufficient condition for representability on a finite set, the finitely many inequalities, and non-uniqueness |
| [MonotoneContinuity](GilboaQualitativeProbability/MonotoneContinuity.lean) | 2 | Monotone continuity of the comparison of events is equivalent to σ-additivity of a non-atomic representation |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
