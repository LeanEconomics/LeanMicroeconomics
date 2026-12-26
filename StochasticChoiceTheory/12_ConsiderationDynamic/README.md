# StrzaleckiConsiderationDynamic

A Lean formalisation of Chapters 11 and 12 of Tomasz Strzalecki, *Stochastic Choice Theory*
(2025): random consideration sets with independent, correlated and Luce consideration; what they
identify; monotone consideration and elimination by aspects; Markov decision problems with
random shocks, bus engine replacement and patent renewal; and dynamic logit on decision trees,
with its preference for larger menus and for early decisions. The sufficiency of the axioms of
dynamic logit, which the book cites without the full list of axioms, is open.

The library has **255 theorems** (369 declarations). It depends on Mathlib,
`../01_RandomUtility` and `../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [ConsiderationSets](StrzaleckiConsiderationDynamic/ConsiderationSets.lean) | 28 | random consideration sets and Definitions 11.1-11.3, 11.5, 11.7; the general model has no content; independent consideration (pp. 151-153) |
| [ConsiderationRelations](StrzaleckiConsiderationDynamic/ConsiderationRelations.lean) | 20 | sleeping agent, Proposition 11.6 corrected with two counterexamples, monotone consideration contains IRC, CRC and LRC, Remark 11.10 (pp. 152-154) |
| [ConsiderationUniqueness](StrzaleckiConsiderationDynamic/ConsiderationUniqueness.lean) | 37 | Proposition 11.8 (IRC = CRC and LRC) and Proposition 11.9 (uniqueness), smaller domains, counterexamples (p. 153) |
| [MonotoneConsideration](StrzaleckiConsiderationDynamic/MonotoneConsideration.lean) | 9 | revealed preference under monotone consideration: acyclicity and identification by the transitive closure (p. 154) |
| [AttributeConsideration](StrzaleckiConsiderationDynamic/AttributeConsideration.lean) | 5 | random consideration with attributes, averaged choice probabilities, asymmetric partial derivatives (pp. 154-155) |
| [EliminationByAspects](StrzaleckiConsiderationDynamic/EliminationByAspects.lean) | 11 | elimination by aspects is well defined and is a random utility model (p. 156) |
| [ShockDifferences](StrzaleckiConsiderationDynamic/ShockDifferences.lean) | 44 | i.i.d. shocks: differences, expected gain of a second alternative, scaling, existence, Gumbel log-sum formula |
| [DecisionTrees](StrzaleckiConsiderationDynamic/DecisionTrees.lean) | 15 | additive dynamic random utility and dynamic logit on decision trees, Axioms 12.3 and 12.4, identification (pp. 161-162) |
| [UniformShocks](StrzaleckiConsiderationDynamic/UniformShocks.lean) | 9 | uniform shocks: Recursivity fails outside the TIEV family (p. 162) |
| [TimingOfDecisions](StrzaleckiConsiderationDynamic/TimingOfDecisions.lean) | 30 | Propositions 12.5 and 12.6, option value of normal shocks, early and late decisions, mixtures (pp. 162-165) |
| [PanelData](StrzaleckiConsiderationDynamic/PanelData.lean) | 4 | permanent unobserved heterogeneity: spurious dependence, conditional logit argument (p. 157) |
| [MarkovDecision](StrzaleckiConsiderationDynamic/MarkovDecision.lean) | 28 | Markov decision problems with private shocks: value function, choice probabilities, identification (pp. 158-161) |
| [BusEngine](StrzaleckiConsiderationDynamic/BusEngine.lean) | 6 | Example 12.1, bus engine replacement (p. 159) |
| [PatentRenewal](StrzaleckiConsiderationDynamic/PatentRenewal.lean) | 9 | Example 12.2, patent renewal: thresholds and counterexamples (p. 160) |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
