# StrzaleckiRationalInattention

A Lean formalisation of Chapter 6 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025), for
finite sets of states: active learning, the logit rule under mutual information costs (Lemma
6.6, with corrected uniqueness), posterior separable and uniformly posterior separable costs
with complete proofs of both directions of Propositions 6.10 and 6.12, prior dependence (6.11),
and the characterisation of active learning by Obedience and the condition NIAC (Theorem 6.14)
for any collection of menus.

The library has **325 theorems** (426 declarations). It depends on Mathlib and on the projects
listed in `lakefile.toml`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Laws](StrzaleckiRationalInattention/Laws.lean) | 50 | Laws of posteriors on the simplex: compactness, means, `p ⊕ β`, the order of informativeness, approximation by finite laws |
| [Costs](StrzaleckiRationalInattention/Costs.lean) | 30 | Constraint and cost form; value of information (6.1), (6.2); cost functions, prior independence; problem (6.3), existence, normalizations, passive learning |
| [Separable](StrzaleckiRationalInattention/Separable.lean) | 18 | UPS and PS costs with corrected signs; indifference to randomization and to sequential learning; compound experiments |
| [SeparableTheorems](StrzaleckiRationalInattention/SeparableTheorems.lean) | 26 | Propositions 6.10 and 6.12, both directions |
| [PriorDependence](StrzaleckiRationalInattention/PriorDependence.lean) | 26 | Proposition 6.11 and Appendix A.6.1; the conditions needed in Propositions 6.10 and 6.12 |
| [RelativeEntropy](StrzaleckiRationalInattention/RelativeEntropy.lean) | 5 | Relative entropy of two vectors and Gibbs' inequality |
| [MutualInformation](StrzaleckiRationalInattention/MutualInformation.lean) | 15 | Entropy, Definition 6.5, equation (6.4), mutual information as a UPS cost |
| [LogitRule](StrzaleckiRationalInattention/LogitRule.lean) | 20 | Problem (6.5), the logit rule (6.6), existence and uniqueness of solutions, the Blahut-Arimoto step |
| [MessageLaws](StrzaleckiRationalInattention/MessageLaws.lean) | 16 | Arbitrary message spaces, equation (6.3), Definition 6.4, action recommendations |
| [MutualInformationChoice](StrzaleckiRationalInattention/MutualInformationChoice.lean) | 21 | Lemma 6.6, its corrected uniqueness, and the counterexamples to the printed form |
| [Examples](StrzaleckiRationalInattention/Examples.lean) | 26 | Examples 6.1 and 6.2; regions without demand for information |
| [WeightPerception](StrzaleckiRationalInattention/WeightPerception.lean) | 4 | Example 6.7, the step function for the weight perception task |
| [PriorIndependentCosts](StrzaleckiRationalInattention/PriorIndependentCosts.lean) | 23 | Costs of experiments, channel capacity, likelihood-separable costs |
| [RelativeEntropyCosts](StrzaleckiRationalInattention/RelativeEntropyCosts.lean) | 24 | Weighted relative entropy, constant marginal cost, total information |
| [ActiveLearning](StrzaleckiRationalInattention/ActiveLearning.lean) | 21 | Revealed laws of posteriors, NIAC, Theorem 6.14 with a convex cost, NIAC across priors, what the theorem needs |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
