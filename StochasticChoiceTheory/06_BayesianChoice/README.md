# StrzaleckiBayesianChoice

A Lean formalisation of Chapter 5 of Tomasz Strzalecki, *Stochastic Choice Theory* (2025),
without Section 5.3: choice of a Bayesian agent who observes a signal, its equivalence with
random utility (Proposition 5.4), Obedience (5.6), accuracy in perceptual tasks (5.9), normal
signals and the Thurstone model, menu-dependent information (Theorem 5.27), and Blackwell's
theorem for finite experiments (Appendix A.6.4). Theorem 5.27 is false for infinite sets of
alternatives; a counterexample on the natural numbers is proved.

The library has **220 theorems** (331 declarations). It depends on Mathlib and on the projects
listed in `lakefile.toml`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Experiments](StrzaleckiBayesianChoice/Experiments.lean) | 36 | Beliefs, experiments with finitely many messages, Bayes' rule (5.1), distributions over posteriors with finite support, the martingale property, the value of a menu, an experiment and information |
| [Blackwell](StrzaleckiBayesianChoice/Blackwell.lean) | 20 | Garblings, dilations, achievable payoff profiles and Blackwell's theorem A.6.4 for finite signal spaces |
| [BayesModel](StrzaleckiBayesianChoice/BayesModel.lean) | 27 | Posteriors as Markov kernels for general states and messages, Bayes' rule for densities, Definitions 5.1-5.3 |
| [BayesEquivalence](StrzaleckiBayesianChoice/BayesEquivalence.lean) | 9 | Proposition 5.4: random utility, average Bayes, rational expectations and distributions over posteriors are equivalent; the averaged tie-breaker |
| [Obedience](StrzaleckiBayesianChoice/Obedience.lean) | 17 | The revealed posterior, Condition 5.5, Proposition 5.6 and what it needs, gluing messages together |
| [HiringExample](StrzaleckiBayesianChoice/HiringExample.lean) | 16 | The recruiter: posteriors, choices, distributions over posteriors, and Blackwell's order of the symmetric experiments (footnote 3) |
| [Accuracy](StrzaleckiBayesianChoice/Accuracy.lean) | 13 | Axioms 5.7 and 5.8, the threshold inequalities (5.2) and (5.3), and Proposition 5.9 (Rambachan) with corrections |
| [CharacterRecognition](StrzaleckiBayesianChoice/CharacterRecognition.lean) | 9 | Signal detection: the likelihood ratio rule and frequency-dependence |
| [NormalUpdating](StrzaleckiBayesianChoice/NormalUpdating.lean) | 22 | Bayes' rule for normal distributions, the laws of the message and of the posterior mean, two independent components |
| [PerceptionThurstone](StrzaleckiBayesianChoice/PerceptionThurstone.lean) | 19 | Thurstone's law of comparative judgment from Bayes' rule, asymmetric priors, opting out |
| [MenuInformation](StrzaleckiBayesianChoice/MenuInformation.lean) | 12 | Definition 5.26 corrected, Example 5.25, the necessity part of Theorem 5.27, Obedience on every menu |
| [MenuInformationTheorem](StrzaleckiBayesianChoice/MenuInformationTheorem.lean) | 14 | Safonov's Theorem 5.27 for finite sets of alternatives, and under Positivity for all sets |
| [MenuInformationCounterexample](StrzaleckiBayesianChoice/MenuInformationCounterexample.lean) | 6 | Theorem 5.27 fails for a countably infinite set of alternatives |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
