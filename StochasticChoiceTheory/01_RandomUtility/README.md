# StrzaleckiRandomUtility

A Lean formalisation of Chapters 1 and 2 of Tomasz Strzalecki, *Stochastic Choice Theory*
(2025): stochastic choice functions; random utility as a distribution over preferences or over
utility functions; ties and tie-breaking; additive random utility, logit and probit; regularity,
supermodularity and the Block-Marschak inequalities; the equivalence of random utility,
coherency and the axiom of revealed stochastic preference; and what choice frequencies identify.

The library has **271 theorems** (364 declarations). It depends on Mathlib,
`../../RevealedPreferenceTheory/01_Foundations` and
`../../RevealedPreferenceTheory/05_StochasticChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [StochasticChoice](StrzaleckiRandomUtility/StochasticChoice.lean) | 31 | menus, stochastic choice functions, preference, utility and random utility representations, ties, additive random utility, positivity |
| [RandomUtilityForms](StrzaleckiRandomUtility/RandomUtilityForms.lean) | 18 | Proposition 1.9, discrete distributions, one menu, menu-dependent distributions, countable sets |
| [DeterministicChoice](StrzaleckiRandomUtility/DeterministicChoice.lean) | 12 | Sen's α, Propositions 1.2 and 1.3, choice correspondences, utility functions |
| [TieBreaking](StrzaleckiRandomUtility/TieBreaking.lean) | 27 | uniform and Gul-Pesendorfer tie-breaking, Proposition 1.10, two notions of a tie |
| [IndependentShocks](StrzaleckiRandomUtility/IndependentShocks.lean) | 9 | independent shocks with densities, positive densities, the Gumbel density |
| [AdditiveUtility](StrzaleckiRandomUtility/AdditiveUtility.lean) | 22 | Proposition 1.12, logit, probit, positivity, Example A.1 |
| [ComparativeJudgment](StrzaleckiRandomUtility/ComparativeJudgment.lean) | 24 | Example 1.15: Thurstone's model, S-shape, diminishing sensitivity, probit in payoffs |
| [SocialSurplus](StrzaleckiRandomUtility/SocialSurplus.lean) | 6 | social surplus and the value of a menu with mistakes |
| [Regularity](StrzaleckiRandomUtility/Regularity.lean) | 13 | Regularity, Sen's α for deterministic choice, Proposition 2.2, Examples 2.4 and 2.5 |
| [AxiomsBlockMarschak](StrzaleckiRandomUtility/AxiomsBlockMarschak.lean) | 22 | partitions by the events `N(x, A)`, Supermodularity, Möbius inversion, Block-Marschak polynomials, equation (2.1), Theorem 2.9 |
| [SmallSets](StrzaleckiRandomUtility/SmallSets.lean) | 16 | Propositions 2.3, 2.7 and 2.13; four and five alternatives |
| [AxiomsCoherency](StrzaleckiRandomUtility/AxiomsCoherency.lean) | 15 | ARSP, Coherency, random utility on a family of menus, Theorem 2.12, the convex hull form |
| [AxiomsConvexHull](StrzaleckiRandomUtility/AxiomsConvexHull.lean) | 5 | the criterion for convex hulls with a maximum, and where it fails |
| [IdentificationPreferences](StrzaleckiRandomUtility/IdentificationPreferences.lean) | 24 | Example 2.14, Proposition 2.15, the events `N*(x, A)`, and the uniqueness results of footnote 3 |
| [IdentificationAdditive](StrzaleckiRandomUtility/IdentificationAdditive.lean) | 18 | utilities are not identified, corrected Proposition 2.16 and its counterexamples |
| [IdentificationCommonShock](StrzaleckiRandomUtility/IdentificationCommonShock.lean) | 9 | corrected Proposition 2.17, correlation through a common shock |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
