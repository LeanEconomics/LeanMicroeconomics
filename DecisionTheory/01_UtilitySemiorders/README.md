# GilboaUtilitySemiorders

A Lean formalisation of Chapter 7 of Itzhak Gilboa, *Theory of Decision under Uncertainty*. The
source is the lecture-notes draft of 22 July 2008, not the edition published in 2009; page and
theorem numbers are those of the draft. The project contains Theorem 1 (a utility function
exists if and only if the preference is a weak order with a countable separating set), Theorem 2
(Luce's theorem on semi-orders, for finite sets) with a utility function that also represents
the indirect preference, and the uniqueness of utility measured in just-noticeable differences.

The library has **130 theorems** (171 declarations). It depends on Mathlib and on
`../../Volume1/01_ChoicePreferenceUtility`; `lakefile.toml` also lists two projects that the
documentation refers to.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [CantorTheorem](GilboaUtilitySemiorders/CantorTheorem.lean) | 23 | Theorem 1: axiom C3, formula (12), necessity by the corrected sequences, uniqueness, and the counterexample to the step on p. 80 |
| [UtilityClaims](GilboaUtilitySemiorders/UtilityClaims.lean) | 17 | claims around Theorem 1: countable sets, Debreu's example, continuity, classes of equivalent alternatives, the finite proofs and why they stop, concavity, cycles |
| [Semiorders](GilboaUtilitySemiorders/Semiorders.lean) | 30 | axioms L1-L4, their necessity and relations, Pareto domination, separating examples, indirect preference `Q` as the strict part of a weak order |
| [LuceTheorem](GilboaUtilitySemiorders/LuceTheorem.lean) | 16 | Theorem 2 with a utility that also represents `Q`, Fishburn's interval relations, formula (14), the two difficulties on infinite sets |
| [JndUniqueness](GilboaUtilitySemiorders/JndUniqueness.lean) | 25 | uniqueness with one just noticeable difference: integer steps, the bound of one step, the exact degree of freedom, counting steps |
| [JndFamilies](GilboaUtilitySemiorders/JndFamilies.lean) | 10 | uniqueness up to positive affine transformations with arbitrarily small just noticeable differences, the counterexample to p. 100, choice probabilities |
| [Psychophysics](GilboaUtilitySemiorders/Psychophysics.lean) | 9 | Weber's law, the cups of coffee, proximity relations, just noticeable differences of money, Bernoulli's logarithm |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
