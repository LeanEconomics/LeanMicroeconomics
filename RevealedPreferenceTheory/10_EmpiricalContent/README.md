# CEEmpiricalContent

A Lean formalisation of Chapter 13 and Section 12.1 of Christopher P. Chambers and Federico
Echenique, *Revealed Preference Theory* (2016): data as relational structures, falsification and
the empirical content of a theory; its axiomatisation by universal negations of conjunctions of
atomic formulas; theories of choice with claims that cannot be falsified; revealed preference
tests derived from certificates for linear systems; and the test for Cournot competition.

The library has **176 theorems** (350 declarations). It depends on Mathlib, `../01_Foundations`
and `../02_AbstractChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [RelationalStructures](CEEmpiricalContent/RelationalStructures.lean) | 31 | languages, structures, data sets, theories, empirical content, UNCAF axioms, Theorem 13.1, Corollary 13.2, binary languages |
| [FirstOrderAxioms](CEEmpiricalContent/FirstOrderAxioms.lean) | 2 | UNCAF axioms are first-order sentences of Mathlib's `FirstOrder.Language` |
| [RationalChoice](CEEmpiricalContent/RationalChoice.lean) | 26 | Popper's swans, rational choice and utility theories, data sets D₁ and D₂, display (13.1), GARP as empirical content |
| [ChoiceTheories](CEEmpiricalContent/ChoiceTheories.lean) | 17 | choice functions as structures, congruence and the weak axiom as UNCAF axioms, Example 13.4 |
| [NonFalsifiableClaims](CEEmpiricalContent/NonFalsifiableClaims.lean) | 38 | rich theories, Theorem 13.5, Corollary 13.6, Proposition 13.7 |
| [StatusQuo](CEEmpiricalContent/StatusQuo.lean) | 12 | choice with a status quo, its UNCAF axioms, Theorem 13.3 |
| [LinearCertificates](CEEmpiricalContent/LinearCertificates.lean) | 24 | restated Lemma 1.13, first-order conditions, Theorems 2.6, 2.8, 2.16, 2.17 from integer certificates |
| [Cournot](CEEmpiricalContent/Cournot.lean) | 16 | the revealed preference test for the Cournot model |
| [PolynomialCertificates](CEEmpiricalContent/PolynomialCertificates.lean) | 10 | ideal, cone and monoid, Theorem 12.1: sufficiency, misprint, linear systems |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
