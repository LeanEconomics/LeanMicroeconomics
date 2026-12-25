# CESocialChoice

A Lean formalisation of Chapter 11 of Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (2016): McGarvey's theorem; unanimity rationalization by a group and by two
agents, with the theorem on transitive orientation of graphs; utilitarian rationalization;
Euclidean and convex preferences of voters; and the rationalization of voting records.

The library has **215 theorems** (282 declarations). It depends on Mathlib, `../01_Foundations`
and `../../MicroeconomicTheory/21_SocialChoice`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [PreferenceAggregation](CESocialChoice/PreferenceAggregation.lean) | 33 | Majority and unanimity rules, McGarvey's theorem with the size of the group, its failure on every infinite set, Condorcet's paradox |
| [UnanimityRationalization](CESocialChoice/UnanimityRationalization.lean) | 22 | Theorem 11.2 with the size of the group and its failure on infinite sets, number of agents, crown relations, Theorem 11.3 (Dushnik-Miller) |
| [TransitiveOrientation](CESocialChoice/TransitiveOrientation.lean) | 24 | Transitive orientation of graphs: forcing classes, triangle lemma, the odd-cycle theorem of Ghouila-Houri and Gilmore-Hoffman on any vertex set |
| [OddIndifferenceCycles](CESocialChoice/OddIndifferenceCycles.lean) | 9 | Theorem 11.4: the printed condition is necessary but not sufficient, corrected theorem on any set |
| [UtilitarianAggregation](CESocialChoice/UtilitarianAggregation.lean) | 14 | Theorem 11.5 (Fishburn): utilitarian rationalizability, over the reals, the rationals and any ordered field |
| [EuclideanProfiles](CESocialChoice/EuclideanProfiles.lean) | 15 | Euclidean rationalizable profiles; the two constructions in the "if" half of Theorem 11.6 |
| [EuclideanRefutation](CESocialChoice/EuclideanRefutation.lean) | 18 | the refuting profile, Theorem 11.6, strict preferences, linear preferences and common placements (p. 173) |
| [EuclideanInversion](CESocialChoice/EuclideanInversion.lean) | 11 | the inversion of p. 166 and footnotes 2 and 3 on affine hulls |
| [ConvexRationalization](CESocialChoice/ConvexRationalization.lean) | 15 | Theorem 11.7 with a complete proof, dimension 0 and the failure on a line |
| [VotingRecords](CESocialChoice/VotingRecords.lean) | 9 | voting records, acyclicity, Proposition 11.8 |
| [VotingConcave](CESocialChoice/VotingConcave.lean) | 16 | Theorem 11.9 (concave, strictly concave, quasiconcave utility), Example 11.10 |
| [VotingEuclidean](CESocialChoice/VotingEuclidean.lean) | 13 | Theorem 11.11 (Euclidean records), Remark 11.12 (linear records) |
| [VotingElections](CESocialChoice/VotingElections.lean) | 16 | elections, Theorem 11.13 with its corrections and an exact criterion |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
