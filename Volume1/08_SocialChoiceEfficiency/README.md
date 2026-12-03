# SocialChoiceEfficiency

This is the independent `Volume1/08_SocialChoiceEfficiency` proof project in Kreps Foundations.
It develops Chapter 8, “Social Choice and Efficiency”, pp. 166–196.

**Status — partial development.** The current library covers Arrow’s theorem, the exact
single-peaked majority result, Pareto dominance and finite-menu efficiency, increasing
welfare maximization, supporting welfare weights, and selected literal examples.
The [source map](docs/source-map.md) lists the remaining obligations, including compact-menu
existence, syndicate theory and exercises. Chapter 8 is not complete.

The library uses the pinned Lean and Mathlib `v4.34.0` environment. Earlier Kreps and MWG
proofs are attributed local copies in `Kreps.SocialChoiceEfficiency`. The
[third-party notices](THIRD_PARTY_NOTICES.md) identify their source revision. The
[corrections](docs/corrections.md) explain the printed IIA condition and empty-menu issue.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](SocialChoiceEfficiency/Basic.lean) | 5 | Attributed Chapter 1 definitions of rationality, strict preference and utility. |
| [StrictPreference](SocialChoiceEfficiency/StrictPreference.lean) | 12 | Attributed Chapter 1 strict and weak transitivity and indifference laws. |
| [PreferenceRelations](SocialChoiceEfficiency/PreferenceRelations.lean) | 2 | Selected MWG Chapter 1 preference lemmas and Condorcet ranks. |
| [Aggregation](SocialChoiceEfficiency/Aggregation.lean) | 23 | Attributed MWG Chapter 21 profiles, rational domains, IIA and vote counts. |
| [Arrow](SocialChoiceEfficiency/Arrow.lean) | 17 | Attributed full decisive-coalition proof of Arrow, including indifference cases. |
| [Borda](SocialChoiceEfficiency/Borda.lean) | 15 | Attributed Borda aggregation and finite voting calculations. |
| [WeakRationality](SocialChoiceEfficiency/WeakRationality.lean) | 15 | Attributed acyclicity and restricted-domain prerequisites. |
| [SinglePeaked](SocialChoiceEfficiency/SinglePeaked.lean) | 21 | Attributed finite-menu and median-voter proof infrastructure. |
| [SinglePeakedDomain](SocialChoiceEfficiency/SinglePeakedDomain.lean) | 6 | Kreps no-valley definition and Proposition 8.5 on arbitrary ordered domains. |
| [SequentialDictatorship](SocialChoiceEfficiency/SequentialDictatorship.lean) | 3 | Selected MWG proofs of sequential dictatorship properties. |
| [SocialPreference](SocialChoiceEfficiency/SocialPreference.lean) | 5 | Literal Definition 8.2, Proposition 8.3, Problems 8.1(a) and 8.1(b). |
| [LiteralExamples](SocialChoiceEfficiency/LiteralExamples.lean) | 8 | Printed Condorcet and Borda profiles, pillow bet and IIA counterexample. |
| [Pareto](SocialChoiceEfficiency/Pareto.lean) | 9 | Definition 8.6, Proposition 8.7, finite 8.8 and welfare-maximization 8.9. |
| [ParetoSeparation](SocialChoiceEfficiency/ParetoSeparation.lean) | 3 | Selected finite-dimensional separation proof from MWG Chapter 16. |
| [UtilityPossibilities](SocialChoiceEfficiency/UtilityPossibilities.lean) | 5 | Both parts of Proposition 8.10 and positive-weight efficiency. |

The current checkpoint passes the full build, fresh source elaboration and axiom audit
for **149 theorems and 239 declarations across 15 modules**, together with all 14 verifier
regression tests. Counts include supporting results copied from earlier chapters. The generated
[verification record](verification/verification.json) identifies the checked source snapshot.

## Build and verify

From this chapter directory, run the following commands.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```
