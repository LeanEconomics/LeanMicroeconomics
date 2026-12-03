# SocialChoiceEfficiency

This is the independent `Volume1/08_SocialChoiceEfficiency` proof project in Kreps Foundations.
It develops Chapter 8, “Social Choice and Efficiency”, pp. 166–196.

**Status — source coverage complete.** The library covers all numbered results, Problems
8.1–8.11, literal examples and mathematical remarks inventoried in the
[source map](docs/source-map.md). It includes Arrow, restricted-domain voting, finite and
compact Pareto existence, welfare selection and supporting weights, full syndicate theory,
all five risk-sharing conclusions and the exact logarithmic resource-division solution.
The [corrections](docs/corrections.md) make the printed IIA convention, nonempty-set condition
and uniqueness qualification explicit.

The library uses the pinned Lean and Mathlib `v4.34.0` environment. Earlier Kreps and MWG
proofs are attributed local copies in `Kreps.SocialChoiceEfficiency`. The
[third-party notices](THIRD_PARTY_NOTICES.md) identify their source revision. The
[corrections](docs/corrections.md) explain the printed IIA condition and empty-menu issue.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Basic](SocialChoiceEfficiency/Basic.lean) | 5 | Attributed Chapter 1 definitions of rationality, strict preference and utility. |
| [StrictPreference](SocialChoiceEfficiency/StrictPreference.lean) | 12 | Attributed Chapter 1 strict and weak transitivity and indifference laws. |
| [Pareto](SocialChoiceEfficiency/Pareto.lean) | 9 | Definition 8.6, Proposition 8.7, finite 8.8 and welfare-maximization 8.9. |
| [ParetoSeparation](SocialChoiceEfficiency/ParetoSeparation.lean) | 4 | Selected MWG separation proof, extended to weak Pareto frontiers. |
| [UtilityPossibilities](SocialChoiceEfficiency/UtilityPossibilities.lean) | 5 | Both parts of Proposition 8.10 and positive-weight efficiency. |
| [Syndicates](SocialChoiceEfficiency/Syndicates.lean) | 7 | All optional syndicate constraints, convexity, concavity and participation. |
| [StatewiseSharing](SocialChoiceEfficiency/StatewiseSharing.lean) | 6 | Statewise optimization equivalence and common-belief fixed-weight invariance. |
| [SharingTransfers](SocialChoiceEfficiency/SharingTransfers.lean) | 8 | Transfers, zero weights and efficiency with nonnegative consumption. |
| [SharingEfficiency](SocialChoiceEfficiency/SharingEfficiency.lean) | 5 | Weak versus strong efficiency and strict improvement for every household. |
| [SharingResources](SocialChoiceEfficiency/SharingResources.lean) | 3 | Weighted optimal and efficient sharing exhaust state resources. |
| [SharingCalculus](SocialChoiceEfficiency/SharingCalculus.lean) | 4 | Concave tangent bounds and derivatives of sharing transfers. |
| [SharingFirstOrder](SocialChoiceEfficiency/SharingFirstOrder.lean) | 6 | Necessary and sufficient statewise first-order conditions. |
| [CommonBeliefs](SocialChoiceEfficiency/CommonBeliefs.lean) | 2 | Full efficient-frontier invariance to common positive beliefs. |
| [SharingOptimality](SocialChoiceEfficiency/SharingOptimality.lean) | 2 | Primitive-assumption first-order characterization of the whole frontier. |
| [CARAUtility](SocialChoiceEfficiency/CARAUtility.lean) | 3 | Attributed exponential utility and analytic properties from Chapter 6. |
| [AffineSharing](SocialChoiceEfficiency/AffineSharing.lean) | 1 | Algebraic derivation of risk-tolerance-proportional slopes. |
| [PreferenceRelations](SocialChoiceEfficiency/PreferenceRelations.lean) | 2 | Selected MWG Chapter 1 preference lemmas and Condorcet ranks. |
| [Aggregation](SocialChoiceEfficiency/Aggregation.lean) | 23 | Attributed MWG Chapter 21 profiles, rational domains, IIA and vote counts. |
| [Arrow](SocialChoiceEfficiency/Arrow.lean) | 17 | Attributed full decisive-coalition proof of Arrow, including indifference cases. |
| [Borda](SocialChoiceEfficiency/Borda.lean) | 15 | Attributed Borda aggregation and finite voting calculations. |
| [CARASharing](SocialChoiceEfficiency/CARASharing.lean) | 2 | Both directions of the exact CARA efficient-sharing characterization. |
| [WeakRationality](SocialChoiceEfficiency/WeakRationality.lean) | 15 | Attributed acyclicity and restricted-domain prerequisites. |
| [SinglePeaked](SocialChoiceEfficiency/SinglePeaked.lean) | 21 | Attributed finite-menu and median-voter proof infrastructure. |
| [SinglePeakedDomain](SocialChoiceEfficiency/SinglePeakedDomain.lean) | 6 | Kreps no-valley definition and Proposition 8.5 on arbitrary ordered domains. |
| [CompactPareto](SocialChoiceEfficiency/CompactPareto.lean) | 5 | Compact nonempty Pareto-frontier existence by sequential maximization. |
| [DiscontinuousWelfare](SocialChoiceEfficiency/DiscontinuousWelfare.lean) | 3 | An infinite-domain efficient point requiring a discontinuous selector. |
| [EndowmentInvariance](SocialChoiceEfficiency/EndowmentInvariance.lean) | 2 | Inverse change of variables and total-endowment frontier invariance. |
| [Figure81](SocialChoiceEfficiency/Figure81.lean) | 7 | All dominance pairs, frontier, both selection orders and policy comparison. |
| [RiskNeutralDisagreement](SocialChoiceEfficiency/RiskNeutralDisagreement.lean) | 2 | General nonexistence with disagreeing risk-neutral members. |
| [InsufficientConcavity](SocialChoiceEfficiency/InsufficientConcavity.lean) | 5 | Smooth strictly concave nonexistence example with positive normalized beliefs. |
| [SequentialDictatorship](SocialChoiceEfficiency/SequentialDictatorship.lean) | 3 | Selected MWG proofs of sequential dictatorship properties. |
| [SocialPreference](SocialChoiceEfficiency/SocialPreference.lean) | 5 | Literal Definition 8.2, Proposition 8.3, Problems 8.1(a) and 8.1(b). |
| [KrepsBorda](SocialChoiceEfficiency/KrepsBorda.lean) | 5 | Exact score convention, six-state tie example, anonymity and nondictatorship. |
| [LiteralExamples](SocialChoiceEfficiency/LiteralExamples.lean) | 8 | Printed Condorcet and Borda profiles, pillow bet and IIA counterexample. |
| [LogDivision](SocialChoiceEfficiency/LogDivision.lean) | 5 | Exact global solution of the literal log-utility Problem 8.11. |
| [MajorityProperties](SocialChoiceEfficiency/MajorityProperties.lean) | 7 | Full printed majority properties, two alternatives and weighted dictatorship. |
| [PillowBet](SocialChoiceEfficiency/PillowBet.lean) | 3 | Literal subjective probabilities, strict ex ante Pareto gain and realized cost. |
| [RiskNeutralSharing](SocialChoiceEfficiency/RiskNeutralSharing.lean) | 7 | Risk-neutral absorption with household-specific optional bounds. |
| [SharingExistence](SocialChoiceEfficiency/SharingExistence.lean) | 7 | Compact nonnegative domains and existence of weighted optimal sharing. |
| [SharingUniqueness](SocialChoiceEfficiency/SharingUniqueness.lean) | 2 | At most one optimum when all but possibly one utility is strictly concave. |
| [VotingExercises](SocialChoiceEfficiency/VotingExercises.lean) | 9 | Full-sequence counterexample and exact plurality-versus-majority exercise. |
| [WeightNormalization](SocialChoiceEfficiency/WeightNormalization.lean) | 2 | Positive scaling and normalization of welfare weights. |
| [WelfareConstruction](SocialChoiceEfficiency/WelfareConstruction.lean) | 11 | Explicit strictly increasing welfare selectors and finite continuous refinement. |
| [WelfareGeometry](SocialChoiceEfficiency/WelfareGeometry.lean) | 6 | Nonconvex utility images and unsupported efficient points. |
| [ZeroWeightExample](SocialChoiceEfficiency/ZeroWeightExample.lean) | 5 | Necessary zero weight and inefficient tied maxima at a flat frontier. |

The current checkpoint passes the full build, fresh source elaboration and axiom audit
for **292 theorems and 417 declarations across 45 modules**, together with all 14 verifier
regression tests. Counts include supporting results copied from earlier chapters. The generated
[verification record](verification/verification.json) identifies the checked source snapshot.

## Build and verify

From this chapter directory, run the following commands.

```sh
lake build
python -m unittest discover -s scripts -p 'test_*.py' -v
python scripts/verify.py
```
