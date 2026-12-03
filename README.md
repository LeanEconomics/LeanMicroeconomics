# Kreps Foundations in Lean

A chapter-by-chapter formalization of David M. Kreps, *Microeconomic Foundations I:
Choice and Competitive Markets*. The [proposal](PROPOSAL-KrepsFoundations.md) specifies
all sixteen chapters and eight appendices, following
[LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming).
The repository also follows the mathematical and provenance practices of
[LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics);
[PROVENANCE.md](PROVENANCE.md) records the inspected revisions and convention choices.

Each chapter is an independent Lean/Mathlib project pinned to `v4.34.0`, with source
maps, corrections and fresh proof audits. Under `Volume1/`, each directory starts with
its two-digit chapter number. The Lake package and Lean imports use the name after the
underscore, for example `import ChoicePreferenceUtility` for Chapter 1.

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [Volume1/01_ChoicePreferenceUtility](Volume1/01_ChoicePreferenceUtility/README.md) | 1. Choice, Preference, and Utility | 263 theorems / 387 declarations; fresh audit passed | [Chapter overview](Volume1/01_ChoicePreferenceUtility/README.md) |
| [Volume1/02_PreferenceProperties](Volume1/02_PreferenceProperties/README.md) | 2. Structural Properties of Preferences and Utility Functions | 1064 theorems / 1378 declarations; fresh audit passed | [Chapter overview](Volume1/02_PreferenceProperties/README.md) |
| [Volume1/03_ConsumerDemand](Volume1/03_ConsumerDemand/README.md) | 3. Basics of Consumer Demand | 455 theorems / 615 declarations; fresh audit passed | [Chapter overview](Volume1/03_ConsumerDemand/README.md) |
| [Volume1/04_RevealedPreference](Volume1/04_RevealedPreference/README.md) | 4. Revealed Preference and Afriat’s Theorem | 137 theorems / 192 declarations; fresh audit passed | [Chapter overview](Volume1/04_RevealedPreference/README.md) |
| [Volume1/05_ChoiceUnderUncertainty](Volume1/05_ChoiceUnderUncertainty/README.md) | 5. Choice under Uncertainty | 276 theorems / 415 declarations; fresh audit passed | [Chapter overview](Volume1/05_ChoiceUnderUncertainty/README.md) |
| [Volume1/06_UtilityForMoney](Volume1/06_UtilityForMoney/README.md) | 6. Utility for Money | 458 theorems / 629 declarations; fresh audit passed | [Chapter overview](Volume1/06_UtilityForMoney/README.md) |
| [Volume1/07_DynamicChoice](Volume1/07_DynamicChoice/README.md) | 7. Dynamic Choice (in progress) | 266 theorems / 394 declarations; fresh audit passed | [Chapter overview](Volume1/07_DynamicChoice/README.md) |
| [Volume1/08_SocialChoiceEfficiency](Volume1/08_SocialChoiceEfficiency/README.md) | 8. Social Choice and Efficiency | 292 theorems / 417 declarations; fresh audit passed | [Chapter overview](Volume1/08_SocialChoiceEfficiency/README.md) |
| [Volume1/09_CompetitiveFirms](Volume1/09_CompetitiveFirms/README.md) | 9. Competitive and Profit-Maximizing Firms (in progress) | 806 theorems / 1067 declarations; fresh audit passed | [Chapter overview](Volume1/09_CompetitiveFirms/README.md) |
| [Volume1/10_ExpenditureMinimization](Volume1/10_ExpenditureMinimization/README.md) | 10. The Expenditure-Minimization Problem | 746 theorems / 988 declarations; fresh audit passed | [Chapter overview](Volume1/10_ExpenditureMinimization/README.md) |
| [Volume1/11_ClassicDemandTheory](Volume1/11_ClassicDemandTheory/README.md) | 11. Classic Demand Theory (in progress) | 750 theorems / 1016 declarations; fresh audit passed | [Chapter overview](Volume1/11_ClassicDemandTheory/README.md) |
| [Volume1/12_ProducerConsumerSurplus](Volume1/12_ProducerConsumerSurplus/README.md) | 12. Producer and Consumer Surplus | 787 theorems / 1053 declarations; fresh audit passed | [Chapter overview](Volume1/12_ProducerConsumerSurplus/README.md) |
| [Volume1/13_Aggregation](Volume1/13_Aggregation/README.md) | 13. Aggregation (in progress) | 637 theorems / 864 declarations; fresh audit passed | [Chapter overview](Volume1/13_Aggregation/README.md) |
| [Volume1/14_GeneralEquilibrium](Volume1/14_GeneralEquilibrium/README.md) | 14. General Equilibrium (in progress) | 144 theorems / 215 declarations; fresh audit passed | [Chapter overview](Volume1/14_GeneralEquilibrium/README.md) |
| [Volume1/15_EfficiencyAndCore](Volume1/15_EfficiencyAndCore/README.md) | 15. General Equilibrium, Efficiency, and the Core (in progress) | 283 theorems / 474 declarations; fresh audit passed | [Chapter overview](Volume1/15_EfficiencyAndCore/README.md) |
| [Volume1/16_TimeAndUncertainty](Volume1/16_TimeAndUncertainty/README.md) | 16. Time and Uncertainty (in progress) | 120 theorems / 228 declarations; fresh audit passed | [Chapter overview](Volume1/16_TimeAndUncertainty/README.md) |

Counts cover each complete independent project, including attributed local prerequisites.
Declarations include theorems, definitions and generated structure constants. Chapter
overviews and source maps give the breakdown and precise chapter/appendix coverage.

Chapters 1–6 are complete within the scope recorded in their source maps, including
their mathematical exercises, examples and documented corrections. Chapters 5–6
passed source review, full builds, fresh compilation and all declaration axiom
audits on 2026-11-07. The appendix inventories record the foundations covered
by each project. Chapters 8, 10 and 12 also completed their source inventories and fresh audits
on 2026-12-03. Chapters 7, 9, 11 and 13–16 have audited partial checkpoints, with open results
and exercises listed in their source maps. Parallel development continues toward full coverage.
An audit establishes the listed proofs' validity. Complete source coverage requires closing
the remaining entries in each chapter's inventory.

The chapters build on one another through attributed local copies of earlier foundations,
while retaining independent Lake projects. The [cross-chapter checks](consistency/README.md)
compare those copies and jointly compile the sixteen implemented libraries with explicit
compatibility proofs. These connect Afriat rationalization to consumer demand and bundle lotteries
to preferences over income after optimal consumption. They also connect menu and social
preferences to Chapter 1, cost minimization to Hicksian demand, and expenditure to
Chapter 3's original indirect utility. Further bridges connect Chapter 10 to the
local derivatives in Chapter 11, duality to the Chapter 12 surplus identities, and
Chapter 9 profit/supply to Chapter 13 industry aggregation. Chapter 12
producer-surplus integrals recover changes in Chapter 9's original profit function. Chapter 14 equilibria
feed Chapter 15's welfare theorem, while Chapter 16's contingent valuation and
local insatiability agree with earlier foundations. Additional proofs connect Chapter 6's
CARA utility to Chapter 8 risk sharing, firm input hulls to Chapter 10 closedness, and
candidate-expenditure utility to equilibrium assumptions. Chapter 10's original hull utility
preserves Chapter 11 indirect utility; its explicit discontinuous Figure 10.2 utility
satisfies the convex-preference and local-insatiability welfare interfaces. CI runs these checks
alongside the individual chapter audits.

## Mas-Colell, Whinston and Green, *Microeconomic Theory*

A second programme formalizes Mas-Colell, Whinston and Green, *Microeconomic Theory*
(Oxford University Press, 1995), chapter by chapter in book order, under
`MicroeconomicTheory/`. The [proposal](PROPOSAL-MicroeconomicTheory.md) gives the
chapter plan and the settled decisions. Each chapter is an independent Lean/Mathlib
project `MicroeconomicTheory/NN_Project/`, with Lake library `MWG<Project>` and namespace
`MWG.<Project>`. It covers every definition, numbered result, example and mathematical
exercise, with source maps, corrections and the same fresh proof audit.

Unlike `Volume1/`, MWG chapters **depend on** earlier material rather than copying it.
They use Lake `path` requirements on Kreps chapters and earlier MWG chapters, and `git`
requirements pinned to a commit for other LeanEconomics repositories. All share the
Mathlib pin above. Each chapter audits only its own modules.

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [MicroeconomicTheory/01_PreferenceChoice](MicroeconomicTheory/01_PreferenceChoice/README.md) | 1. Preference and Choice | 73 theorems / 101 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/01_PreferenceChoice/README.md) |
| [MicroeconomicTheory/02_ConsumerChoice](MicroeconomicTheory/02_ConsumerChoice/README.md) | 2. Consumer Choice (with Appendix M.A, M.B, M.D) | 273 theorems / 356 declarations; fresh audit passed; 1 exercise converse open | [Chapter overview](MicroeconomicTheory/02_ConsumerChoice/README.md) |
| [MicroeconomicTheory/03_ClassicalDemand](MicroeconomicTheory/03_ClassicalDemand/README.md) | 3. Classical Demand Theory (with Appendix M.C, M.E, M.F, M.G, M.H, M.J, M.K, M.L) | 949 theorems / 1152 declarations; fresh audit passed; 1 item open | [Chapter overview](MicroeconomicTheory/03_ClassicalDemand/README.md) |
| [MicroeconomicTheory/04_AggregateDemand](MicroeconomicTheory/04_AggregateDemand/README.md) | 4. Aggregate Demand | 204 theorems / 274 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/04_AggregateDemand/README.md) |
| [MicroeconomicTheory/05_Production](MicroeconomicTheory/05_Production/README.md) | 5. Production (with Appendix 5.A, M.M) | 306 theorems / 383 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/05_Production/README.md) |
| [MicroeconomicTheory/06_ChoiceUnderUncertainty](MicroeconomicTheory/06_ChoiceUnderUncertainty/README.md) | 6. Choice Under Uncertainty | 352 theorems / 442 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/06_ChoiceUnderUncertainty/README.md) |
| [MicroeconomicTheory/07_NoncooperativeGames](MicroeconomicTheory/07_NoncooperativeGames/README.md) | 7. Basic Elements of Noncooperative Games | 183 theorems / 301 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/07_NoncooperativeGames/README.md) |
| [MicroeconomicTheory/08_SimultaneousMoveGames](MicroeconomicTheory/08_SimultaneousMoveGames/README.md) | 8. Simultaneous-Move Games (with Appendix M.I) | 347 theorems / 504 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/08_SimultaneousMoveGames/README.md) |
| [MicroeconomicTheory/09_DynamicGames](MicroeconomicTheory/09_DynamicGames/README.md) | 9. Dynamic Games | 653 theorems / 953 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/09_DynamicGames/README.md) |
| [MicroeconomicTheory/10_CompetitiveMarkets](MicroeconomicTheory/10_CompetitiveMarkets/README.md) | 10. Competitive Markets | 365 theorems / 471 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/10_CompetitiveMarkets/README.md) |
| [MicroeconomicTheory/11_ExternalitiesPublicGoods](MicroeconomicTheory/11_ExternalitiesPublicGoods/README.md) | 11. Externalities and Public Goods | 235 theorems / 349 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/11_ExternalitiesPublicGoods/README.md) |
| [MicroeconomicTheory/12_MarketPower](MicroeconomicTheory/12_MarketPower/README.md) | 12. Market Power (with Appendices A-B) | 661 theorems / 866 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/12_MarketPower/README.md) |
| [MicroeconomicTheory/13_AdverseSelection](MicroeconomicTheory/13_AdverseSelection/README.md) | 13. Market Signaling, Adverse Selection and Screening (with Appendix A) | 501 theorems / 795 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/13_AdverseSelection/README.md) |
| [MicroeconomicTheory/14_PrincipalAgent](MicroeconomicTheory/14_PrincipalAgent/README.md) | 14. The Principal-Agent Problem (with Appendices A-B) | 331 theorems / 510 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/14_PrincipalAgent/README.md) |
| [MicroeconomicTheory/15_GeneralEquilibriumExamples](MicroeconomicTheory/15_GeneralEquilibriumExamples/README.md) | 15. General Equilibrium Theory: Some Examples | 424 theorems / 573 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/15_GeneralEquilibriumExamples/README.md) |
| [MicroeconomicTheory/16_WelfareTheorems](MicroeconomicTheory/16_WelfareTheorems/README.md) | 16. Equilibrium and Its Basic Welfare Properties (with Appendix A) | 181 theorems / 275 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/16_WelfareTheorems/README.md) |
| [MicroeconomicTheory/17_PositiveEquilibriumTheory](MicroeconomicTheory/17_PositiveEquilibriumTheory/README.md) | 17. The Positive Theory of Equilibrium | 983 theorems / 1344 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/17_PositiveEquilibriumTheory/README.md) |
| [MicroeconomicTheory/18_CoreFoundations](MicroeconomicTheory/18_CoreFoundations/README.md) | 18. Some Foundations for Competitive Equilibria | 387 theorems / 552 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/18_CoreFoundations/README.md) |
| [MicroeconomicTheory/19_EquilibriumUncertainty](MicroeconomicTheory/19_EquilibriumUncertainty/README.md) | 19. General Equilibrium Under Uncertainty | 278 theorems / 436 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/19_EquilibriumUncertainty/README.md) |
| [MicroeconomicTheory/20_EquilibriumTime](MicroeconomicTheory/20_EquilibriumTime/README.md) | 20. Equilibrium and Time | 321 theorems / 460 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/20_EquilibriumTime/README.md) |
| [MicroeconomicTheory/21_SocialChoice](MicroeconomicTheory/21_SocialChoice/README.md) | 21. Social Choice Theory | 281 theorems / 418 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/21_SocialChoice/README.md) |
| [MicroeconomicTheory/22_WelfareBargaining](MicroeconomicTheory/22_WelfareBargaining/README.md) | 22. Elements of Welfare Economics and Axiomatic Bargaining | 502 theorems / 701 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/22_WelfareBargaining/README.md) |
| [MicroeconomicTheory/23_MechanismDesign](MicroeconomicTheory/23_MechanismDesign/README.md) | 23. Incentives and Mechanism Design | 649 theorems / 971 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/23_MechanismDesign/README.md) |

MWG Chapters 1–23 are implemented.

## Tirole, *The Theory of Industrial Organization*

A third programme formalizes Jean Tirole, *The Theory of Industrial Organization* (MIT
Press, 1988), chapter by chapter in book order, under `IndustrialOrganization/`. The
[proposal](PROPOSAL-IndustrialOrganization.md) gives the chapter plan and decisions. Each
chapter is an independent Lean/Mathlib project `IndustrialOrganization/NN_Project/`
(`00` is the theory of the firm), with Lake library `TIO<Project>` and namespace
`TIO.<Project>`. Tirole derives most results inside worked models rather than numbered
propositions, so each chapter states the models' claims as theorems, together with every
in-text exercise and the review exercises tagged with that chapter. Like MWG, Tirole
chapters depend on earlier Kreps and MWG chapters through Lake requirements rather than
copying them, and each audits only its own modules.

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [IndustrialOrganization/00_TheoryOfTheFirm](IndustrialOrganization/00_TheoryOfTheFirm/README.md) | 0. The Theory of the Firm | 175 theorems / 242 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/00_TheoryOfTheFirm/README.md) |
| [IndustrialOrganization/01_Monopoly](IndustrialOrganization/01_Monopoly/README.md) | 1. Monopoly | 202 theorems / 284 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/01_Monopoly/README.md) |
| [IndustrialOrganization/02_ProductSelection](IndustrialOrganization/02_ProductSelection/README.md) | 2. Product Selection, Quality, and Advertising | 169 theorems / 301 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/02_ProductSelection/README.md) |
| [IndustrialOrganization/03_PriceDiscrimination](IndustrialOrganization/03_PriceDiscrimination/README.md) | 3. Price Discrimination | 442 theorems / 630 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/03_PriceDiscrimination/README.md) |
| [IndustrialOrganization/04_VerticalControl](IndustrialOrganization/04_VerticalControl/README.md) | 4. Vertical Control | 350 theorems / 512 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/04_VerticalControl/README.md) |
| [IndustrialOrganization/05_ShortRunPriceCompetition](IndustrialOrganization/05_ShortRunPriceCompetition/README.md) | 5. Short-Run Price Competition | 593 theorems / 754 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/05_ShortRunPriceCompetition/README.md) |
| [IndustrialOrganization/06_DynamicPriceCompetition](IndustrialOrganization/06_DynamicPriceCompetition/README.md) | 6. Dynamic Price Competition and Tacit Collusion | 534 theorems / 726 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/06_DynamicPriceCompetition/README.md) |
| [IndustrialOrganization/07_ProductDifferentiation](IndustrialOrganization/07_ProductDifferentiation/README.md) | 7. Product Differentiation: Price Competition and Non-Price Competition | 375 theorems / 473 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/07_ProductDifferentiation/README.md) |
| [IndustrialOrganization/08_EntryAccommodationExit](IndustrialOrganization/08_EntryAccommodationExit/README.md) | 8. Entry, Accommodation, and Exit | 551 theorems / 813 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/08_EntryAccommodationExit/README.md) |
| [IndustrialOrganization/09_InformationStrategicBehavior](IndustrialOrganization/09_InformationStrategicBehavior/README.md) | 9. Information and Strategic Behavior: Reputation, Limit Pricing, and Predation | 538 theorems / 863 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/09_InformationStrategicBehavior/README.md) |
| [IndustrialOrganization/10_ResearchDevelopment](IndustrialOrganization/10_ResearchDevelopment/README.md) | 10. Research and Development and the Adoption of New Technologies | 317 theorems / 467 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/10_ResearchDevelopment/README.md) |
| [IndustrialOrganization/11_GameTheoryManual](IndustrialOrganization/11_GameTheoryManual/README.md) | 11. Noncooperative Game Theory: A User's Manual | 786 theorems / 1288 declarations; fresh audit passed | [Chapter overview](IndustrialOrganization/11_GameTheoryManual/README.md) |

Tirole Chapters 0–11 are implemented.

## Build and verify

From an implemented chapter directory:

```sh
lake exe cache get
python scripts/verify.py
```

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed in the transitive
axiom audit. The verifier checks the complete library and freshly re-elaborates its
source. Documentation distinguishes verified results from outstanding source coverage.

## License and provenance

Apache 2.0; see [LICENSE](LICENSE) and each chapter's third-party notices. Formalization
is developed with OpenAI Codex under the user's direction; the MWG programme is
developed with Claude Code under the user's direction. The textbooks are cited and are
not distributed. Read the [working guidance](AGENTS.md) before contributing;
[UPSTREAM.md](UPSTREAM.md) records possible reusable mathematical contributions and
the duplication checks still required before an upstream proposal.
