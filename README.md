# Microeconomic Theory in Lean

Lean 4 formalizations of textbooks in microeconomic theory, checked against Mathlib: consumer and
producer theory, general equilibrium, game theory, industrial organization, auctions, contracts,
mechanism design, revealed preference and decision theory. It began with Kreps, *Microeconomic
Foundations I*, and now covers these books. Each section below lists the projects, what is proved
and what remains open.

| Book | Folder |
| --- | --- |
| [Kreps, *Microeconomic Foundations I*](#kreps-microeconomic-foundations-i) | `Volume1/` |
| [Mas-Colell, Whinston and Green (MWG), *Microeconomic Theory*](#mas-colell-whinston-and-green-microeconomic-theory) | `MicroeconomicTheory/` |
| [Tirole, *The Theory of Industrial Organization*](#tirole-the-theory-of-industrial-organization) | `IndustrialOrganization/` |
| [Osborne and Rubinstein, *A Course in Game Theory*](#osborne-and-rubinstein-a-course-in-game-theory) | `GameTheory/` |
| [Krishna, *Auction Theory*](#krishna-auction-theory) | `AuctionTheory/` |
| [Laffont and Martimort, *The Theory of Incentives*](#laffont-and-martimort-the-theory-of-incentives) | `IncentiveTheory/` |
| [Topkis, *Supermodularity and Complementarity*](#topkis-supermodularity-and-complementarity) | `Supermodularity/` |
| [Chambers and Echenique, *Revealed Preference Theory*](#chambers-and-echenique-revealed-preference-theory) | `RevealedPreferenceTheory/` |
| [Börgers, *An Introduction to the Theory of Mechanism Design*](#börgers-an-introduction-to-the-theory-of-mechanism-design) | `MechanismDesign/` |
| [Strzalecki, *Stochastic Choice Theory*](#strzalecki-stochastic-choice-theory) | `StochasticChoiceTheory/` |
| [Gilboa, *Theory of Decision under Uncertainty*](#gilboa-theory-of-decision-under-uncertainty) | `DecisionTheory/` |

## Kreps, *Microeconomic Foundations I*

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
| [Volume1/07_DynamicChoice](Volume1/07_DynamicChoice/README.md) | 7. Dynamic Choice (in progress) | 579 theorems / 824 declarations; fresh audit passed | [Chapter overview](Volume1/07_DynamicChoice/README.md) |
| [Volume1/08_SocialChoiceEfficiency](Volume1/08_SocialChoiceEfficiency/README.md) | 8. Social Choice and Efficiency | 292 theorems / 417 declarations; fresh audit passed | [Chapter overview](Volume1/08_SocialChoiceEfficiency/README.md) |
| [Volume1/09_CompetitiveFirms](Volume1/09_CompetitiveFirms/README.md) | 9. Competitive and Profit-Maximizing Firms | 890 theorems / 1165 declarations; fresh audit passed | [Chapter overview](Volume1/09_CompetitiveFirms/README.md) |
| [Volume1/10_ExpenditureMinimization](Volume1/10_ExpenditureMinimization/README.md) | 10. The Expenditure-Minimization Problem | 746 theorems / 988 declarations; fresh audit passed | [Chapter overview](Volume1/10_ExpenditureMinimization/README.md) |
| [Volume1/11_ClassicDemandTheory](Volume1/11_ClassicDemandTheory/README.md) | 11. Classic Demand Theory (in progress) | 939 theorems / 1245 declarations; fresh audit passed | [Chapter overview](Volume1/11_ClassicDemandTheory/README.md) |
| [Volume1/12_ProducerConsumerSurplus](Volume1/12_ProducerConsumerSurplus/README.md) | 12. Producer and Consumer Surplus | 787 theorems / 1053 declarations; fresh audit passed | [Chapter overview](Volume1/12_ProducerConsumerSurplus/README.md) |
| [Volume1/13_Aggregation](Volume1/13_Aggregation/README.md) | 13. Aggregation (in progress) | 866 theorems / 1143 declarations; fresh audit passed | [Chapter overview](Volume1/13_Aggregation/README.md) |
| [Volume1/14_GeneralEquilibrium](Volume1/14_GeneralEquilibrium/README.md) | 14. General Equilibrium (in progress) | 561 theorems / 791 declarations; fresh audit passed | [Chapter overview](Volume1/14_GeneralEquilibrium/README.md) |
| [Volume1/15_EfficiencyAndCore](Volume1/15_EfficiencyAndCore/README.md) | 15. General Equilibrium, Efficiency, and the Core | 310 theorems / 508 declarations; fresh audit passed | [Chapter overview](Volume1/15_EfficiencyAndCore/README.md) |
| [Volume1/16_TimeAndUncertainty](Volume1/16_TimeAndUncertainty/README.md) | 16. Time and Uncertainty (in progress) | 608 theorems / 955 declarations; fresh audit passed | [Chapter overview](Volume1/16_TimeAndUncertainty/README.md) |

Counts cover each complete independent project, including attributed local prerequisites.
Declarations include theorems, definitions and generated structure constants. Chapter
overviews and source maps give the breakdown and precise chapter/appendix coverage.

Chapters 1–6 are complete within the scope recorded in their source maps, including
their mathematical exercises, examples and documented corrections. Chapters 5–6
passed source review, full builds, fresh compilation and all declaration axiom
audits on 2026-11-07. The appendix inventories record the foundations covered
by each project. Chapters 8–10, 12 and 15 also completed their source inventories and fresh audits
on 2026-12-03. Chapters 7, 11, 13, 14 and 16 have audited partial checkpoints, with open results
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
| [MicroeconomicTheory/03_ClassicalDemand](MicroeconomicTheory/03_ClassicalDemand/README.md) | 3. Classical Demand Theory (with Appendix M.C, M.E, M.F, M.G, M.H, M.J, M.K, M.L) | 949 theorems / 1152 declarations; fresh audit passed; 2 items open | [Chapter overview](MicroeconomicTheory/03_ClassicalDemand/README.md) |
| [MicroeconomicTheory/04_AggregateDemand](MicroeconomicTheory/04_AggregateDemand/README.md) | 4. Aggregate Demand | 204 theorems / 274 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/04_AggregateDemand/README.md) |
| [MicroeconomicTheory/05_Production](MicroeconomicTheory/05_Production/README.md) | 5. Production (with Appendix 5.A, M.M) | 306 theorems / 383 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/05_Production/README.md) |
| [MicroeconomicTheory/06_ChoiceUnderUncertainty](MicroeconomicTheory/06_ChoiceUnderUncertainty/README.md) | 6. Choice Under Uncertainty | 352 theorems / 442 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/06_ChoiceUnderUncertainty/README.md) |
| [MicroeconomicTheory/07_NoncooperativeGames](MicroeconomicTheory/07_NoncooperativeGames/README.md) | 7. Basic Elements of Noncooperative Games | 183 theorems / 301 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/07_NoncooperativeGames/README.md) |
| [MicroeconomicTheory/08_SimultaneousMoveGames](MicroeconomicTheory/08_SimultaneousMoveGames/README.md) | 8. Simultaneous-Move Games (with Appendix M.I) | 347 theorems / 504 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/08_SimultaneousMoveGames/README.md) |
| [MicroeconomicTheory/09_DynamicGames](MicroeconomicTheory/09_DynamicGames/README.md) | 9. Dynamic Games | 653 theorems / 953 declarations; fresh audit passed; 1 exercise item open | [Chapter overview](MicroeconomicTheory/09_DynamicGames/README.md) |
| [MicroeconomicTheory/10_CompetitiveMarkets](MicroeconomicTheory/10_CompetitiveMarkets/README.md) | 10. Competitive Markets | 365 theorems / 471 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/10_CompetitiveMarkets/README.md) |
| [MicroeconomicTheory/11_ExternalitiesPublicGoods](MicroeconomicTheory/11_ExternalitiesPublicGoods/README.md) | 11. Externalities and Public Goods | 235 theorems / 349 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/11_ExternalitiesPublicGoods/README.md) |
| [MicroeconomicTheory/12_MarketPower](MicroeconomicTheory/12_MarketPower/README.md) | 12. Market Power (with Appendices A-B) | 661 theorems / 866 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/12_MarketPower/README.md) |
| [MicroeconomicTheory/13_AdverseSelection](MicroeconomicTheory/13_AdverseSelection/README.md) | 13. Market Signaling, Adverse Selection and Screening (with Appendix A) | 501 theorems / 795 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/13_AdverseSelection/README.md) |
| [MicroeconomicTheory/14_PrincipalAgent](MicroeconomicTheory/14_PrincipalAgent/README.md) | 14. The Principal-Agent Problem (with Appendices A-B) | 331 theorems / 510 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/14_PrincipalAgent/README.md) |
| [MicroeconomicTheory/15_GeneralEquilibriumExamples](MicroeconomicTheory/15_GeneralEquilibriumExamples/README.md) | 15. General Equilibrium Theory: Some Examples | 424 theorems / 573 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/15_GeneralEquilibriumExamples/README.md) |
| [MicroeconomicTheory/16_WelfareTheorems](MicroeconomicTheory/16_WelfareTheorems/README.md) | 16. Equilibrium and Its Basic Welfare Properties (with Appendix A) | 181 theorems / 275 declarations; fresh audit passed; 1 footnote open | [Chapter overview](MicroeconomicTheory/16_WelfareTheorems/README.md) |
| [MicroeconomicTheory/17_PositiveEquilibriumTheory](MicroeconomicTheory/17_PositiveEquilibriumTheory/README.md) | 17. The Positive Theory of Equilibrium | 983 theorems / 1344 declarations; fresh audit passed; open items listed in the source map | [Chapter overview](MicroeconomicTheory/17_PositiveEquilibriumTheory/README.md) |
| [MicroeconomicTheory/18_CoreFoundations](MicroeconomicTheory/18_CoreFoundations/README.md) | 18. Some Foundations for Competitive Equilibria | 387 theorems / 552 declarations; fresh audit passed; 2 items open | [Chapter overview](MicroeconomicTheory/18_CoreFoundations/README.md) |
| [MicroeconomicTheory/19_EquilibriumUncertainty](MicroeconomicTheory/19_EquilibriumUncertainty/README.md) | 19. General Equilibrium Under Uncertainty | 278 theorems / 436 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/19_EquilibriumUncertainty/README.md) |
| [MicroeconomicTheory/20_EquilibriumTime](MicroeconomicTheory/20_EquilibriumTime/README.md) | 20. Equilibrium and Time | 321 theorems / 460 declarations; fresh audit passed; open items listed in the source map | [Chapter overview](MicroeconomicTheory/20_EquilibriumTime/README.md) |
| [MicroeconomicTheory/21_SocialChoice](MicroeconomicTheory/21_SocialChoice/README.md) | 21. Social Choice Theory | 281 theorems / 418 declarations; fresh audit passed | [Chapter overview](MicroeconomicTheory/21_SocialChoice/README.md) |
| [MicroeconomicTheory/22_WelfareBargaining](MicroeconomicTheory/22_WelfareBargaining/README.md) | 22. Elements of Welfare Economics and Axiomatic Bargaining | 502 theorems / 701 declarations; fresh audit passed; 1 item open | [Chapter overview](MicroeconomicTheory/22_WelfareBargaining/README.md) |
| [MicroeconomicTheory/23_MechanismDesign](MicroeconomicTheory/23_MechanismDesign/README.md) | 23. Incentives and Mechanism Design | 649 theorems / 971 declarations; fresh audit passed; 1 item open | [Chapter overview](MicroeconomicTheory/23_MechanismDesign/README.md) |

MWG Chapters 1–23 are implemented. Items still OPEN are listed in each chapter's source map: Chapters 1, 4–8, 10–15,
19 and 21 have none; Chapters 2, 9, 16, 22 and 23 have one each, Chapters 3 and 18 two each,
and Chapters 17 and 20 several (Chapter 17 lists them at the top of its source map).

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

## Osborne and Rubinstein, *A Course in Game Theory*

A fourth programme formalizes Martin J. Osborne and Ariel Rubinstein, *A Course in Game
Theory* (MIT Press, 1994), under `GameTheory/`, in sixteen projects that follow the book's
chapters in order. The [proposal](PROPOSAL-GameTheory.md) gives the project plan and
decisions. Each project is an independent Lean/Mathlib project `GameTheory/NN_Project/`, with
Lake library `OR<Project>` and namespace `OR.<Project>`. Declarations carry the book's own
page-based numbers (`proposition_20_3`, `exercise_35_1`), and every exercise is formalised.
Projects depend on MWG chapters, Tirole Chapter 11 and earlier projects through Lake
requirements, bridging to their definitions rather than duplicating them.

| Project | Chapter | Checked results | Start here |
| --- | --- | --- | --- |
| [GameTheory/01_StrategicGames](GameTheory/01_StrategicGames/README.md) | 1–2. Introduction; Nash Equilibrium | 413 theorems / 606 declarations; fresh audit passed | [Project overview](GameTheory/01_StrategicGames/README.md) |
| [GameTheory/02_MixedCorrelatedEvolutionary](GameTheory/02_MixedCorrelatedEvolutionary/README.md) | 3. Mixed, Correlated, and Evolutionary Equilibrium | 419 theorems / 583 declarations; fresh audit passed | [Project overview](GameTheory/02_MixedCorrelatedEvolutionary/README.md) |
| [GameTheory/03_Rationalizability](GameTheory/03_Rationalizability/README.md) | 4. Rationalizability and Iterated Elimination of Dominated Actions | 281 theorems / 402 declarations; fresh audit passed | [Project overview](GameTheory/03_Rationalizability/README.md) |
| [GameTheory/04_KnowledgeEquilibrium](GameTheory/04_KnowledgeEquilibrium/README.md) | 5. Knowledge and Equilibrium | 396 theorems / 540 declarations; fresh audit passed | [Project overview](GameTheory/04_KnowledgeEquilibrium/README.md) |
| [GameTheory/05_PerfectInformation](GameTheory/05_PerfectInformation/README.md) | 6. Extensive Games with Perfect Information | 862 theorems / 1247 declarations; fresh audit passed | [Project overview](GameTheory/05_PerfectInformation/README.md) |
| [GameTheory/06_BargainingGames](GameTheory/06_BargainingGames/README.md) | 7. Bargaining Games | 878 theorems / 1148 declarations; fresh audit passed | [Project overview](GameTheory/06_BargainingGames/README.md) |
| [GameTheory/07_RepeatedGames](GameTheory/07_RepeatedGames/README.md) | 8. Repeated Games | 570 theorems / 780 declarations; fresh audit passed | [Project overview](GameTheory/07_RepeatedGames/README.md) |
| [GameTheory/08_MachineGames](GameTheory/08_MachineGames/README.md) | 9. Complexity Considerations in Repeated Games | 351 theorems / 520 declarations; fresh audit passed | [Project overview](GameTheory/08_MachineGames/README.md) |
| [GameTheory/09_Implementation](GameTheory/09_Implementation/README.md) | 10. Implementation Theory | 342 theorems / 588 declarations; fresh audit passed | [Project overview](GameTheory/09_Implementation/README.md) |
| [GameTheory/10_ImperfectInformation](GameTheory/10_ImperfectInformation/README.md) | 11. Extensive Games with Imperfect Information | 531 theorems / 963 declarations; fresh audit passed | [Project overview](GameTheory/10_ImperfectInformation/README.md) |
| [GameTheory/11_SequentialEquilibrium](GameTheory/11_SequentialEquilibrium/README.md) | 12. Sequential Equilibrium (12.1, 12.2, 12.5) | 720 theorems / 991 declarations; fresh audit passed | [Project overview](GameTheory/11_SequentialEquilibrium/README.md) |
| [GameTheory/12_PerfectBayesian](GameTheory/12_PerfectBayesian/README.md) | 12. Perfect Bayesian Equilibrium and Refinements (12.3, 12.4) | 847 theorems / 1113 declarations; fresh audit passed | [Project overview](GameTheory/12_PerfectBayesian/README.md) |
| [GameTheory/13_Core](GameTheory/13_Core/README.md) | 13. The Core | 280 theorems / 430 declarations; fresh audit passed | [Project overview](GameTheory/13_Core/README.md) |
| [GameTheory/14_StableSetsNucleolus](GameTheory/14_StableSetsNucleolus/README.md) | 14. Stable Sets, the Bargaining Set, Kernel and Nucleolus (14.1-14.3) | 343 theorems / 435 declarations; fresh audit passed | [Project overview](GameTheory/14_StableSetsNucleolus/README.md) |
| [GameTheory/15_ShapleyValue](GameTheory/15_ShapleyValue/README.md) | 14. The Shapley Value (14.4) | 282 theorems / 384 declarations; fresh audit passed | [Project overview](GameTheory/15_ShapleyValue/README.md) |
| [GameTheory/16_NashSolution](GameTheory/16_NashSolution/README.md) | 15. The Nash Solution | 466 theorems / 629 declarations; fresh audit passed | [Project overview](GameTheory/16_NashSolution/README.md) |

Osborne and Rubinstein projects 01–16 are implemented.

## Krishna, *Auction Theory*

A further programme formalizes Vijay Krishna, *Auction Theory* (2nd edition, Academic Press,
2010), under `AuctionTheory/`, in eighteen projects that follow the book's chapters (the
appendices used later come first). The [proposal](PROPOSAL-AuctionTheory.md) gives the project
plan and decisions. Each project is an independent Lean/Mathlib project
`AuctionTheory/NN_Project/`, with Lake library `Krishna<Project>` and namespace
`Krishna.<Project>`. Projects depend on MWG chapters, Tirole Chapter 11 and earlier projects
through Lake requirements rather than duplicating them.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [AuctionTheory/00_Foundations](AuctionTheory/00_Foundations/README.md) | Appendices A–D and F | 637 theorems / 798 declarations; fresh audit passed | [Project overview](AuctionTheory/00_Foundations/README.md) |
| [AuctionTheory/02_PrivateValues](AuctionTheory/02_PrivateValues/README.md) | Chapters 1–2 | 365 theorems / 464 declarations; fresh audit passed | [Project overview](AuctionTheory/02_PrivateValues/README.md) |
| [AuctionTheory/03_RevenueEquivalence](AuctionTheory/03_RevenueEquivalence/README.md) | Chapter 3 | 253 theorems / 310 declarations; fresh audit passed | [Project overview](AuctionTheory/03_RevenueEquivalence/README.md) |
| [AuctionTheory/04_Extensions](AuctionTheory/04_Extensions/README.md) | Chapter 4 | 590 theorems / 736 declarations; fresh audit passed | [Project overview](AuctionTheory/04_Extensions/README.md) |
| [AuctionTheory/05_MechanismDesign](AuctionTheory/05_MechanismDesign/README.md) | Chapter 5 | 347 theorems / 517 declarations; fresh audit passed | [Project overview](AuctionTheory/05_MechanismDesign/README.md) |
| [AuctionTheory/06_InterdependentValues](AuctionTheory/06_InterdependentValues/README.md) | Chapter 6 | 551 theorems / 771 declarations; fresh audit passed | [Project overview](AuctionTheory/06_InterdependentValues/README.md) |
| [AuctionTheory/07_LinkagePrinciple](AuctionTheory/07_LinkagePrinciple/README.md) | Chapter 7 | 269 theorems / 355 declarations; fresh audit passed | [Project overview](AuctionTheory/07_LinkagePrinciple/README.md) |
| [AuctionTheory/08_Asymmetries](AuctionTheory/08_Asymmetries/README.md) | Chapter 8 | 319 theorems / 429 declarations; fresh audit passed | [Project overview](AuctionTheory/08_Asymmetries/README.md) |
| [AuctionTheory/09_EnglishEfficiency](AuctionTheory/09_EnglishEfficiency/README.md) | Chapter 9, Appendix E | 218 theorems / 314 declarations; fresh audit passed | [Project overview](AuctionTheory/09_EnglishEfficiency/README.md) |
| [AuctionTheory/10_InterdependentMechanisms](AuctionTheory/10_InterdependentMechanisms/README.md) | Chapter 10 | 173 theorems / 262 declarations; fresh audit passed | [Project overview](AuctionTheory/10_InterdependentMechanisms/README.md) |
| [AuctionTheory/11_BiddingRings](AuctionTheory/11_BiddingRings/README.md) | Chapter 11 | 269 theorems / 317 declarations; fresh audit passed | [Project overview](AuctionTheory/11_BiddingRings/README.md) |
| [AuctionTheory/13_MultiunitPrivate](AuctionTheory/13_MultiunitPrivate/README.md) | Chapters 12-13 | 665 theorems / 881 declarations; fresh audit passed | [Project overview](AuctionTheory/13_MultiunitPrivate/README.md) |
| [AuctionTheory/14_MultiunitRevenue](AuctionTheory/14_MultiunitRevenue/README.md) | Chapter 14 | 236 theorems / 298 declarations; fresh audit passed | [Project overview](AuctionTheory/14_MultiunitRevenue/README.md) |
| [AuctionTheory/15_SequentialSales](AuctionTheory/15_SequentialSales/README.md) | Chapter 15 | 383 theorems / 480 declarations; fresh audit passed | [Project overview](AuctionTheory/15_SequentialSales/README.md) |
| [AuctionTheory/16_NonidenticalObjects](AuctionTheory/16_NonidenticalObjects/README.md) | Chapter 16 | 194 theorems / 319 declarations; fresh audit passed | [Project overview](AuctionTheory/16_NonidenticalObjects/README.md) |
| [AuctionTheory/17_PackagesPositions](AuctionTheory/17_PackagesPositions/README.md) | Chapter 17 | 192 theorems / 269 declarations; fresh audit passed | [Project overview](AuctionTheory/17_PackagesPositions/README.md) |
| [AuctionTheory/18_MultipleInterdependent](AuctionTheory/18_MultipleInterdependent/README.md) | Chapter 18 | 143 theorems / 210 declarations; fresh audit passed | [Project overview](AuctionTheory/18_MultipleInterdependent/README.md) |
| [AuctionTheory/19_EquilibriumExistence](AuctionTheory/19_EquilibriumExistence/README.md) | Appendix G | 153 theorems / 183 declarations; fresh audit passed | [Project overview](AuctionTheory/19_EquilibriumExistence/README.md) |

Implemented Krishna projects: 00, 02, 03, 04, 05, 06, 07, 08, 09, 10, 11, 13, 14, 15, 16, 17, 18, 19.

## Laffont and Martimort, *The Theory of Incentives*

A further programme formalizes Jean-Jacques Laffont and David Martimort, *The Theory of
Incentives I: The Principal-Agent Model*, from the authors' draft of 6 February 2001, under
`IncentiveTheory/`, with one project for each of Chapters 2-9. The
[proposal](PROPOSAL-IncentiveTheory.md) gives the project plan and decisions. Each project is an
independent Lean/Mathlib project `IncentiveTheory/NN_Project/`, with Lake library
`Incentives<Project>` and namespace `Incentives.<Project>`. Chapter 1, a history of incentives in
economic thought, has no project; its models return in the later chapters.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [IncentiveTheory/02_RentExtraction](IncentiveTheory/02_RentExtraction/README.md) | Chapter 2 | 400 theorems / 676 declarations; fresh audit passed | [Project overview](IncentiveTheory/02_RentExtraction/README.md) |
| [IncentiveTheory/03_ParticipationConstraints](IncentiveTheory/03_ParticipationConstraints/README.md) | Chapter 3 | 334 theorems / 634 declarations; fresh audit passed | [Project overview](IncentiveTheory/03_ParticipationConstraints/README.md) |
| [IncentiveTheory/04_MoralHazard](IncentiveTheory/04_MoralHazard/README.md) | Chapter 4 | 286 theorems / 417 declarations; fresh audit passed | [Project overview](IncentiveTheory/04_MoralHazard/README.md) |
| [IncentiveTheory/05_MoralHazardConstraints](IncentiveTheory/05_MoralHazardConstraints/README.md) | Chapter 5 | 318 theorems / 548 declarations; fresh audit passed | [Project overview](IncentiveTheory/05_MoralHazardConstraints/README.md) |
| [IncentiveTheory/06_NonVerifiability](IncentiveTheory/06_NonVerifiability/README.md) | Chapter 6 | 142 theorems / 244 declarations; fresh audit passed | [Project overview](IncentiveTheory/06_NonVerifiability/README.md) |
| [IncentiveTheory/07_MixedModels](IncentiveTheory/07_MixedModels/README.md) | Chapter 7 | 296 theorems / 603 declarations; fresh audit passed | [Project overview](IncentiveTheory/07_MixedModels/README.md) |
| [IncentiveTheory/08_FullCommitment](IncentiveTheory/08_FullCommitment/README.md) | Chapter 8 | 324 theorems / 506 declarations; fresh audit passed | [Project overview](IncentiveTheory/08_FullCommitment/README.md) |
| [IncentiveTheory/09_LimitsExtensions](IncentiveTheory/09_LimitsExtensions/README.md) | Chapter 9 | 333 theorems / 810 declarations; fresh audit passed | [Project overview](IncentiveTheory/09_LimitsExtensions/README.md) |

Implemented Laffont-Martimort projects: 02, 03, 04, 05, 06, 07, 08, 09.

## Topkis, *Supermodularity and Complementarity*

A further programme formalizes Donald M. Topkis, *Supermodularity and Complementarity* (Princeton
University Press, 1998), under `Supermodularity/`, in nine projects that follow the book's
sections. The [proposal](PROPOSAL-Supermodularity.md) gives the project plan and decisions. Each
project is an independent Lean/Mathlib project `Supermodularity/NN_Project/`, with Lake library
`Topkis<Project>` and namespace `Topkis.<Project>`. Chapter 1 is a verbal introduction and has no
project.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [Supermodularity/01_Lattices](Supermodularity/01_Lattices/README.md) | Sections 2.2-2.5 | 286 theorems / 336 declarations; fresh audit passed | [Project overview](Supermodularity/01_Lattices/README.md) |
| [Supermodularity/02_SupermodularFunctions](Supermodularity/02_SupermodularFunctions/README.md) | Sections 2.6-2.7 | 381 theorems / 430 declarations; fresh audit passed | [Project overview](Supermodularity/02_SupermodularFunctions/README.md) |
| [Supermodularity/03_ComparativeStatics](Supermodularity/03_ComparativeStatics/README.md) | Sections 2.1, 2.8-2.9 | 192 theorems / 239 declarations; fresh audit passed | [Project overview](Supermodularity/03_ComparativeStatics/README.md) |
| [Supermodularity/04_MatchingFirm](Supermodularity/04_MatchingFirm/README.md) | Sections 3.1-3.3 | 290 theorems / 476 declarations; fresh audit passed | [Project overview](Supermodularity/04_MatchingFirm/README.md) |
| [Supermodularity/05_NetworksPlanning](Supermodularity/05_NetworksPlanning/README.md) | Sections 3.4-3.7 | 335 theorems / 430 declarations; fresh audit passed | [Project overview](Supermodularity/05_NetworksPlanning/README.md) |
| [Supermodularity/06_DynamicStochastic](Supermodularity/06_DynamicStochastic/README.md) | Sections 3.8-3.10 | 340 theorems / 610 declarations; fresh audit passed | [Project overview](Supermodularity/06_DynamicStochastic/README.md) |
| [Supermodularity/07_SupermodularGames](Supermodularity/07_SupermodularGames/README.md) | Chapter 4 | 426 theorems / 574 declarations; fresh audit passed | [Project overview](Supermodularity/07_SupermodularGames/README.md) |
| [Supermodularity/08_ConvexGames](Supermodularity/08_ConvexGames/README.md) | Sections 5.1-5.3 | 410 theorems / 553 declarations; fresh audit passed | [Project overview](Supermodularity/08_ConvexGames/README.md) |
| [Supermodularity/09_ActivityGames](Supermodularity/09_ActivityGames/README.md) | Sections 5.4-5.6 | 304 theorems / 455 declarations; fresh audit passed | [Project overview](Supermodularity/09_ActivityGames/README.md) |

Implemented Topkis projects: 01, 02, 03, 04, 05, 06, 07, 08, 09.

## Chambers and Echenique, *Revealed Preference Theory*

A further programme formalizes Christopher P. Chambers and Federico Echenique, *Revealed
Preference Theory* (Cambridge University Press, 2016), under `RevealedPreferenceTheory/`, in
eleven projects. The [proposal](PROPOSAL-RevealedPreference.md) gives the project plan and
decisions. Each project is an independent Lean/Mathlib project
`RevealedPreferenceTheory/NN_Project/`, with Lake library `CE<Project>` and namespace
`CE.<Project>`.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [RevealedPreferenceTheory/01_Foundations](RevealedPreferenceTheory/01_Foundations/README.md) | Chapter 1 | 169 theorems / 230 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/01_Foundations/README.md) |
| [RevealedPreferenceTheory/02_AbstractChoice](RevealedPreferenceTheory/02_AbstractChoice/README.md) | Chapter 2 | 188 theorems / 253 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/02_AbstractChoice/README.md) |
| [RevealedPreferenceTheory/03_RationalDemand](RevealedPreferenceTheory/03_RationalDemand/README.md) | Chapter 3 | 287 theorems / 426 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/03_RationalDemand/README.md) |
| [RevealedPreferenceTheory/04_DemandProduction](RevealedPreferenceTheory/04_DemandProduction/README.md) | Chapters 4-6 | 309 theorems / 490 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/04_DemandProduction/README.md) |
| [RevealedPreferenceTheory/05_StochasticChoice](RevealedPreferenceTheory/05_StochasticChoice/README.md) | Chapter 7 | 332 theorems / 457 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/05_StochasticChoice/README.md) |
| [RevealedPreferenceTheory/06_Uncertainty](RevealedPreferenceTheory/06_Uncertainty/README.md) | Chapter 8 | 173 theorems / 243 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/06_Uncertainty/README.md) |
| [RevealedPreferenceTheory/07_GeneralEquilibrium](RevealedPreferenceTheory/07_GeneralEquilibrium/README.md) | Chapter 9 | 242 theorems / 377 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/07_GeneralEquilibrium/README.md) |
| [RevealedPreferenceTheory/08_Games](RevealedPreferenceTheory/08_Games/README.md) | Chapter 10, Section 12.2 | 256 theorems / 406 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/08_Games/README.md) |
| [RevealedPreferenceTheory/09_SocialChoice](RevealedPreferenceTheory/09_SocialChoice/README.md) | Chapter 11 | 215 theorems / 282 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/09_SocialChoice/README.md) |
| [RevealedPreferenceTheory/10_EmpiricalContent](RevealedPreferenceTheory/10_EmpiricalContent/README.md) | Chapter 13, Section 12.1 | 176 theorems / 350 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/10_EmpiricalContent/README.md) |
| [RevealedPreferenceTheory/11_CitedResults](RevealedPreferenceTheory/11_CitedResults/README.md) | Chapters 3, 4 and 9 (cited results) | 116 theorems / 170 declarations; fresh audit passed | [Project overview](RevealedPreferenceTheory/11_CitedResults/README.md) |

Implemented Chambers-Echenique projects: 01, 02, 03, 04, 05, 06, 07, 08, 09, 10, 11.

## Börgers, *An Introduction to the Theory of Mechanism Design*

A further programme formalizes Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An
Introduction to the Theory of Mechanism Design* (Oxford University Press, 2015), under
`MechanismDesign/`, in ten projects. The [proposal](PROPOSAL-MechanismDesign.md) gives the project
plan and decisions. Each project is an independent Lean/Mathlib project
`MechanismDesign/NN_Project/`, with Lake library `Borgers<Project>` and namespace
`Borgers.<Project>`.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [MechanismDesign/01_Screening](MechanismDesign/01_Screening/README.md) | Chapter 2 | 280 theorems / 441 declarations; fresh audit passed | [Project overview](MechanismDesign/01_Screening/README.md) |
| [MechanismDesign/02_IncentiveCompatibility](MechanismDesign/02_IncentiveCompatibility/README.md) | Chapter 5 | 183 theorems / 248 declarations; fresh audit passed | [Project overview](MechanismDesign/02_IncentiveCompatibility/README.md) |
| [MechanismDesign/03_BayesianExamples](MechanismDesign/03_BayesianExamples/README.md) | Chapter 3 | 665 theorems / 913 declarations; fresh audit passed | [Project overview](MechanismDesign/03_BayesianExamples/README.md) |
| [MechanismDesign/04_DominantExamples](MechanismDesign/04_DominantExamples/README.md) | Chapter 4 | 230 theorems / 304 declarations; fresh audit passed | [Project overview](MechanismDesign/04_DominantExamples/README.md) |
| [MechanismDesign/05_DynamicDesign](MechanismDesign/05_DynamicDesign/README.md) | Chapter 11 | 497 theorems / 815 declarations; fresh audit passed | [Project overview](MechanismDesign/05_DynamicDesign/README.md) |
| [MechanismDesign/06_BayesianDesign](MechanismDesign/06_BayesianDesign/README.md) | Chapter 6 | 205 theorems / 284 declarations; fresh audit passed | [Project overview](MechanismDesign/06_BayesianDesign/README.md) |
| [MechanismDesign/07_DominantDesign](MechanismDesign/07_DominantDesign/README.md) | Chapter 7 | 125 theorems / 155 declarations; fresh audit passed | [Project overview](MechanismDesign/07_DominantDesign/README.md) |
| [MechanismDesign/08_VotingInterdependence](MechanismDesign/08_VotingInterdependence/README.md) | Chapters 8-9 | 290 theorems / 423 declarations; fresh audit passed | [Project overview](MechanismDesign/08_VotingInterdependence/README.md) |
| [MechanismDesign/09_RobustDesign](MechanismDesign/09_RobustDesign/README.md) | Chapter 10 | 478 theorems / 696 declarations; fresh audit passed | [Project overview](MechanismDesign/09_RobustDesign/README.md) |
| [MechanismDesign/10_RobertsHylland](MechanismDesign/10_RobertsHylland/README.md) | Propositions 7.7 and 10.12 | 126 theorems / 165 declarations; fresh audit passed | [Project overview](MechanismDesign/10_RobertsHylland/README.md) |

Implemented Börgers projects: 01, 02, 03, 04, 05, 06, 07, 08, 09, 10.

## Strzalecki, *Stochastic Choice Theory*

A further programme formalizes Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University
Press, 2025), under `StochasticChoiceTheory/`, in thirteen projects. The
[proposal](PROPOSAL-StochasticChoice.md) gives the project plan and decisions. Each project is an
independent Lean/Mathlib project `StochasticChoiceTheory/NN_Project/`, with Lake library
`Strzalecki<Project>` and namespace `Strzalecki.<Project>`.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [StochasticChoiceTheory/01_RandomUtility](StochasticChoiceTheory/01_RandomUtility/README.md) | Chapters 1-2 | 271 theorems / 364 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/01_RandomUtility/README.md) |
| [StochasticChoiceTheory/02_LogitMixtures](StochasticChoiceTheory/02_LogitMixtures/README.md) | Chapter 3: logit and mixtures | 228 theorems / 306 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/02_LogitMixtures/README.md) |
| [StochasticChoiceTheory/03_FechnerTransitivity](StochasticChoiceTheory/03_FechnerTransitivity/README.md) | Sections 3.6-3.7: Fechnerian models, transitivity | 198 theorems / 261 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/03_FechnerTransitivity/README.md) |
| [StochasticChoiceTheory/04_PerturbedUtility](StochasticChoiceTheory/04_PerturbedUtility/README.md) | Sections 3.8-3.9: perturbed utility | 141 theorems / 194 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/04_PerturbedUtility/README.md) |
| [StochasticChoiceTheory/05_StochasticRisk](StochasticChoiceTheory/05_StochasticRisk/README.md) | Chapter 4: risk | 388 theorems / 505 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/05_StochasticRisk/README.md) |
| [StochasticChoiceTheory/06_BayesianChoice](StochasticChoiceTheory/06_BayesianChoice/README.md) | Chapter 5: Bayesian choice | 220 theorems / 331 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/06_BayesianChoice/README.md) |
| [StochasticChoiceTheory/07_RationalInattention](StochasticChoiceTheory/07_RationalInattention/README.md) | Chapter 6: rational inattention | 325 theorems / 426 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/07_RationalInattention/README.md) |
| [StochasticChoiceTheory/08_DynamicChoice](StochasticChoiceTheory/08_DynamicChoice/README.md) | Chapter 7: dynamic choice | 159 theorems / 240 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/08_DynamicChoice/README.md) |
| [StochasticChoiceTheory/09_MenusExpectations](StochasticChoiceTheory/09_MenusExpectations/README.md) | Chapter 8: menus and rational expectations | 205 theorems / 301 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/09_MenusExpectations/README.md) |
| [StochasticChoiceTheory/10_ResponseTimes](StochasticChoiceTheory/10_ResponseTimes/README.md) | Chapter 9: response times | 595 theorems / 765 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/10_ResponseTimes/README.md) |
| [StochasticChoiceTheory/11_DiscreteChoice](StochasticChoiceTheory/11_DiscreteChoice/README.md) | Chapter 10: discrete choice | 270 theorems / 397 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/11_DiscreteChoice/README.md) |
| [StochasticChoiceTheory/12_ConsiderationDynamic](StochasticChoiceTheory/12_ConsiderationDynamic/README.md) | Chapters 11-12: consideration sets and dynamic discrete choice | 255 theorems / 369 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/12_ConsiderationDynamic/README.md) |
| [StochasticChoiceTheory/13_CitedResults](StochasticChoiceTheory/13_CitedResults/README.md) | Section 5.3: random beliefs; open cited results | 232 theorems / 348 declarations; fresh audit passed | [Project overview](StochasticChoiceTheory/13_CitedResults/README.md) |

Implemented Strzalecki projects: 01, 02, 03, 04, 05, 06, 07, 08, 09, 10, 11, 12, 13.

## Gilboa, *Theory of Decision under Uncertainty*

A further programme formalizes Itzhak Gilboa, *Theory of Decision under Uncertainty*, under
`DecisionTheory/`, in nine projects. The source is the lecture-notes draft of 22 July 2008, not the
edition published in 2009. The [proposal](PROPOSAL-DecisionTheory.md) gives the project plan and
decisions. Each project is an independent Lean/Mathlib project `DecisionTheory/NN_Project/`, with
Lake library `Gilboa<Project>` and namespace `Gilboa.<Project>`.

| Project | Source | Checked results | Start here |
| --- | --- | --- | --- |
| [DecisionTheory/01_UtilitySemiorders](DecisionTheory/01_UtilitySemiorders/README.md) | Chapter 7: utility and semi-orders | 130 theorems / 171 declarations; fresh audit passed | [Project overview](DecisionTheory/01_UtilitySemiorders/README.md) |
| [DecisionTheory/02_LotteriesBets](DecisionTheory/02_LotteriesBets/README.md) | Chapters 9 and 10: expected utility, and probability from bets | 164 theorems / 212 declarations; fresh audit passed | [Project overview](DecisionTheory/02_LotteriesBets/README.md) |
| [DecisionTheory/03_QualitativeProbability](DecisionTheory/03_QualitativeProbability/README.md) | Sections 11.4 and 11.7: finitely additive measures and qualitative probability | 236 theorems / 326 declarations; fresh audit passed | [Project overview](DecisionTheory/03_QualitativeProbability/README.md) |
| [DecisionTheory/04_Savage](DecisionTheory/04_Savage/README.md) | Chapter 11 and Sections 13.1 and 13.2: Savage's theorem | 213 theorems / 258 declarations; fresh audit passed | [Project overview](DecisionTheory/04_Savage/README.md) |
| [DecisionTheory/05_ChoquetUtility](DecisionTheory/05_ChoquetUtility/README.md) | Chapters 15 and 16, Sections 17.3 and 17.4: Anscombe-Aumann and Choquet expected utility | 173 theorems / 256 declarations; fresh audit passed | [Project overview](DecisionTheory/05_ChoquetUtility/README.md) |
| [DecisionTheory/06_MaxminUtility](DecisionTheory/06_MaxminUtility/README.md) | Chapter 18 and Section 13.3: maxmin expected utility and Ellsberg's paradox | 217 theorems / 313 declarations; fresh audit passed | [Project overview](DecisionTheory/06_MaxminUtility/README.md) |
| [DecisionTheory/07_CaseBased](DecisionTheory/07_CaseBased/README.md) | Chapters 19 and 20: case-based beliefs and similarity-weighted frequencies | 157 theorems / 240 declarations; fresh audit passed | [Project overview](DecisionTheory/07_CaseBased/README.md) |
| [DecisionTheory/08_StatesEvidence](DecisionTheory/08_StatesEvidence/README.md) | Chapters 4, 5, 12 and most of 6: indifference, frequencies, evidence and states | 323 theorems / 438 declarations; fresh audit passed | [Project overview](DecisionTheory/08_StatesEvidence/README.md) |
| [DecisionTheory/09_Exchangeability](DecisionTheory/09_Exchangeability/README.md) | Section 6.3.3: exchangeability and the law of large numbers | 101 theorems / 119 declarations; fresh audit passed | [Project overview](DecisionTheory/09_Exchangeability/README.md) |

Implemented Gilboa projects: 01, 02, 03, 04, 05, 06, 07, 08, 09.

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
