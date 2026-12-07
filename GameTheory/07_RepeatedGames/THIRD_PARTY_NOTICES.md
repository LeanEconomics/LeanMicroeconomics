# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are copied from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and
attribution belong to their original contributors. The Lake configuration, dependency
pins and CI conventions follow the same repository.

This project depends (Lake `path` requirements) on the O&R projects `ORPerfectInformation`
(Chapter 6) and `ORMixedCorrelatedEvolutionary` (Chapter 3) and the MWG chapter project
`MWGMarketPower` (Chapter 12) of this repository (all imported directly) and, through them, on
the O&R projects `ORStrategicGames` (Chapters 1-2) and `ORRationalizability` (Chapter 4), the
MWG chapter projects `MWGCompetitiveMarkets` (Chapter 10), `MWGDynamicGames` (Chapter 9, whose
module `Repeated` is also imported directly), `MWGSimultaneousMoveGames`
(Chapter 8), `MWGNoncooperativeGames` (Chapter 7) and the earlier MWG chapters they require, the
Kreps chapter projects they require (among them `ChoicePreferenceUtility`, Chapter 1) and
LeanEconomics. Their results are imported, not copied; their notices apply to them.

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, is cited by printed page, section, numbered item and exercise. Its text and
figures are not distributed. The local copy is excluded from version control.

Original formalization is developed with Claude Code under the user's direction;
mathematical coverage and verification status are recorded separately.
