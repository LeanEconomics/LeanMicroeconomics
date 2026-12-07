# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are copied from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and
attribution belong to their original contributors. The Lake configuration, dependency
pins and CI conventions follow the same repository.

This project depends (Lake `path` requirements) on the O&R project `ORPerfectInformation`
(Chapter 6) and the Tirole chapter project `TIOGameTheoryManual` (Chapter 11) of this
repository, and, through them, on the O&R project `ORStrategicGames` (Chapters 1-2) and the MWG
chapter projects `MWGMechanismDesign` (Chapter 23) and `MWGSocialChoice` (Chapter 21), all
imported directly, and on the other O&R, MWG, Tirole and Kreps chapter projects they require
(among them `ORRationalizability`, `MWGDynamicGames`, `MWGWelfareBargaining`,
`MWGAdverseSelection` and `ChoicePreferenceUtility`) and LeanEconomics. Their results are
imported, not copied; their notices apply to them.

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, is cited by printed page, section, numbered item and exercise. Its text and
figures are not distributed. The local copy is excluded from version control.

Original formalization is developed with Claude Code under the user's direction;
mathematical coverage and verification status are recorded separately.
