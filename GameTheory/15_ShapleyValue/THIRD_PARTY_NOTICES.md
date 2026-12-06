# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are copied from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and
attribution belong to their original contributors. The Lake configuration, dependency
pins and CI conventions follow the same repository.

This project depends (Lake `path` requirements) on the O&R Chapter 14 project
`ORStableSetsNucleolus` (`../14_StableSetsNucleolus`, Sections 14.1-14.3) of this repository and,
through it, on the O&R Chapter 13 project `ORCore` (`../13_Core`, "The Core") and the MWG chapter
projects ORCore requires (among them MWG Chapter 18, `MWGCoreFoundations`, and Chapter 22,
`MWGWelfareBargaining`, whose Shapley value is bridged here). It also declares the O&R Chapter 7
project `ORBargainingGames` (`../06_BargainingGames`), which no module currently imports. Their
results are imported, not copied; their notices apply to them.

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, is cited by printed page, section, numbered item and exercise. Its text and
figures are not distributed. The local copy is excluded from version control.

Original formalization is developed with Claude Code under the user's direction;
mathematical coverage and verification status are recorded separately.
