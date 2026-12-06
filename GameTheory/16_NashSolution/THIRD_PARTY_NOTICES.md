# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are copied from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and
attribution belong to their original contributors. The Lake configuration, dependency
pins and CI conventions follow the same repository.

This project depends (Lake `path` requirements) on the Osborne and Rubinstein projects
`ORCore` (project 13, Chapter 13, "The Core"), `ORBargainingGames` (project 06, Chapter 7,
"Bargaining Games"), `ORImplementation` (project 09, Chapter 10, "Implementation Theory") and
`ORPerfectInformation` (project 05, Chapter 6), on the MWG chapter projects
`MWGChoiceUnderUncertainty` (Chapter 6, "Choice Under Uncertainty") and `MWGWelfareBargaining`
(Chapter 22), and on Kreps's `ChoiceUnderUncertainty` (Volume 1, Chapter 5), all of this
repository, and, through them, on the other chapter projects they require. Their results
are imported, not copied; their notices apply to them.

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press, 1994, ISBN
0-262-65040-1, is cited by printed page, section, numbered item and exercise. Its text and
figures are not distributed. The local copy is excluded from version control.

Original formalization is developed with Claude Code under the user's direction;
mathematical coverage and verification status are recorded separately.
