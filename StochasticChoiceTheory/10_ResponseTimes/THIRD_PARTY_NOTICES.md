# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are copied from LeanEconomics/DynamicProgramming,
commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and
attribution belong to their original contributors. The Lake configuration, dependency
pins and CI conventions follow the same repository.

It depends on Mathlib and on the projects listed in `lakefile.toml`. The modules
`BrownianSchauder`, `BrownianUnit`, `BrownianExist` and `BrownianTools` are an exception to the
next sentence: they are copied from the repository LeanMonetaryEconomics (Copyright (c) 2026
Robert Kirkby, Apache License 2.0), as each of them states.
The results of the other projects are imported, not copied; their notices apply to them.

Tomasz Strzalecki, *Stochastic Choice Theory* (Cambridge University Press, 2025), is cited by page and item. Its text and figures are not distributed. The local copy is excluded from version control.

Original formalization is developed with Claude Code under the user's direction;
mathematical coverage and verification status are recorded separately.
