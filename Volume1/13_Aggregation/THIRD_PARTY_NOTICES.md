# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are unchanged copies from Chapter 6, originating in
LeanEconomics/DynamicProgramming, commit `d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Copyright and attribution
belong to their original contributors. The pinned project configuration follows that
repository's independent-chapter convention.

David M. Kreps, *Microeconomic Foundations I: Choice and Competitive Markets*,
Princeton University Press, ISBN 978-0-691-15583-8, is cited by printed page and result.
Its text and figures are not distributed. The local PDF and derived page images are ignored.

Original formalization is developed with OpenAI Codex under the user's direction.
Neither the reference repository maintainers nor the textbook author are represented as
reviewers of this work. Mathematical coverage and verification are recorded separately.

This independent package copies the full import closure of MWG Chapter 5's
`MWGProduction/Aggregation.lean` at repository commit `1d3b13b`: production, classical demand,
consumer choice, and earlier Kreps consumer/preference foundations. It also copies MWG
Chapter 17's `MWGPositiveEquilibriumTheory/ShapleyFolkman.lean` at that commit. Original
copyright headers are retained and each module records its origin. Namespaces/imports are
changed to `Kreps.Aggregation`/`Aggregation`; the unused equilibrium import in the
Shapley–Folkman file is replaced by Mathlib tactics. The root consistency mapping records
the exact source and substitutions for every copied module.

The lifted Carathéodory argument and the replication bounds were already formalized in that
MWG source. New Kreps wrappers, scalar and certificate radius proofs, the Euclidean
nonattainment counterexample, exact replication grids, and utility witnesses
are distinguished from these copies in the source map. The MWG book is Mas-Colell, Whinston
and Green, *Microeconomic Theory*, Oxford University Press (1995).

Chapter 3's `ConsumerDemand/HomotheticDemand.lean` is additionally copied at commit
`1ebcd70`, with only import/namespace substitutions and attribution. It provides the
preference-based scaling of the full demand correspondence used in Antonelli's theorem.
The source and substitutions are recorded in `docs/new-copy-mappings.json` for the
joint consistency audit.

`QuasilinearBundles` retains three definitions and three selected elementary proofs
from Chapter 3 at `0c49aa8d029bcc844b4f59c8f0318b147742aaca`:
`QuasiLinearDemand.lean` (`NonmoneyPrices`, `NonmoneyBundle`),
`QuasiLinearUniqueness.lean` (`expenditure_nonmoney_split`), and
`QuasiLinearWealth.lean` (`NumeraireResidualBundle`, `nonmoney_residualBundle`,
`residualBundle_expenditure`). Only the namespace/import context changes. These
are attributed excerpts, not additional whole-module copies. The general surplus,
strict-concavity, affine-demand and aggregate arguments are new Chapter 13 work.
