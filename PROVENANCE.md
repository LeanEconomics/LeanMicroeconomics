# Provenance and convention alignment

Reference audit: 21 October 2026. Both branch heads were resolved before inspecting the
files below. These revisions fix what was read; later upstream changes are not implicitly
adopted.

| Reference | Inspected commit | Role in this repository |
| --- | --- | --- |
| [LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming/tree/d39805f553dfb9619271b32bbf858d3162ca7e4e) | `d39805f553dfb9619271b32bbf858d3162ca7e4e` | Independent chapter packages, stable dependency pins, source maps, corrections and the fresh proof verifier. |
| [LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics/tree/8295256bbd64ab488c8cb436d68e7064db560dfc) | `8295256bbd64ab488c8cb436d68e7064db560dfc` | Explicit hypotheses, reusable mathematical foundations, human/AI provenance, local Mathlib checks and evidence-based upstream tracking. |

## Inspected material

DynamicProgramming:

- [README](https://github.com/LeanEconomics/DynamicProgramming/blob/d39805f553dfb9619271b32bbf858d3162ca7e4e/README.md)
  and the chapter plans `PROPOSAL-SargentStachurski.md` and
  `PROPOSAL-StokeyLucasPrescott.md`.
- The representative `RecursiveMethods/DeterministicDP` chapter's README,
  [CONTRIBUTING](https://github.com/LeanEconomics/DynamicProgramming/blob/d39805f553dfb9619271b32bbf858d3162ca7e4e/RecursiveMethods/DeterministicDP/CONTRIBUTING.md),
  third-party notices, source map, corrections, manifest, Lake configuration and toolchain.
- [Principle.lean](https://github.com/LeanEconomics/DynamicProgramming/blob/d39805f553dfb9619271b32bbf858d3162ca7e4e/RecursiveMethods/DeterministicDP/DeterministicDP/Principle.lean),
  as an example of source-numbered theorems, explicit assumptions, section documentation
  and a corrected endpoint case.
- Its verifier and failure-path tests, and the
  [CI matrix](https://github.com/LeanEconomics/DynamicProgramming/blob/d39805f553dfb9619271b32bbf858d3162ca7e4e/.github/workflows/check.yml).

LeanEconomics:

- [README](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/README.md),
  [CLAUDE.md](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/CLAUDE.md),
  and [UPSTREAM.md](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/UPSTREAM.md).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and its build/documentation,
  dependency-update and release workflows.
- [Berge.lean](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/LeanEconomics/Topology/Berge.lean),
  [Parametric.lean](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/LeanEconomics/DynamicProgramming/Parametric.lean),
  and [DecreasingIncrements.lean](https://github.com/LeanEconomics/LeanEconomics/blob/8295256bbd64ab488c8cb436d68e7064db560dfc/LeanEconomics/Analysis/DecreasingIncrements.lean).
  These illustrate reusable helpers, a check that substantive hypotheses can hold,
  economical assumptions and explicit discussion of existing Mathlib results.

The inspected LeanEconomics tree has a `CLAUDE.md` but no separate `AGENTS.md`,
`CONTRIBUTING.md`, `GOVERNANCE.md`, `CODEOWNERS`, `CODE_OF_CONDUCT.md` or `SECURITY.md`.
Its README describes human direction and review by its own principal. Those roles and
names do not establish governance or authorship for this separate repository.

## Decisions where the references differ

| Issue | Adopted convention |
| --- | --- |
| Package layout | DynamicProgramming's independent chapter projects; no root Lake library or cross-chapter Lake dependencies. |
| Versions | Lean/Mathlib `v4.34.0` from DynamicProgramming. LeanEconomics still uses `v4.34.0-rc2`; its release-candidate pins are not copied here. |
| Incomplete proofs | DynamicProgramming's strict prohibition on placeholders. The older LeanEconomics guidance allowing a visibly annotated unfinished proof is not adopted. |
| Verification | Keep the existing fresh recompilation and named-declaration axiom audit, in addition to normal `lake build` checks with configured linters. |
| CI | Preserve the read-only per-chapter matrix and pinned action revisions. LeanEconomics' documentation deployment, release-writing and dependency-update workflows are not required to build these chapter packages. |
| Naming | Keep chapter namespaces, established definitions and numbered source aliases; use descriptive names for reusable helpers. Do not rename the existing API merely to match another project's vocabulary. |
| Storage | Retain ignored local caches. Dropbox-specific extended attributes and local paths in the reference's environment notes do not apply here. |
| Subject matter | Formalize Kreps's microeconomics. The other repository's recursive-macroeconomics priorities and model-specific differentiability conventions do not replace the book's assumptions. |
| Attribution | State this project's own human direction and Codex assistance; preserve original notices when actual code is copied. |
| Upstream candidates | Record searches and limitations in `UPSTREAM.md`, distinguishing useful local wrappers from possible Mathlib contributions. |

## Dependency and verifier identity

All six implemented chapter manifests have exactly the same `packages` entries as the
inspected DynamicProgramming `RecursiveMethods/DeterministicDP/lake-manifest.json`. The only
top-level manifest difference is the chapter package name. The nine pinned packages are
Mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli.
The Mathlib revision is `5ed2965256430c3649e86755f9576b54eca72435`.

All six chapters use byte-for-byte copies of the following reference files.

| File | SHA-256 |
| --- | --- |
| `scripts/verify.py` | `a70b1fa704dd590f937f8b37682afa88a9d85a9150065acb935c7d2c9589da3b` |
| `scripts/test_verify.py` | `3edbe360ed0a2d9071d2d3402ef2205e116f466f8af213ab241840cd9255666c` |

The dependency and verifier identity checks were repeated for Chapters 1–6 on
2026-11-07. The Chapter 5–6 milestone extends the CI matrix and the cross-chapter
verification to the lottery and income models. The copy inventory records Chapter 6's
use of the Chapter 3 budget and demand results, Chapter 4's finite minima, and Chapter 5's
mixture representation and Borel lottery results. Future changes to the baseline require
their own provenance entry and verification.

## MWG dependency arrangement (Phase 0, 2026-11-13)

The MWG programme (`MicroeconomicTheory/`) departs from the copy rule above at the
user's direction. Its chapters depend on earlier work through Lake requirements rather
than local copies. Phase 0 tested this with a temporary stub project, which was not
committed. The stub had three requirements:

- Mathlib `v4.34.0`;
- `path = "../../Volume1/01_ChoicePreferenceUtility"`;
- LeanEconomics by `git`, pinned to
  [`04deccaf63`](https://github.com/LeanEconomics/LeanEconomics/tree/04deccaf63), which
  provides `LeanEconomics.FixedPoint.kakutani_euclidean`.

Its manifest, made from a Kreps manifest with `lake update` of the two new requirements,
kept all nine Mathlib-family revisions above unchanged. `lake build`, the unchanged
verifier tests (14) and `scripts/verify.py` passed. The fresh audit kept the Kreps and
LeanEconomics imports as library imports, and audited only the stub's own declarations.
The verifier copies are byte-identical to the hashes above. CI fetches the whole pinned
Mathlib cache for a project with more than one Lake requirement, because its
dependencies' Mathlib imports are not listed in its own modules.

## Tirole dependency arrangement (Phase 0, 2026-11-23)

The Tirole programme (`IndustrialOrganization/`) uses the MWG arrangement unchanged: Lake
`path` requirements on Kreps and MWG chapters (`../../MicroeconomicTheory/NN_Project`),
LeanEconomics through those chapters at the same pin, and the same Mathlib-family
revisions. Phase 0 tested it with the Chapter 0 scaffold project itself, which requires
MWG Chapter 14.

## Osborne and Rubinstein dependency arrangement (Phase 0, 2026-12-02)

The Osborne and Rubinstein programme (`GameTheory/`) uses the same arrangement: Lake `path`
requirements on MWG chapters (`../../MicroeconomicTheory/NN_Project`), on Tirole Chapter 11
(`../../IndustrialOrganization/11_GameTheoryManual`) and on earlier `GameTheory/` projects,
LeanEconomics at the same pin, and the same Mathlib-family revisions.

## Krishna dependency arrangement (Phase 0, 2026-12-24)

The Krishna programme (`AuctionTheory/`) uses the same arrangement: Lake `path` requirements on
MWG chapters, on Tirole Chapter 11 and on earlier `AuctionTheory/` projects, LeanEconomics
through those chapters at the same pin, and the same Mathlib-family revisions. Phase 0 tested
it with a temporary stub, not committed, that required MWG Chapters 6 and 23 and Tirole
Chapter 11. The programme is developed with Claude Code (Anthropic) under the user's direction.
Vijay Krishna's *Auction Theory* (2nd edition, 2010) remains copyrighted by its rights holders
and is not distributed.

## Laffont-Martimort dependency arrangement (Phase 0, 2026-12-25)

The Laffont-Martimort programme (`IncentiveTheory/`) uses the same arrangement: Lake `path`
requirements on MWG chapters, Tirole and Osborne-Rubinstein projects and earlier
`IncentiveTheory/` projects, LeanEconomics through those projects at the same pin, and the same
Mathlib-family revisions. The programme is developed with Claude Code (Anthropic) under the
user's direction. Jean-Jacques Laffont and David Martimort's *The Theory of Incentives I: The
Principal-Agent Model* (draft of 6 February 2001) remains copyrighted by its rights holders and
is not distributed.

## Topkis dependency arrangement (Phase 0, 2026-12-25)

The Topkis programme (`Supermodularity/`) uses the same arrangement: Lake `path` requirements on
MWG chapters and earlier `Supermodularity/` projects, and the same Mathlib-family revisions. The
programme is developed with Claude Code (Anthropic) under the user's direction. Donald M.
Topkis's *Supermodularity and Complementarity* (Princeton University Press, 1998) remains
copyrighted by its rights holders and is not distributed.

## Chambers-Echenique dependency arrangement (Phase 0, 2026-12-25)

The Chambers-Echenique programme (`RevealedPreferenceTheory/`) uses the same arrangement: Lake
`path` requirements on Kreps and MWG chapters, `Supermodularity/` projects and earlier
`RevealedPreferenceTheory/` projects, and the same Mathlib-family revisions. The programme is
developed with Claude Code (Anthropic) under the user's direction. Christopher P. Chambers and
Federico Echenique's *Revealed Preference Theory* (Cambridge University Press, 2016) remains
copyrighted by its rights holders and is not distributed.

## Kreps Chapters 7–16 continuation (2026-12-03)

At the user's request, the remaining Kreps chapters are developed by dedicated chapter
agents in parallel, with joint integration and source review. The independent-package
arrangement and Lean/Mathlib pins are unchanged. Reuse now also includes attributed local
copies of the existing MWG formalization at repository commit
`1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`. These are copies within the receiving Kreps
namespace, not additional Lake dependencies. Selected proofs retain their originating
file and revision in module headers and chapter third-party notices.

The root copy inventory records complete-file mappings and the exact namespace/import
adaptations. Joint verification hashes both originals and copies, including MWG originals
outside the jointly compiled Kreps libraries. It also checks substantive compositions
between the independently defined chapter interfaces. The chapter source maps distinguish
audited partial results from complete source coverage; copied theorem counts do not count
as newly formalized Kreps results.

Chapter 14 additionally copies five fixed-point proof modules from LeanEconomics at
`04deccaf63f7e95d0d23c50fed44c7ea69f57e5a`. The local declarations are freshly compiled
and axiom-audited alongside the chapter. Its
[fixed-point provenance ledger](Volume1/14_GeneralEquilibrium/docs/fixed-point-provenance.json)
records immutable raw-source URLs, original and adapted SHA256 hashes, and the focused
import adaptations. Integration independently checked all five original Git blobs and
the equality of proof bodies after removing imports and normalizing namespaces.
These external files are separate from the root inventory of in-repository full copies.

For concurrent integration, a detached worktree freezes the published chapter snapshots
and the completed new packages. It permits ongoing chapter work without changing the
sources under a joint audit. Verification records refer to the exact source hashes
published in the resulting commit, rather than uncommitted continuation work.

## Authorship, licenses and review

The original formalization and supporting documentation are developed with OpenAI Codex,
including parallel agents, under the user's direction. Existing file headers identify
the contributors collectively. The user determines scope; economic interpretation and
source correspondence require substantive review. Lean checks the encoded propositions,
and the verifier separately records their transitive axioms and source hashes. A kernel
check does not imply that an external researcher or reference-project maintainer reviewed
the economics.

The MWG programme is developed with Claude Code (Anthropic) under the user's direction,
with the same review caveats. So are the Tirole and the Osborne and Rubinstein programmes.

Original project material is Apache 2.0 licensed. Lean, Mathlib, copied verification code
and other dependencies retain their notices. See the chapter `THIRD_PARTY_NOTICES.md`
files for copied material, including the Chapter 1 prerequisites copied into Chapter 2.
The convention documents are newly written adaptations; no LeanEconomics proof module
was copied as part of this alignment.

Kreps's book remains copyrighted by its rights holders. The repository cites printed
pages, result numbers and bibliographic details, and keeps the locally supplied PDF
outside version control. It does not distribute the textbook or its figures.
The same applies to Mas-Colell, Whinston and Green's *Microeconomic Theory* (1995) and to

Tirole's *The Theory of Industrial Organization* (1988), and to Osborne and Rubinstein's
*A Course in Game Theory* (1994).

## Kreps Chapter 16 Student's Guide

The public [Princeton University Press Chapter 16 guide](https://pup-assets.s3.amazonaws.com/public/resources/9780691155838/microeconomic-foundations-1-chap16guide.pdf),
SG-16.16–18, was consulted on 2026-12-03 for Problem 16.15's firm objective and
subsequent-owner technology qualification. The formal subtree-splicing condition,
proofs and supplementary counterexample are this repository's implementation.
The guide remains an external source; its PDF and prose are not distributed here.

