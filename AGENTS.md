# Working on KrepsFoundations

This repository formalizes David M. Kreps, *Microeconomic Foundations I*, chapter by
chapter. The user sets the mathematical scope. Chapters 1–6 have completed their source
reviews and proof audits. Chapters 8–10, 12 and 15 have also completed source reviews and
proof audits. Chapters 7, 11, 13, 14 and 16 have audited partial checkpoints and remain in
parallel development. The chapter source maps identify all remaining obligations.
Keep status claims tied to the actual statements and completed verification, rather than
declaration counts alone.

The convention references and their exact revisions are recorded in
[PROVENANCE.md](PROVENANCE.md). This file combines DynamicProgramming's independent
chapter and audit workflow with LeanEconomics' reusable mathematics and provenance
practice. The reference repositories are sources to inspect, not additional dependencies.

The repository also formalizes Mas-Colell, Whinston and Green, *Microeconomic Theory*,
under `MicroeconomicTheory/`; see the MWG section below and
[PROPOSAL-MicroeconomicTheory.md](PROPOSAL-MicroeconomicTheory.md). Everything in this
file applies to it except where that section says otherwise.

It also formalizes Tirole, *The Theory of Industrial Organization*, under
`IndustrialOrganization/`; see the Tirole section below and
[PROPOSAL-IndustrialOrganization.md](PROPOSAL-IndustrialOrganization.md). The MWG
section applies to it, with the differences listed there.

It also formalizes Osborne and Rubinstein, *A Course in Game Theory*, under `GameTheory/`;
see the Osborne and Rubinstein section below and [PROPOSAL-GameTheory.md](PROPOSAL-GameTheory.md).
The MWG section applies to it, with the differences listed there.

It also formalizes Krishna, *Auction Theory*, under `AuctionTheory/`; see the Krishna section
below and [PROPOSAL-AuctionTheory.md](PROPOSAL-AuctionTheory.md). The MWG section applies to
it, with the differences listed there.

It also formalizes Laffont and Martimort, *The Theory of Incentives I*, under
`IncentiveTheory/`; see the Laffont-Martimort section below and
[PROPOSAL-IncentiveTheory.md](PROPOSAL-IncentiveTheory.md). The MWG section applies to it, with
the differences listed there.

It also formalizes Topkis, *Supermodularity and Complementarity*, under `Supermodularity/`; see
the Topkis section below and [PROPOSAL-Supermodularity.md](PROPOSAL-Supermodularity.md). The MWG
section applies to it, with the differences listed there.

It also formalizes Chambers and Echenique, *Revealed Preference Theory*, under
`RevealedPreferenceTheory/`; see the Chambers-Echenique section below and
[PROPOSAL-RevealedPreference.md](PROPOSAL-RevealedPreference.md). The MWG section applies to it,
with the differences listed there.

It also formalizes Börgers, *An Introduction to the Theory of Mechanism Design*, under
`MechanismDesign/`; see the Börgers section below and
[PROPOSAL-MechanismDesign.md](PROPOSAL-MechanismDesign.md). The MWG section applies to it, with
the differences listed there.

It also formalizes Strzalecki, *Stochastic Choice Theory*, under `StochasticChoiceTheory/`; see the
Strzalecki section below and [PROPOSAL-StochasticChoice.md](PROPOSAL-StochasticChoice.md). The MWG
section applies to it, with the differences listed there.

It also formalizes Gilboa, *Theory of Decision under Uncertainty*, under `DecisionTheory/`; see the
Gilboa section below and [PROPOSAL-DecisionTheory.md](PROPOSAL-DecisionTheory.md). The MWG section
applies to it, with the differences listed there.

## Project structure and environment

- Each `Volume1/NN_Project/` directory is an independent Lake project. Use the two-digit
  book chapter number for `NN` and the unprefixed `Project` for the Lake package,
  Lean library, module imports and `Kreps.Project` namespace. Run Lake from that directory.
  There is no root Lake package or dependency on another chapter.
- Keep Lean `leanprover/lean4:v4.34.0`, Mathlib `v4.34.0`, and the committed transitive
  dependency revisions. The resolved Mathlib revision is
  `5ed2965256430c3649e86755f9576b54eca72435`. Do not silently move a chapter to another
  version, including the release-candidate version used by the LeanEconomics reference.
- Preserve the configured standard Mathlib linters, explicit implicit-variable settings,
  and `maxSynthPendingDepth`. Use ordinary `lake build` during development so these
  project options are applied.
- Preserve `.lake/` caches during ordinary development. Do not put local toolchain,
  cache, PDF or machine-specific paths into project configuration.
- Reuse prior chapter material by making attributed local copies in the receiving
  chapter's namespace. Record the originating commit and review all affected copies
  when changing a common definition or statement.
- Keep full-copy mappings in `consistency/copies.json` and semantic interface checks in
  `consistency/ChapterBridges.lean`. After changing shared foundations, run the root
  consistency tests and `python scripts/verify_consistency.py`, in addition to affected
  chapter audits. Preserve independent packages; this check compiles their sources jointly.

## Mathematical work

- Read the relevant source statement, proof, examples and exercises before implementing
  it. Record printed pages and result numbers in docstrings and source maps.
- Preserve the book's domains, quantifiers and endpoints. Supply primitive-assumption
  wrappers when an intermediate theorem uses representation, attainment, separability
  or another conclusion that the source derives.
- A theorem with the desired conclusion as an assumption does not complete the source
  result. A finite special case does not complete an infinite-domain statement. When a
  problem requests a particular construction, formalize that construction and its steps.
- If the printed claim is false or ambiguous, expose the issue in `docs/corrections.md`
  and prove a faithful corrected statement or counterexample. Do not silently strengthen
  the assumptions and report the unqualified source claim as complete.
- Search the pinned local Mathlib first and check the actual hypotheses and API names.
  Use established Mathlib notions when available; describe the bridge when the chapter
  needs a domain-internal economics definition. Prefer focused imports.
- State useful general results separately from economic specializations. Check that
  major packages of hypotheses have meaningful examples or an existing witness; do not
  introduce smoothness, monotonicity or nonemptiness merely to simplify a proof.
- Keep the existing naming scheme: descriptive theorem names, numbered source aliases,
  and the chapter's established definition names. Avoid unrelated API renaming.
- Every Lean file needs its Apache 2.0 header and module documentation. Public
  definitions and results need concise documentation. Use UTF-8, LF, and lines of at
  most 100 characters.

## Proof checking and completion

- Do not add proof placeholders, new axioms, `unsafe` proof shortcuts or `native_decide`.
  The only allowed transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`.
  Keep incomplete obligations in the source inventory instead of executable placeholders.
- The copied `scripts/verify.py` and `scripts/test_verify.py` are the audit baseline.
  Do not modify them to accommodate a failing proof, count or warning. Do not suppress
  configured linters to turn a failing check into a passing check.
- During iteration run `lake build <Chapter.Module>` for changed modules. Before a
  verified milestone run, from each affected chapter:

  ```sh
  python -m unittest discover -s scripts -p 'test_*.py' -v
  python scripts/verify.py
  ```

- Update the root module, `proof-manifest.json`, chapter README library map,
  `docs/source-map.md` and relevant correction/appendix inventories with mathematical
  changes. The source map distinguishes complete results, partial results and remaining
  obligations. Verification JSON records a run; it is not a proof of source fidelity.
- A passing module build is an iteration check. Full completion also requires the fresh
  recompilation, transitive-axiom audit and source review. Only report the checks actually
  performed, against the source snapshot that they checked.
- In parallel work, agree on file ownership and keep shared integration files with the
  coordinator. Review a frozen snapshot for the final audit so subsequent edits cannot
  be confused with checked source. Preserve other contributors' changes.

## Mas-Colell, Whinston and Green (`MicroeconomicTheory/`)

- Each `MicroeconomicTheory/NN_Project/` directory is an independent Lake project, with
  the two-digit book chapter number. The Lake package and library are `MWG<Project>`, the
  namespace is `MWG.<Project>`, and modules are imported as `MWG<Project>.Module`.
- **Dependencies replace copies.** Unlike `Volume1/`, an MWG chapter uses earlier work
  through Lake requirements: a `path` requirement for Kreps chapters and earlier MWG
  chapters, and a `git` requirement pinned to a commit for other LeanEconomics
  repositories. Every dependency must resolve to the Mathlib and transitive pins above.
  Create the manifest by copying a Kreps `lake-manifest.json`, renaming the package and
  running `lake update <new dependencies>` only. Check that the Mathlib-family revisions
  are unchanged. Remove an unused requirement before the chapter is committed.
- `proof-manifest.json` lists only the chapter's own modules. `scripts/verify.py` (the
  unchanged baseline copy) keeps imports from dependencies as library imports in the
  fresh audit. Dependency declarations are therefore trusted from their own audited
  projects, not re-audited.
- Check a dependency's hypotheses against MWG's statement before using it; a theorem with
  a similar name is not enough. Record each use in the source map with the providing
  package and commit.
- Cite as `MWG, Prop. 3.D.3, p. 56` or `MWG, Exercise 3.D.6, p. 98`. Numbered aliases follow
  `proposition_3_D_3`, `definition_16_C_1`, `example_6_B_2` and `exercise_3_D_6`, with
  `M_` for the Mathematical Appendix (`theorem_M_I_1`). Each appendix section is formalized
  in the first chapter that uses it.
- The local source is an image scan: work from the page images. OCR text is only a search
  aid, and OCR artefacts are never textbook corrections.
- **One Mathlib on disk.** A project's `.lake` is a link to a build directory outside the
  repository. That directory's `packages` is either a link to the single shared package
  directory, or a real directory of per-package links to it plus clones of the chapter's
  git dependencies. Never run a command that downloads a second Mathlib or writes into the
  shared packages.

## Tirole (`IndustrialOrganization/`)

Everything in the MWG section applies, with these differences:

- Directories `IndustrialOrganization/NN_Project/`, where `00` is the theory of the firm.
  The Lake package and library are `TIO<Project>` and the namespace is `TIO.<Project>`.
- Tirole numbers few results. A claim derived in the text is named after the numbered
  equation it characterises (`eq_5_3`), or by section and order (`claim_5_3_a`), with a
  docstring citing section and page: `**Claim** (Tirole, §5.3, p. 214)`. Exercises are
  `exercise_5_3`, and review exercises `review_exercise_17`. A review exercise goes in the
  first chapter of its bracket tag, in a module `ReviewExercises`.
- Supplementary sections and chapter appendices are in scope.
- The local scan lacks some printed pages; the proposal lists them. A claim on a missing
  page is recorded as OPEN ("page not in source copy"), not reconstructed from other
  sources.
- Cite as `Tirole, §5.3, p. 214` or `Tirole, Exercise 5.3, p. 216`.

## Osborne and Rubinstein (`GameTheory/`)

Everything in the MWG section applies, with these differences:

- Directories `GameTheory/NN_Project/` (`01`-`16`, the project plan is in the proposal).
  The Lake package and library are `OR<Project>` and the namespace is `OR.<Project>`.
- Osborne and Rubinstein number items by page. Declarations carry the book's number:
  `proposition_20_3`, `lemma_33_2`, `definition_44_1`, `exercise_35_1` (subparts
  `exercise_35_1_a`), `example_15_3`; an unnumbered claim is `claim_<section>_<letter>`
  (`claim_2_4_a`). Docstrings cite the item and page: `**Proposition 20.3** (O&R, p. 20)`.
- Preferences are the primitive where the book uses preference relations, with a bridge to
  payoff representations; definitions shared with MWG are bridged, not duplicated.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- Cite as `O&R, Proposition 20.3, p. 20` or `O&R, Exercise 35.1, p. 35`.

## Krishna (`AuctionTheory/`)

Everything in the MWG section applies, with these differences:

- Directories `AuctionTheory/NN_Project/`; the project plan is in the proposal, and `00` holds
  Appendices A-D and F. The Lake package and library are `Krishna<Project>` and the namespace is
  `Krishna.<Project>`.
- Declarations carry the book's number: `proposition_2_2`, `lemma_9_1`, `example_4_3`,
  `equation_6_4`, `problem_2_5` (subparts `problem_2_5_a`). An unnumbered claim is
  `claim_<chapter>_<letter>` (`claim_2_a`), or has a descriptive name, with the page in the
  docstring: `**Proposition 2.2** (Krishna, p. 15)`.
- Ties are broken uniformly at random and are part of the model. "Symmetric equilibrium" means
  optimal against all bids, not only bids in the range of the strategy.
- Results of MWG, Tirole and Osborne-Rubinstein are imported, and Krishna's version derived.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- The local text layer drops minus signs, superscripts and fraction bars. Check every formula
  against the page image; extraction faults are never textbook corrections.

## Laffont-Martimort (`IncentiveTheory/`)

Everything in the MWG section applies, with these differences:

- Directories `IncentiveTheory/NN_Project/`, one for each of Chapters 2-9. The Lake package and
  library are `Incentives<Project>` and the namespace is `Incentives.<Project>`.
- The source is the authors' draft of 6 February 2001. Page and item numbers, and all
  corrections, refer to that draft, not to the published edition.
- Declarations carry the book's number: `proposition_2_1`, `definition_2_1`, `equation_2_28`. An
  unnumbered claim is `claim_<chapter>_<descriptive name>`, with the page in the docstring:
  `**Proposition 2.1** (Laffont-Martimort, p. 50)`.
- An "optimal contract" is optimal among all incentive-feasible contracts of the stated problem.
  Constraints that the book drops are checked, existence is proved, and first-order conditions
  are derived.
- A verbal proposition is stated as the precise claim that its model supports.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- The local text layer drops underlines, overbars and fraction bars. Check every formula against
  the page image; extraction faults are never textbook corrections.

## Topkis (`Supermodularity/`)

Everything in the MWG section applies, with these differences:

- Directories `Supermodularity/NN_Project/`, one for each block of sections in the proposal. The
  Lake package and library are `Topkis<Project>` and the namespace is `Topkis.<Project>`.
- Declarations carry the book's number: `theorem_2_8_1`, `lemma_2_6_2`, `corollary_3_9_1`,
  `example_2_2_7`; parts get suffixes (`theorem_2_4_5_a`). An unnumbered claim is
  `claim_<section>_<descriptive name>`, with the page in the docstring:
  `**Theorem 2.8.1** (Topkis, p. 76)`.
- Results are stated for general lattices and partially ordered sets wherever the book does so.
- The order on sets is the induced set order `InducedLE` of project 01. The book leaves implicit
  that ordered sets are nonempty sublattices; a theorem says so where it needs it.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- The local text layer drops primes, brackets, order signs and "not equal" signs. Check every
  formula against the page image; extraction faults are never textbook corrections.

## Chambers-Echenique (`RevealedPreferenceTheory/`)

Everything in the MWG section applies, with these differences:

- Directories `RevealedPreferenceTheory/NN_Project/`, one for each block of chapters in the
  proposal. The Lake package and library are `CE<Project>` and the namespace is `CE.<Project>`.
- Declarations carry the book's number: `theorem_2_19`, `lemma_1_12`, `proposition_2_22`; parts
  get suffixes. An unnumbered claim is `claim_<section>_<descriptive name>`, with the page in the
  docstring: `**Theorem 2.19** (Chambers-Echenique, p. 26)`.
- Preferences are plain relations `X → X → Prop`, and order pairs are those of project 01.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- A result that the book only cites is attempted in project 11, and is marked open until proved.
- The local text layer drops primes and preference symbols. Check every formula against the page
  image; extraction faults are never textbook corrections.

## Börgers (`MechanismDesign/`)

Everything in the MWG section applies, with these differences:

- Directories `MechanismDesign/NN_Project/`, one for each block of chapters in the proposal. The
  Lake package and library are `Borgers<Project>` and the namespace is `Borgers.<Project>`.
- Declarations carry the book's number: `proposition_5_2`, `lemma_2_1`, `corollary_7_1`; parts get
  suffixes. An unnumbered claim is `claim_<section>_<descriptive name>`, with the page in the
  docstring: `**Proposition 5.2** (Börgers, p. 100)`.
- Optimality results say that a rule is optimal and, where true, that every other optimal rule
  agrees with it outside a set of probability zero.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- The local PDFs are reflowed and the text layer garbles formulas. Check every formula against the
  page image; extraction faults are never textbook corrections.

## Strzalecki (`StochasticChoiceTheory/`)

Everything in the MWG section applies, with these differences:

- Directories `StochasticChoiceTheory/NN_Project/`, as listed in the proposal. The Lake package and
  library are `Strzalecki<Project>` and the namespace is `Strzalecki.<Project>`.
- Declarations carry the book's number: `proposition_2_3`, `theorem_2_12`, `example_2_14`; an
  unnumbered claim is `claim_<section>_<descriptive name>`, with the page in the docstring:
  `**Proposition 2.3** (Strzalecki, p. 21)`.
- Many results have no proof in the book; the proofs here are our own. A result marked with a dagger
  in the book is stated with a condition of our own, marked as ours, or is left open.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- Check every formula against the page image; extraction faults are never textbook corrections.

## Gilboa (`DecisionTheory/`)

Everything in the MWG section applies, with these differences:

- Directories `DecisionTheory/NN_Project/`, as listed in the proposal. The Lake package and library
  are `Gilboa<Project>` and the namespace is `Gilboa.<Project>`.
- The source is the lecture-notes draft of 22 July 2008, not the edition published in 2009. Page and
  theorem numbers are those of the draft; every README says so.
- The eleven numbered theorems are `theorem_1` to `theorem_11`; an unnumbered claim is
  `claim_<section>_<descriptive name>`, with the page in the docstring: `**Theorem 8** (Gilboa, p. 215)`.
- Most results have no complete proof in the book; the proofs here are our own.
- A false printed claim is proved false (`..._printed_false`) beside the corrected statement.
- Check every formula against the page image; extraction faults are never textbook corrections.

## Attribution and reusable work

Keep copyright and third-party notices for adapted code. Cite the book by result and page
without reproducing its text or figures. Record human direction and AI assistance
accurately; do not transfer the reference repositories' authorship or claim their
maintainers reviewed this work. See each chapter's `THIRD_PARTY_NOTICES.md`.

Track potentially reusable mathematical additions in [UPSTREAM.md](UPSTREAM.md), with
the Mathlib revision searched, existing related lemmas, and the work needed before any
upstream proposal. A candidate is not a novelty claim or an upstream submission.
