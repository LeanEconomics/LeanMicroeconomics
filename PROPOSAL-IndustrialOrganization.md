# Proposal: Tirole, *The Theory of Industrial Organization*, in Lean

**Source.** Jean Tirole, *The Theory of Industrial Organization*, MIT Press, 1988 (seventh
printing, 1994). The local copy is
`Various Textbooks/Tirole - Theory of Industrial Organization.pdf` (kept outside version
control). It is a 476-page **image scan with no text layer**, one printed page per PDF
page. A working OCR is kept outside the repository at
`~/.cache/lean-builds/tirole-work/ocr/pNNN.txt`, with PDF page numbers. It is a search aid
only: every statement, number and page cited in Lean is checked against the rendered page
image, as for MWG.

**The scan is incomplete.** Phase 0 located the missing printed pages from the printed page
numbers in the page footers. The PDF-to-printed offset is +7 for pp. 1–60, +3 for pp. 65–131,
+2 for pp. 133–299, +1 for pp. 301–303, 0 for pp. 305–359, −1 for pp. 361–421 and −2 from
p. 423. The pages missing from the copy are:

| Printed pages | Content | Effect |
| --- | --- | --- |
| 61–64 | Part I title page and Introduction to Part I (prose overview) | nothing to formalise; the overview is listed only |
| 132 | end of the Ch 2 references, or blank | none |
| **300** | end of §7.5 (supplementary section: vertical differentiation and monopolistic competition) and the start of Ch 7's Answers and Hints | **mathematical content missing**: the claims on that page are OPEN until the page is supplied |
| 304 | blank page after the Ch 7 references | none |
| 360 | last page of the Ch 8 references | none |
| 422 | last page of the Ch 10 references | none |

**Book.** An Introduction, a chapter on the theory of the firm, two parts with 11
chapters, and 43 review exercises, pp. 1–472:

- **Introduction** (pp. 1–14) and **The Theory of the Firm** (pp. 15–60; Tirole calls it
  chapter "0").
- **Part I, The Exercise of Monopoly Power** (Ch 1–4, pp. 61–203).
- **Part II, Strategic Interaction** (Ch 5–11, pp. 204–459). Ch 11 is a "user's manual" on
  noncooperative game theory.
- **Review Exercises** (pp. 460–472). Each is tagged with its most relevant chapter, in
  brackets.

Each chapter has a main text and a **Supplementary Section** of harder material. Some
chapters also have an appendix, e.g. the heuristic proof of the Coase conjecture in Ch 1.
Exercises appear in the text, starred by difficulty, with answers or hints at the chapter
end.

**Tirole's style differs from MWG's.** Results are rarely labelled "Proposition". Most
are derived inside worked models, with numbered equations `(N.k)`, and stated in the
prose. Formalising the book therefore means:

- building each model;
- stating each derived claim as a theorem;
- proving every in-text exercise.

Decision 3 fixes how claims without numbers are named.

**Target.** This repository (`LeanEconomics/KrepsFoundations`), in a new top-level folder
`IndustrialOrganization/` next to `Volume1/` (Kreps) and `MicroeconomicTheory/` (MWG).
Tirole depends heavily on MWG's game theory and market-power chapters (§3), which are
committed but not yet pushed, on stacked branches up to `mwg-ch23-mechanism-design`. The
scaffold therefore branches from that tip.

**Status.** Proposal, 2026-11-23. The user asked to start, one chapter at a time, with the
§5 decisions as drafted (2026-11-23). Phase 0 on branch `tio-scaffold`.

---

## 1. Layout

```text
KrepsFoundations/
├── Volume1/                       Kreps (existing)
├── MicroeconomicTheory/           MWG (complete, 23 chapters)
├── IndustrialOrganization/        Tirole, one independent Lake project per chapter
│   ├── 00_TheoryOfTheFirm/
│   ├── 01_Monopoly/
│   ├── ...
│   └── 11_GameTheoryManual/
└── PROPOSAL-IndustrialOrganization.md
```

- **Directories.** `IndustrialOrganization/NN_Project/`, with a two-digit chapter number.
  The theory-of-the-firm chapter is `00`, following Tirole's own "[0]" label.
- **Names.** Lake package and library `TIO<Project>`, namespace `TIO.<Project>`. The
  prefix avoids clashes with MWG and Kreps roots.
- **Per-chapter files.** The same set as MWG, with the scripts byte-identical to the
  `PROVENANCE.md` baselines:
  - README with library map, `CONTRIBUTING.md`, `LICENSE`, `THIRD_PARTY_NOTICES.md`;
  - `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `proof-manifest.json`;
  - `docs/source-map.md`, `docs/corrections.md`;
  - `scripts/verify.py`, `scripts/test_verify.py`, and the generated `verification/`.
- **Root README.** A "Tirole, *The Theory of Industrial Organization*" table section, and
  one CI matrix entry per chapter.

## 2. Environment: one shared Mathlib

The arrangement is the same as for MWG, with no second Mathlib copy:

- Each project's `.lake` is a symlink to
  `~/.cache/lean-builds/KrepsFoundations-TIO-<Project>-<key>`.
- That directory's `packages/` links to the one shared package set in
  `~/.cache/lean-builds/EconomicGrowth-SolowSwan/packages`.
- LeanEconomics (pinned `04decca`, already reached through MWG Ch 3) is pre-seeded from
  the MWG build, including its Kakutani and Brouwer oleans.

The MWG scaffolding scripts (`newproject.sh`, `commit-chapter.py`, the agent brief) are
reused with the folder, prefix and PDF path changed.

## 3. Chapter projects

**How the counts were made.** IT counts the in-text exercises found in the OCR, as unique
"Exercise N.k" labels. They are **lower bounds**, since the OCR drops some labels.
**Rev** is the number of review exercises tagged with the chapter; the tags still need
checking against the images. There are no D/P columns, because Tirole numbers few
definitions or propositions; the source inventory in each chapter's step 1 produces the
real list of claims.

| Ch | Directory under `IndustrialOrganization/` | Pages | IT | Main content | MWG material to require | Main obstacle |
| ---: | --- | --- | ---: | --- | --- | --- |
| 0 | `00_TheoryOfTheFirm` | 15–60 | — | Transaction costs, incomplete contracts and hold-up, the profit-maximisation hypothesis; supplementary principal–agent | Ch 14 (principal–agent), Ch 13 | hold-up and underinvestment models are informal; their stated claims must be pinned down |
| 1 | `01_Monopoly` | 65–94 | 10 | Monopoly pricing, multiproduct monopoly, cost distortions, rent seeking; supplementary durable goods, Coase conjecture (appendix: heuristic proof) | Ch 10 (surplus), Ch 12.B | Coase conjecture: the book's heuristic gap-case proof is formalised; the general Gul–Sonnenschein–Wilson theorem is beyond the text |
| 2 | `02_ProductSelection` | 95–131 | 9 | Product space, product selection and welfare (Spence), quality and information (lemons, warranties), advertising; supplementary repeat purchases and reputation | Ch 13 (adverse selection), Ch 9 | quality and signalling equilibria |
| 3 | `03_PriceDiscrimination` | 133–168 | 10 | Perfect, third-degree and second-degree discrimination; supplementary nonlinear pricing | Ch 14.C and Ch 23.F (screening, monotone virtual valuation) | nonlinear pricing with a continuum of types (envelope and monotonicity, as in MWG Ch 23) |
| 4 | `04_VerticalControl` | 169–203 | 7 | Double marginalisation, vertical restraints (RPM, exclusive territories), intra- and interbrand competition; supplementary competition-reducing restraints | Ch 12 | many models with uncertainty and private information about retail demand |
| 5 | `05_ShortRunPriceCompetition` | 209–238 | 9 | Bertrand paradox, capacity constraints and decreasing returns (Kreps–Scheinkman), Cournot, concentration indices; supplementary quantity competition | Ch 8, Ch 12 (Bertrand, Cournot, existence) | **Kreps–Scheinkman** (mixed-strategy price subgame). MWG Ch 12 left it cited and OPEN; here it is in scope |
| 6 | `06_DynamicPriceCompetition` | 239–276 | 10 | Collusion, supergames and folk theorems, price rigidities (Maskin–Tirole alternating moves), reputation for friendly behaviour; supplementary dynamic games and tacit collusion | Ch 12 App A (folk theorem), Ch 9 | Markov perfect equilibria in alternating-move games (Maskin–Tirole edgeworth cycles and kinked demand) |
| 7 | `07_ProductDifferentiation` | 277–304 | 3 | Hotelling (linear and quadratic transport), Salop circle, monopolistic competition (Chamberlin, Dixit–Stiglitz), informative advertising; supplementary vertical differentiation (Shaked–Sutton) | Ch 8, Ch 12 | d'Aspremont–Gabszewicz–Thisse nonexistence with linear costs, existence with quadratic costs; p. 300 missing from the scan |
| 8 | `08_EntryAccommodationExit` | 305–360 | 8 | Natural monopoly and contestability, Stackelberg–Spence–Dixit, the taxonomy of business strategies (top dog, puppy dog, …), applications, prices vs quantities; supplementary barriers to entry or mobility | Ch 9 (SPE), Ch 12 | comparative statics by strategic complements and substitutes: needs sign conditions on cross partials, done like MWG's implicit-function bridges |
| 9 | `09_InformationStrategicBehavior` | 361–388 | 2 | Limit pricing (Milgrom–Roberts), predation for merger, multimarket reputation, long purse; supplementary Darwinian selection | Ch 9 (PBE), Ch 13 (signalling, intuitive criterion) | separating and pooling equilibria of the limit-pricing game under the intuitive criterion |
| 10 | `10_ResearchDevelopment` | 389–422 | 3 | Value of innovation (Arrow replacement effect), patent races (memoryless, Poisson), patent welfare, adoption of new technologies, network externalities and standards; supplementary licensing and research joint ventures | Ch 8 | exponential-hazard races need expected discounted values as integrals (Mathlib measure theory) |
| 11 | `11_GameTheoryManual` | 423–459 | 12 | Games and strategies, Nash, perfect, Bayesian and perfect Bayesian equilibrium; supplementary refinements, existence, signalling | Ch 7, 8, 9 (game trees, Kuhn, Nash existence, SPE, sequential equilibrium), Ch 13 App A | largely bridges to MWG; the new parts are the PBE definitions Tirole uses and the supplementary refinements |
| R | Review exercises | 460–472 | 43 | Tagged `[0]`–`[11]` | — | placement follows decision 5 |

Part I barely depends on Ch 11. Part II uses it throughout, but the needed game theory
already exists in MWG Ch 7–9, so Ch 11 can stay in book order (decision 6).

**Scale.** There is no theorem-count estimate before each chapter's inventory, following
the Kreps rule. For a rough guide, Tirole's 460 text pages are about half of MWG's, and
MWG produced about 9,400 audited theorems. Tirole's density is lower (models more than
lemmas), but each model brings existence, comparative-statics and welfare claims.

## 4. Conventions carried over

Everything in the MWG brief carries over unchanged. Specifically:

- **Sources and proofs:** read page images, not OCR; re-prove the book's statements in
  the book's setting.
- **Errors:** prove a counterexample plus a corrected statement for every false claim,
  and record it in `docs/corrections.md`.
- **No faked results:** no hypothesis that carries the conclusion; every hypothesis
  bundle has a proved instance; anything beyond reach is recorded as OPEN with what is
  missing.
- **Mathlib and syntax:** no `import Mathlib`; the same forbidden-keyword and
  line-length rules.
- **Commits:** verify green before every commit; one stacked branch per chapter
  (`tio-chNN-<name>`); `git commit -o <paths>`; never push.
- **Agents:** at most two Lean processes at once; main agent, then a closer agent for
  OPEN items; the coordinator verifies independently before each commit.

## 5. Decisions to settle

1. **Folder, prefix and namespace.** Proposed: `IndustrialOrganization/NN_Project/`,
   library `TIO<Project>`, namespace `TIO.<Project>`, with Theory of the Firm as `00`.
2. **Missing scan pages.** Only p. 300 carries mathematical content (see the table
   above). Proposed: you supply it, from a print copy or another scan. Until then, its
   items are recorded as OPEN ("page not in source copy") rather than reconstructed
   from other sources.
3. **Naming claims without numbers.** Proposed:
   - a claim stated next to a numbered equation is named after it, e.g. `eq_5_3` for
     the claim that equation (5.3) characterises;
   - other claims are named by section and order, e.g. `claim_5_3_a`, `claim_5_3_b`,
     each with a docstring `**Claim** (Tirole, §5.3, p. 214)` that quotes the sentence's
     substance;
   - exercises are `exercise_5_3` and review exercises `review_exercise_17`.
4. **Supplementary sections and appendices are in scope.** This covers, for example,
   Kreps–Scheinkman in §5.7, the Coase-conjecture appendix, Shaked–Sutton and nonlinear
   pricing. They are the mathematically hardest parts. An OPEN item is allowed only when
   the book itself only sketches or cites the result (e.g. full Gul–Sonnenschein–Wilson).
5. **Review exercises.** Proposed: each one goes in the project of the first chapter in
   its bracket tag, in a module `ReviewExercises.lean`. Exercises with no tag or several
   tags go in the latest chapter they use. There is no separate review project.
6. **Order.** Book order, 0 → 11. Ch 11 is a reference chapter, and the game theory Part
   II needs already exists in MWG Ch 7–9, so it does not need to come first.
7. **Dependencies.** Depend, do not copy, as for MWG:
   - path requirements on MWG chapters (mainly 7, 8, 9, 10, 12, 13, 14, 23) and Kreps
     chapters;
   - LeanEconomics fixed points;
   - unused requirements removed before each commit.
8. **Hard results in scope.** Each chapter is complete only when these are done, or
   refuted and corrected:
   - Kreps–Scheinkman, the folk theorems Tirole states, Maskin–Tirole alternating-move
     equilibria;
   - d'Aspremont–Gabszewicz–Thisse, Shaked–Sutton natural oligopoly, Milgrom–Roberts
     limit pricing, the Coase conjecture in the book's setting;
   - the patent-race equilibria.

## 6. Plan

- **Phase 0 (on approval).**
  - Branch `tio-scaffold` from the MWG tip `mwg-ch23-mechanism-design`.
  - Add this proposal, the root README section, and the Tirole paragraphs in `AGENTS.md`
    and `PROVENANCE.md`.
  - Adapt `newproject.sh`, `commit-chapter.py` and the agent brief (Tirole page renderer:
    one page per PDF page, with a printed-to-PDF page table that skips the missing
    pages).
  - List the missing printed pages exactly.
  - Test a stub project that requires MWG Ch 12 and confirm it builds against the shared
    Mathlib.
- **Per chapter.**
  1. OCR-assisted read checked against the page images, then `docs/source-map.md` listing
     every claim, exercise and review exercise.
  2. Dependency assessment (MWG and Kreps chapters, LeanEconomics).
  3. Scaffold.
  4. Formalise in source order, one chapter at a time (the user, 2026-11-23).
  5. Closer agent for OPEN items.
  6. Coordinator's own `verify.py`, then commit.
- Chapters run one at a time, in book order.
