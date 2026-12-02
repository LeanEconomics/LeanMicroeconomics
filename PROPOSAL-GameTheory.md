# Proposal: Osborne & Rubinstein, *A Course in Game Theory*, in Lean

Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory* (MIT Press, 1994), formalised in
this repository after MWG (Chapters 1–23) and Tirole (Chapters 0–11). Source: the authors' electronic
edition (368 PDF pages, clean pdfTeX text layer; PDF page = printed page + 16). Surveys of every
numbered item are in `~/.cache/lean-builds/or-work/survey-ch01-05.md`, `survey-ch06-10.md`,
`survey-ch11-15.md` (not committed). Nothing is built yet.

The book has 15 chapters in four parts (strategic games; extensive games with perfect information;
extensive games with imperfect information; coalitional games). Items are numbered by page:
Definition 44.1, Proposition 20.3, Lemma 33.2, Exercise 35.1. There are about 350 numbered items
(roughly 170 exercises, 170 definitions/propositions/lemmas, plus examples) and about 200 unnumbered
claims with mathematical content. The book prints no answers to exercises.

## 1. Layout

- Folder `GameTheory/NN_Project` (NN = 01–15), library `OR<Project>`, namespace `OR.<Project>`.
- Declarations named by the book's numbers: `proposition_20_3`, `lemma_33_2`, `definition_44_1`
  (for the defining structure/predicate where a name is natural, with `definition_44_1` an `Iff`/`rfl`
  bridge), `exercise_35_1` (subparts `exercise_35_1_a`), `example_15_3`. Unnumbered claims:
  `claim_<section>_<letter>` as in Tirole.
- Each project: `docs/source-map.md` (every numbered item and every claim, with page), `docs/corrections.md`,
  `README.md`, `proof-manifest.json`, `verification/`, the shared `scripts/verify.py`. Book errors are
  proved false (`..._printed_false`) with a corrected statement beside them, as in Tirole.

## 2. Environment

One shared Mathlib (v4.34.0) as for MWG and Tirole: each project's `.lake` links into
`~/.cache/lean-builds/`, no new Mathlib copy, no `lake update` of Mathlib. Path dependencies on
`../../MicroeconomicTheory/NN_*` and `../../IndustrialOrganization/11_GameTheoryManual`; fixed-point
theorems from the pinned LeanEconomics package (Kakutani, Schauder–Tychonoff, Fan–Glicksberg).

## 3. Chapter projects (16 projects, about 830–950 theorems)

| NN | Project | Book | Est. thms | Main bridges |
|---|---|---|---:|---|
| 01 | StrategicGames | Ch 1–2: games, Nash equilibrium, existence, strictly competitive games, Bayesian games | 55 | MWG 7–8, Kakutani |
| 02 | MixedCorrelatedEvolutionary | Ch 3: mixed, correlated, evolutionarily stable | 50 | MWG 8 (`proposition_8_D_*`, `correlated_iff_not_dominated`) |
| 03 | Rationalizability | Ch 4: rationalizability, iterated elimination | 40 | MWG 8 (`example_8_C_1_rationalizable`) |
| 04 | KnowledgeEquilibrium | Ch 5: knowledge, common knowledge, agreement, foundations of equilibria | 55 | none (new) |
| 05 | PerfectInformation | Ch 6: extensive games, SPE, Kuhn, one-deviation, backward induction | 80 | MWG 9 (`exists_backwardInduction`, `DominanceBI`) |
| 06 | BargainingGames | Ch 7: alternating offers, breakdown risk | 60 | MWG 9/22 (`rubinstein_value`, `RubinsteinGame`) |
| 07 | RepeatedGames | Ch 8: limit of means, overtaking, discounting folk theorems; finite repetition | 115 | MWG 12 (`folk_theorem`), MWG 9 (`proposition_9_B_4`) |
| 08 | MachineGames | Ch 9: complexity, machine games | 45 | none (new) |
| 09 | Implementation | Ch 10: DSE, Nash and SPE implementation | 60 | MWG 23 (`proposition_23_C_*`, `maskin_fullyImplements`), Tirole 11 |
| 10 | ImperfectInformation | Ch 11: information sets, Kuhn's theorem for behaviour strategies | 30 | MWG 7 (`kuhn_theorem`) |
| 11 | SequentialEquilibrium | Ch 12.1–12.2, 12.5: assessments, consistency, THP | 60 | MWG 8–9 (`IsSequentialEq`, `exists_isEFTHP`), Tirole 11 |
| 12 | PerfectBayesian | Ch 12.3–12.4: PBE, signalling, chain store and reputation | 55 | MWG 13, Tirole 9/11 |
| 13 | Core | Ch 13: core, Bondareva–Shapley, markets, Debreu–Scarf | 50 | MWG 18 |
| 14 | StableSetsNucleolus | Ch 14.1–14.3: stable sets, bargaining set, kernel, nucleolus | 55 | MWG 18 (3-player nucleolus only) |
| 15 | ShapleyValue | Ch 14.4: Shapley value, axioms, balanced contributions | 35 | MWG 18 (`egalitarian_unique`) |
| 16 | NashSolution | Ch 15: Nash bargaining solution, axioms, alternating offers, implementation | 40 | MWG 22 (`proposition_22_E_1`) |

Order: 01 → 16 as listed, one project at a time, each verified and committed on its own stacked branch
`or-chNN-<name>` before the next starts. Chapter 1 (no numbered items) is folded into 01.

## 4. What the surveys found

- **Already in Lean** (bridged, not redone): about 20 items in Ch 2–5, most of Ch 11–12's theory
  (Kuhn, consistency, sequential equilibrium, THP ⇒ SE), Rubinstein bargaining, the two-player discounted
  folk theorem, much of Ch 10 (MWG 23), Bondareva–Shapley, Debreu–Scarf, Shapley value in the core of convex
  games, balanced contributions, the Nash solution in MWG's model.
- **New:** correlated equilibrium, ESS, knowledge and common knowledge (agreement theorem), all of
  Ch 9 (machine games), the overtaking and limit-of-means folk theorems, PBE and the chain store, the
  bargaining set, kernel and general nucleolus (lexicographic excess vectors), Shapley uniqueness under
  SYM/DUM/ADD, O&R's preference-based Nash solution.
- **Hard / likely OPEN:** Glicksberg's theorem, Harsanyi purification, Mertens–Zamir universal type
  space, Thompson's game transformations (§11.2), Kreps–Wilson genericity, Exercises 35.2 and 42.1
  (continua), 280.3, 295.4, 296.1; Props 146.2, 149.1 and 160.1, whose proofs the book leaves out.
- **Book errors already confirmed** (page images checked), for example: p. 50–51 uniqueness needs
  0 < γ < 1; Exercise 71.1(b) false for infinite Ω; Prop 75.1 misses ρ(P_i(ω)) > 0; Exercise 57.1
  index slip; p. 138 sum to T should be to ∞; Lemma 153.3's proof has a gap for infinite action sets;
  Example 189.1 "any other profile is not an equilibrium" false; Prop 193.1 needs payoffs that are not
  affine transforms of each other and bounded payoffs; Selten's horse perturbation on p. 226; the
  excess-change direction in Lemma 287.1's proof; Lemma 306.1 names the wrong problem. Def 224.2 and
  Corollary 253.2 need chance moves with full support.

## 5. Decisions to settle

1. **Primitive: preferences or payoffs.** O&R use preference relations ≿ᵢ for strategic games
   (Ch 2), extensive games with perfect information (Ch 6–7) and bargaining (Ch 15), and payoff functions
   once lotteries enter (Ch 3 onwards). *Proposed:* follow the book: preferences where O&R use them, with
   a payoff-representation bridge (`u represents ≿`) to reach MWG's real-payoff results; real payoffs
   from Ch 3 on.
2. **Action sets.** *Proposed:* arbitrary types in definitions and in results the book states
   generally; `Finite`/`Fintype` only where a proof needs it (mixed strategies in Ch 3, Ch 8–9 machine
   and repeated-game results, which the book proves for finite games anyway). Compact infinite action
   sets in Ch 2 existence results via Kakutani.
3. **Mixed strategies.** *Proposed:* MWG's representation for finite games, so the existing Nash,
   correlated-equilibrium and THP results bridge for free; measures only for the hard continuum items.
4. **Extensive games.** O&R define them by sets of histories (finite or infinite sequences), MWG by a
   finite tree with histories stored latest-first. *Proposed:* an O&R-style structure (histories as lists
   in book order, infinite histories as `ℕ → A`), with a bridge to MWG's `ExtensiveForm` for finite games
   (list reversal) used for Kuhn, SPE existence, SE and THP.
5. **Beliefs and chance.** *Proposed:* beliefs per information set (O&R), bridged to MWG's per-node
   beliefs; full support of chance moves as an explicit hypothesis, recorded as a correction where
   O&R need it silently.
6. **Rationalizability with three or more players.** O&R allow correlated beliefs; MWG's
   rationalizability uses independent beliefs. *Proposed:* O&R's correlated version as primary, with the
   two-player equivalence proved and a three-player example where they differ.
7. **Knowledge model (Ch 5).** *Proposed:* information functions Pᵢ : Ω → Set Ω (O&R), partitional case
   as a hypothesis, with a bridge to `Setoid`; common knowledge for n individuals; Ω arbitrary where the
   book's result allows it, finite where needed (the agreement theorem).
8. **Coalitional games (Ch 13–15).** *Proposed:* TU games on a `Finset` universe with v(∅) = 0 so values
   can be defined on every player set; NTU games as preference relations over outcomes as in O&R, with
   utility-possibility sets as a bridge; in Ch 15, vNM utilities on X taken as given (only two-point
   lotteries are used).
9. **Hard items.** *Proposed:* attempt each; where Mathlib lacks the machinery (Glicksberg, purification,
   Mertens–Zamir, Kreps–Wilson genericity) prove the finite or special case the book uses and record the
   general statement as OPEN, as in Tirole.
10. **Exercises.** *Proposed:* every exercise, including "show that…" and "find…" parts; discussion
    questions recorded as verbal with any precise core proved. The book prints no answers, so the proofs
    are ours.
11. **Base branch.** *Proposed:* stack on local `main` at 348af84 (MWG + Tirole, which you are pushing),
    in a new worktree `~/.cache/lean-builds/worktrees/KrepsFoundations-or`, branch `or-scaffold` for
    Phase 0.

## 6. Plan

Status: the decisions in §5 were settled as proposed on 2026-12-02.

- **Phase 0:** this proposal committed, README section "Osborne and Rubinstein", tooling in
  `~/.cache/lean-builds/or-work/` (scaffold script, per-chapter task files, commit script), no Lean.
- **Projects 01–16** in order, one at a time: scaffold, coordinator agent with section helpers, my own
  `verify.py` run and the verifier's tests, then commit with `git commit -o` on `or-chNN-<name>`.
- Nothing is pushed; you push.
- After O&R: Maschler, Solan & Zamir, *Game Theory*, reusing these projects.
