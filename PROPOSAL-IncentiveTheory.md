# Proposal: Laffont and Martimort, *The Theory of Incentives I*, in Lean

**Source.** Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The
Principal-Agent Model*. The local copy, in `Various Textbooks/ToFormalize/`, is the authors'
**draft of 6 February 2001** (381 pages), not the edition Princeton University Press later
published. Page and result numbers below are the draft's. The text layer drops underlines, which
the book uses for the efficient type, so every statement cited in Lean is checked against the
page image.

**Book.** Nine chapters, pp. 17-363, then references:

- Ch 1 is a history of incentives in economic thought (no numbered results or equations).
- Ch 2-3 adverse selection; Ch 4-5 moral hazard; Ch 6 non-verifiability; Ch 7 mixed models;
  Ch 8 repeated relationships with full commitment; Ch 9 limits and extensions.

There are 48 numbered propositions, 16 definitions and about 800 numbered equations, eight
appendices with proofs or extensions, and no end-of-chapter problems. Much of the content is in
unnumbered applications ("Contract Theory at Work").

**Target.** This repository, in a new top-level folder `IncentiveTheory/`, next to
`AuctionTheory/` (Krishna).

**Status.** All nine decisions in section 6 approved 25 December 2026; the projects are done in order
without stopping between them. Progress is in the README table.

---

## 1. What the repository already has

| Existing project | What Laffont and Martimort can use |
| --- | --- |
| MWG 14, `MWGPrincipalAgent` | hidden action with a risk-neutral and a risk-averse agent, extra signals, the first-order approach, Kuhn-Tucker conditions proved necessary as well as sufficient; hidden information with two types; Maskin-Riley and Baron-Myerson |
| MWG 23, `MWGMechanismDesign`; Krishna 5, `KrishnaMechanismDesign` | revelation principle, envelope formula, optimal contracts with a continuum of types, Nash and subgame-perfect implementation |
| Osborne-Rubinstein 9, `ORImplementation` | Maskin's theorem, subgame-perfect implementation |
| Tirole 0, `TIOTheoryOfTheFirm` | Rogerson's validity theorem under MLRP and convexity, a Grossman-Hart example, hold-up |
| Tirole 3, `TIOPriceDiscrimination` | nonlinear pricing with two types and a continuum, insurance screening |
| MWG 13, `MWGAdverseSelection` | signalling and competitive screening |

So Ch 2 and the first half of Ch 4 are partly bridges. New to the repository, as far as the file
and text searches for this proposal show: type-dependent participation and countervailing
incentives, multidimensional types, random participation, audits, the multi-task problem, mixed
models, dynamic contracts, renegotiation and enforcement-proofness.

## 2. Layout

One independent Lake project per chapter, 2-9. Ch 1 has no project: its content is historical, and
its ideas return with proofs in later chapters. Its models would be listed in the README with a
pointer to where each is formalised.

Names: directory `IncentiveTheory/NN_Project`, library `Incentives<Project>`, namespace
`Incentives.<Project>`. Scripts, documentation set, shared Mathlib and manifest pins as for Krishna.

## 3. Projects

| # | Directory | Pages | Props | Main content | Main obstacle |
| ---: | --- | --- | ---: | --- | --- |
| 2 | `02_RentExtraction` | 37-90 | 5 | two-type contract, revelation principle, general costs, ex ante contracting, stochastic mechanisms, signals; App 2.1-2.2; applications | existence and uniqueness of optimal contracts under the book's assumptions; the claim that random contracts do not help |
| 3 | `03_ParticipationConstraints` | 91-146 | 7 | three types, two-dimensional types, countervailing incentives, random participation, limited liability, audits, redistribution; App 3.1-3.3 | bunching with a continuum of types (App 3.1); the full case analysis in 3.3 and 3.4 |
| 4 | `04_MoralHazard` | 147-182 | 8 | limited liability, risk aversion, many outcomes, informative signals, Blackwell comparison; App 4.1-4.3; applications | Kim's ranking by mean-preserving spreads, cited without proof |
| 5 | `05_MoralHazardConstraints` | 183-230 | 7 | many efforts, first-order approach, multi-task contracts, non-separable utility; App 5.1-5.3 | continuous outcomes in the first-order approach; which constraints bind with two tasks |
| 6 | `06_NonVerifiability` | 231-254 | 3 | Nash and subgame-perfect implementation with a principal and an agent, risk aversion | Prop 6.2 is proved in the draft by a picture |
| 7 | `07_MixedModels` | 255-288 | 5 | adverse selection before and after moral hazard, insurance, false moral hazard | Props 7.1 and 7.5 are verbal and need precise statements |
| 8 | `08_FullCommitment` | 289-320 | 5 | repeated adverse selection, long-term moral hazard, renegotiation, saving, infinite horizon; App 8.1 | **the infinite-horizon contract** (Prop 8.5): existence of the value function, unbounded promises, and effort in every period |
| 9 | `09_LimitsExtensions` | 321-363 | 8 | informed principal, enforcement, renegotiation, hold-up, linear contracts, bounded rationality | many short separate models; Prop 9.2 is stated for all contracts but argued in one regime |

## 4. Likely corrections

Found while reading for this proposal, and checked by hand on the page images of the draft.
**None has been checked in Lean, and the published edition may already have fixed some.**

- **Proposition 3.5** (limited liability on transfers). The first-best survives only if
  `l >= -(v*theta_L + (1-v)*theta_H)*q_H*`; the draft has `l >= -(v*theta_L*q_L* + (1-v)*theta_H*q_H*)`.
  Example: `v = 1/2`, costs 1 and 2, first-best outputs 2 and 1. The draft's bound is -2, the
  correct one -1.5. At `l = -1.8` both transfers must be at least 1.8, but they average 2 and must
  differ by at least 1, which is impossible.
- **Equations (3.28), (3.29), (3.31), (3.32)** (two-dimensional types). Differentiating the
  program printed on p. 102 gives `2*v_H` where (3.28) and (3.31) have `v_H`, so the threshold
  between weak and strong correlation changes. In (3.32) the ratio should be
  `(v_L + v_M/2)/(v_M/2 + v_H)`, which agrees with the text below it.
- **p. 316** (infinite horizon). The coefficient `beta` should be `1 + r*psi`, not `1 + r`.
  Convergence is uniform only on bounded sets of promised utility, not on the whole line.
- **Appendix 8.1.** The condition for effort is said not to depend on the promised utility `U`. It
  contains the term `r*psi*(1-delta)*U`, so for large promises inducing effort stops being optimal.
  This also affects the text around Proposition 8.5, which assumes effort in every period.
- **Section 8.4.6.** With quadratic `h` the inverse utility is increasing only above `-1/r`, while
  the optimal promises are unbounded, so the formulas leave the range where the model makes sense.
- **Proposition 7.1.** "Allocative distortions are greater" is not what its model gives: outputs
  are the same as under pure adverse selection, and only shut-down becomes more likely.
- **p. 195, Remark 2.** Convexity of the distribution function in effort is called stringent for
  `q = e + noise` with noise on the whole line. It is impossible: an increasing density on the
  whole line cannot integrate to one.

## 5. Results stated or used without proof

1. That the constraints left out of each reduced program are slack ("we let the reader check").
   This is the main recurring gap, and it is where most of the real work lies.
2. Existence and concavity of the infinite-horizon value function (p. 314 cites Stokey and Lucas,
   whose theorem needs assumptions this problem may not meet).
3. That the principal loses nothing by offering only renegotiation-proof (p. 338) or
   enforcement-proof (Prop 9.2) contracts.
4. Kim (1995) on likelihood ratios and agency costs (p. 171).
5. Surveyed literature with no precise statement here, for example Rochet and Stole, and Araujo
   and Moreira. **Proposed: out of scope.**

## 6. Decisions (approved)

1. **Edition.** Work from the 2001 draft and call every correction a correction to the draft. If a
   copy of the published book is added to `ToFormalize/`, use that instead and renumber. This is
   the one decision best settled before starting.
2. **Folder and names.** As in section 2.
3. **Chapter 1.** No project.
4. **Reuse.** Depend on the existing projects and derive the book's versions; do not copy.
5. **Optimality.** Each "optimal contract" is proved optimal among *all* incentive-feasible
   contracts, with the omitted constraints checked, not only for the reduced program. First-order
   conditions are derived from the program, and existence is proved, not assumed.
6. **Verbal propositions** (7.1, 7.5, 5.4, 4.3, 4.5). State the precise claim the model supports,
   and record how it differs from the text.
7. **Applications.** "Contract Theory at Work" sections are in scope where they state a model.
8. **Omitted proofs.** Items 1-4 of section 5 are in scope; item 5 is not.
9. **Order.** 2, 3, 4, 5, 6, 7, 8, 9, without stopping between projects, as for Krishna.

## 7. Plan

- **Start** once Krishna is finished, so the two do not compete for memory. At most three Lean
  processes run at once.
- **Phase 0.** Branch `incentives-scaffold`; folder, README section, conventions; confirm that a
  stub depending on MWG 14 and 23 builds against the shared Mathlib.
- **Per project.** Read the page images; write the source map; formalise; second pass for open
  items; full check with `verify.py`; commit locally on a stacked branch. Nothing is pushed.
- **Where the effort goes.** Projects 3, 5 and 8 are the heavy ones; 2 and 6 are the lightest.
