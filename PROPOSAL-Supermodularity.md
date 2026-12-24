# Proposal: Topkis, *Supermodularity and Complementarity*, in Lean

**Source.** Donald M. Topkis, *Supermodularity and Complementarity*, Princeton University Press,
1998. Local copy in `Various Textbooks/ToFormalize/` (284 PDF pages; printed page = PDF page - 12).
The text layer drops primes, brackets and "not equal" signs, so every statement cited in Lean is
checked against the page image.

**Book.** Five chapters, pp. 3-261:

- Ch 1 introduction (verbal, no results).
- Ch 2 lattices, supermodular functions, monotone comparative statics.
- Ch 3 optimal decision models. Ch 4 noncooperative games. Ch 5 cooperative games.

There are 103 theorems, 31 lemmas, 24 corollaries, 66 numbered examples and 3 algorithms, plus
about twenty unnumbered worked models. There are no exercises.

**Target.** This repository, in a new top-level folder `Supermodularity/`.

**Status.** All nine decisions in section 6 approved 25 December 2026. No Lean has been written yet.

---

## 1. What already exists

| Existing code | What it gives |
| --- | --- |
| Mathlib | sublattices, complete lattices, Knaster-Tarski for monotone *functions*, Birkhoff's representation theorem, measure theory. Its submodularity is only for matroid ranks |
| MWG 5, `theorem_M_M_1` and `farkas` | linear-programming duality, needed for the transportation problem |
| MWG 18, `MWGCoreFoundations` | convex games: marginal vectors and the Shapley value lie in the core |
| Osborne-Rubinstein 13-15 | core, balanced games, Shapley value |
| Krishna 0, `KrishnaFoundations` | supermodular from pairwise increasing differences on a product of real sets; affiliation = log-supermodularity |
| LeanDynamicProgramming, `MonotonePolicies` | Topkis's theorem and monotone policies for *finite, linearly ordered* actions |

These are special cases. The searches for this proposal found no general supermodular function on a
lattice, induced set order as an order on sublattices, fixed-point theorem for increasing
*correspondences* (Zhou), supermodular game, or description of the faces of the core.

`MonotonePolicies` is in another repository. I would prove the general result here and check that
it covers the finite case, rather than add a dependency between repositories.

## 2. Layout

One independent Lake project per block of sections. Directory `Supermodularity/NN_Project`, library
`Topkis<Project>`, namespace `Topkis.<Project>`. Scripts, documentation set, shared Mathlib and
manifest pins as for Krishna and Laffont-Martimort. Ch 1 has no project.

## 3. Projects

| # | Directory | Sections, pages | Thm / Lem / Cor / Ex | Main obstacle |
| ---: | --- | --- | ---: | --- |
| 1 | `01_Lattices` | 2.2-2.5, pp. 11-41 | 13 / 10 / 4 / 11 | representing sublattices by two-variable constraints; Zhou's fixed-point theorem |
| 2 | `02_SupermodularFunctions` | 2.6-2.7, pp. 42-73 | 15 / 6 / 7 / 15 | the converse results on sets of maximisers (2.7.8, 2.7.9); the discontinuous additive function (Ex 2.6.4) |
| 3 | `03_ComparativeStatics` | 2.1, 2.8-2.9, pp. 7-10, 74-93 | 14 / 1 / 5 / 11 | necessity: which objectives *must* be supermodular (2.8.8-2.8.14); making the list on pp. 92-93 precise |
| 4 | `04_MatchingFirm` | 3.2-3.3, pp. 95-125 | 14 / 0 / 2 / 10 | lexicographic argument in 3.2.3; five firm models with many hypotheses |
| 5 | `05_NetworksPlanning` | 3.4-3.7, pp. 125-150 | 12 / 5 / 2 / 4 | duality for transportation; extreme points in the lot-size model (3.5.2); cuts and closures |
| 6 | `06_DynamicStochastic` | 3.8-3.10, pp. 151-174 | 8 / 5 / 3 / 5 | measurability and integrability; infinite-horizon limit |
| 7 | `07_SupermodularGames` | Ch 4, pp. 175-206 | 7 / 2 / 0 / 9 | games whose feasible set is not a product; the repair of 4.2.2; two algorithms with iteration bounds |
| 8 | `08_ConvexGames` | 5.1-5.3, pp. 207-243 | 14 / 2 / 0 / 0 | **geometry of the core** (5.2.9-5.2.13): adjacent extreme points, path lengths, diameter n(n-1)/2 |
| 9 | `09_ActivityGames` | 5.4-5.6, pp. 244-261 | 6 / 0 / 1 / 1 | many models; the cut test for core membership (5.5.1) |

Projects 1-3 are used by all the others. Projects 4-6, 7 and 8-9 are then separate blocks, except
that 9 also uses the cuts in 5.

## 4. Likely corrections

Found while reading and checked by hand. **None has been checked in Lean.** I read all numbered
statements, and the proofs in Chapters 3-5 closely but not completely. I read fewer of the
Chapter 2 proofs, so more may turn up there.

**Statements that look false as printed**

- **Theorem 4.2.2** (equilibria increase with a parameter). Two players, `t' < t''`. In game `t'` the
  feasible set is `{0,1} x {0}`; in game `t''` it is `{0,1} x {1}`. Payoffs do not depend on `t`:
  `f1 = x1*(1 - 2*x2)`, `f2 = 0`. Within each game `x2` is fixed, so each game is supermodular and
  every hypothesis holds. The only equilibria are `(1,0)` and then `(0,1)`, which is not an
  increase. The proof uses a fixed-point theorem that needs one common domain for all `t`.
  *Repair:* require increasing differences in own and others' strategies across all the feasible
  sets together. Theorem 4.2.3 applies the result with one fixed payoff function, so it should
  survive.
- **Theorem 3.9.1** (expectations of increasing functions). It fails for the cone of nonnegative
  functions: all probabilities are nonnegative, but the expectation of the increasing function
  `h = -1` is not. *Repair:* let the cone contain the constants. Corollary 3.9.1, the part used
  later, survives.
- **Theorem 3.4.1(a)** (transportation cost is supermodular). The set of feasible supplies and
  demands is not a lattice. With one factory and one customer, `(S,D) = (1,1)` and `(2,2)` are
  feasible, but their join in `(-S,D)` is supply 1 and demand 2. *Repair:* give infeasible problems
  infinite cost. The versions with factories or customers removed compare dual solutions in spaces
  of different dimension, and also need a precise statement.

**Definitions and smaller slips**

- p. 178: payoffs are defined only on the feasible set `S`, but a supermodular game puts conditions
  on them over a larger product set. This matters whenever `S` is not a product.
- Theorem 2.8.8 uses a set `T` that is never defined (it should be `R^n`). Theorem 2.8.12 leaves
  `w(x)` out of the set where a maximum exists.
- Theorems 3.10.2 and 3.10.3 say "a single product (so `m = 1`)", but `m` counts periods there and
  `n` counts products.
- Theorem 3.4.1(c) has `Y(D,S)` for `Y(S,D)`. On p. 96, `n-j+1` should be `m-j+1`.

**Bounds that can be sharpened.** Theorem 5.2.4(b) writes a core payoff as an average of `n+1` extreme
points; `n` are enough.

## 5. Used or stated without proof

1. Linear-programming duality (3.4.1); separation and Caratheodory arguments (5.2.4).
2. A discontinuous additive function on the line (Ex 2.6.4).
3. A convex function being continuous inside its domain, and a concave function attaining its
   minimum over a compact polytope at an extreme point (2.6, 3.5.2).
4. Extensions stated in a sentence: quasisupermodular games and infinitely many players
   (pp. 184, 190, 195), the algorithms started from the greatest element (p. 195), the
   infinite-horizon decision problem (p. 166), and critical inventory levels (p. 173).
5. Correctness of maximum-flow algorithms, the ellipsoid method and other computational-complexity
   claims (pp. 143, 223-227). **Proposed: out of scope**, apart from the book's own counts of
   steps, which can be proved.
6. Results of other authors that are only surveyed. **Proposed: out of scope.**

## 6. Decisions (approved)

1. **Edition.** Use the 1998 local copy and its numbering.
2. **Folder and names.** As in section 2, with the nine projects in section 3.
3. **Generality.** State results for general lattices wherever the book does, not only for `R^n`.
4. **Reuse.** Use Mathlib and this repository's projects; no dependency on LeanDynamicProgramming.
5. **False or incomplete statements.** Prove a refutation of the printed statement, then the
   repaired one, as for the earlier books.
6. **Section 2.9.** Turn the ten verbal properties and their claimed implications into precise
   theorems, with a counterexample where an implication needs more than the text says.
7. **Examples and models.** All numbered examples and the unnumbered models in Chapters 3-5 are in
   scope. Each set of model assumptions gets a concrete instance, so no result holds vacuously.
8. **Omitted proofs.** Items 1-4 of section 5 are in scope; items 5 and 6 are not.
9. **Order.** Projects 1 to 9, without stopping between them.

## 7. Plan

- **Phase 0.** Branch `supermodularity-scaffold`, stacked on the finished Laffont-Martimort branch;
  folder, README section, conventions; one stub that builds against the shared Mathlib.
- **Per project.** Read the page images; write the source map; formalise; second pass for open
  items; full check with `verify.py`; commit locally. Nothing is pushed.
- **Memory.** Projects 1-3 run mostly in sequence. After that at most three Lean processes run at
  once, counting any from the Maschler-Solan-Zamir work.
- **Where the effort goes.** Projects 1, 3 and 8 are the heavy ones; 9 is the lightest.
- **Overlap.** Topkis was in the queue of the Maschler-Solan-Zamir session. Its notes now say that
  this session has taken it.
