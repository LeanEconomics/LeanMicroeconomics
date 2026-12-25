# Proposal: Börgers, *An Introduction to the Theory of Mechanism Design*, in Lean

**Source.** Tilman Börgers, with Daniel Krähmer and Roland Strausz, *An Introduction to the Theory
of Mechanism Design*, Oxford University Press, 2015. Local copy in
`Various Textbooks/ToFormalize/`, one PDF per chapter. The PDFs are reflowed: printed page numbers
appear in the margin, and there is no fixed offset. The text layer garbles much of the mathematics,
so every statement is checked against the page image.

**Book.** Eleven chapters, pp. 1-234: screening; Bayesian and dominant-strategy examples; incentive
compatibility in general; Bayesian and dominant-strategy design; no transfers; interdependent
types; robust design; dynamic design. There are 93 propositions, 19 lemmas, 1 corollary, 80
definitions, 6 assumptions, 6 examples and 39 end-of-chapter problems.

**Target.** This repository, in a new top-level folder `MechanismDesign/`.

**Status.** All ten decisions in section 6 approved 25 December 2026. All
ten projects are implemented (26 December 2026): 3,079 theorems. Corrections to the book are in the
`docs/corrections.md` of each project. Open: the genericity theorem of Jehiel et al. (p. 162),
which the book states only verbally; the universal type space (Definition 10.5) is not constructed.

---

## 1. What already exists

| Existing code | What it gives |
| --- | --- |
| MWG 23 | revelation principles, Gibbard-Satterthwaite, Groves and Clarke, Myerson-Satterthwaite, optimal auctions |
| Krishna 3, 5, 10, 16 | revenue equivalence, Myerson's auction, Crémer-McLean for auctions, multidimensional envelope results |
| Laffont-Martimort 2, 3, 8 | screening with cost types, repeated contracts with two types |
| MWG 5 / 8, Osborne-Rubinstein 2, Kreps 14 | Farkas' lemma; Nash's theorem; Kakutani |
| Maschler-Solan-Zamir 12-13 (another session) | belief spaces and the universal belief space; **not finished** |
| Mathlib | Krein-Milman, separation, fundamental theorem of calculus for absolutely continuous functions |

About a quarter of the book overlaps with this. I matched it from source maps and theorem names;
generality has to be checked before reuse. What is **new**: the extreme-point proof that a posted price
is optimal, public goods, second-best trade, most of the dominant-strategy characterisations,
Chapter 5 (Rochet's cyclic monotonicity), positive association of differences, Holmström's budget-balance
theorem, the Jehiel-Moldovanu impossibility, and nearly all of Chapters 10-11.

## 2. Layout

One independent Lake project per block. Directory `MechanismDesign/NN_Project`, library
`Borgers<Project>`, namespace `Borgers.<Project>`. Scripts, documentation set, shared Mathlib and
manifest pins as for Topkis. Chapter 1 has no results and no project.

## 3. Projects

| # | Directory | Chapters, pages | Prop / Lem / Cor / Problems | Main obstacle |
| ---: | --- | --- | ---: | --- |
| 1 | `01_Screening` | 2, pp. 6-30 | 6 / 7 / 0 / 6 | extreme points of the set of increasing functions |
| 2 | `02_IncentiveCompatibility` | 5, pp. 95-112 | 9 / 0 / 0 / 5 | weak monotonicity on rich domains (5.7); revenue equivalence with convex utility (5.8) |
| 3 | `03_BayesianExamples` | 3, pp. 31-75 | 16 / 11 / 0 / 4 | second-best public good and second-best trade (3.8, 3.13) |
| 4 | `04_DominantExamples` | 4, pp. 76-94 | 12 / 0 / 0 / 5 | exact budget balance (4.8, 4.12); half the proofs are left to the reader |
| 5 | `05_DynamicDesign` | 11, pp. 204-234 | 12 / 1 / 0 / 4 | envelope theorem with kinks (11.9); optimal sequential screening |
| 6 | `06_BayesianDesign` | 6, pp. 113-129 | 6 / 0 / 0 / 1 | Kosenok-Severinov (6.6) |
| 7 | `07_DominantDesign` | 7, pp. 130-140 | 10 / 0 / 1 / 3 | repairing 7.6-7.7; Holmström's theorem |
| 8 | `08_VotingInterdependence` | 8-9, pp. 141-163 | 7 / 0 / 0 / 8 | Reny's proof of Gibbard-Satterthwaite; Jehiel-Moldovanu |
| 9 | `09_RobustDesign` | 10, pp. 164-203 | 15 / 0 / 0 / 3 | large type spaces; repairing 10.7, 10.9, 10.13, 10.15 |
| 10 | `10_RobertsHylland` | 7.7 and 10.12 only | (counted above) | two long theorems the book only cites |

Dependencies: 3, 4 and 5 use 1; 6, 7 and 8 use 2; 9 uses 3, 6 and 8, and the universal type space.
Project 10 comes last. In 7, Proposition 7.6 uses Roberts' theorem, so its repaired form is completed there.

## 4. Likely corrections

Found by reading the book in full and checked by hand. **None has been checked in Lean.** I re-checked
the first four against the page images myself.

**False as printed**

- **Proposition 5.8** (transfers are unique up to a constant), and with it 6.2, 7.3 and Corollary 7.1. A
  convex function can jump at the edge of its domain. Types `[0,1]`, two alternatives, `u(a,.) = 0`,
  `u(b,.)` zero except `u(b,1) = 1`; choose `b` only at type 1. Every price for `b` between 0 and 1
  works. *Repair:* utility also continuous in the type.
- **Proposition 5.7** (weak monotonicity suffices on rich domains). "Rich" asks that every utility
  representing the order `R` occurs, but not that every type represents `R`. Adding three unrelated types
  with a cycle breaks it. *Repair:* require both.
- **Propositions 7.6 and 7.7** (Roberts). The weights cannot all be strictly positive: a dictatorship
  satisfies the hypotheses. With a dictator whose ties are broken against another agent, 7.6 fails too.
  *Repair:* weights nonnegative and not all zero, maximum over the range of the rule; 7.6 with positive
  weights or a suitable tie rule.
- **Proposition 10.9** (robust implementation is ex post implementation). The proof needs types with
  the same belief and different payoff types, which "large variety of certainties" does not give. Two agents suffice
  for a counterexample. *Repair:* add that condition; it holds on the universal type space.
- **Proposition 10.7(v)**: the signs of the side bet are reversed.
- **"Only if, for all types"** in 3.5, 3.8, 3.9, 3.13, 3.14, 11.8 and 11.11: optimality fixes the rule
  only up to probability zero, and with weak regularity (3.14, 11.8, 11.11) not even that.
- **p. 227**, handicap auction: the special case described cannot occur under the maintained assumptions.
- **Problems 5(c), 11(b), 11(c), 11(d)(ii)** contain errors; **10(b)** probably says "ex post" for
  "interim" (less sure).

**True, but the proof needs repair:** 4.8 (types at the lower end), 10.13 and 10.15 (an arbitrary
equilibrium can elect a worst candidate; 10.13 also needs a larger lower bound on `eta`), 11.9 (kinks),
Lemma 3.8. Proposition 9.1's hypothesis cannot hold with two agents.

**Smaller slips.** Complementary slackness is reversed on p. 55; a derivative is wrong on p. 60, though the
conclusion holds. About 25 misprints are listed in the reading notes.

## 5. Used or stated without proof

1. Proofs left to the reader or "as before": most of Chapter 3's opening lemmas, 4.2-4.3, 4.6-4.7, 4.9-4.12,
   6.1-6.3, 7.1-7.3, 10.2-10.3.
2. The extreme-point theorem, Farkas' lemma, optimality conditions for constrained problems, Nash's theorem.
3. Weak monotonicity on rich domains (5.7), Krishna-Maenner (5.8), Kosenok-Severinov (6.6).
4. Statements with only an intuition: 10.7, 10.10, 10.11.
5. Roberts' theorem (7.7) and Hylland's theorem (10.12). Both are long, and neither is in Mathlib or our code.
6. The universal type space (Section 10.5).
7. An unnumbered claim credited to Börgers and Postl (pp. 151-152), and results only named in the
   literature sections, such as McAfee-Reny and Pavan-Segal-Toikka.

## 6. Decisions (approved)

1. **Edition.** Use the 2015 local copy and its numbering.
2. **Folder and names.** As in section 2, with the ten projects in section 3.
3. **Reuse.** Depend on this repository's projects where generality fits, and otherwise prove the book's version.
   Where the book gives a new proof of a result we have (posted price, Gibbard-Satterthwaite), follow the
   book's proof too.
4. **False statements.** Refute the printed statement in Lean, then prove the repaired one.
5. **Almost-everywhere statements.** State optimality results as: the rule is optimal, and any other optimal rule
   agrees with it outside a set of probability zero, when that is true.
6. **Problems.** All 39 are in scope, in corrected form where needed.
7. **Omitted proofs.** Items 1-4 of section 5 are in scope. For item 7, the Börgers-Postl claim is in scope if it
   can be stated precisely; results only named in the literature sections are out.
8. **Roberts and Hylland.** In scope, as project 10 at the end. If you would rather not spend the effort, they
   stay as clearly marked open items and nothing else is blocked except 7.6.
9. **Universal type space.** Reuse the Maschler-Solan-Zamir project once that session has finished it. If it is
   not ready, state Chapter 10 for any type space with the property each proof uses, and connect the
   universal space later.
10. **Order.** Projects 1 to 10, without stopping between them, after Topkis and Chambers-Echenique.

## 7. Plan

- **Phase 0.** New branch stacked on the finished work before it; folder, README section, conventions; one stub.
- **Per project.** Read the page images; source map; formalise; second pass for open items; full check with
  `verify.py`; commit locally. Nothing is pushed.
- **Memory.** One Lean job at a time under a memory cap, as now for Topkis.
- **Where the effort goes.** Projects 3, 9 and 10 are the heavy ones; 1 and 2 are the most reusable.
