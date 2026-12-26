# Proposal: Chambers and Echenique, *Revealed Preference Theory*, in Lean

**Source.** Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory*, Cambridge
University Press, 2016. Local copy in `Various Textbooks/ToFormalize/`, one PDF per chapter. The text
layer drops primes and some symbols, so every statement is checked against the page image.

**Book.** Thirteen chapters, pp. 1-197. There are 136 numbered items: 79 theorems, 17 propositions, 8 lemmas,
9 corollaries, 17 observations and remarks, and 6 examples. Afriat's theorem (p. 40), the
Sonnenschein-Mantel-Debreu theorem (p. 130) and McGarvey's theorem (p. 159) are named but not numbered.
There are no exercises, and definitions are not numbered.

**Target.** This repository, in a new top-level folder `RevealedPreferenceTheory/`.

**Status.** All eleven decisions in section 6 approved 25 December 2026. See the README for the
projects implemented so far.

---

## 1. What already exists

| Existing code | What it gives |
| --- | --- |
| Kreps 1, 4 | rationalisable choice, congruence, Afriat's theorem for linear budgets; the general matrix form `matrixGARP_iff_afriat` also serves nonlinear budgets |
| Kreps 9 | weak axiom of profit maximisation and bounds on production sets (6.4, 6.6) |
| MWG 3, 5, 8 | strong axiom for demand *functions*; Farkas' lemma and theorem-of-the-alternative arguments, **over the reals only** |
| MWG 17 | Sonnenschein-Mantel-Debreu; strict convexity of the preferences is still open there |
| MWG 21, Osborne-Rubinstein 15 | Euclidean preferences; the Nash bargaining solution for two players |
| Mathlib | Szpilrajn, Zorn, separating hyperplanes, Birkhoff-von Neumann, Möbius inversion |

About 15 of the numbered results overlap with this. The order-pair approach of Chapters 1-2, and nearly
all of Chapters 7, 8 and 10-13, would be **new**.

## 2. Layout

One independent Lake project per block. Directory `RevealedPreferenceTheory/NN_Project`, library
`CE<Project>`, namespace `CE.<Project>`. The name `RevealedPreference` is already taken by Kreps 4. Scripts,
documentation set, shared Mathlib and manifest pins as for Topkis.

## 3. Projects

| # | Directory | Chapters, pages | Numbered items | Main obstacle |
| ---: | --- | --- | ---: | --- |
| 1 | `01_Foundations` | 1, pp. 1-14 | 14 | theorem of the alternative over any ordered field, with integer certificates |
| 2 | `02_AbstractChoice` | 2, pp. 15-33 | 23 | many axioms on general families of budgets; Fishburn's partial congruence (2.23) |
| 3 | `03_RationalDemand` | 3, pp. 34-56 | 18 | a gap in the two-good theorem (3.4); graphs of revealed preference (3.17-3.18) |
| 4 | `04_DemandProduction` | 4-6, pp. 57-94 | 22 | supermodular utility (4.1, uses Topkis); partially observed production (6.10-6.12) |
| 5 | `05_StochasticChoice` | 7, pp. 95-113 | 9 | Block-Marschak polynomials (7.2); uniqueness of the Gumbel distribution (7.8) |
| 6 | `06_Uncertainty` | 8, pp. 114-128 | 10 | Epstein's test (8.5); Börgers' single-choice theorem (8.7) |
| 7 | `07_GeneralEquilibrium` | 9, pp. 129-142 | 9 | Mantel's homothetic consumers (9.4); Brown-Matzkin (9.6) |
| 8 | `08_Games` | 10 and 12.2, pp. 143-157, 182-185 | 10 | aggregate matchings (10.9): the book gives only intuition |
| 9 | `09_SocialChoice` | 11, pp. 158-174 | 13 | orienting indifference graphs (11.3-11.4); Euclidean voting (11.6, 11.11) |
| 10 | `10_EmpiricalContent` | 13, pp. 186-197 | 7 | first-order languages of data and theories |
| 11 | `11_CitedResults` | results of section 5, item 2 | (counted above) | no proof in the book |

Project 1 is used by all the others, and 2 by 3, 8 and 10. Project 3 is used by 4, 6 and 7. Project 11
comes last. The remaining numbered item, Theorem 12.1, is discussed in section 5.

## 4. Likely corrections

Found by reading the book in full and checked by hand. **None has been checked in Lean.** I re-checked
3.13, 3.15, 4.4 and 8.6 against the page images myself.

**False as printed**

- **3.13** (smooth utility): asks that equal prices go with equal bundles, but income can differ.
  `p = (1,1)` twice, with bundles `(1,1)` and `(2,2)`. *Repair:* normalised income and interior bundles.
- **3.15** (some prices unobserved): the condition looks only at strictly positive unobserved goods, but
  zero consumption is allowed. *Repair:* include zeros.
- **3.18** (two graphs on one space): fails when the consumption space is a line. *Repair:* the whole
  nonnegative orthant.
- **4.4** (separability): statement (III) names the wrong group of goods.
- **7.4(II)**: fails for the empty set and the full set.
- **7.9** (random expected utility): the probability is only finitely additive in general.
- **8.6** (subjective expected utility): the axiom leaves out "doubly balanced", defined on the page before.
  One observation with bundle and prices both `(2,1)` violates the printed axiom but is rationalisable.
- **9.9** (core): the path sets are too large, and both inclusions are reversed.
- **11.2 and McGarvey**: the set of alternatives must be finite. **11.13**: elections must be distinct (minor).
- **12.1** (Positivstellensatz): one term should be squared.
- **12.2** (bargaining): an inequality is reversed, and multipliers must depend on the observation.
- **13.5**: "rich" is too weak for the conclusion (fairly sure, not certain).
- **13.3, 13.7**: the right-hand side is misprinted.
- **Unnumbered:** the claims on p. 32 (random decisions), p. 178 (Cournot) and p. 187 (content of rationality),
  and Remark 4.3 when some bundles are zero.

**True, but the proof needs repair:** Afriat (the proof should take the *maximum* number of zeros), 3.4 (a
missing case), 8.3, 10.5, 11.6, 13.3. About 25 misprints are listed in the reading notes.

## 5. Used or stated without proof

1. The theorem of the alternative (1.12) and its variants, supergradients, and "routine" steps in 6, 9.4,
   10.2, 10.3, 11.9 and 13.1.
2. Numbered results with no full proof in the book: 3.13, 3.14, 4.4, 4.8, 4.9, 7.9, 8.6, 9.2, 9.9, 10.4, 10.6, 10.9,
   the sufficiency half of 11.4, and 11.7. The reading found no error in 3.14, 4.8, 4.9, 9.2, 10.4, 10.6 or
   10.9, but could not confirm them either.
3. Two general theorems of real algebra: Tarski-Seidenberg (9.7) and the Positivstellensatz (12.1). Neither is
   in Mathlib, each would be a project of its own, and no other numbered proof depends on them.
4. Computational-complexity claims (pp. xviii, 70, 81, 138, 142, 162, 173, 175, 181, 184-185). None is proved
   in the book.
5. Chapter 5 and parts of Chapters 4 and 12 are empirical or descriptive; only Proposition 5.1 and the
   precise unnumbered claims can be formalised.

## 6. Decisions (approved)

1. **Edition.** Use the 2016 local copy and its numbering.
2. **Folder and names.** As in section 2, with the eleven projects in section 3.
3. **Ordered fields.** Prove the theorem of the alternative for any ordered field, not only the reals. The book
   needs rational and integer certificates.
4. **Reuse.** Depend on this repository's projects where generality fits, including Topkis for 4.1. Otherwise prove
   the book's version.
5. **False statements.** Refute the printed statement in Lean, then prove the repaired one.
6. **Unnumbered results.** Named theorems and precise claims in the text are in scope.
7. **Omitted proofs.** Item 1 of section 5 is in scope within each project.
8. **Cited results.** Item 2 is attempted in project 11, at the end. Some may need the original papers: I would
   ask you for a copy when one is needed, and mark the result open until then.
9. **Real algebra.** Tarski-Seidenberg and the Positivstellensatz are **out of scope**. The misprint in 12.1 is still
   refuted, and the easy direction (a certificate rules out solutions) is proved.
10. **Complexity.** Item 4 is **out of scope** here. If you go ahead with Topkis's complexity results, these could
    join that work.
11. **Order.** Projects 1 to 11, without stopping between them, after Topkis and before Börgers.

## 7. Plan

- **Phase 0.** New branch stacked on the finished Topkis branch; folder, README section, conventions; one stub.
- **Per project.** Read the page images; source map; formalise; second pass for open items; full check with
  `verify.py`; commit locally. Nothing is pushed.
- **Memory.** One Lean job at a time under a memory cap, as now for Topkis.
- **Where the effort goes.** Projects 2, 3, 8 and 9 are the heavy ones; 11 is the most uncertain.
