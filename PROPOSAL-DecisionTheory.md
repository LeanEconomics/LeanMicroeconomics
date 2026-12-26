# Proposal: Gilboa, *Theory of Decision under Uncertainty*, in Lean

**Source.** Itzhak Gilboa, *Theory of Decision under Uncertainty*. The copy in
`Various Textbooks/ToFormalize/` is the lecture-notes draft of 22 July 2008 (279 pages). It is not
the edition published by Cambridge University Press in 2009. Page and theorem numbers below are those
of the draft.

**Target.** Repository LeanMicroeconomics, new top-level folder `DecisionTheory/`.

**Status.** All seven decisions in section 6 approved 26 December 2026. Work started on 26 December 2026, after Strzalecki.
**All nine projects are implemented (26 December 2026), and no statement in their scope is open.**
Section 4 lists what was suspected before the work; the checked corrections are in the
`docs/corrections.md` of each project.

---

## 1. What kind of book this is

Mostly discussion: what probability means, and when it is rational to have one. It has only eleven
numbered theorems, but they are the main representation theorems of decision theory.

| # | Theorem | Page | Proof in the book |
| ---: | --- | ---: | --- |
| 1 | Cantor: utility and countable separability | 77 | yes |
| 2 | Luce: semi-orders, finite X | 97 | no |
| 3 | von Neumann-Morgenstern | 118 | three sketches |
| 4 | de Finetti: subjective probability from bets | 130 | yes |
| 5 | Savage, finite set of outcomes | 155 | strategy only |
| 6 | Savage, general set of outcomes | 156 | strategy only |
| 7 | Anscombe-Aumann | 205 | no |
| 8 | Schmeidler: Choquet expected utility | 215 | sketch |
| 9 | Gilboa-Schmeidler: maxmin expected utility | 229 | no |
| 10 | Gilboa-Schmeidler: case-based rankings | 243 | no |
| 11 | Billot-Gilboa-Samet-Schmeidler: similarity-weighted probabilities | 255 | no |

So most proofs would be our own. There are also about 40 unnumbered claims and worked examples with
mathematical content. Compared with Strzalecki there are far fewer results, but several are long:
Savage's theorem is the largest single proof in the book.

## 2. What already exists

| Existing code | What it gives |
| --- | --- |
| Kreps Volume 1, 01 and 02 | Theorem 1 (countable separating set) |
| Kreps Volume 1, 05 | mixture-space theorem, Theorem 3, Theorem 7 (finite S), Allais, Ellsberg |
| Chambers-Echenique 01 | theorems of the alternative, for Theorems 2 and 10 |
| Topkis 08 | convex games, their core and the greedy algorithm, for Choquet integrals |
| LeanEconometrics, Imbens-Rubin 8 | finite exchangeability and a counterexample; not de Finetti's theorem |
| Mathlib | strong law of large numbers, separation theorems, projective spaces |

A search found none of these in Mathlib or in our repositories: Savage's theorem, representation of a
qualitative probability, semi-orders, the Choquet integral, Theorems 8 to 11, Bewley's
representation, de Finetti's exchangeability theorem.

## 3. Projects

Library `Gilboa<Project>`, namespace `Gilboa.<Project>`.

| # | Directory | Part of the book | Main obstacle |
| ---: | --- | --- | --- |
| 1 | `01_UtilitySemiorders` | 7 | Theorem 2 (Luce), with the same utility also ranking indirect preference |
| 2 | `02_LotteriesBets` | 9, 10 | the separation proof for infinite X |
| 3 | `03_QualitativeProbability` | 11.4, 11.7 | five-state counterexample; Savage's "fine" and "tight" examples |
| 4 | `04_Savage` | 11, 13.2 | Theorem 6: axiom P7 and boundedness of utility |
| 5 | `05_ChoquetUtility` | 15, 16, 17.3-17.4 | Theorem 8, pasting the cones together |
| 6 | `06_MaxminUtility` | 18, Ellsberg in 13.3 | Theorem 9; Bewley's representation |
| 7 | `07_CaseBased` | 19, 20 | Theorems 10 and 11, for infinite sets of cases |
| 8 | `08_StatesEvidence` | 4, 5, 6.1, 6.2, 6.3.4-6.3.5, 12 | none large |
| 9 | `09_Exchangeability` | 6.3.3 | de Finetti's theorem and the law of large numbers for it |

Order: 1, 2, 5, 6, 3, 4, 7, 8, 9. Savage comes after the finite-state theorems because it is the
hardest. Project 4 uses 2 and 3; project 6 uses 5.

**Project 8** collects the puzzles: indifference and changes of variable, coin-tossing measures on
[0, 1], grue and bleen, dependence of complexity on the language, Pascal's wager, confidence against
probability, Hempel's ravens and Good's variation, Newcomb, Monty Hall.

**Savage's axioms must be shown to be consistent.** They need a finitely additive, non-atomic
probability on *all* subsets of S. I would build one on the natural numbers (a limit of frequencies
along an ultrafilter), so that the theorem is not about an empty class.

## 4. Likely corrections

Found by hand from the text; pages 80, 123, 228 and 243 were also checked on the page image.
**None has been checked in Lean.** The published edition may already have corrected some of them.

**False as printed**

1. **p. 228, set C3 is empty.** The sum of squared distances to (.5, .5, 0) and (0, .5, .5) is never
   below 1/4, but the text asks for less than 0.1. So C3 can be described by finitely many
   inequalities. A bound above 1/4 repairs the example.
2. **pp. 246-247, maximum likelihood does not always satisfy the axioms of Theorem 10.** For the mean
   of a normal distribution with known variance, likelihood is single-peaked, so many orderings of
   the parameters never occur and Diversity (A4) fails. Kernel estimation (Example B) can fail too,
   for instance with a kernel that ignores the data.
3. **p. 123, the topology in the third proof of Theorem 3.** Vector addition is not jointly
   continuous in it, even in the plane. The proof needs another argument. The displayed
   neighbourhood also has the weight on the wrong lottery: it contains points near R, not near P.
4. **p. 80, proof that Theorem 1 needs C3.** The sequences may approach the infimum and supremum
   without reaching them, and then the set Z can miss a pair. Add the minimiser and maximiser when
   they exist. The theorem itself is right.
5. **p. 100, uniqueness with many just-noticeable differences.** u and 2u represent the same family
   of semi-orders, with thresholds doubled. So utility is unique up to positive affine
   transformations, not "identical", unless the thresholds are fixed too.
6. **p. 26, the sets A_p are not all disjoint.** A_0 and A_1 share the binary rationals, which have
   two expansions. True for p strictly between 0 and 1.

**Statements to make precise**

7. **p. 228:** C2 and C3 use strict inequalities, so they are not closed, as p. 227 requires.
8. **p. 154:** the three definitions of "non-atomic" differ for finitely additive measures, but I
   expect the second and third to agree when all subsets of S are events.
9. **p. 156:** the text derives bounded utility from P3. I expect P7 to be needed as well.
10. **p. 168:** an observation strictly confirms a theory only if the theory also has positive prior
    probability.
11. **p. 98:** L3 and L4 are equivalent given only that P is irreflexive; L2 is not needed.

**Misprints:** p. 160 (μ(B) > μ(B)); p. 205 (AA5: f, g in F, not X); p. 233 ("g is better than f"
should be the reverse); p. 243 (reference to (3) should be (27)); p. 244 (1{a=b} should be 1{x=b});
p. 255 (Theorem 11 says Combination, meaning Concatenation).

## 5. What would be left out

- Philosophy, interpretation, experimental evidence and history: chapters 2, 3, 8, 14 and 21, and
  most of 5, 7.3 and 13.
- Theorems 7, 8 and 9 for infinite S. The book states them for finite S and only remarks that they
  extend.
- Results cited without a statement: Machina-Schmeidler, Rostek, Wakker (unbounded utility),
  Beja-Gilboa (infinite semi-orders), Karni-Schmeidler-Vind, smooth and variational preferences,
  dynamic maxmin.
- Statistical theory of the empirical similarity (20.4) beyond its definition.
- Applications in 18.8, except the Dow-Werlang no-trade interval, which is included.

**May stay open:** none expected among the eleven theorems. The least certain are the three examples
Savage gives of rankings that no probability represents (p. 160), which the draft only mentions.

## 6. Decisions for you

1. **Edition:** use the 2008 draft, and say so in every README. If you have the 2009 book, put the PDF
   in the folder and I will use its numbering instead.
2. **Scope:** the nine projects above.
3. **Names:** folder `DecisionTheory/`, library `Gilboa<Project>`.
4. **Results without a proof in the book:** write our own proofs.
5. **Repeated results:** link to the Kreps versions of Theorems 1, 3 and 7. Prove only what differs:
   the book's own proofs, uniqueness, and the exact statement.
6. **de Finetti's exchangeability theorem:** prove it for 0-1 variables, as in the book's example,
   with the law of large numbers. The general version would be left out.
7. **Left out:** the items in section 5.

## 7. Plan

As for the previous books: one project at a time, one Lean job at a time, each committed only after
its full check is green. Nothing is pushed. A full report at the end of the book.
