# Proposal: Strzalecki, *Stochastic Choice Theory*, in Lean

**Source.** Tomasz Strzalecki, *Stochastic Choice Theory*, Cambridge University Press, 2025. Local
copy in `Various Textbooks/ToFormalize/`, one PDF per chapter.

**Book.** Twelve chapters and Appendix A, pp. 3-176: random utility, logit and its relatives, risk,
learning, dynamic choice, response times, discrete choice. There are 72 results (propositions,
theorems and lemmas), 58 definitions and 57 axioms.

**Target.** This repository, new top-level folder `StochasticChoiceTheory/`.

**Status.** All seven decisions in section 6 approved 25 December 2026.  Work started on 26 December 2026, after Börgers.
**All thirteen projects are implemented (26 December 2026).** The source maps list what is open:
Theorems 7.13, 7.14 and 9.11, the characterisation on p. 110 and the sufficiency of the axioms for
dynamic logit (all cited from papers), uniqueness in Proposition 9.10, and Blackwell's theorem for
general message spaces.
(This replaces the draft of 25 December.)

---

## 1. What kind of book this is

It is a short survey. Of the 72 results, 46 have no proof in the book. Ten are marked with a dagger,
which means that the exact statement is only in the original paper. Most of the work is therefore
writing our own proofs, and for a few results also fixing the statement.

| Daggered results | Plan |
| --- | --- |
| 8.11, 8.15 | exact statement can be rebuilt from the book |
| 3.8, 5.18, 5.21, 5.23, 6.10 | can be stated with a condition of our own, marked as ours |
| 7.13, 7.14, 9.11 | need the original paper |

## 2. What already exists

| Existing code | What it gives |
| --- | --- |
| Chambers-Echenique 05 | 2.2, 2.9, 3.1, most of 1.9, 2.12 and 3.5, existence in 4.17, and 4.19 (i) |
| Chambers-Echenique 01 | theorems of the alternative, cyclic monotonicity (for 6.14 and chapter 10) |
| Kreps Volume 1 | 1.3, 4.5, 5.14, 8.6 |
| MWG 6 | risk aversion: 4.8 and 4.10 in the standard case |
| LeanDynamicProgramming | Blackwell's theorem for finite signals; finite decision processes; Gumbel logit |
| LeanMonetaryEconomics | existence of Brownian motion, its filtration and martingales |
| Mathlib | no existence theorem for Brownian motion; optional stopping in discrete time only |

## 3. Projects

Library `Strzalecki<Project>`, namespace `Strzalecki.<Project>`.

| # | Directory | Part of the book | Main obstacle |
| ---: | --- | --- | --- |
| 1 | `01_RandomUtility` | 1-2, A.1 | corrected 2.16: shocks with a density and given means |
| 2 | `02_LogitMixtures` | 3.1-3.5, 3.36 | nested logit is a random utility model |
| 3 | `03_FechnerTransitivity` | 3.2.2, 3.6-3.7 | Debreu's theorem (3.21); moderate utility (3.32) |
| 4 | `04_PerturbedUtility` | 3.8-3.9 | single-crossing random utility (3.41) |
| 5 | `05_StochasticRisk` | 4 | Machina representation (4.26) |
| 6 | `06_BayesianChoice` | 5.1, 5.2, 5.4, A.5, finite A.6.4 | finite signal spaces only |
| 7 | `07_RationalInattention` | 6 | 6.10 and 6.12, the "if" direction |
| 8 | `08_DynamicChoice` | 7, A.7 | the four-option example that the book only cites |
| 9 | `09_MenusExpectations` | 8 | Theorem 8.10 (Dekel, Lipman and Rustichini) |
| 10 | `10_ResponseTimes` | 9 | stopping times for Brownian motion (9.7, 9.9) |
| 11 | `11_DiscreteChoice` | 10, A.10 | corrected 10.5 and 10.11 |
| 12 | `12_ConsiderationDynamic` | 11-12 | no large one |
| 13 | `13_CitedResults` | 5.3 (Lu), 7.13, 7.14, 9.10, 9.11, open items | statements and proofs only in papers |

Order: 1, 2, 5, 12, 8, 6, 4, 3, 7, 9, 11, 10, 13: the easier ones first.

## 4. Likely corrections

Found by hand; those marked * I also checked myself against the text of the book.
**None has been checked in Lean.**

**Numbered results false as printed, with a counterexample**

1. **Proposition 2.16***: utility can be replaced by any other one with mean-zero shocks. False when
   one option is chosen for sure. Enough: every option is chosen from X with positive probability.
2. **Proposition 2.17**: a common shock can destroy the density. True for an independent shock.
3. **Proposition 3.6***: the logit surplus omits Euler's constant times the noise parameter.
4. **Theorem 3.23** (Scott): needs finite X in the statement.
5. **Theorem 5.23**: the order of "more random" is the wrong way round against p. 50.
6. **Theorem 5.27**: fails for uncountable X.
7. **Lemma 6.6**: no uniqueness when two actions have equal payoffs; and the definition uses log
   base 2 where the formula needs the natural logarithm.
8. **Proposition 6.12**: needs a continuous and finite cost.
9. **Proposition 7.7***: fails with one option in period 1 and three in period 2.
10. **Theorem 9.5*** (Wald): fails when waiting is so costly that stopping at once is optimal.
11. **Theorem 9.9**: needs a continuous boundary that is reached with probability one.
12. **Theorem 10.5*** (Williams-Daly-Zachary): the conditions do not suffice with three or more
    options; also needs a positive density for the converse.
13. **Theorem 10.11** (Hofbauer-Sandholm): same counterexample and repair as 10.5.
14. **Proposition 11.6**: fails for infinitely many options.
15. **Proposition 11.9 (ii)**: utility is not unique if two options are never considered together.
16. **Propositions 12.5 and 12.6**: fail at discount factor 0; need shocks with full support.

**Definitions:** 5.26 omits the prior; 6.8 and 6.9 have the wrong sign, so costs are negative.

**Missing hypotheses:** a prior with full support in 5.6, 5.21 and 6.14; also 5.9, 8.11, 8.13/8.15,
11.8, 11.9 (i) and Table 4.1.

**Examples and text:** the intransitive dice of Example 3.25* win with probability 5/9, not 2/3;
p. 37* (not every finite Fechnerian model has i.i.d. shocks); pp. 30, 59, 64, 92, 102, 125*, 148, 154
and 160; Example 10.9.

## 5. What would be left out

- Surveys of the literature, experimental evidence and history.
- Estimation and identification claims cited without a statement.
- General extreme value models beyond nested logit; random utility on infinite X; random expected
  utility with infinitely many prizes; signal spaces that are not finite in Blackwell's theorem.
- Axioms for constant marginal cost of information (pp. 92-93), which the book only cites.

May stay open: 5.18 (Lu), 9.10 (Chernoff's boundary), 4.26 and the "if" direction of 6.10 and 6.12.

## 6. Decisions for you

1. **Scope:** all twelve chapters and Appendix A, in the thirteen projects above.
2. **Names:** folder `StochasticChoiceTheory/`, library `Strzalecki<Project>`.
3. **Results without a proof in the book:** write our own proofs, as for Chambers-Echenique.
4. **Daggered results:** as in the table of section 1. Papers known to be needed: Frick, Iijima and
   Strzalecki (2019) for 7.13; Chambers, Masatlioglu and Turansick (2021) for 7.14; the paper cited
   for 9.11. They stay open until you supply them.
5. **Brownian motion:** copy the few files needed from LeanMonetaryEconomics, with a note of their
   origin, so that this repository does not depend on that one.
6. **Repeated results:** link to a theorem that this repository already has; do not prove it again.
7. **Left out:** the items in section 5.

## 7. Plan

As for the previous books: shared definitions first; one project at a time, committed only after its
full check is green; nothing pushed; one Lean job at a time because of memory.
