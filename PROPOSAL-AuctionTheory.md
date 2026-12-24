# Proposal: Krishna, *Auction Theory*, in Lean

**Source.** Vijay Krishna, *Auction Theory*, 2nd edition, Academic Press (Elsevier), 2010. The
local copy is `Various Textbooks/ToFormalize/Krishna - Auction Theory/`, one PDF per chapter
and appendix (kept outside version control). It has a text layer, but the layer drops minus
signs, superscripts and fraction bars, so every statement cited in Lean is checked against the
page image.

**Book.** 18 chapters and 7 appendices, pp. 1–304:

- **Part I, Single Object Auctions** (Ch 1–11, pp. 1–169).
- **Part II, Multiple Object Auctions** (Ch 12–18, pp. 173–265).
- **Appendices A–G** (pp. 269–304): distributions, stochastic orders, order statistics,
  affiliation, a linear-algebra lemma, Bayesian games, equilibrium existence.

The numbered items are 57 propositions, 6 lemmas, 30 examples and 48 end-of-chapter problems.
Much of the book is also stated in unnumbered text: the appendices, for instance, contain only
one numbered proposition and two lemmas.

**Target.** This repository, in a new top-level folder `AuctionTheory/`, next to `Volume1/`
(Kreps), `MicroeconomicTheory/` (MWG), `IndustrialOrganization/` (Tirole) and `GameTheory/`
(Osborne and Rubinstein).

**Status.** Decisions in §6 approved by the user on 2026-12-24, as written. The user also asked for
the whole book to be done without stopping between projects. Progress is in the README table.

---

## 1. What the repository already has

These results are proved and will be reused, not repeated.

| Existing project | What Krishna can use |
| --- | --- |
| MWG 23, `MWGMechanismDesign` | revelation principle, incentive compatibility and the envelope formula, revenue equivalence for asymmetric bidders with independent values, Myerson's optimal auction, optimal reserve prices, VCG mechanisms, Myerson–Satterthwaite |
| Tirole 11, `TIOGameTheoryManual` | the first-price auction with values distributed `t^α`: the equilibrium is unique among all measurable strategies, pure or mixed, for any number of bidders |
| MWG 8, `MWGSimultaneousMoveGames`; O&R 1, `ORStrategicGames` | dominance of truthful bidding in second-price auctions, first-price auctions with uniform values, wars of attrition, Bayesian games |
| MWG 6, `MWGChoiceUnderUncertainty` | first- and second-order stochastic dominance and mean-preserving spreads, including the converse that Krishna's Appendix B states without proof |
| `LeanEconomics` | Kakutani's fixed point theorem (Appendix G) |

A text search found **no affiliation or log-supermodularity** in this repository. Chapters 6–8
need both throughout, so that theory is the main new foundation. Order statistics, the hazard-rate
orders and the English auction as a game also have to be built.

## 2. Layout

One independent Lake project per chapter, as for the other books, with three exceptions:

- the appendices that later chapters use come first, in one project (`00_Foundations`);
- Ch 1 (definitions and strategic equivalences) goes in the Ch 2 project, and Ch 12 (definitions
  of the multiunit formats) in the Ch 13 project, because neither has numbered results;
- Appendix E is one lemma used only in Ch 9, and goes there.

Names: library `Krishna<Project>`, namespace `Krishna.<Project>`. The scripts, documentation set,
shared Mathlib arrangement and `lake-manifest` pins are the same as for Tirole.

## 3. Projects

**P/L/E/Pr** count numbered propositions, lemmas, examples and problems.

| # | Directory under `AuctionTheory/` | Source | P/L/E/Pr | Main content | Main obstacle |
| ---: | --- | --- | --- | --- | --- |
| 0 | `00_Foundations` | App A–D, F | 0/0/0/0 | hazard rates, five stochastic orders, order statistics, affiliated variables, Bayesian games | affiliation of the order statistics; monotone conditional expectations of affiliated variables, conditional on a box (the FKG-type inequality stated in App D without proof) |
| 2 | `02_PrivateValues` | Ch 1–2 | 4/0/2/5 | Dutch = first-price and English = second-price, symmetric equilibria, revenue comparison, reserve prices | general distributions, where MWG and Tirole have uniform and power cases |
| 3 | `03_RevenueEquivalence` | Ch 3 | 2/0/1/2 | revenue equivalence for symmetric auctions, all-pay and third-price auctions, uncertain number of bidders | third-price equilibrium under log-concavity |
| 4 | `04_Extensions` | Ch 4 | 6/0/4/5 | risk aversion, budget constraints, asymmetric first-price auctions, resale | **Prop 4.6** (resale does not give efficiency): the book only sketches the case with pooling |
| 5 | `05_MechanismDesign` | Ch 5 | 7/0/0/5 | optimal and efficient mechanisms, VCG, budget balance, bilateral trade | mostly bridges to MWG 23; Prop 5.6 for general buyers |
| 6 | `06_InterdependentValues` | Ch 6 | 7/0/4/5 | the symmetric affiliated model: second-price, English and first-price equilibria, revenue ranking | conditional densities and expectations; the English auction as a dynamic game |
| 7 | `07_LinkagePrinciple` | Ch 7 | 2/0/0/0 | linkage principle, public information, all-pay auctions | public information in second-price and English auctions, which the book omits |
| 8 | `08_Asymmetries` | Ch 8 | 1/0/6/3 | failures of linkage, asymmetric equilibria, informed and uninformed bidders | six numerical examples to verify by exact calculation; Problem 8.2, which the book leaves to a computer |
| 9 | `09_EnglishEfficiency` | Ch 9, App E | 2/4/4/2 | single and average crossing, efficient ex post equilibria | break-even strategies as solutions of a differential system in every subauction |
| 10 | `10_InterdependentMechanisms` | Ch 10 | 2/0/1/4 | generalized VCG, Crémer–McLean full extraction | light: finite linear algebra |
| 11 | `11_BiddingRings` | Ch 11 | 3/0/1/4 | collusion in second- and first-price auctions, reserve prices against a ring | the pre-auction knockout; Problem 11.2 has mixed equilibria |
| 13 | `13_MultiunitPrivate` | Ch 12–13 | 7/0/1/3 | uniform-price, discriminatory, Vickrey and Ausubel auctions; demand reduction | **Props 13.4–13.7**: statements about *every* equilibrium, where bids can have mass points |
| 14 | `14_MultiunitRevenue` | Ch 14 | 1/0/1/0 | revenue equivalence with multidimensional values | envelope formula along paths |
| 15 | `15_SequentialSales` | Ch 15 | 3/0/2/3 | sequential first- and second-price auctions, price martingale | dynamic game with revealed prices |
| 16 | `16_NonidenticalObjects` | Ch 16 | 3/0/1/2 | VCG for many objects, substitutes and complements, bundling | light, apart from the equivalent forms of the substitutes condition |
| 17 | `17_PackagesPositions` | Ch 17 | 2/1/0/5 | ascending proxy auction, gross substitutes, position auctions | **Lemma 17.1**, stated without proof (gross substitutes implies submodular surplus) |
| 18 | `18_MultipleInterdependent` | Ch 18 | 4/0/2/0 | multiunit generalized VCG, Vickrey and Ausubel auctions, multidimensional signals | Prop 18.3 looks false as printed (§4) |
| 19 | `19_EquilibriumExistence` | App G | 1/1/0/0 | existence in asymmetric first-price auctions | the passage from discrete to continuous bids, which the book omits |

## 4. Likely corrections

Found while reading for this proposal. **None has been checked in Lean**; each will be proved, or
withdrawn, when its chapter is done.

- **Proposition 18.3** (efficiency with multidimensional signals needs *equal* gradients). Take one
  informed buyer with `v₁ = x₁ + x₂`, and another with `v₂ = (x₁ + x₂)/2 + 1/2`. Giving buyer 1 the
  object at price 1 when he reports `x₁ + x₂ ≥ 1` is efficient, and truth-telling is an ex post
  equilibrium, but the gradients at a tie are `(1, 1)` and `(1/2, 1/2)`. The argument supports
  *parallel* gradients.
- **Lemma G.1** (every best response is monotone in the value). If a range of low bids never wins,
  all of them are best responses at every value where winning is unprofitable, so the lowest best
  response at a high value can lie below the highest at a low value. It needs a positive chance of
  winning. Proposition G.1 may survive with a monotone selection.
- **Proposition 4.6** (resale). The proof uses `E[X₁] ≠ E[X₂]`, which the text assumes but the
  proposition does not state.

## 5. Results the book states or uses without proof

The numbered item is complete only if these are proved too, or recorded as open with the reason:

1. Appendix D's monotonicity of conditional expectations (needed for Ch 6–8).
2. Lemma 17.1. Without it Proposition 17.1 would be conditional on submodularity.
3. The continuous-bid limit in Appendix G. Without it, Propositions 4.4 and 4.5 are about
   equilibria assumed to exist. This is the hardest item in the book.
4. Existence of pure-strategy equilibria in uniform-price and discriminatory auctions, which
   Ch 13 cites. **Proposed: out of scope**; Ch 13's results describe any equilibrium, and an
   explicit example shows the hypotheses can be met.

## 6. Decisions (approved 2026-12-24)

1. **Folder and names.** `AuctionTheory/NN_Project/`, library `Krishna<Project>`, namespace
   `Krishna.<Project>`.
2. **Merged projects.** Appendices A–D and F as `00_Foundations`; Ch 1 with 2; Ch 12 with 13;
   Appendix E with 9; Appendix G last, as 19. That makes 18 projects.
3. **Reuse.** Depend on the MWG, Tirole and Osborne–Rubinstein projects; do not copy them.
   Where MWG already proves a result, state Krishna's version and derive it.
4. **Values and signals.** Use densities, as the book does, but general measures wherever the proof
   allows. Ties are broken uniformly at random and are part of the model, not assumed away.
5. **Equilibrium.** "Symmetric equilibrium" means optimal against *all* bids, not only against bids
   in the range of the strategy, and is proved from the payoff integral. The book's first-order
   derivations are recorded as necessary conditions. Uniqueness is proved only where the book
   claims it.
6. **English auctions.** Modelled as a clock game with observed exits, so that Propositions 6.2, 9.2
   and 17.2 are about strategies, not a reduced form.
7. **Omitted proofs.** Items 1–3 of §5 are in scope; item 4 is not.
8. **Problems.** All 48 are in scope, including Problem 8.2, by exact bounds rather than numerical
   output.
9. **Order.** 0, 2, 3, 4, 5, then 6–11, then 13–18, with 19 last.

## 7. Plan

- **Phase 0 (on approval).** Branch `krishna-scaffold` from `main`; add the folder, the README
  section and the paragraphs in `AGENTS.md` and `PROVENANCE.md`; adapt the scaffolding scripts and
  the brief; confirm that a stub depending on MWG 23, Tirole 11 and `LeanEconomics` builds against
  the shared Mathlib.
- **Per project.** Read the page images and write `docs/source-map.md`; formalise in source order;
  run a second pass for open items; check independently with `verify.py`; commit locally on a
  stacked branch `krishna-chNN-<name>`. Nothing is pushed.
- **At most three Lean processes at once**, because of the machine's memory.
- **Where the effort goes.** Projects 0, 6, 9, 13 and 19 are the heavy ones. Projects 5, 10, 14 and
  16 are light, because MWG 23 or finite algebra does most of the work.
