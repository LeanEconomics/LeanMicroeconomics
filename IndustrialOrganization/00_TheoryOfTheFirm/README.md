# TIOTheoryOfTheFirm

Formalization of Jean Tirole, *The Theory of Industrial Organization*, "The Theory of the Firm"
(the chapter Tirole cites as [0]), pp. 15-60, with its Supplementary Section on the
principal-agent relationship, the Answers and Hints, and Review Exercises 1 [0] and 2 [0, 4]
(p. 461). It covers the firm as a loophole (§1.1: sales and value-added taxes, price controls),
as a static synergy (§1.2: average and marginal cost, subadditivity and its converses, natural
monopoly, economies of scope), as a long-run relationship (§1.3: bilateral monopoly pricing and
equation (1), footnote 25 corrected with a counterexample, the expected-externality mechanism,
hold-up and specific investment with outside opportunities, Exercise 1) and as an incomplete
contract (§1.4: Grossman-Hart-Moore authority and the buyer/supplier control example); the
basic incentive problem (§2.1: optimal risk sharing, Example 1 with (2), (3'), (4'), footnotes
65-66, limited liability and rents, Example 2 with (6)-(7) and `0 < b < 1`), limits to discretion
(§2.2: yardstick competition, Exercise 2 on sole versus dual sourcing, the takeover free-rider
problem, team production and budget breaking), the profit-maximization hypothesis and the market
(§2.4), and the principal-agent relationship (§3: full insurance, selling the firm, infinite risk
aversion and moving supports, (10), (12), positivity of the multipliers, (12'), footnote 105,
signals (13)-(14), the two-profit-level slope), and the results Tirole cites: the
Myerson-Satterthwaite theorem of footnote 28 (by a bridge to MWG's Proposition 23.E.1, with the
envelope bounds of the footnote's sketch), the validity of the first-order approach under MLRP
and CDFC (Rogerson, finitely many profit levels), the Holmström-Shavell informativeness theorem
and the many-agent Remark of p. 42 (finite versions), and a Grossman-Hart example with three
profit levels in which a `$1` profit increase lowers the wage. The audit passed **175 theorems
and 242 declarations across 19 modules**. Coverage is in the [source map](docs/source-map.md);
the OPEN items are the positive part of Grossman-Hart's Proposition ("increasing somewhere, slope
`< 1` somewhere") and the continuous-profit version of the first-order approach. Departures are
in [corrections](docs/corrections.md), among them the unsatisfiable printed definitions of strict
subadditivity, the false "only if" of footnote 25, "both constraints are binding" in Example 1
(false for general concave `u`, with a counterexample satisfying all the book's hypotheses),
strictness in footnote 66, the missing "gains from trade possible" in footnote 28, and the "only
if" of the many-agent Remark (false with three performance levels).

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake requirements, no
copies) MWG Chapter 14 (`MWGPrincipalAgent`): the hidden-action model `HAModel`, Propositions
14.B.1-14.B.2, Lemma 14.B.1, the monotone likelihood ratio property, the tangent-line lemmas of
its `Basic` module and the Figure 14.B.1 example `exA` (`exA_optimal`, `exA_strictConcave`); and
MWG Chapter 23 (`MWGMechanismDesign`): the bilateral trade setting, Proposition 23.D.2 and the
Myerson-Satterthwaite theorem `proposition_23_E_1_general`. See
[third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Loophole](TIOTheoryOfTheFirm/Loophole.lean) | 2 | §1.1: price controls and rents; sales tax versus value-added tax |
| [CostFunctions](TIOTheoryOfTheFirm/CostFunctions.lean) | 13 | §1.2: footnotes 15-17, Figures 2a-2b, the converses, multiproduct subadditivity and scope, divisions |
| [Bargaining](TIOTheoryOfTheFirm/Bargaining.lean) | 13 | §1.3: efficiency under symmetric information, (1), footnotes 25-26, contracting, the rigid norm |
| [Mechanisms](TIOTheoryOfTheFirm/Mechanisms.lean) | 3 | Footnote 29: the expected-externality mechanism |
| [HoldUp](TIOTheoryOfTheFirm/HoldUp.lean) | 14 | §1.3: hold-up, Nash bargaining, outside opportunities, fixed prices, supplier authority, footnote 33 |
| [Exercise1](TIOTheoryOfTheFirm/Exercise1.lean) | 5 | Exercise 1 (i)-(iv) |
| [Authority](TIOTheoryOfTheFirm/Authority.lean) | 7 | §1.4: authority and renegotiation; the buyer/supplier control example |
| [IncentiveProblem](TIOTheoryOfTheFirm/IncentiveProblem.lean) | 18 | §2.1: risk sharing; Example 1, (2), footnotes 65-66, binding constraints (CARA), low effort, many agents, limited liability |
| [LinearSchemes](TIOTheoryOfTheFirm/LinearSchemes.lean) | 13 | §2.1 Example 2: effort, (6), (7), `b = 1` and `0 < b < 1`; §2.4 X-inefficiency |
| [Yardstick](TIOTheoryOfTheFirm/Yardstick.lean) | 7 | §2.2: yardstick competition, footnote 78, Exercise 2 (i)-(iii) |
| [Discretion](TIOTheoryOfTheFirm/Discretion.lean) | 7 | §2.2: takeovers, dilution, large shareholders, team production, footnote 87; §2.4 separability |
| [PrincipalAgent](TIOTheoryOfTheFirm/PrincipalAgent.lean) | 10 | §3: footnotes 103-104, selling the firm, infinite risk aversion, (10), (12), second-order condition, (12'), monotone wages |
| [PrincipalAgentB](TIOTheoryOfTheFirm/PrincipalAgentB.lean) | 5 | §3: `λ, η > 0`, footnote 105, (13)-(14), two profit levels |
| [ReviewExercises](TIOTheoryOfTheFirm/ReviewExercises.lean) | 7 | Review Exercises 1 [0] and 2 [0, 4] |
| [BindingConstraints](TIOTheoryOfTheFirm/BindingConstraints.lean) | 14 | Example 1: "both constraints are binding" refuted for general concave `u`; (3) binds for strictly concave `u` |
| [GrossmanHart](TIOTheoryOfTheFirm/GrossmanHart.lean) | 7 | pp. 54-55: three profit levels, an optimal wage with negative slope (bridge to MWG's `exA_optimal`) |
| [BilateralTrade](TIOTheoryOfTheFirm/BilateralTrade.lean) | 12 | Footnote 28: Myerson-Satterthwaite (bridge to MWG Proposition 23.E.1), the envelope bounds, the need for possible gains |
| [Rogerson](TIOTheoryOfTheFirm/Rogerson.lean) | 4 | p. 54: validity of the first-order approach under MLRP and CDFC, finitely many profit levels |
| [Signals](TIOTheoryOfTheFirm/Signals.lean) | 14 | p. 54: Holmström-Shavell (both directions, finite); p. 42 Remark: many agents, with a counterexample to "only if" |

## Build and verify

From this chapter directory:

```sh
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, recompiles all sources in a fresh file, and audits every
declaration's axioms (only `propext`, `Classical.choice` and `Quot.sound` are allowed).
