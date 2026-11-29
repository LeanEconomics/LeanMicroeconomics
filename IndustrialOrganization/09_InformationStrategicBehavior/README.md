# TIOInformationStrategicBehavior

Formalization of Jean Tirole, *The Theory of Industrial Organization*, Chapter 9, "Information
and Strategic Behavior: Reputation, Limit Pricing, and Predation", pp. 361-388, with the
chapter's Answers and Hints (pp. 384-385) and the Review Exercises whose first tag is `[9]`
(Exercises 35, 36, 37 and 38, pp. 469-470): static price competition under asymmetric
information, equations (9.1)-(9.4), and information exchange (§9.1); dynamics, accommodation and
tacit collusion, equations (9.5)-(9.7) (§9.2-§9.3); the Milgrom-Roberts model of limit pricing,
equations (9.8)-(9.13) (§9.4); predation for merger, equations (9.14)-(9.15) (§9.5); multimarket
reputation (§9.6); the long-purse story, equations (9.16)-(9.18) (§9.7); and Darwinian selection
in a war of attrition, equation (9.19) (§9.9), with every in-text exercise (9.1-9.3). The audit
passed **538 theorems and 863 declarations across 15 modules**. Verbal,
graphical and cited items are listed in the [source map](docs/source-map.md); departures and
book errors are in [corrections](docs/corrections.md). Results Tirole only cites are recorded as
OPEN in the source map. In Review Exercise 35(ii) the dynamic equilibrium (separating, pooling and hybrid
equilibria with an exact existence condition, asymmetric equilibria, strategies with infinite
support, and the intuitive-criterion selection, also in the asymmetric game) is formalised,
with the added hypotheses in corrections items 57-59; nothing in it is OPEN.

This is a Lake project pinned to Lean and Mathlib `v4.34.0`. It imports (Lake `path`
requirements, no copies) Tirole Chapter 8 (`TIOEntryAccommodationExit`: the war of attrition,
predation) and, through it, Tirole Chapter 7 (`TIOProductDifferentiation`: the linear city) and
Chapter 5 (`TIOShortRunPriceCompetition`: best responses, Nash pairs, strategic complements);
and MWG Chapter 13 (`MWGAdverseSelection`: signalling games, perfect Bayesian equilibrium,
reasonable beliefs) and, through it, MWG Chapter 8 (`MWGSimultaneousMoveGames`: Bayesian Nash
equilibrium). See [third-party notices](THIRD_PARTY_NOTICES.md).

| Module | Theorems | Contents |
| --- | ---: | --- |
| [StaticAsymmetricInformation](TIOInformationStrategicBehavior/StaticAsymmetricInformation.lean) | 49 | Introduction, §9.1: linear differentiated Bayesian Bertrand with private cost, (9.1)-(9.4), Figure 9.1, unravelling (fn 6), information exchange, auctions, §9.1.2 discussion, Exercise 9.1(i)-(iii) |
| [AccommodationTacitCollusion](TIOInformationStrategicBehavior/AccommodationTacitCollusion.lean) | 36 | §9.2-§9.3: sorting condition (fn 14), signal extraction, Ortega-Reichert exponential-gamma family (fns 17-18), Riordan-type signal jamming, (9.5)-(9.7), unique symmetric equilibrium, fns 21-23 |
| [LimitPricing](TIOInformationStrategicBehavior/LimitPricing.lean) | 77 | §9.4.1: the Milgrom-Roberts model, PBE (bridge to MWG Ch 13), single crossing, (9.8)-(9.13), the interval of separating prices, Figure 9.2, least-cost refinement, pooling equilibria, Conclusions 1-3 and 1'-3' |
| [PredationMergerReputation](TIOInformationStrategicBehavior/PredationMergerReputation.lean) | 60 | §9.4.2-§9.6: Harrington, Bayes rule (fn 37), Areeda-Turner, Saloner predation for merger (9.14)-(9.15), fns 41-42, two-market reputation game, Selten chain store (fn 47) |
| [LongPurse](TIOInformationStrategicBehavior/LongPurse.lean) | 32 | §9.7-§9.8: Telser, the entrepreneur-bank debt model (9.16)-(9.18), fn 51, uniform instance of the zero-profit rate, equity and the predation threshold, fn 53 |
| [WarOfAttritionSelection](TIOInformationStrategicBehavior/WarOfAttritionSelection.lean) | 64 | §9.9: Fudenberg-Tirole Darwinian selection, monotone exit (fn 62), (9.19) necessary and sufficient, boundary conditions, finite selection, Figure 9.3, comparative statics, fns 58-66 |
| [WarOfAttritionExercises](TIOInformationStrategicBehavior/WarOfAttritionExercises.lean) | 20 | Exercises 9.2-9.3: war-of-attrition ODEs, the K > 0 family of equilibria, weak and strong types, q = p^{b/a}, the date-0 atom, fn 67 |
| [WarOfAttritionDifference](TIOInformationStrategicBehavior/WarOfAttritionDifference.lean) | 8 | Exercise 9.2(ii) and Answer 9.2(ii): how Riley's war of attrition differs from §9.9's (the lost boundary condition at infinity, continuum of equilibria) |
| [ReviewExercises](TIOInformationStrategicBehavior/ReviewExercises.lean) | 65 | Review Exercises 35, 36, 37 and 38 |
| [ReviewExercise35Dynamic](TIOInformationStrategicBehavior/ReviewExercise35Dynamic.lean) | 62 | Review Exercise 35(ii), the dynamic equilibrium set: second period after arbitrary beliefs, symmetric mixed PBE and their reduction, pooling (characterisation, existence), hybrid equilibria (support structure, an instance), the intuitive criterion and the least-cost separating equilibrium (selection under single crossing, counterexample without it) |
| [ReviewExercise35Support](TIOInformationStrategicBehavior/ReviewExercise35Support.lean) | 10 | Review Exercise 35(ii): at most two shared prices, at most five prices in any equilibrium |
| [ReviewExercise35Hybrid](TIOInformationStrategicBehavior/ReviewExercise35Hybrid.lean) | 13 | Review Exercise 35(ii): exact existence condition for hybrid equilibria, nonexistence, instances |
| [ReviewExercise35Asymmetric](TIOInformationStrategicBehavior/ReviewExercise35Asymmetric.lean) | 14 | Review Exercise 35(ii): asymmetric equilibria, reduction to the rival's mean price, carry-over, translation invariance, an asymmetric equilibrium with a new outcome |
| [ReviewExercise35Measure](TIOInformationStrategicBehavior/ReviewExercise35Measure.lean) | 18 | Review Exercise 35(ii): strategies as probability measures, reduction, finite support (at most five prices), equivalence with finitely supported equilibria |
| [ReviewExercise35AsymIntuitive](TIOInformationStrategicBehavior/ReviewExercise35AsymIntuitive.lean) | 10 | Review Exercise 35(ii): the intuitive criterion in the asymmetric game; selection of the symmetric least-cost equilibrium; the one-firm-pools equilibrium fails it |

From this directory, run:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```
