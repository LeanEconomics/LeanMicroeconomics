# TopkisMatchingFirm

A Lean formalisation of Sections 3.1 to 3.3 of Donald M. Topkis, *Supermodularity and
Complementarity* (1998): optimal matchings with complementary workers, their operations and
hiring decisions; and the comparative statics of a profit-maximizing firm, with price as a
parameter or a decision, manufacturing applications, and the conditions that are necessary for
monotone optimal decisions.

The library has **290 theorems** (476 declarations). It depends on Mathlib, `../01_Lattices`,
`../02_SupermodularFunctions` and `../03_ComparativeStatics`.

The [source map](docs/source-map.md) links each item of the book to its Lean names, and
[corrections](docs/corrections.md) records where the printed text is wrong or imprecise.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [MatchingMarket](TopkisMatchingFirm/MatchingMarket.lean) | 25 | labour markets, matchings by quality and by worker, tight and loose markets, increasing and ordered matchings |
| [MatchingExchange](TopkisMatchingFirm/MatchingExchange.lean) | 18 | the matching problem (3.2.1), the exchange of workers between two firms, the lexicographic step |
| [MatchingComplementarity](TopkisMatchingFirm/MatchingComplementarity.lean) | 9 | the supermodularity hypotheses as complementarity of pairs of variables |
| [MatchingOptimal](TopkisMatchingFirm/MatchingOptimal.lean) | 14 | Theorems 3.2.3-3.2.5; homogeneous firms: Becker, Lin, Kremer |
| [MatchingLoose](TopkisMatchingFirm/MatchingLoose.lean) | 7 | loose labour markets and wages: Theorems 3.2.1 and 3.2.2 |
| [MatchingOperations](TopkisMatchingFirm/MatchingOperations.lean) | 10 | operational decisions within the firms: Theorems 3.2.6 and 3.2.7 |
| [MatchingHiring](TopkisMatchingFirm/MatchingHiring.lean) | 11 | hiring no worker of a type, or several workers from one pool |
| [MatchingExamples](TopkisMatchingFirm/MatchingExamples.lean) | 19 | instances of the hypotheses and counterexamples |
| [FirmModel](TopkisMatchingFirm/FirmModel.lean) | 18 | the profit function (3.3.1), its five specializations, the conventions of p. 106 on chains, attainment and compactness |
| [CostLinear](TopkisMatchingFirm/CostLinear.lean) | 5 | when a linear production cost is submodular or supermodular in the level of production and the other variables |
| [FirmConstantPrice](TopkisMatchingFirm/FirmConstantPrice.lean) | 7 | Example 3.3.1 and Theorem 3.3.1: constant price, concave production cost |
| [ProfitPriceChoice](TopkisMatchingFirm/ProfitPriceChoice.lean) | 12 | the optimal margin over the price for a log-supermodular demand; two-stage optimization |
| [FirmPriceDecision](TopkisMatchingFirm/FirmPriceDecision.lean) | 16 | Example 3.3.3 and Theorem 3.3.2: price as a decision, variable unit cost |
| [FirmPriceAnomalies](TopkisMatchingFirm/FirmPriceAnomalies.lean) | 13 | the examples and remarks on Theorem 3.3.2, pp. 111-113 |
| [FirmVariablePrice](TopkisMatchingFirm/FirmVariablePrice.lean) | 29 | Examples 3.3.5, 3.3.7, 3.3.9 and Theorems 3.3.3, 3.3.4, 3.3.5 |
| [FirmApplications](TopkisMatchingFirm/FirmApplications.lean) | 18 | Examples 3.3.6, 3.3.8 with the momentum property, 3.3.10, and the remark on Milgrom and Shannon |
| [FirmManufacturing](TopkisMatchingFirm/FirmManufacturing.lean) | 20 | Example 3.3.2 and Corollary 3.3.1: the manufacturing firm with a constant price |
| [FirmManufacturingPrice](TopkisMatchingFirm/FirmManufacturingPrice.lean) | 14 | Example 3.3.4 and Corollary 3.3.2: the manufacturing firm with price as a decision |
| [FirmNecessity](TopkisMatchingFirm/FirmNecessity.lean) | 19 | Theorem 3.3.6: necessity of the hypotheses |
| [DemandNecessity](TopkisMatchingFirm/DemandNecessity.lean) | 6 | Theorem 3.3.7: necessity of a log-supermodular demand; the three degrees of generality |

## Build and verify

```sh
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier builds the library, re-elaborates its source and audits the axioms of every
declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
