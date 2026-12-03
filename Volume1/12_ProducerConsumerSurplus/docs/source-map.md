# Chapter 12 source map

Source: David M. Kreps, *Microeconomic Foundations I*, Chapter 12, “Producer and
Consumer Surplus”, printed pp. 289–305. The chapter text, proofs and five problems
were reviewed; page images were checked for the variation equations on p. 297,
the weak inequalities on p. 302, and the precise requests in Problems 12.4–12.5
on p. 305. Page references below are printed book pages.

This is a **partial checkpoint**. “Complete” means the stated source obligation is
proved under its economic hypotheses, or under weaker hypotheses explicitly noted.
“Partial” identifies the proved part and the missing step. “Open” is an inventory
entry, not an executable proof placeholder. All Chapter 12 declarations are in
`Kreps.ProducerConsumerSurplus`; copied prerequisites use nested namespaces.

## Numbered assumptions, definitions and results

| Source | Status | Lean implementation and exact scope |
| --- | --- | --- |
| Assumption 12.1, p. 290 | Open local interface | Chapter 9 now proves the recession-condition existence and local-bound results. Attributed local reuse in this chapter remains to be integrated. `ProfitSupply` presently defines maximizers directly; no recession hypothesis is hidden in it. |
| Proposition 12.2, p. 290 | Complete | `proposition_12_2_firm` compares every pair of maximizing netput vectors at strictly ordered own-prices. `proposition_12_2_industry` sums over an arbitrary finite collection of firms, including an empty one. Neither needs convex technology or existence assumed independently of the supplied maximizers. |
| Proposition 12.3, p. 292 | Open | Differentiate the one-price profit function when only the projected output correspondence is a singleton. Uniqueness of the entire netput vector must not be substituted. Derive local boundedness and upper hemicontinuity from Assumption 12.1. |
| Corollary 12.4, p. 294 | Partial | Countability and selection independence are proved. `surplus_integral_of_countable_exceptions` supplies the analytic FTC step with explicit continuity, off-countable differentiability and integrability hypotheses. Deriving these hypotheses and the profit identity from Assumption 12.1 remains open. |
| Definition 12.5, p. 294 | Complete | `ProducerSurplusChange` integrates supply from old to new price. `producerSurplusChange_reverse` records the signed orientation. |
| Corollary 12.6, p. 295 | Partial | `producerSurplusChange_sum` interchanges a finite sum and the integral under interval integrability. Concluding that aggregate surplus equals the sum of profit changes awaits Corollary 12.4 and its primitive-assumption wrappers. |
| Assumption 12.7, p. 296 | Complete as a hypothesis interface | `ContinuousOn u (nonnegOrthant k)` and `LocallyNonsatiated (nonnegOrthant k) (utilityPref u)` are the explicit hypotheses of the variation theorems. `problem_12_4_preferences` provides a concrete rational, continuous, locally insatiable example. |
| Definition 12.8, pp. 296–297 | Complete | `EquivalentVariation`, `CompensatingVariation`, both `*_indifference` theorems, and both `*_unique` theorems establish the two income-compensation equations and uniqueness on feasible compensated incomes. `variations_zero` covers income zero. |
| Proposition 12.9, pp. 297–298 | Complete | `proposition_12_9` proves both expenditure differences under continuous, locally insatiable utility, positive price vectors and nonnegative income. It permits arbitrary changes of the full price vector, hence includes the book's single-price changes. |
| Proposition 12.10(a), p. 298 | Complete | `proposition_12_10a` proves own-price ordering for every pair of Hicksian selections without convexity or uniqueness. |
| Proposition 12.10(b), p. 298 | Complete | `proposition_12_10b` proves countably many nontrivial projected fibers. `proposition_12_10b_singleton` adds actual singleton values outside that set at positive prices, deriving expenditure-minimizer existence from continuous utility and an attainable target. Local insatiability is unnecessary for this part. |
| Proposition 12.10(c), p. 298 | Open | Singleton projected Hicksian quantity implies differentiability of one-price expenditure. Derive the local compactness/envelope conditions from the primitive assumptions; do not assume all-good Hicksian uniqueness. |
| Proposition 12.10(d), p. 298 | Complete | `proposition_12_10d` constructs actual Hicksian selections from continuous utility and an attainable target. `proposition_12_10d_selection` and `hicksian_integral_on_interval` derive integrability and the expenditure integral identity for every selection. The proof uses antitone slopes, countably many discontinuities and supporting inequalities; it does not depend on the unfinished projected-singleton part (c). |
| Corollary 12.11; (12.1a,b), pp. 298–299 | Complete | `corollary_12_11` identifies EV with the new-utility Hicksian integral and CV with the old-utility integral, both from new to old price. `proposition_12_10d` supplies selections for attainable endpoint utility; `proposition_3_D_1` supplies attainment of indirect utility. Nonnegative income and either price-change direction are included. |
| Assumption 12.12, p. 301 | Complete as a hypothesis interface | `SingleQuantityOn` requires singleton projected quantities over an explicit price/parameter region. `singleQuantityOn_corresponding_iff` transfers this property between matching income and utility regions without requiring uniqueness of the whole bundle. |
| Definition 12.13, pp. 301–302 | Complete | `NormalGoodOn`, `InferiorGoodOn`, `HicksNormalGoodOn` and `HicksInferiorGoodOn` compare every pair of projected quantities at strictly ordered parameters. Under singleton quantities, `quantityOrderedOn_singleton_iff_monotoneOn` and `quantityOrderedOn_singleton_iff_antitoneOn` prove exact equivalence with the book's function definitions. The explicit correspondence extension is also supported. |
| Lemma 12.14, p. 302 | Complete | `lemma_12_14` proves both normality and inferiority equivalences under continuous locally insatiable utility, positive prices and income regions contained in `[0,∞)`. `CorrespondingUtilities` is the image of the income region under indirect utility, separately at each price. Strict income monotonicity and full demand-set duality give both directions, including income zero; neither inverse-expenditure strictness below zero-bundle utility nor global normality is assumed. |
| Proposition 12.15, p. 302 | Open | Prove `EV ≥ ΔCS ≥ CV` for regional normal demand and the reversed inequalities for regional inferior demand, for both directions of the price change and equal-price/zero-income boundaries. A globally normal, strictly quasiconcave specialization is not the full source result. |

## Text, examples and figures

| Source | Status | Lean implementation and remaining scope |
| --- | --- | --- |
| Figure 12.1, p. 289 | Partial | The signed integrals are defined. A concrete market example interpreting their shaded areas and connecting them to welfare/profit is not yet formalized. |
| Figure 12.2 and discussion, pp. 291–292 | Partial | `proposition_12_2_firm` excludes overlapping output ranges at distinct prices; `intermediate_supply_eq` proves that a shared endpoint output forces every intermediate selection to equal it. Literal technologies realizing the smooth, flat-face, kink and nonconvex-gap cases remain open. |
| Countable exceptional supply prices, p. 293 | Complete for the multivalued-fiber claim | `supply_countable_exceptions` follows from `countable_increasing_fibers`. Intervals between two selections at distinct prices are disjoint, and second countability of the real line makes the family countable. Existence of supply under Assumption 12.1 remains part of the unfinished primitive production interface. |
| Arbitrary values at exceptional prices, pp. 294–295, 298 | Complete for the integral comparison | `integral_congr_off_countable` permits arbitrary changes, even outside the demand/supply correspondence, at a countable exceptional set. `integral_selections_eq` and the supply/Hicksian specializations compare selections. Countable changes are Lebesgue null. |
| Empirical versus notional supply warning, pp. 295–296 | Open | Construct a factor-market example in which changing an input price changes the measured supply path. State precisely which fixed-price or joint-price path is being used when comparing the integral with profit changes. |
| EV/CV signs, p. 297 | Complete | `variations_nonneg_of_price_fall` and `variations_nonpos_of_price_rise` prove the weak sign statements; several prices may move together. |
| Marshallian versus Hicksian integrands, pp. 299–301 | Partial | `marshallianGood_eq_hicksianQuantity` identifies the full projected demand sets at matched income and utility, including income zero. `indirectUtility_between_endpoint_utilities` proves the relevant utility bounds along either direction of a price change. `noIncomeEffects_marshallian_eq` handles every target in a no-income-effect region. The general normal/inferior integrand and integral comparisons in 12.15 remain open. |
| Equation (12.2), p. 300 | Complete as a definition | `ConsumerSurplusChange` integrates fixed-income demand from new to old price. `consumerSurplusChange_reverse` proves the sign reversal. |
| Multivalued Marshallian demand on a price interval, p. 300 | Complete | `problem_12_4` and `problem_12_4_nontrivial` give a first-good demand interval of positive length for every price in `[1,2]`, with fixed income and second-good price. |
| No income effects means both normal and inferior, pp. 301–302 | Complete in the singleton function convention | `normal_and_inferior_iff_constant` proves that monotonicity and antitonicity on a region are equivalent to constant demand. The singleton bridges in `RegionalNormality` connect these function notions to the four economic definitions. |
| Global inferiority forces zero consumption, p. 301 | Open | Derive the claim from nonnegative quantities, zero demand at income zero, and inferiority on all nonnegative incomes. The regional definitions deliberately do not impose this global restriction. |
| Figure 12.3, p. 303 | Open | Prove the regional ordering of old/new-utility Hicksian demand around Marshallian demand, including the price-rise case depicted. |
| Slutsky slope comparison, pp. 302–303 | Open | State the differentiability hypotheses, relate the one-price derivatives to the existing Slutsky identity, and derive the weak slope comparison for a normal good. |
| Aggregate consumer surplus, p. 304 | Complete for finite aggregation | `consumerSurplusChange_sum` identifies the market-demand integral with the sum of individual integrals whenever those individual integrals exist. Existence and EV/CV welfare bounds under the chapter's primitives remain tied to the unfinished regional theorems. |
| Bibliographic notes and policy discussion, p. 304 | Expository | Historical attributions and judgments about interpersonal welfare aggregation are not asserted as mathematical theorems. |

## Problems

| Source | Status | Lean implementation and exact remaining work |
| --- | --- | --- |
| Problem 12.1, p. 304 | Open | Prove the converse to 12.3: differentiability in one price forces all optimal quantities of that good to equal the derivative, and include existence under Assumption 12.1. |
| Problem 12.2, p. 304 | Partial | Parts (a), (b) and (d) of 12.10 are proved from primitives, including nonempty singleton demand off a countable set, actual selections and their integrability. Part (c), the envelope conclusion at every singleton projected quantity, remains open. |
| Problem 12.3, p. 304 | Open | Formalize consumer endowment income along a sale-price change and firms' input demand; interpret seller/buyer surplus with the corresponding income and profit effects. |
| Problem 12.4, p. 305 | Complete | `multivaluedUtility x = (x₁ - 4 - 3 max(1 - x₀,0)) / max(1,x₀)` on two goods, with income `4`, second-good price `1`, and first-good price `p ∈ [1,2]`. `multivaluedUtility_continuous` and `problem_12_4_preferences` establish the primitive assumptions. `multivalued_demand_iff` characterizes all maximizing bundles, `problem_12_4` proves projected demand is exactly `[1,4/p]`, and `problem_12_4_nontrivial` proves distinct endpoints throughout the whole price interval. The example is a construction in response to the problem; the book supplies no particular formula. |
| Problem 12.5, p. 305 | Complete | `NoIncomeEffectsOn` makes constancy of projected Hicksian demand precise on the traversed price region and the unordered interval between old/new utility. `problem_12_5` proves `ΔCS = EV = CV` for every Marshallian selection on this region, deriving integrability from its identification with Hicksian demand. `problem_12_5_exists` derives selection existence from continuous utility. Both price directions, equal prices and income zero are included; no welfare equality or integrability is a hypothesis. |

## Foundations and follow-up order

The 39 local prerequisite modules reproduce published Kreps Chapters 2–3 and MWG
Chapters 2–3 material at commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
All copied declarations are freshly re-audited in this independent package.
`ClassicalDemand.WelfareBasic` supplies utility/expenditure duality; the receiving
chapter's new wrappers cover zero income explicitly. Copied theorem counts are
reported separately from Chapter 12 results. Their original source status remains
described by their source chapters and is not promoted to Chapter 12 coverage.

The remaining envelope dependency is a one-coordinate theorem under local
compactness, followed by primitive production and expenditure applications. Those
results unlock 12.3, the producer integral/corollary pair 12.4/12.6, 12.10(c) and
Problem 12.1. The reusable `integral_of_support_on_interval` already proves the
analytic integral step from supporting inequalities and value continuity.

The consumer integral theorem 12.10(d), Corollary 12.11, regional Lemma 12.14 and
Problem 12.5 are now independent completed results. The remaining consumer task is
12.15: combine the regional integrand order with the full primitive continuity and
integrability argument for singleton projected Marshallian demand, including the
inferior-good case. Problem 12.3 and the literal production/factor-price examples
remain separate tasks.

The published MWG `WelfareIntegrals` module was inspected but deliberately not copied:
its global normality and strict-quasiconcavity hypotheses do not supply Kreps's
regional, projected-demand result 12.15. No theorem in this checkpoint is labeled
as completing that result.
