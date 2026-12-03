# Chapter 12 source map

Source: David M. Kreps, *Microeconomic Foundations I*, Chapter 12, “Producer and
Consumer Surplus”, printed pp. 289–305. The chapter text, proofs and five problems
were reviewed; page images were checked for the variation equations on p. 297,
the weak inequalities on p. 302, and the precise requests in Problems 12.4–12.5
on p. 305. Page references below are printed book pages.

All mathematical source obligations in the inventory below are implemented. “Complete”
means the stated source obligation is proved under its economic hypotheses, or under
weaker hypotheses explicitly noted. Definitions and expository discussion are identified
separately. All Chapter 12 declarations are in `Kreps.ProducerConsumerSurplus`; copied
prerequisites use nested namespaces. Completion concerns this finite source inventory;
it does not assert that every possible extension suggested in the prose is proved.

## Numbered assumptions, definitions and results

| Source | Status | Lean implementation and exact scope |
| --- | --- | --- |
| Assumption 12.1, p. 290 | Complete as a hypothesis interface | `ProductionAssumptions` is exactly closedness, nonemptiness and the Chapter 9 recession property. Attributed local Chapter 9 results derive maximizing supply, local compact bounds and continuous profit. Unbounded and nonconvex technologies are allowed. |
| Proposition 12.2, p. 290 | Complete | `proposition_12_2_firm` compares every pair of maximizing netput vectors at strictly ordered own-prices. `proposition_12_2_industry` sums over an arbitrary finite collection of firms, including an empty one. Neither needs convex technology or existence assumed independently of the supplied maximizers. |
| Proposition 12.3, p. 292 | Complete | `proposition_12_3` differentiates one-price profit when only the projected output set is a singleton. `supply_priceLine_upperHemicontinuousAt` derives the compact-envelope prerequisites from Assumption 12.1; uniqueness of the other netput coordinates is not assumed. |
| Corollary 12.4, p. 294 | Complete | `corollary_12_4` derives integrability for every output selection on the traversed positive-price interval and identifies its signed integral with the profit change. `exists_outputSupply_selection` derives actual selection existence. The proof uses convex supporting slopes; arbitrary changes at countably many prices preserve the integral by `integral_congr_off_countable`. |
| Definition 12.5, p. 294 | Complete | `ProducerSurplusChange` integrates supply from old to new price. `producerSurplusChange_reverse` records the signed orientation. |
| Corollary 12.6, p. 295 | Complete | `corollary_12_6` identifies aggregate producer surplus with the sum of profit changes under each firm’s primitive Assumption 12.1. `producerSurplusChange_sum` supplies finite aggregation, including an empty industry. |
| Assumption 12.7, p. 296 | Complete as a hypothesis interface | `ContinuousOn u (nonnegOrthant k)` and `LocallyNonsatiated (nonnegOrthant k) (utilityPref u)` are the explicit hypotheses of the variation theorems. `problem_12_4_preferences` provides a concrete rational, continuous, locally insatiable example. |
| Definition 12.8, pp. 296–297 | Complete | `EquivalentVariation`, `CompensatingVariation`, both `*_indifference` theorems, and both `*_unique` theorems establish the two income-compensation equations and uniqueness on feasible compensated incomes. `variations_zero` covers income zero. |
| Proposition 12.9, pp. 297–298 | Complete | `proposition_12_9` proves both expenditure differences under continuous, locally insatiable utility, positive price vectors and nonnegative income. It permits arbitrary changes of the full price vector, hence includes the book's single-price changes. |
| Proposition 12.10(a), p. 298 | Complete | `proposition_12_10a` proves own-price ordering for every pair of Hicksian selections without convexity or uniqueness. |
| Proposition 12.10(b), p. 298 | Complete | `proposition_12_10b` proves countably many nontrivial projected fibers. `proposition_12_10b_singleton` adds actual singleton values outside that set at positive prices, deriving expenditure-minimizer existence from continuous utility and an attainable target. Local insatiability is unnecessary for this part. |
| Proposition 12.10(c), p. 298 | Complete | `proposition_12_10c` differentiates one-price expenditure at every singleton projected Hicksian quantity. Continuity and an attainable target give local compact bounds and upper hemicontinuity. An actual singleton itself witnesses attainability. Full-bundle uniqueness and local insatiability are unnecessary. |
| Proposition 12.10(d), p. 298 | Complete | `proposition_12_10d` constructs actual Hicksian selections from continuous utility and an attainable target. `proposition_12_10d_selection` and `hicksian_integral_on_interval` derive integrability and the expenditure integral identity for every selection. Antitone slopes, countably many discontinuities and supporting inequalities yield the analytic identity independently of part (c). |
| Corollary 12.11; (12.1a,b), pp. 298–299 | Complete | `corollary_12_11` identifies EV with the new-utility Hicksian integral and CV with the old-utility integral, both from new to old price. `proposition_12_10d` supplies selections for attainable endpoint utility; `proposition_3_D_1` supplies attainment of indirect utility. Nonnegative income and either price-change direction are included. |
| Assumption 12.12, p. 301 | Complete as a hypothesis interface | `SingleQuantityOn` requires singleton projected quantities over an explicit price/parameter region. `singleQuantityOn_corresponding_iff` transfers this property between matching income and utility regions without requiring uniqueness of the whole bundle. |
| Definition 12.13, pp. 301–302 | Complete | `NormalGoodOn`, `InferiorGoodOn`, `HicksNormalGoodOn` and `HicksInferiorGoodOn` compare every pair of projected quantities at strictly ordered parameters. Under singleton quantities, `quantityOrderedOn_singleton_iff_monotoneOn` and `quantityOrderedOn_singleton_iff_antitoneOn` prove exact equivalence with the book's function definitions. The explicit correspondence extension is also supported. |
| Lemma 12.14, p. 302 | Complete | `lemma_12_14` proves both normality and inferiority equivalences under continuous locally insatiable utility, positive prices and income regions contained in `[0,∞)`. `CorrespondingUtilities` is the image of the income region under indirect utility, separately at each price. Strict income monotonicity and full demand-set duality give both directions, including income zero; neither inverse-expenditure strictness below zero-bundle utility nor global normality is assumed. |
| Proposition 12.15, p. 302 | Complete | `proposition_12_15` proves `EV ≥ ΔCS ≥ CV` for regional Hicks-normal demand and the reversed inequalities for regional Hicks-inferior demand. Lemma 12.14 transfers the hypotheses from matching Marshallian regions. Only projected quantities are singleton; primitive continuity yields Marshallian integrability. Both price-change directions, equal endpoints and income zero are included. No global normality, strict quasiconcavity or assumed integral identity is used. |

## Text, examples and figures

| Source | Status | Lean implementation and exact scope |
| --- | --- | --- |
| Figure 12.1, p. 289 | Complete as schematic area realizations | `figure_12_1_level_areas` evaluates the two illustrated kinds of level area for supply `s(p)=p` and demand `d(p)=4-p` at price two. `figure_12_1_signed_areas` evaluates their signed changes. These chosen numerical curves illustrate the schematic figure; the book supplies no formulas. Exact economic change interpretations are supplied separately by Corollaries 12.4/12.11 and Proposition 12.15, without assigning a dollar value to an unnormalized utility level. |
| Figure 12.2 and discussion, pp. 291–292 | Complete as schematic technology realizations | `SupplyGeometry` constructs closed technologies satisfying the recession property: quadratic cost gives smooth supply, linear cost on a compact output interval gives a flat face, `max(q,2q-1)` gives a kink with a price interval of constant output, and disconnected feasible outputs `{0,2}` give a nonconvex gap. Every stated output set is proved by profit maximization. `figure_12_2_crossing_impossible` excludes panel (c); `intermediate_supply_eq` proves the shared-endpoint restriction. The numerical formulas are constructions illustrating the figure, not book-specified formulas. |
| Countable exceptional supply prices, p. 293 | Complete | `supply_countable_exceptions` proves countably many nontrivial projected fibers using disjoint open intervals and second countability of the real line. `supply_singleton_off_countable` adds actual singleton supply at every other positive price, deriving nonemptiness from Assumption 12.1. |
| Arbitrary values at exceptional prices, pp. 294–295, 298 | Complete for the integral comparison | `integral_congr_off_countable` permits arbitrary changes, even outside the demand/supply correspondence, at a countable exceptional set. `integral_selections_eq` and the supply/Hicksian specializations compare selections. Countable changes are Lebesgue null. |
| Empirical versus notional supply warning, pp. 295–296 | Complete as an explicit factor-market example | `FactorTechnology` requires `q` units of a variable-price input and `q²/2` numeraire units. Optimized conditional output is `p-r`; fixing `r=1` gives notional supply, whereas upstream clearing `r=q` gives empirical supply `p/2`. `factor_price_warning` proves, over output prices two to four, notional area and fixed-input-price profit change are both `4`, empirical area is `3`, and the actual joint-price profit change is `3/2`. These are three distinct price experiments. The example makes the source’s fixed-other-prices proviso explicit. |
| EV/CV signs, p. 297 | Complete | `variations_nonneg_of_price_fall` and `variations_nonpos_of_price_rise` prove the weak sign statements; several prices may move together. |
| Marshallian versus Hicksian integrands, pp. 299–301 | Complete | `marshallianGood_eq_hicksianQuantity` identifies the full projected sets at matched income and utility, including income zero. `indirectUtility_between_endpoint_utilities` proves intermediate utility bounds. `figure_12_3_integrand_order` gives the displayed price-rise ordering, and `integral_target_comparison` with its inferior counterpart handles both orientations for Proposition 12.15. |
| Equation (12.2), p. 300 | Complete as a definition | `ConsumerSurplusChange` integrates fixed-income demand from new to old price. `consumerSurplusChange_reverse` proves the sign reversal. |
| Multivalued Marshallian demand on a price interval, p. 300 | Complete | `problem_12_4` and `problem_12_4_nontrivial` give a first-good demand interval of positive length for every price in `[1,2]`, with fixed income and second-good price. |
| No income effects means both normal and inferior, pp. 301–302 | Complete in the singleton function convention | `normal_and_inferior_iff_constant` proves that monotonicity and antitonicity on a region are equivalent to constant demand. The singleton bridges in `RegionalNormality` connect these function notions to the four economic definitions. |
| Global inferiority forces zero consumption, p. 301 | Complete | `marshallianGood_zero` and `hicksianQuantity_zero` prove zero quantities at zero income and zero-bundle utility. `globally_inferior_zero` combines nonnegativity with inferiority on all nonnegative incomes to force every demanded quantity to zero. This also holds for the stated correspondence extension, without differentiability or bundle uniqueness. |
| Figure 12.3, p. 303 | Complete | `figure_12_3_integrand_order` proves that, for a price rise and regional normality, new-utility Hicksian demand is at most Marshallian demand, which is at most old-utility Hicksian demand. Equalities are allowed. The signed integration reversals for both price directions are proved in `integral_target_comparison` and used by Proposition 12.15. |
| Slutsky slope comparison, pp. 302–303 | Complete | `projected_slutsky` derives the scalar Slutsky equation by expenditure/demand duality and the projected envelope theorem. It assumes differentiability of a local Marshallian quantity selection and local uniqueness only of the relevant Hicksian quantity, at positive income and prices. `normal_good_slope_comparison` derives the Marshallian slope ≤ Hicksian slope ≤ zero from local income monotonicity. There is no full-bundle uniqueness or convexity hypothesis. |
| Aggregate consumer surplus, p. 304 | Complete for the source’s finite market | `consumerSurplusChange_sum` identifies the market-demand integral with the sum of individual integrals. `marshallian_quantity_continuousOn` derives the required integrability under the primitive consumer assumptions and projected uniqueness. Proposition 12.15 gives each individual’s EV/CV bounds. Interpersonal welfare judgments are not mathematical conclusions of the aggregation identity. |
| Bibliographic notes and policy discussion, p. 304 | Expository | Historical attributions and judgments about interpersonal welfare aggregation are not asserted as mathematical theorems. |

## Problems

| Source | Status | Lean implementation and exact scope |
| --- | --- | --- |
| Problem 12.1, p. 304 | Complete | `outputSupply_eq_derivative` forces every optimal quantity to equal the own-price derivative of profit, using the supporting inequality and a differentiable local minimum. `problem_12_1` adds nonemptiness from Assumption 12.1 and proves the full projected supply set is exactly that singleton. |
| Problem 12.2, p. 304 | Complete | All four parts of Proposition 12.10 are proved from primitives: ordering, countable exceptions with attainment, the projected-singleton envelope, and selection existence/integrability with the expenditure identity. |
| Problem 12.3, p. 304 | Complete | `EndowmentIncome` includes the market value of a nonnegative consumer endowment. The two endowed variation definitions satisfy exact old/new indifference equations. `seller_surplus_net_quantity` integrates net sales, adding endowment revaluation to the signed demand integral. `problem_12_3_consumer` identifies exact EV/CV with compensated net-sales integrals at new/old utility. Uncompensated consumer seller surplus is not asserted to be an exact profit or compensation identity. `problem_12_3_firm` proves that input-buyer surplus is exactly a profit change. Finite market aggregation uses the existing signed-integral sum identities. |
| Problem 12.4, p. 305 | Complete | `multivaluedUtility x = (x₁ - 4 - 3 max(1 - x₀,0)) / max(1,x₀)` on two goods, with income `4`, second-good price `1`, and first-good price `p ∈ [1,2]`. `multivaluedUtility_continuous` and `problem_12_4_preferences` establish the primitive assumptions. `multivalued_demand_iff` characterizes all maximizing bundles, `problem_12_4` proves projected demand is exactly `[1,4/p]`, and `problem_12_4_nontrivial` proves distinct endpoints throughout the whole price interval. The example is a construction in response to the problem; the book supplies no particular formula. |
| Problem 12.5, p. 305 | Complete | `NoIncomeEffectsOn` makes constancy of projected Hicksian demand precise on the traversed price region and the unordered interval between old/new utility. `problem_12_5` proves `ΔCS = EV = CV` for every Marshallian selection on this region, deriving integrability from its identification with Hicksian demand. `problem_12_5_exists` derives selection existence from continuous utility. Both price directions, equal prices and income zero are included; no welfare equality or integrability is a hypothesis. |

## Foundations, reuse and verification

The 39 consumer prerequisite modules reproduce published Kreps Chapters 2–3 and MWG
Chapters 2–3 material at commit `1d3b13bce9f3aa3e46f1499167cfcfe5708b1d83`.
Eight production prerequisite modules reproduce Chapter 9 at published commit
`1ebcd70`. All 47 copies preserve statements and proofs after the documented import,
namespace and layout changes, and are freshly re-audited in this independent package.
The copy mappings have been checked by the root normalization checker. The compact
continuity and scalar Slutsky arguments adapt, rather than copy, Chapter 10
`DemandContinuity` and Chapter 11 `LocalDemand` at `1ebcd70`; the module documentation
and third-party notices attribute those arguments.

The local dependency chain is explicit: primitive consumer/producer problems imply
attainment and local bounds; projected continuity gives the envelope derivatives;
support inequalities give integrability and expenditure/profit differences; duality
and regional monotonicity give EV/CV bounds. The projected envelope is not replaced
by a full-bundle uniqueness specialization. The reusable `integral_of_support_on_interval`
proves the analytic integral step from supporting inequalities and value continuity.
Copied theorem counts are reported separately from Chapter 12 results. Their original
source status remains described by their source chapters and is not promoted to
Chapter 12 coverage.

The published MWG `WelfareIntegrals` module was inspected but not copied: its global
normality and strict-quasiconcavity hypotheses do not supply Kreps’s regional,
projected-demand result. The direct Chapter 12 proof preserves that distinction.
The source’s optional suggestion of developing new definitions for multivalued
normal/inferior demand is not a numbered problem or a claimed theorem; the explicit
correspondence extension in `RegionalNormality` supports the statements proved here.

The unchanged verifier and its 14 regression tests check this package. The verification
record states the observed build, fresh-source and axiom-audit results for the frozen
source hashes. No tests or audit outcomes are inferred solely from this source inventory.
