# Source conventions and corrections

No correction is needed for the implemented Proposition 7.1 or Problem 7.3.

The utilities used for the literal alternative-menu examples provide cardinal
normalizations of the printed ordinal rankings. The standard strategic example uses
the exact printed numbers, fish 2, chicken 1 and steak 0.

Problem 7.3 includes the book's extra singleton antisymmetry assumption. Its proof
therefore establishes the statement of that problem. The general representation without
singleton antisymmetry cited to Gul and Pesendorfer requires separate work.

Problem 7.1 permits nonnegative consumption but writes logarithms. We use the conventional
extension of logarithmic utility to negative infinity whenever a consumption coordinate is
zero. This preserves the feasible boundary and avoids giving zero consumption Lean's
totalized real value `Real.log 0 = 0`. On every positive feasible plan the utility is
exactly the displayed real logarithmic expression. The acquired-taste and sophisticated
solutions are exact constructed roots with proven global optimality; no numerical
first-order estimate is substituted for an existence or optimization argument.

Problem 7.4 asks for an aggregator strictly increasing on the range of the statewise
maximum map. `StrictMonoOn` records precisely this qualification. The additional additive
representation is now proved separately in `AdditiveFlexibility`, including both
directions. Its utility normalization is an increasing transform of the original ordinal
rank, not a claim that every preselected numerical menu utility itself is additive.

Appendix 6's unrestricted signed Bellman/strategy theory is not identified with the
nonnegative discrete interface. The source inventory records each restriction and the
remaining state-reduction, stationary and application development. Signed convergence is developed separately
using `EReal`, so nonintegrable values are retained as positive or negative infinity.
`extendedExpectation` is used under `QuasiIntegrable`; the decomposition and convergence
theorems require one expected positive/negative component to be finite and do not assign
economic meaning to an indeterminate infinity-minus-infinity case.

The source writes its cumulative negative part as a nonpositive quantity. `negativeReward`
records its nonnegative magnitude. Thus the source's uniform lower bound on that negative
part is exactly the uniform upper bound used for the magnitude here. Discounting is
absorbed into period rewards; the shift-and-scale theorem allows every starting date's
relative discount normalization. No bounded-state or bounded-period-reward assumption is added.

The separate bounded-discounted results do impose the bound stated in A6.8(c) and
A6.12(b), with `0 ≤ δ < 1`. They use real sums because absolute summability is proved,
then explicitly identify those sums and their Bochner expectations with the general signed
extended definitions. The optimal-value tail estimate `M δ^N / (1 - δ)` is sharper than
the sufficient constant stated in the book; the history-envelope estimate has the printed
factor of two. No optimal strategy or finite strategy/state space is assumed.

The general reward/menu argument in §7.3 uses rational preference over joint outcome/reward
pairs. Strictly more reward is required to improve a fixed outcome, exactly as stated in the
source. Preferences may otherwise interact arbitrarily across the two coordinates. Restriction
is ruled out even for a weak menu inclusion, which includes the source's strict-inclusion case.

Appendix 6, pp. 492–494, explicitly limits its fully rigorous discussion to countable
complete-history spaces and sets aside general measurable selection. `ConditionalPaths`
uses the pinned Mathlib Ionescu–Tulcea construction on arbitrary measurable coordinate
spaces, but starts with measurable probability kernels. It does not infer a measurable
selector merely from pointwise existence. The signed composition and verification
theorems permit either one-sided uniform bound. `FullProbabilityRestriction` now supplies
the adapter when this bound holds only on a common measurable probability-one subset.

`SignedPathProblem` uses a date-indexed family of partial-history types. The disjoint
union of dated observations supplies the history-envelope interface, and `trajectoryProblem`
constructs the probability support and composition laws from Ionescu–Tulcea transitions.
Countable coordinate spaces ensure countable finite prefixes; their infinite product
can be uncountable. This closes the varying-history adapter obligation. The source's
finite-action existence assertion is proved for finite nonempty feasible-law sets;
`ControlledStrategies` constructs the pasting operation used by signed Bellman.
The model's primitive actions are feasible next-observation probability laws. Observed
coordinates may encode chosen actions as well as signals. `ActionStrategies` supplies
the separate action-labelled adapter and proves pure-action implementation of every
feasible-law plan. Uncountable measurable selection is not claimed.

## Zero discount and continuation optimality

Printed p. 501 explicitly permits a nonnegative discount factor, including zero. On p. 503
the source writes original utility as past rewards plus `δ^t` times current-unit
continuation utility, then identifies the original and continuation optimality conditions.
For `δ = 0` and `t > 0`, that identification fails: the multiplier is zero.

`ZeroDiscount` gives a bounded two-reward counterexample. Both complete histories have
first reward zero; their second rewards are zero and one. Their original zero-discount
utilities tie at zero, while their date-one continuation utilities are strictly ordered.
Thus maximizing the original criterion does not imply maximizing the continuation
criterion. `positive_discount_continuation_order` proves the correct comparison for
strictly positive discount. The geometric bounds and convergence theorems still include
`δ = 0`; only the purported equivalence after cancellation needs this qualification.
The printed pages were visually checked, not inferred from OCR.

The literal Appendix 6 Example 1 uses the same negative-infinite logarithmic boundary
as Problem 7.1. Its backward value functions include zero wealth, where every feasible
remaining plan has negative-infinite utility. No first-order calculation is substituted
for global optimality: the proof uses the global logarithmic supporting inequality,
then establishes both the Bellman maximum and its attainment at every finite stage.

## Additive subjective-state construction

The final paragraph of Problem 7.4 asks for an additive representation of preferences.
The proof extends finite ordinal ranks by a strictly inferior empty set. A menu's closure
contains all outcomes that add no value; irrelevance proves that closure preserves rank.
Residual masses are defined backwards through strict closed supersets. The rank transform
`ε^rank`, with `ε = 1 / (number of finite subsets + 1)`, decays rapidly enough that all
these masses are nonnegative. Their conservation identity gives the additive maximum
representation of `ε^rank(empty) - ε^rank(menu)`. The state space is finite subsets,
with zero masses allowed. No ties are broken, and the argument includes empty outcome
spaces without assuming an outcome exists.

## The envelope-integral step in A6.10

Definition A6.9 (p. 517) bounds the limiting utility on a strategy-specific
probability-one set. Footnote 11 retains either a global upper or a global lower
bound, without requiring the direction to match the transience condition. The
proof on p. 518 passes from monotone history envelopes to their expected limit.
The almost-sure bound on the limit alone does not justify this step.

`TransienceGap` gives a countable history model. Utility is globally nonnegative
and zero on a probability-one set; its upper history envelopes converge to zero
on that set. Nevertheless each envelope has expectation positive infinity.
`envelopeGap_no_expectation_convergence` disproves the asserted analytic step.
This is not a full decision-problem counterexample to Proposition A6.10, and the
source inventory keeps that distinction explicit. `PolicyImprovement` proves the
four claims with global bounds in the matching direction, stated in each theorem.
The printed definition, proposition and footnote were checked on rendered p. 517.

## Problem 8(a), p. 530: initial button label

The rendered source says the initial state is as if button A had been pushed.
The buttons are X and Y; A and B label signals. The same sentence explicitly
sets the probability of signal A to 0.75, so `ButtonMachine.high` uses the X
predictive state initially. No probability or payoff is changed.
