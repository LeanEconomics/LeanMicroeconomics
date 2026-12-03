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
maximum map. `StrictMonoOn` records precisely this qualification. The separate additive
representation remark is still pending and is not included in the completed claim.

Appendix 6's unrestricted signed Bellman/strategy theory is not identified with the
nonnegative discrete interface. The source inventory records each restriction and the
remaining strategy-pasting and history-interface integration. Signed convergence is developed separately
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
theorems assume a uniform bound on the represented history domain; restriction to a
common full-probability subset, when used in the source, must be supplied by an adapter.

`SignedPathProblem` uses a date-indexed family of partial-history types. The disjoint
union of dated observations supplies the history-envelope interface, and `trajectoryProblem`
constructs the probability support and composition laws from Ionescu–Tulcea transitions.
Countable coordinate spaces ensure countable finite prefixes; their infinite product
can be uncountable. This closes the varying-history adapter obligation. The source's
finite-action existence assertion and general strategy-pasting argument remain pending.
