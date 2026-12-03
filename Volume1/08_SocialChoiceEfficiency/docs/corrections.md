# Chapter 8 corrections and conventions

## Independence in Definition 8.2(b)

The image of printed p. 168 requires only agreement of each individual's ordered weak
comparison `x ≽ y` to conclude agreement of the social weak comparison `x ≽ y`.
`PrintedIIA` preserves that literal statement. Standard pairwise independence requires
agreement in both directions, so an indifference cannot become strict preference while
remaining an unchanged pairwise ranking.

`printedIIA_pairwise` proves the printed stronger condition implies standard pairwise
independence. Accordingly `proposition_8_3` proves Arrow's theorem under the literal printed
condition, and `proposition_8_3_pairwise` proves it under the usual condition.

For Problem 8.1(b), the distinction changes the answer. Sequential dictatorship is rational,
unanimous and pairwise independent, as proved by `problem_8_1b`. The theorem
`sequential_not_printedIIA` exhibits two voters and two alternatives where voter 1 changes
from indifference to strictly favoring alternative 0, while voter 2 strictly favors 1.
Every voter's weak `0 ≽ 1` comparison stays fixed, but society changes from strictly
favoring 1 to strictly favoring 0. Thus sequential dictatorship fails the stronger literal
condition. Both readings are recorded explicitly.

## Nonempty feasible sets in Proposition 8.8

The printed statement says a finite or compact feasible set has a nonempty frontier,
without stating nonemptiness of that set. An efficient point must be feasible, so the
empty set has no efficient points. `proposition_8_8_finite` includes `A.Nonempty`.
The compact version remains open and must also include this condition.

## Single-peaked preferences

Kreps's Definition 8.4 uses the three-point no-valley condition. The reused MWG definition
requires an attained peak. `proposition_8_5` uses the exact Kreps condition and obtains peaks
only on finite restrictions. An infinite ordered domain therefore needs no attained peak.
The printed majority rule counts weak preferences, including each indifferent voter in both
counts. `KrepsMajority` retains this rule. `krepsMajority_iff` proves its equivalence to the
reused strict-vote rule on the antisymmetric profiles required by Proposition 8.5.
