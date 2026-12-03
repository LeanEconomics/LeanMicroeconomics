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
empty set has no efficient points. Both `proposition_8_8_finite` and
`proposition_8_8_compact` include `A.Nonempty`.
`empty_pareto_frontier` formally proves the counterexample.

## Single-peaked preferences

Kreps's Definition 8.4 uses the three-point no-valley condition. The reused MWG definition
requires an attained peak. `proposition_8_5` uses the exact Kreps condition and obtains peaks
only on finite restrictions. An infinite ordered domain therefore needs no attained peak.
The printed majority rule counts weak preferences, including each indifferent voter in both
counts. `KrepsMajority` retains this rule. `krepsMajority_iff` proves its equivalence to the
reused strict-vote rule on the antisymmetric profiles required by Proposition 8.5.

## Existence and uniqueness in the first conclusion on p. 191

The printed first conclusion says there is a unique solution for every weighting vector
when all but possibly one utility is strictly concave. Unrestricted sharing may fail to
attain a maximum, as the preceding discussion explains. A zero welfare weight alone
precludes an unrestricted maximum (`problem_8_8a`), even under strictly concave utilities.
`sharing_maximum_unique` proves the appropriate at-most-one conclusion under strict
concavity for all but possibly one household. For nonnegative consumption and nonnegative
resources, `nonnegative_sharing_maximum` independently proves existence under continuity.
The two theorems together give existence and uniqueness in that compact setting.

## Full sequential dictatorship in Problem 8.1(c)

The sequence in part (b) consults every household until strict preference is found, leaving
society indifferent only when everyone is indifferent. `problem_8_1c` uses precisely that
full-sequence convention. A pure dictator who retains her own ties satisfies the printed
axioms but differs from every ordering of the full two-person sequence. The witness has
four alternatives, as required. If the phrase “sequential dictatorship” is broadened to
allow a sequence that omits households, a pure dictator is a one-element sequence; that is
not the full-household procedure specified in part (b).
