# Chapter 15 qualifications and corrections

## Proposition 15.4 requires a nonzero price qualification

Definition 14.2 allows the zero price vector; the paragraph on p. 332 explicitly says that
nonzero prices are not required. Definition 15.3, p. 362, requires `p ≠ 0`. Therefore the
first implication of Proposition 15.4, p. 363, is false without an extra qualification.

`satiatedEconomy` is a one-consumer, one-good, pure-exchange economy with nonnegative
consumption, zero endowment and constant zero utility. It satisfies Assumption 15.1.
At zero prices the zero allocation is Walrasian, but it is not a quasi-equilibrium under
Definition 15.3. `zeroPrice_counterexample` proves both statements.

`proposition_15_4_forward` supplies the exact missing hypothesis `p ≠ 0`.
`proposition_15_4_forward_of_insatiable` derives it from local insatiability of one consumer
using Chapter 14's result. The positive-wealth converse is proved under the book's continuity
and orthant assumptions, without requiring local insatiability or positive prices.

The separate Problem 15.4 construction shows why the quasi-equilibrium conclusion in
Proposition 15.6 cannot generally be strengthened. Its preferences are continuous, convex
and locally insatiable, but the efficient boundary allocation gives the first consumer zero
wealth at supporting prices `(1,0)`. An explicit affordable strict improvement exists at
every real price vector, so changing individual endowments cannot restore full equilibrium.
This verifies the book's qualification; it is not an additional source correction.

## The two core conventions must remain distinct

Kreps Definition 15.7 uses weak improvement for everyone and strict improvement for someone.
Many MWG Chapter 18 results use strict improvement for every member. This development uses
Kreps's weak-blocking core explicitly. In particular Proposition 15.10 needs only strict
convexity; it does not inherit stronger monotonicity assumptions from an MWG theorem.

## Aggregate versus individual endowment in Debreu–Scarf

Kreps Proposition 15.11 assumes a strictly positive **social endowment**.
The existing MWG Chapter 18 theorem in this repository has an individual-positive-endowment
hypothesis. Substituting that theorem without deriving the weaker Kreps version would not
complete this chapter. The present `proposition_15_11` proves Kreps's exact version instead:
positive aggregate wealth supplies one consumer who rules out zero prices, and strictly
positive prices then support every consumer, including those with zero endowment or wealth.
Proposition 15.12 is proved separately without convexity or positive endowment. The source
statements were visually checked on pp. 373 and 377; neither requires a source correction.
