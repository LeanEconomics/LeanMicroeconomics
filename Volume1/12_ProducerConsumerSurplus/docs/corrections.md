# Source conventions and fidelity notes

No correction to a numbered Chapter 12 result is needed for these proofs.
The following source conventions are preserved throughout the implementation.

1. **Weak inequalities.** The scanned p. 302 has weak inequalities in Proposition
   12.15. OCR can lose the equality strokes. Equality is essential for no income
   effects and zero price changes. The implementation retains it.
2. **Projected uniqueness.** Propositions 12.3 and 12.10(c) concern the quantity of
   the varying-price good. They do not assume uniqueness of the complete optimal
   production or consumption vector. Replacing this by a strictly convex technology
   or strictly quasiconcave utility would strengthen the book's hypotheses.
3. **Positive prices and boundary income.** Consumer statements use strictly positive
   full price vectors. Variation identities include nonnegative income, with income
   zero treated explicitly. Utility targets used for expenditure attainment must be
   attainable; the singleton wrapper permits any weakly attainable target.
4. **Countability versus existence.** The real-order argument proves countably many
   fibers containing two distinct quantities. Calling all other fibers singletons
   also requires existence. `proposition_12_10b_singleton` supplies that additional
   step under primitive consumer assumptions. `supply_singleton_off_countable`
   supplies the analogous primitive production result using the attributed Chapter 9 copies.
5. **Integral orientation and exceptional values.** Producer changes integrate from
   old to new price; consumer changes integrate from new to old. Lebesgue interval
   integrals are insensitive to countably many choices. Monotone selections, once
   their existence over the positive-price interval is established, are the natural
   integrable choices. The generic conditional FTC lemma alone makes no economic claim.
   `HicksianIntegrals` now derives its consumer continuity, off-countable derivative
   and integrability hypotheses from supporting inequalities. `ProducerEnvelope`
   derives the analogous producer identities under the exact recession assumption.
6. **Regional income effects.** Definition 12.13 and Proposition 12.15 are regional.
   Globally normal demand and full-bundle uniqueness are stronger than the source.
   The corresponding regional domains are now formalized as income regions
   and their price-dependent images under indirect utility. `proposition_12_15`
   proves both regional orderings, including equal endpoints and income zero.
7. **Factor prices.** The warning on pp. 295–296 distinguishes a fixed-input-price
   supply path from an empirical path with changing factor prices. The source’s
   statement that notional supply gives the right profit answer is read with its
   explicit “all other prices fixed” proviso. `factor_price_warning` proves the fixed
   experiment’s identity and also computes the distinct joint-price profit change;
   an unqualified identification with the latter would be false in this example.

The local utility for Problem 12.4 is an original explicit construction satisfying
the problem's request. It is not presented as a formula printed in the book.

The proof of 12.10(d) uses the countably many discontinuities of an antitone Hicksian
selection. This is a different proof route from first deriving the singleton-price
envelope result 12.10(c). Continuity of expenditure follows from finite concavity on
the open positive-price domain; the two optimizing inequalities give its derivative
at continuity points of the selection. Part (c) is separately proved by the projected
compact-envelope argument in `QuantityContinuity`.

The correspondence definitions of regional normality compare every pair of selections
at distinct parameter values. The code proves that, under the book's projected
singleton assumption, they are exactly the function definitions. The no-income-effect
extension requires equality of entire projected quantity sets over the utility region;
its scalar singleton instance is precisely the condition requested in Problem 12.5.

The schematic supply and area figures do not specify numeric functions. `SupplyGeometry`
and `FactorPriceExample` supply concrete realizations and state this explicitly.
They do not claim a unique reconstruction of the drawings. Consumer endowments in
Problem 12.3 make income price-dependent; ordinary net-sales area and exact compensated
net-sales area are therefore distinguished, just as ordinary consumer surplus and
EV/CV are distinguished for consumer buyers.
