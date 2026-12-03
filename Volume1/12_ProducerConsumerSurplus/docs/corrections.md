# Source conventions and fidelity notes

No correction to a numbered Chapter 12 result is claimed by this checkpoint.
The following details constrain the unfinished results as well as the checked ones.

1. **Weak inequalities.** The scanned p. 302 has weak inequalities in Proposition
   12.15. OCR can lose the equality strokes. Equality is essential for no income
   effects and zero price changes. The implementation target retains it.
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
   step under primitive consumer assumptions. The analogous primitive production
   existence wrapper awaits the Chapter 9 recession-condition development.
5. **Integral orientation and exceptional values.** Producer changes integrate from
   old to new price; consumer changes integrate from new to old. Lebesgue interval
   integrals are insensitive to countably many choices. Monotone selections, once
   their existence over the positive-price interval is established, are the natural
   integrable choices. The conditional FTC lemma does not claim that economic
   continuity, differentiability or integrability have already been established.
6. **Regional income effects.** Definition 12.13 and Proposition 12.15 are regional.
   Globally normal demand and full-bundle uniqueness are stronger than the source.
   The corresponding regional income and utility domains remain to be formalized.
7. **Factor prices.** The warning on pp. 295–296 distinguishes a fixed-input-price
   supply path from an empirical path with changing factor prices. A formal example
   must state which path is held fixed and account for the input-price contribution
   to profit on a joint-price path; it cannot identify two different experiments.

The local utility for Problem 12.4 is an original explicit construction satisfying
the problem's request. It is not presented as a formula printed in the book.
