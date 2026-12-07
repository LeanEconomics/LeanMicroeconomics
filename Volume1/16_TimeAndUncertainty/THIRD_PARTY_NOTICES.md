# Third-party notices

Original code and documentation are released under Apache 2.0; see `LICENSE`.
Lean, Mathlib and their dependencies retain their upstream licenses.

The verifier and its tests are unchanged copies from the existing Chapter 10 package,
with the baseline originating in LeanEconomics/DynamicProgramming, commit
`d39805f553dfb9619271b32bbf858d3162ca7e4e`,
`RecursiveMethods/DeterministicDP/scripts/`, under Apache 2.0. Project configuration follows
that repository's independent-chapter convention and the current repository's pinned tools.

David M. Kreps, *Microeconomic Foundations I: Choice and Competitive Markets*,
Princeton University Press, ISBN 978-0-691-15583-8, is cited by printed page and result.
The source PDF, extracted text and rendered page images are local ignored materials.
No book text or figures are distributed in this package.

Original formalization is developed with OpenAI Codex under the user's direction.
Neither the textbook author nor reference repository maintainers are represented as reviewers.
This checkpoint contains original Lean proofs using Mathlib's separation, finite-dimensional
linear algebra, duality and topology. The financial results are original. The production-economy prerequisites below are
attributed local copies; their interfaces are checked by the coordinator.

`TimeAndUncertainty/GeneralEquilibrium/Basic.lean` and `PriceProperties.lean` are
whole-file copies of the corresponding Chapter 14 modules at repository commit
`e95204fd561029e4aaabf3cdb3360ef1af226b77`, with only namespace/import adaptation
and attribution comments. They retain the unrestricted-price production economy,
endogenous wealth, ownership and price-property statements.

`TimeAndUncertainty/ProductionWelfare.lean` contains selected definitions and proofs
from `Volume1/15_EfficiencyAndCore/EfficiencyAndCore/Welfare.lean` at that revision,
from `ParetoDominates` through `proposition_15_2`, without the unrelated standing
predicate or demand-metric bridges. The proofs are unchanged under the receiving
namespace and use the exact Chapter 14 economy copy. `StampedProduction` supplies
the separate contingency-coordinate and primitive-assumption wrappers.

`TimeAndUncertainty/GeneralEquilibrium/LogExchangeDemand.lean` is a whole-file
copy of Chapter 14's `GeneralEquilibrium/LogExchangeDemand.lean` at commit
`da61bce18850eb36f97079feef283b1570dfd0da`, with namespace/import adaptation and
attribution only. Its positive-domain log demands and global uniqueness proofs
supply the seven-contingency exercise; the original Chapter 15 attribution is retained.
