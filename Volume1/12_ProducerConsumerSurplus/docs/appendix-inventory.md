# Supporting mathematics

Chapter 12 has no separate numbered appendix. Its supporting mathematics is tracked
here to separate reusable results from economic conclusions.

| Tool | Status | Implementation and use |
| --- | --- | --- |
| Disjoint intervals in the real line form a countable family | Complete | Mathlib `Pairwise.countable_of_isOpen_disjoint`, applied by `countable_nontrivial_fibers` to open intervals between correspondence selections. |
| Countable sets are Lebesgue null | Complete | Mathlib `Set.Countable.ae_notMem`, used in `integral_selections_eq`. |
| Finite sum and signed interval integration | Complete | Mathlib `intervalIntegral.integral_finsetSum` and `integral_symm`, with interval integrability explicitly required for sums. |
| FTC allowing a countable exceptional set | Supporting lemma complete | `surplus_integral_of_countable_exceptions` applies Mathlib `integral_eq_of_hasDerivAt_off_countable`. Economic hypotheses implying its analytic assumptions remain open. |
| Projected-coordinate envelope theorem | Open | Needed without uniqueness of the entire optimizer for 12.3 and 12.10(c). |
| Integrability of actual supply/Hicksian selections | Open | Derive existence over the interval from primitives, choose monotone/antitone selections, and use bounded-interval integrability. |
| Regional order transport through utility/expenditure inverses | Open | Needed for the precise corresponding regions in 12.14 and the comparisons in 12.15. |

The pinned Mathlib revision searched was
`5ed2965256430c3649e86755f9576b54eca72435`. Existing utility representation,
compact maximization and duality results are retained as attributed local prerequisites;
their own appendix inventories are not new completion claims for this chapter.
