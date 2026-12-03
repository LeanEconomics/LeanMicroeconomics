# Supporting mathematics

Chapter 12 has no separate numbered appendix. Its supporting mathematics is tracked
here to separate reusable results from economic conclusions.

| Tool | Status | Implementation and use |
| --- | --- | --- |
| Disjoint intervals in the real line form a countable family | Complete | Mathlib `Pairwise.countable_of_isOpen_disjoint`, applied by `countable_nontrivial_fibers` to open intervals between correspondence selections. |
| Countable sets are Lebesgue null | Complete | Mathlib `Set.Countable.ae_notMem`, used in `integral_selections_eq`. |
| Finite sum and signed interval integration | Complete | Mathlib `intervalIntegral.integral_finsetSum` and `integral_symm`, with interval integrability explicitly required for sums. |
| FTC allowing a countable exceptional set | Complete supporting mathematics and consumer application | `surplus_integral_of_countable_exceptions` applies Mathlib `integral_eq_of_hasDerivAt_off_countable`. `integral_of_support_on_interval` derives antitonicity and integrability from supporting inequalities, then proves the integral identity for a continuous value function. `HicksianIntegrals` derives the consumer hypotheses from primitives. |
| Projected-coordinate envelope theorem | Open | Needed without uniqueness of the entire optimizer for 12.3 and 12.10(c). |
| Integrability of actual supply/Hicksian selections | Consumer side complete; producer wrapper open | `proposition_12_10d` derives Hicksian selection existence and integrability, and `hicksian_integral_on_interval` works with any selection on the given price interval. |
| Regional order transport | Complete | `quantityOrderedOn_image_iff` transports arbitrary pairwise quantity comparisons under a strictly increasing parameter change. `lemma_12_14` applies strict income monotonicity of indirect utility and demand-set duality, including income zero. |

The pinned Mathlib revision searched was
`5ed2965256430c3649e86755f9576b54eca72435`. Existing utility representation,
compact maximization and duality results are retained as attributed local prerequisites;
their own appendix inventories are not new completion claims for this chapter.
