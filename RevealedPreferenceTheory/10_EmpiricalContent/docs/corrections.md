# Corrections and departures: Empirical content and polynomial certificates (Chapter 13, Section 12.1)

Page and item numbers refer to Christopher P. Chambers and Federico Echenique, *Revealed Preference Theory* (Cambridge
University Press, 2016).

1. **Section 12.1.1, Cournot test (pp. 177-178).** Printed: the data are Cournot rationalizable,
   with one inverse demand function, iff there are numbers `δᵢᵏ` with (12.3) and `δᵢᵏ < δⱼᵏ`
   whenever `qᵢᵏ < qᵢˡ`. One demand function cannot give two prices for one total quantity, so the
   test is not sufficient (`claim_12_1_cournot_printed_false`). The monotonicity condition has a
   wrong index and is not necessary (`claim_12_1_cournot_index_printed_false`); it must compare
   `δᵢᵏ` with `δᵢˡ`. Whether this comparison is weak or strict does not matter for the existence of
   the numbers (`claim_12_1_cournot_strict_iff_weak`), although the marginal costs of a given
   linear cost function are only weakly increasing. Corrected, with demand that varies across
   observations: `claim_12_1_cournot` (nonnegative prices, nondecreasing costs, `δᵢᵏ ≥ 0`) and
   `claim_12_1_cournot_real_prices` (no sign conditions). With nonnegative prices and costs that
   may decrease, the test without `δᵢᵏ ≥ 0` is not sufficient (`claim_12_1_cournot_sign_needed`).
2. **Section 12.1.1, Cournot test, hypotheses.** Observed quantities are positive, since (12.3)
   divides by them (the book allows zero), and inverse demand has a negative derivative, which the
   book uses in (12.3) but which does not follow from "smooth and decreasing".
3. **Display (12.1) (p. 177).** The first-order condition as an equality needs a bundle with
   positive coordinates (`claim_12_1_first_order_condition`); it can fail at a corner
   (`claim_12_1_first_order_corner`).
4. **Theorem 12.1 (p. 181).** Printed: `f + g + h = 0`. The condition must be `f + g + h² = 0`
   (`theorem_12_1_printed_false`). For the corrected condition the sufficiency of a certificate is
   `theorem_12_1_sufficiency`; the necessity is proved for homogeneous strict linear systems only
   (`theorem_12_1_linear`).
5. **Display (13.1) (pp. 187, 192).** Only the closing comparison of a cycle is allowed to be
   strict. If strict comparisons need not be recorded as weak ones, as for the data sets of
   Chapter 13, this is not the empirical content of completeness and transitivity: `D₂` satisfies
   (13.1) and falsifies the theory (`claim_13_0_display_13_1_printed_false`). Every link must be
   allowed to be weak or strict (`claim_13_1_garp`). When strict comparisons are also weak ones,
   (13.1) is right (`claim_13_1_garp_order_pair`).
6. **Theorem 13.1 (p. 191).** The book gives no proof; `theorem_13_1` proves it. The conjunction in
   an UNCAF axiom is nonempty, as in the book.
7. **Theorem 13.3 (p. 193).** Printed: the relative empirical content of `T_sq` is `T_csq`. This is
   false (`theorem_13_3_printed_false`); it is `T_sq` (`theorem_13_3`).
8. **Theorem 13.3, proof (pp. 193-194).** The reference set `Q(d)` must also contain `d`
   (`claim_13_2_printed_reference_set`). The condition `xᵢ₊₁ ≠ yᵢ` in the definition of a cycle is
   not needed (`claim_13_2_cycle_condition`), and the displayed axioms do not contain it.
9. **Theorem 13.5 (p. 195).** The printed definition of a rich theory allows the new alternative to
   belong to no budget. With it both parts of the theorem are false
   (`theorem_13_5_printed_false`). The proof uses that the new alternative can be added to any one
   budget and to no other (`Rich`); then the theorem holds (`theorem_13_5`,
   `theorem_13_5_greatest`).
10. **Proposition 13.7 (p. 196).** The right-hand side is printed as `ec(T_R)` and must be `T_R`
   (`proposition_13_7`). As printed the statement is true only because the empirical content
   contains structures that are not choice functions (`proposition_13_7_as_printed`).
11. **Representation of structures.** Domains are types, so "the domain of the data is a subset of
   the domain of the structure" becomes an injective map
   (`claim_13_1_rationalizes_iff_subset`). The union of the alternatives and the budgets in the
   structure of a choice function is a disjoint union, the symbols relate an alternative to a
   budget (or two budgets), and the set of alternatives is nonempty because domains are.
12. **Status quo structures (p. 193).** The book takes `Σ`, a set of pairs `(E, b)`, as part of the
   domain but uses `E` as an object; here the objects are the alternatives and the sets `E`, and
   `c(a, b, E)`, `c̃(a, b, E)` hold only if `(E, b) ∈ Σ`.
