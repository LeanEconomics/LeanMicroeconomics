# Corrections and departures: The rent extraction-efficiency trade-off (Chapter 2)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **(2.66), p. 67.** The exponent has the wrong sign. With constant absolute risk aversion `r` the
   condition is `S'(q) = θH + ν/(1 - ν) Δθ (1 - 1/(ν + (1 - ν) exp(+r Δθ q)))` (`equation_2_66`).
   The printed formula, with `exp(-r Δθ q)`, puts `S'(q)` below `θH` and is false for every `r > 0`
   (`equation_2_66_printed_false`). (2.67) and (2.68) are correct.
2. **(2.158), p. 90.** The printed condition `S'(q̄) = θH + λ/(μ (1 - ν)) Δθ` has an extra factor
   `1/μ`. Differentiating (2.152) gives `S'(q̄) = θH + λ/(1 - ν) Δθ`, and with (2.156) this is
   (2.65) (`equation_2_158`). The two agree only when `μ = 1`; they differ for `u(x) = 2 (1 -
   exp(-x))` (`equation_2_158_printed_false`).
3. **Section 2.14, pp. 73-74, Figures 2.8 and 2.9.** The claim that random mechanisms give the
   principal strictly more when `Φ` is not convex is false in the model of the section. A random
   mechanism earns at most the expectation of the reduced objective (2.80), hence at most its
   maximum, which a deterministic menu attains. No assumption on the curvature of `S`, `C` or `Φ` is
   needed (`claim_2_random_le`, `claim_2_random_optimal`), so the condition `C_qqθ > 0` of p. 72 is
   not needed for this conclusion either. The point D of Figure 2.9 is not better than A and B: a
   counterexample with two maximisers is `claim_2_expost_randomization_printed_false`. Randomising
   does help when the neglected constraint (2.77) binds, for instance when the surplus depends on
   the type (`claim_2_random_commonValues`).
4. **p. 74.** The objective (2.82) is called strictly convex in `(U, q̄)`; it is concave (linear in
   `U`).
5. **p. 72, the averaging argument.** Replacing a random mechanism by its expected outputs and rents
   preserves (2.76), (2.78) and (2.79) but not necessarily the constraint (2.77), which is neglected
   there (`claim_2_jensen`). The conclusion of p. 72 is proved by a different argument
   (`claim_2_random_support`, `claim_2_convexRent_deterministic`).
6. **Remark on shut-down, p. 54, and (2.31).** The Inada condition is used only to make the solution
   of (2.28) positive (`claim_2_inada`). Whenever `q̄SB > 0`, (2.31) fails, with or without the
   Inada condition (`claim_2_31_never`): without a fixed cost or a positive reservation utility,
   shut-down is optimal exactly when `q̄SB = 0` (`claim_2_shutdown`).
7. **Appendix 2.1, p. 88, the cut-off type.** The interior condition `S(qSB(θ*)) = (θ* +
   F(θ*)/f(θ*)) qSB(θ*)` holds only at types with `qSB(θ*) = 0` (`virtual_surplus_zero_iff`): the
   virtual surplus is strictly positive wherever `qSB > 0`. The optimal cut-offs are those above
   which `qSB = 0`, and `θ* = θ̄` is always optimal (`claim_2_cutoff`). The Inada condition makes it
   the only one, and a weaker condition suffices (`claim_2_cutoff_inada`).
8. **Figure 2.7 and p. 63.** The pooling point E is said to be to the left or to the right of D.
   When pooling is optimal, E is strictly to the right of D; it is to the left only when the
   separating menu is optimal (`claim_2_pool_position`).
9. **Section 2.11.2, p. 61.** Non-responsiveness of the first best (`S_qθ > 1`) does not by itself
   make pooling optimal. The separating menu is optimal when `ν/(1 - ν) Δθ ≥ Sq(q*, θH) - θH`, that
   is for `ν` large (`claim_2_small_ν`, `claim_2_nonresponsive_optimal`). The sentence on p. 63 that
   the use of information is impossible applies to the pooling case only.
10. **p. 77, shut-down after a good signal.** "If `μ2` is large enough, the principal shuts down the
   inefficient firm after `σ1`" requires that `S'` be bounded near zero (`claim_2_signal_shutdown`);
   under the Inada condition it never happens (`claim_2_signal_no_shutdown`).
11. **p. 78, the ex ante rent.** The rent `U(ν)` is said to decrease in `ν` when `Δθ` is rather
   large. For `S(q) = 2√q` and `ν ≤ 1/3` it increases for every `Δθ > 0`
   (`claim_2_rent_large_printed_false`); for `ν = 1/2` it decreases iff `Δθ > θL/2`. The claim for
   small `Δθ` is correct (`claim_2_rent_small`).
12. **(2.102), (2.107), (2.112), pp. 79-82.** These conditions have a solution only if `θL > ν/(1 -
   ν) Δθ`. Otherwise the low type is not served, even under the Inada condition
   (`claim_2_sale_shutdown`). The formulas are stated for a served low type.
13. **p. 84, overemployment.** The claim that the union expands employment "over the first-best
   level `l̄*`" is false in general. In `laborExample` the first-best employment is `9/4` in the
   good state and the second-best employment is smaller (`claim_2_overemployment_printed_false`): in
   the good state the workers' income exceeds the first-best wage, which lowers the marginal utility
   of income. What holds is that employment is above the level that is efficient at the workers'
   actual marginal utility of income, `θH f'(l̄) < ψ'(l̄)/v'(V̄)`, and that the virtual shock
   exceeds `θH` (`equation_2_122`).
14. **p. 84, implementability.** The book states `V̄ > V` "as long as" `l̄SB > lSB`. The inequality
   `l̄SB > lSB` follows from (2.120) and (2.121) (`claim_2_labor_order`).
15. **(2.133), p. 86.** The integration variable of the first integral is `τ`, not `u`.
16. **Cross-references in Section 2.16.5, p. 82.** The model with a risk-averse principal is in
   Section 2.12.2, not 2.13.2.
17. **Standing assumption added: the first best exists.** The book assumes only `S' > 0`, `S'' < 0`,
   `S(0) = 0`. Then (2.4) may have no solution because `S'` stays above `θL`. `BasicModel` contains
   the assumption `attain`: `S'(b) < θL` for some `b > 0`; it is implied by `S'(q) → 0`. The other
   models have the corresponding assumption. No Inada condition is assumed: corner solutions are
   allowed, and results for positive outputs carry the hypothesis that the output is positive.
18. **Smoothness.** `S'' < 0` is replaced by a strictly decreasing derivative `S'` on `q > 0`, and
   nothing is required of the derivative at `0`, so that `S'(0) = +∞` is allowed. The same holds for
   the cost functions.
19. **Proposition 2.1.** Stated in the printed form for `q̄SB > 0` (`proposition_2_1`) and without
   this hypothesis as an equivalence: a menu is optimal among all incentive feasible menus iff it is
   `sbMenu` (`proposition_2_1_optimal_iff`). If `q̄* = 0` there is no distortion of the inefficient
   type's output.
20. **Proposition 2.3.** No distortion for the efficient type, the downward distortion and the
   slackness of (2.40) do not need `C_qqθ > 0`; this condition gives existence, uniqueness and
   sufficiency of (2.48) (`proposition_2_3_existsUnique`, `proposition_2_3_foc`). The solution of
   the relaxed problem satisfies (2.40) even without the Spence-Mirrlees condition
   (`proposition_2_3_optimal_iff`, `argMax_implementable`), because the surplus does not depend on
   the type. The model needs only that costs increase with the type.
21. **Proposition 2.4.** The only added hypothesis is `q̄* > 0`. Shut-down never occurs, and no
   Inada condition is needed: the optimal output of the inefficient type is strictly positive for
   every risk-averse agent. The Lagrangian argument of Appendix 2.2 is valid (`equation_2_152`);
   existence and uniqueness are proved separately (`proposition_2_4_existsUnique`).
22. **p. 67, infinite risk aversion.** Proved in both readings: the limit of the optimal menus for
   constant absolute risk aversion `r → ∞` is the menu of Proposition 2.1, also when `q̄SB = 0`
   (`claim_2_cara_limit_top`), and an agent who evaluates a menu by his smaller ex post rent accepts
   ex ante exactly the menus that satisfy (2.22) and (2.23) (`claim_2_infinite_riskAversion`).
23. **Section 2.11.3.** Outputs are vectors with nonnegative components, and (2.56)-(2.58) are
   stated for the positive components. The example in which a component is distorted upwards is ours
   (`claim_2_multi_example`).
24. **Appendix 2.1, differentiability.** The book restricts attention to differentiable mechanisms.
   Here incentive compatibility is characterised without any differentiability (`typeIC_iff`), and
   optimality is proved among all incentive compatible mechanisms with nonnegative outputs
   (`claim_2_continuum_optimal_iff`); all integrals exist because the schedules are monotone. The
   optimal output is unique almost everywhere, and at interior continuity points of `qSB`; it can be
   changed at isolated points (`claim_2_continuum_unique`). `U' = -q` holds at the types where `q`
   is continuous (`equation_2_135`).
25. **Appendix 2.1, p. 87.** The monotone hazard rate property excludes bunching only where `qSB >
   0`; the types that are shut down all have the output `0` (`claim_2_no_bunching`). It is used in
   the form that `F/f` is nondecreasing. The density need not be continuous.
26. **Appendix 2.1, p. 85.** That `t` has "the same points of non-differentiability" as `q` is
   proved at every type `θ ≠ 0`, which covers positive marginal costs (`claim_2_same_points`).
27. **Appendix 2.1, p. 89.** The marginal transfer `T'(q)` is a derivative within the set of outputs
   that are offered (`claim_2_tariff_deriv`).
28. **Section 2.16.5, second model.** Existence of the first-best and second-best contracts with
   positive employment is proved under the Inada condition for `f` and a bound at large employment,
   `θH v'(0) f'(b) < ψ'(b)` for some `b > 0` (`LaborModel`, `claim_2_labor_firstBest_exists`,
   `claim_2_labor_secondBest_exists`).
