# Corrections and departures: Incentive and participation constraints with adverse selection (Chapter 3)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **p. 95.** Among the global incentive constraints the book lists the downward constraint (3.4);
   the global downward constraint is (3.6), and (3.4) is local, as stated one line earlier.
2. **(P'), p. 96.** In the term `ν̂ (S(q̂) - θ̂ q̄ - Δθ q̄)` the first `q̄` should be `q̂`
   (`ThreeTypeModel.claim_3_reduced_eq`).
3. **Proposition 3.1, pp. 96-97.** The thresholds are correct. The case `ν̂ = ν̄ ν`, which is left
   out, belongs to the bunching regime: the virtual costs in (3.14), (3.15) and (3.16) coincide
   (`ThreeTypeModel.proposition_3_1_boundary`). The strict inequalities need positive outputs, which
   the book assumes tacitly; the optimum itself is characterised with outputs that may be zero
   (`ThreeTypeModel.proposition_3_1_optimal_iff`). Condition (3.17) is sufficient for separation,
   not necessary (`ThreeTypeModel.definition_3_1`).
4. **Section 3.2.3, pp. 98-100.** The step from (3.18) to single crossing of indifference curves
   uses the additional assumption that any change of output can be compensated by a transfer (field
   `AgentUtility.reach` of `AgentUtility`). The utility `t - θ q` satisfies it.
5. **(3.28), p. 102.** The right-hand side should be `θ̄ + (ν + ν̂)/(2 ν̄) Δθ`, not `θ̄ + (ν +
   ν̂)/ν̄ Δθ`: the least efficient type produces two goods with cost `θ̄`
   (`TwoDimModel.equation_3_28`, `TwoDimModel.equation_3_28_printed_false`).
6. **(3.29), p. 103.** Weak correlation is `ν/ν̂ ≤ (ν + ν̂)/(2 ν̄)`, or `ρ ≤ ν̂ (2 ν + ν̂)/4`. Both
   printed forms, `ν/ν̂ ≤ (ν + ν̂)/ν̄` and `ρ ≤ ν̂ (ν + (3/4) ν̂)`, are too weak: for probabilities
   2/5, 3/10, 3/10 they hold and the optimum has bunching (`TwoDimModel.equation_3_29`,
   `TwoDimModel.equation_3_29_printed_false`).
7. **(3.31) and (3.32), p. 105.** `(2 ν + ν̂)/ν̄` in (3.31) should be `(2 ν + ν̂)/(2 ν̄)`
   (`TwoDimModel.equation_3_31`), and `(ν + ν̂)/(ν̂ + ν̄)` in (3.32) should be `(ν + ν̂/2)/(ν̂/2 +
   ν̄)` (`TwoDimModel.equation_3_32`, `TwoDimModel.equation_3_29_printed_false`). The corrected
   (3.32) is the distortion of the two-type model with probabilities `ν + ν̂/2` and `ν̂/2 + ν̄`
   announced on the same page (`TwoDimModel.claim_3_strong_two_type`).
8. **p. 105, the analogy with the three-type model.** The distortion in (3.27) equals that in
   (3.14), but the distortion in the corrected (3.28) is half of that in (3.15).
9. **p. 106, negative correlation.** In the symmetric model of the section a negative correlation
   adds no complexity: it is a case of weak correlation (`TwoDimModel.claim_3_independent_weak`),
   and `TwoDimModel.proposition_3_2_optimal_iff` holds for every correlation.
10. **Example 1, p. 106.** The book states no solution. The case of a known marginal cost and an
   unknown fixed cost is solved (`claim_3_fixed_cost`).
11. **Example 2, p. 106.** The solution of Section 3.3.2 cannot be applied, because the two
   quantities of the retailer are the same. Only the sum of the two parameters matters, and the
   optimum is that of the three-type model of Section 3.2 (`claim_3_retail_optimal_iff`). The
   conclusion about inflexible contracts holds when `ν̂ < ν̄ ν` (`claim_3_retail_inflexible`).
12. **Section 3.3.3, p. 107.** The argument in the text proves that a mechanism in which the least
   efficient type `(θ̄, θ̄)` produces positive amounts of both goods is not optimal
   (`claim_3_exclusion_not_optimal`), not that a set of types of positive measure is shut down at
   every optimum. Assumed: a bounded density, a bounded social surplus, and measurable mechanisms
   with an integrable payoff.
13. **Case 4, pp. 109-110.** The upper end `U0 ≤ Δθ qCI` of the case is not stated. The output
   `OutsideModel.qCI` of (3.35) exists only if `S'` falls below `θ - ((1 - ν)/ν) Δθ`; otherwise Case
   5 does not occur (`OutsideModel.claim_3_case_4`, `OutsideModel.claim_3_case_4_range`).
14. **p. 112, the inefficient type's rent.** It is not true that this rent is strictly positive for
   all `U0 > Δθ q*`: it is zero in Case 4 (`OutsideModel.claim_3_case_4_rent_printed_false`) and
   positive exactly in Case 5 (`OutsideModel.claim_3_rent_positive_iff`).
15. **Section 3.4.1.** The five cases describe the best contract that both types accept. For large
   `U0` the principal does better by employing the inefficient type only
   (`OutsideModel.claim_3_exclude_efficient`).
16. **p. 113, three types.** The remark on pooling is made precise for reservation utilities `0`,
   `0`, `-R` with `R` large and `ν ≥ ν̄`: the intermediate type attracts both other types, and he is
   pooled with the least efficient type if `ν - ν̄ > ν̂`
   (`ThreeTypeModel.claim_3_countervailing_three_iff`,
   `ThreeTypeModel.claim_3_countervailing_pooling`). Without that inequality the types are
   separated, so pooling is possible but not necessary.
17. **Bypass, p. 113.** Countervailing incentives require a network that is less efficient at the
   margin than the bypass technology (`claim_3_bypass_no_countervailing`).
18. **(3.42), (3.43), (3.46), (3.47), p. 114.** The last terms of (3.42) and (3.43) are misprinted,
   and in (3.46) and (3.47) `Δθ` should be the difference of the full costs (`equation_3_44`).
19. **Downsizing, p. 115.** The rent of the worker with the high full cost depends on the employment
   probability of the other worker, and that probability is increased, not `p̄`. In the second case
   the roles are exchanged and `p̄` is increased, not decreased; the conclusion that downsizing
   decreases is correct (`claim_3_downsizing_iff`, `claim_3_downsizing_smaller`).
20. **p. 116.** (3.50) is proved with imports, `pw/θ ≤ Q`, where `Q` is national consumption at the
   world price, and `α < 1` (`equation_3_50`).
21. **p. 117.** The displayed ratio of marginal utilities is `U_ta/U_tn`, not `U_tn/U_ta`
   (`InsuranceModel.claim_3_insurance_mrs`). The conditions for full insurance omit the initial
   wealth: they are `w - d + t_a = w - t_n` equal to the certainty equivalent
   (`InsuranceModel.claim_3_insurance_firstBest`).
22. **(3.59), (3.60), p. 119.** The multiplier `μ` should be multiplied by `θ` and `1 - θ`, for the
   low-risk `θ` (`InsuranceModel.equation_3_59`). The value of `μ` given after (3.63) is correct.
23. **p. 120.** `u(w - d) - u(w)`, which occurs twice, should be `u(w) - u(w - d)`
   (`InsuranceModel.equation_3_68`, `InsuranceModel.claim_3_insurance_corner`). When both
   participation constraints bind, the high-risk incentive constraint binds too, and the low-risk
   agent is not insured at all.
24. **(3.67), p. 120.** The factor `1/(θ (1 - θ))` is missing (`InsuranceModel.equation_3_67`, a
   limit as `Δθ` tends to 0; `InsuranceModel.equation_3_67_printed_false`).
25. **Proposition 3.3, (3.74), p. 123.** (3.74) is the first-order condition for an interior rent.
   For small `ε̄` the optimum can be at the corner `Ū = ε̄`, where the inefficient type participates
   for sure and (3.74) fails; with a uniform distribution this is always so for small `ε̄`
   (`claim_3_uniform_corner`, `proposition_3_3_printed_false`). The rent is interior if the density
   vanishes at `ε̄` (`claim_3_interior_rent`). "`ε̄` small enough" is made explicit by `SmallNoise`,
   and it needs `q̄SB > 0` (`claim_3_small_noise`). No quasi-concavity is assumed.
26. **p. 123, the first remark.** Conditionally on trade an efficient agent is more likely, not less
   likely (`claim_3_posterior`).
27. **p. 123, positive rent.** `Ū > 0` does not follow from a positive surplus and a monotone hazard
   rate (`claim_3_positive_rent_printed_false`). It holds for small `ε̄` if `G(0) ≤ 1/2`
   (`claim_3_positive_rent`).
28. **p. 123, participation.** The condition for a participation probability below one has the wrong
   direction; it should be `S(q̄SB) - θ̄ q̄SB < ε̄ + 1/((1 - ν) g(ε̄))`
   (`claim_3_participation_lt_one`).
29. **Proposition 3.4, p. 125.** Correct. For `ℓ > ν Δθ q̄*` the rents are not unique and (3.79)
   need not bind (`proposition_3_4_first`). On p. 144 "as long as `q̄ ≥ q̄*`" should be `q̄ ≤ q̄*`.
30. **Proposition 3.5, pp. 126 and 145.** The threshold between the first two items should be `-(ν θ
   + (1 - ν) θ̄) q̄*`, not `-(ν θ q* + (1 - ν) θ̄ q̄*)`; this follows from (3.82) at `q̄L = q̄*`
   (`proposition_3_5_first`, `proposition_3_5_second`). With costs 1 and 4, first-best outputs 9 and
   4, `ν = 1/2` and `ℓ = -11` the printed condition for the first best holds, but the inefficient
   type's optimal output is 22/5 (`proposition_3_5_printed_false`).
31. **(3.90), p. 128.** With endogenous punishments (3.90) can force a negative `P̄`, since `t - θ̄
   q` can be negative. This does not matter because the efficient type is not audited; punishments
   are not restricted in sign.
32. **Proposition 3.6, pp. 129-131.** For exogenous punishments the statement requires `ℓ p̄ ≤ Δθ
   q̄SB`, as the book notes afterwards; the other case is `proposition_3_6_exogenous_binding`. For
   endogenous punishments a positive output of the inefficient type is needed, for which `q̄SB > 0`
   suffices. The reduced problem is not jointly concave, so (3.95) and (3.97) are proved as
   necessary conditions, with existence by compactness (`proposition_3_6_endogenous`).
33. **p. 132.** The high-profit borrower is not audited: `p̄ = 0`, not `p̄ = 1`
   (`claim_3_financial_optimal_iff`).
34. **p. 134, binding constraints.** (3.101) and (3.106) are not the only binding constraints: under
   (3.107), (3.102) and (3.104) bind too at the optimum
   (`RefinanceModel.claim_3_termination_binding`).
35. **p. 134, `V^SB`.** The lender's profit is `θ - F + ν (ν θ̄ + (1 - ν) θ - F)`; the factor `ν` is
   missing (`RefinanceModel.claim_3_termination_values`,
   `RefinanceModel.claim_3_termination_value_printed_false`). The comparison on p. 135 holds with
   the corrected value.
36. **p. 137.** "`Ū > U` is necessary to satisfy (3.112)" should read `U > Ū` (`proposition_3_7`).
37. **Proposition 3.7, p. 137.** A distortion requires `q̄* > 0`. The social welfare function is
   normalised by `G(0) = 0`, which has no effect on the policy.
38. **(3.120), p. 138.** The approximation is stated as a limit: `(S'(q̄) - θ̄)/Δθ²` tends to `-ν
   (G''(U*)/G'(U*)) q̄*` (`equation_3_120`). The remark refers to (3.117); it should be (3.119).
39. **(3.122), p. 139.** `q̇ ≥ 0` should be `q̇ ≤ 0`, as in (3.125).
40. **(3.127), p. 139.** The right-hand side lacks a minus sign: `μ̇ = -∂H/∂q = -(S'(q) - θ - F/f)
   f` (`equation_3_127`). With the printed sign `μ ≥ 0` would fail on bunching intervals.
   (3.129)-(3.131) are not affected.
41. **Appendix 3.1, regularity.** The book assumes a differentiable schedule. The optimum is
   characterised here among all incentive-feasible mechanisms for a measurable positive density
   (`claim_3_ironing_optimal_iff`). (3.128) at the ends of a bunching interval requires a density
   that is continuous there and, at the upper end, `θ1 < θ̄` (`claim_3_bunching_boundary`);
   (3.129)-(3.131) need neither. The equivalence with the Pontryagin conditions is stated for
   positive outputs (`claim_3_pontryagin_iff`).
42. **Appendix 3.2, pp. 142-143.** In the unnumbered formula between (3.133) and (3.134) the sign of
   the second term should be minus. The Spence-Mirrlees condition cited as (3.136) at the end of the
   argument on p. 143 is (3.135).
