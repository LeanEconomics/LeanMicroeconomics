# Corrections and departures: Mixed models (Chapter 7)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **p. 261, definition of `u_l`.** Printed `u_l = t_h - θq`, required to be positive by (7.7). It
   is `t_l - θq`, and the constraint is (7.8). `QualityModel.rents`.
2. **p. 261, equal payment differentials.** The text says that both types must get the same
   differential `t_h - t_l = ψ/Δπ`. This holds for the inefficient type. When he produces, the
   efficient type's limited liability constraint is slack and larger differentials are also optimal
   for the efficient type. `QualityModel.claim_7_same_differential_printed_false`,
   `QualityModel.optimal_quality_iff`.
3. **p. 262, condition against shut-down.** The printed condition leaves out the disutility of
   effort and charges the limited liability rent of both types to the inefficient type. The exact
   comparison, with the excluded type free to take the other contract, is `QualityModel.serve_iff`;
   for `π₀ψ/Δπ ≤ Δθ q*` it is `QualityModel.serve_iff_small`.
   `QualityModel.claim_7_shutdown_printed_false`.
4. **Proposition 7.1.** The book calls it "rather imprecise". In the model of Section 7.2.1 no
   output is distorted more: the outputs are those of pure adverse selection, each type gets the
   additional rent `π₀ψ/Δπ`, and shut-down becomes more likely if `π₀ψ/Δπ ≤ Δθ q*`. Without the last
   condition moral hazard can remove shut-down. `QualityModel.proposition_7_1`,
   `QualityModel.proposition_7_1_printed_false`.
5. **p. 268, first display.** The signs inside the brackets of the insurer's profit are wrong; those
   of problem (P') on the same page are right. `InsuranceModel.profit_eq`.
6. **p. 268, omitted constraints.** The low-risk agent's constraint (7.31) holds at the solution of
   (P') if `π(θ̄, 1) ≤ π(θ, 0)`, an assumption that the book uses only for single crossing on p.
   270. Without it all numbered assumptions can hold while the low-risk agent lies and shirks. The
   optimality theorems for the full problem carry this hypothesis.
   `InsuranceModel.insurance_feasible`, `InsuranceModel.insurance_feasible_iff`,
   `claim_7_joint_deviation`.
7. **p. 270, single crossing.** With `π(θ, 0) < π(θ̄, 1)` the indifference curves can meet twice.
   `InsuranceModel.claim_7_single_crossing`, `claim_7_single_crossing_fails`.
8. **(7.38).** The strict inequality needs (7.27) to be strict for the low-risk agent.
   `InsuranceModel.equation_7_38`.
9. **p. 272, slack and binding constraints.** The participation constraint said to be slack is
   (7.25), not (7.26), and the binding moral hazard constraint is (7.35), not (7.36). Moreover
   (7.25) can bind: it is slack iff the low-risk agent keeps some insurance.
   `InsuranceModel.participation_slack_iff`, `participation_slack_printed_false`.
10. **p. 273, problem (P').** The weight of the low-risk agent is `1 - ν`, not `ν`. The sentence
   after (7.44) prints `π(θ̄, 1) > π(θ̄, 1)` for `π(θ, 1) > π(θ̄, 1)`, and the agent who must bear
   some risk there is the low-risk agent.
11. **p. 274, concavity.** Under pure adverse selection the objective is strictly concave in the
   risk for all differences between the types, not only for small ones.
   `InsuranceModel.riskCostAS_strictConvex`.
12. **p. 274, `Δu^SB > Δu^AS`.** For `h'` convex only `≥` holds. The strict inequality holds when
   `h'` is strictly convex and the low-risk agent keeps some insurance under pure adverse selection.
   With `u = √` the two risks can be equal. The comparison does not need (7.43) to be slack.
   `InsuranceModel.claim_7_more_risk`, `claim_7_more_risk_printed_false`.
13. **Footnote 9.** `p_u < 3 r_u` does not hold for every utility with constant relative risk
   aversion `ρ`, but only for `ρ > 1/2`. For `ρ = 1/3` the marginal cost `h'` is not convex.
   `footnote_7_9_crra`, `footnote_7_9_printed_false`.
14. **p. 275, disutility of effort.** The model uses `ψ` at negative efforts, because an efficient
   type can inflate his cost. `EffortCost` therefore asks for `ψ'` nonnegative, weakly increasing
   and convex on the whole line. This covers `exp e - 1` and also `max(e, 0)²/2`. The first-best
   effort is assumed to exist and `ψ'` to be below one somewhere. As in the book, the unit is always
   procured. `EffortCost`, `ProcurementModel`.
15. **(7.49).** The last expression is `U - Φ(θ̄ - C)`, not `U - Φ(θ - C)`.
   `ProcurementModel.equation_7_48_7_51`, `ProcurementModel.equation_7_49_printed_false`.
16. **Footnote 11.** Random contracts are never better, whatever the sign of `ψ'''`.
   `ProcurementModel.random_contracts_bound`.
17. **pp. 277-278, the nonlinear schedule.** A transfer net of cost falls with the cost, so its
   slopes are `-ψ'(e*) = -1` and `-ψ'(ē^SB)`. The middle part is `Φ(ē^SB) + ψ(θ - C)`; the rent
   `Φ(ē^SB)` is missing in print. The printed schedule never implements the optimum.
   `ProcurementModel.claim_7_tariff`, `ProcurementModel.claim_7_tariff_printed_false`.
18. **Footnote 12.** The kink at `C̄^SB` is a property of every schedule that implements the
   optimum. `ProcurementModel.footnote_7_12`.
19. **(7.55).** The last expression is `Ū - Φ(ē θ̄/θ)`, not `Ū - Φ(ē)`.
   `TaxModel.equation_7_54_7_56`, `TaxModel.equation_7_55_printed_false`.
20. **p. 279, the taxation problem.** Problem (P) is subject to (7.54)-(7.56), not only to (7.54)
   and (7.55). The Lagrangean prints `ψ(e)` for `ψ(ē)`. The budget constraint that binds is (7.56),
   not (7.55). `TaxModel.equation_7_57_7_61`, `TaxModel.claim_7_taxation_optimum`.
21. **(7.62).** The argument of `Φ'` is the effort of the less productive agent, `e^SB`, not `ē^SB`.
   `TaxModel.equation_7_62`.
22. **p. 278, assumptions of the taxation model.** Incomes are nonnegative, `ψ'(0) < θ`, and `ψ'`
   reaches `θ̄`. `TaxModel`.
23. **p. 280, first-order condition of the income tax.** Printed `θ - τ'(θe) = ψ'(e)`. The
   derivative of `θe - τ(θe) - ψ(e)` gives `θ(1 - τ'(θe)) = ψ'(e)`; the printed form holds only if
   `τ' = 0` or `θ = 1`. `TaxModel.claim_7_income_tax_foc`.
24. **p. 280, marginal tax rate at the bottom.** No tax that implements the optimum is
   differentiable at the income of the less productive agent, so `τ'(q)` does not exist there. Every
   right-hand marginal rate is positive, and one schedule has the left-hand rate `1 - ψ'(e^SB)/θ >
   0`. `TaxModel.claim_7_marginal_tax`, `TaxModel.claim_7_marginal_tax_kink`.
25. **Figure 7.6.** The figure shows effort after `θ` is learned. In the model effort comes first.
   The text refers to this figure as Figure 7.5.
26. **Proposition 7.3.** "Before risk aversion" should read "before adverse selection". The
   proposition uses (7.63). `MixedModel.proposition_7_3`.
27. **p. 283, limited liability and the first best.** Limited liability does not always make the
   first best unattainable: under (7.63) it is attained iff `ν₀ = 0` and `ψ/Δν ≥ Δθ q̄*`.
   `MixedModel.limited_firstBest`, `MixedModel.claim_7_limited_liability_printed_false`.
28. **Proposition 7.4, second regime.** At the endpoint `ψ/Δν = Δθ q̄*` the output is first best, so
   `q̄^SB < q̄*` fails. `MixedModel.proposition_7_4`, `MixedModel.proposition_7_4_printed_false`.
29. **Proposition 7.4, a fourth regime.** For `ψ/Δν > Δθ q*` the constraint (7.67) binds and the
   output of the low-cost agent is above the first best. (7.63) excludes this regime, and it never
   arises when the principal can also choose not to induce effort.
   `MixedModel.proposition_7_4_fourth_regime`, `MixedModel.claim_7_fourth_regime_no_effort`.
30. **Proposition 7.5.** The precise claim needs (7.63) and is weak: distortions are not greater and
   rents not lower. Both comparisons are strict when `ψ/Δν > Δθ q̄^SB(ν₁)` (for the output also `q̄*
   > 0`), and the two contracts are the same otherwise. Without (7.63) a new distortion can appear.
   The preview on p. 258, that such models "reduce allocative efficiency", contradicts the
   proposition. `MixedModel.proposition_7_5`, `MixedModel.proposition_7_5_printed_false`.
31. **(7.75).** `Ū^MH < 0` needs `ν₀ > 0`. For `ν₀ = 0` the rent is zero.
   `MixedModel.equation_7_74_7_75`, `MixedModel.equation_7_75_printed_false`.
32. **p. 287, no contract is "generally" dominated.** It is dominated iff `Δν(W* - W̄*)` exceeds the
   cost of the moral hazard contract. (7.63) is not enough. `MixedModel.claim_7_no_contract`,
   `MixedModel.claim_7_no_contract_printed_false`.
33. **p. 288, the set `F`.** The pair `(t̂₂, q̂₂)` must satisfy (7.77), (7.78) and (7.80); the text
   prints (7.81) for (7.78). That `E` and `F` are not empty needs `q* > 0`.
   `RevelationGame.Truthful`, `MixedModel.claim_7_sets_nonempty`.
34. **Normalisations.** In Sections 7.3 and 7.4 the surplus satisfies `S(0) = 0`, outputs may be
   zero, and the Inada condition is not assumed: strict comparisons of outputs state the positivity
   that they need. In Section 7.4 the two utility levels of the moral hazard contract must belong to
   the range of the utility function (`MixedModel.LevelsAttained`).
