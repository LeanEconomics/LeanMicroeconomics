# Corrections and departures: Moral hazard: the basic trade-offs (Chapter 4)

Page and item numbers refer to Jean-Jacques Laffont and David Martimort, *The Theory of Incentives I: The Principal-Agent
Model*, draft of 6 February 2001,
not to the published edition, in which some points may already be corrected.

1. **Proposition 4.2, second case (p. 157).** The rent (4.21) is said to be strictly positive for
   `0 ≤ ℓ ≤ π₀ ψ / Δπ`. At `ℓ = π₀ ψ / Δπ` it is zero; it is positive exactly for smaller `ℓ`. Lean:
   `proposition_4_2`, `proposition_4_2_rent_printed_false`.
2. **Proposition 4.2, first case (p. 157).** For `ℓ > π₀ ψ / Δπ` the incentive constraint (4.15)
   need not bind: there is a continuum of optimal contracts, and some make effort strictly
   preferred. The contract (4.12)-(4.13) is one of them. Lean: `proposition_4_2_all`,
   `proposition_4_2_binding_printed_false`.
3. **Appendix 4.1 (p. 181).** In the first case the relevant constraints are (4.15) and (4.18), not
   (4.15) and (4.16). In the second case the condition is `ℓ > π₀ ψ / Δπ`, without the minus sign,
   and `t̄* = ψ + (1 - π₁) ψ / Δπ`, not `-ψ + (1 - π₁) ψ / Δπ`; with the printed value the agent
   refuses the contract. Lean: `appendix_4_1_printed_false`.
4. **(4.27) (p. 160).** In the first expression the last term should be `μ (1 - π₁)`, not `μ π₁`;
   the second expression is right. Lean: `Binary.equation_4_26_4_31`,
   `Binary.equation_4_27_printed_false`.
5. **Proposition 4.4 (pp. 160-161).** The utility levels in (4.32) and (4.33) must be in the range
   of `u`. If utility has a least level above the level in (4.33), the participation constraint is
   slack at the unique optimum; if the levels are bounded below but the bound is not attained, no
   optimal contract exists. The hypothesis is stated in the theorem, and holds for every `u` with
   range the whole line. Lean: `Binary.proposition_4_4`, `Binary.proposition_4_4_bounded_utility`,
   `Binary.no_optimum_of_open_levels`, `Binary.feasible_iff_of_deep`.
6. **Figures 4.3-4.4 and the intervals on pp. 159 and 162.** For benefits `B` in `[C^FB, C^SB]` the
   second-best effort is said to be strictly below the first-best one. At the end points the
   principal is indifferent, so the statement holds on the open interval. Lean: `proposition_4_3`,
   `Binary.proposition_4_5`.
7. **Proposition 4.5, last sentence (p. 162).** The principal induces effort less often than *in the
   first best with the same agent*. The comparison with a risk-neutral agent needs a normalization
   such as `h(ψ) ≥ ψ`: with `u(t) = 10 log(1 + t)` effort is induced for some returns for which it
   is not with a risk-neutral agent. Lean: `Binary.proposition_4_5_risk_neutral`,
   `proposition_4_5_printed_false`.
8. **(4.37) (p. 162).** The formula needs `π₀ ψ / Δπ ≤ 1 / r`, since
   `u(x) = (-1 + √(1 + 2 r x)) / r` is never below `-1 / r`. Otherwise the agent keeps a rent and
   the cost is different. Lean: `equation_4_37`, `equation_4_37_outside_range`.
9. **The measure `η` (p. 162).** The agency cost (4.39) is increasing in `π₁ (1 - π₁) / (Δπ)²`, not
   in the printed `π₁ (1 - π₁) / Δπ`. Lean: `claim_4_agency_cost_monotone`,
   `claim_4_eta_printed_false`.
10. **Footnotes 9 and 10 and p. 166.** Footnote 9 should read "if `n = 2`"; footnote 10 should refer
   to Appendix 4.3; the binding incentive constraint at the end of the paragraph after (4.48) is
   (4.44), not (4.41).
11. **Proposition 4.6 (p. 165).** When several outputs have the greatest likelihood ratio, payments
   at these outputs are indeterminate and some optimal contracts are not monotone. The proposition
   holds for a well-chosen optimal contract, as Appendix 4.3 says, and for every optimal contract
   when the greatest ratio is attained only at `qₙ`. Lean: `InfoStructure.proposition_4_6`,
   `InfoStructure.proposition_4_6_printed_false`.
12. **Example (p. 165).** With limited liability and risk neutrality the agent need not receive the
   same transfer after `q₁` and `q₃`: only a weighted sum is determined, and a monotone optimal
   contract exists even though MLRP fails. The two transfers are equal for a strictly risk-averse
   agent. Lean: `InfoStructure.example_4_6_optimal`, `InfoStructure.example_4_6_printed_false`,
   `InfoStructure.example_4_6_risk_averse`.
13. **(4.53) (p. 168).** The strict inequality holds only if the payment really varies with the
   signal after some possible output (and `h` is strictly convex). Lean:
   `InfoStructure.equation_4_53`.
14. **Proposition 4.7 (p. 169).** The proposition is right in the model of p. 167, where the signal
   depends only on effort. For a signal correlated with output, "informative" must mean informative
   *given output*: a noisy copy of output is correlated with effort but is not used. The agent must
   be strictly risk averse. Lean: `InfoStructure.proposition_4_7`,
   `InfoStructure.proposition_4_7_iff`, `proposition_4_7_marginal_reading_false`,
   `InfoStructure.proposition_4_7_needs_risk_aversion`.
15. **Kim's criterion (p. 171), direction.** The more efficient structure is the one with the *more*
   dispersed likelihood ratio: `π` is more efficient than `π̂` if the ratio of `π` is a
   mean-preserving spread of that of `π̂`, not the reverse. Lean: `InfoStructure.kim_ranking`,
   `kim_direction_printed_false`.
16. **Kim's criterion (p. 171), formula.** The printed condition has denominator `πᵢ₀` on one side
   and `π̂ᵢ₁` on the other, and an unweighted sum `∑ zᵢ = 0`. Both ratios should have the
   probability with effort in the denominator, and the noise should have conditional mean zero. The
   printed condition does not imply the conclusion. Lean: `InfoStructure.LRSpread`,
   `kim_formula_printed_false`.
17. **Kim's criterion and Blackwell (p. 171).** The book says that the spread property is not
   implied by Blackwell's dominance. With two effort levels it is implied, and the two are
   equivalent when every outcome is possible with effort. Lean: `InfoStructure.kim_tfae`.
18. **Efficiency wage (p. 172).** Effort is induced when `Δπ ΔV ≥ π₁ ψ / Δπ`, as in (4.23), not
   `π₀ ψ / Δπ`. Lean: `claim_4_efficiency_wage`, `claim_4_efficiency_wage_printed_false`.
19. **Sharecropping (pp. 173-174).** The linear contract is strictly worse for the landlord and
   strictly better for the tenant only if `q̲ > 0`; for `q̲ = 0` it is the second-best contract.
   Lean: `equation_4_65_4_66`.
20. **The fixed fee (p. 174).** With the fee `β^SB` the tenant pays `π₀ ψ / Δπ` in the bad state,
   which violates the limited liability assumed in the section when `π₀ > 0`. The contract is that
   of (4.12)-(4.13). Lean: `claim_4_sharecropping_fixed_fee`.
21. **Wholesale prices (p. 174).** The first pricing rule is for demand `D̄` and the second for
   `D̲`. Each is a necessary condition at an interior price; the optimality statement is in terms of
   maximal profits. Lean: `claim_4_wholesale`, `claim_4_wholesale_foc`.
22. **(4.71) (p. 175).** Under complete information the project is financed when
   `I < π₁ V̄ + (1 - π₁) V̲ - h(ψ)`; the book omits the compensation `h(ψ)` of the effort. Credit is
   rationed exactly for `I^SB ≤ I < I*` with this `I*`. Lean: `equation_4_71_corrected`,
   `equation_4_71_printed_false`, `claim_4_credit_rationing`.
23. **The low payment (p. 175).** The formula should read `h(ψ - π₁ ψ / Δπ)`. It is negative exactly
   when `π₀ > 0`. Lean: `claim_4_loan_violates_limited_liability`.
24. **(4.72) (p. 176).** The inequality is reversed: since `h` is strictly convex and both utility
   spreads equal `ψ / Δπ`, the spread of payments is *larger* in the debt contract. (Also `π` stands
   for `π₁`.) The conclusion that the debt contract has less incentive power does not follow. Lean:
   `equation_4_72_reversed`, `equation_4_72_printed_false`.
25. **Reservation utility without insurance (p. 177).** The text defines `ŵ` for an uninsured agent
   who exerts no effort, but the displayed formula and footnote 16 are for an agent who exerts
   effort when uninsured. The theorems hold for any `ŵ`; both cases of the utility without insurance
   are given. The damage is written both `d` and `D`. Lean: `equation_4_76_4_79`, `footnote_4_16`.
26. **(4.80) (p. 178).** The strict inequality needs `h'` strictly convex; if `h'` is only convex
   the derivative is nonnegative, and for the quadratic `h` of p. 162 it is zero. ("Concavity" in
   the next sentence should be "convexity"; `p_u < 3 r_u` gives strict convexity.) Lean:
   `equation_4_80`, `equation_4_80_printed_false`, `claim_4_prudence`.
27. **`U* > Û` (p. 179).** This is not the condition `w - d (1 - π₁) - h(ψ) > 0`, which says only
   that `U* > 0`. Lean: `claim_4_social_value`, `claim_4_social_value_printed_false`.
28. **Breakdown of the insurance market (p. 179).** A breakdown needs an agent who does not exert
   effort when uninsured. Under footnote 16 the absence of insurance is itself a contract that
   satisfies (4.81)-(4.82), so `U^M ≥ Û`. Lean: `claim_4_no_breakdown`, `claim_4_market_breakdown`.
29. **End of Appendix 4.2 (p. 182).** `t^SB(π)` increasing in `π` should be `t^SB(q)` increasing in
   `q`. As contracts matter only up to null sets, the statement holds outside a null set. Lean:
   `Densities.claim_4_continuum_monotone`.
30. **Departure: general assumptions.** The reservation utility is a parameter `U₀` (the book: `0`),
   needed for Section 4.9.5. The utility of money is defined on an interval of transfers with an
   arbitrary interval of levels, so that limited liability and bounded utilities are covered.
   `π₀ = 0` is allowed; `π₁ < 1` is assumed.
31. **Departure: optimality.** Optimal contracts are compared with all incentive-feasible contracts,
   and `C^SB(π)` is an infimum, so Proposition 4.8 needs neither existence of an optimum nor
   positive probabilities. Existence with many outcomes assumes that the utility levels of bounded
   cost form a closed set.
32. **Departure: interior solutions.** The first-order conditions (4.46)-(4.52) and (4.90) assume
   that the optimal payments are interior points of the set of transfers; this is automatic when `u`
   takes all real values. In Appendix 4.2 contracts are measurable with finite expected payment and
   utilities, conditions hold almost everywhere, and existence of an optimum is not claimed.
