/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.RiskNeutral

/-!
# Limited liability rent against efficiency

Laffont and Martimort, Section 4.4 (pp. 156-159) and Appendix 4.1 (p. 181). The agent is risk
neutral and every transfer must be at least `-ℓ`, with `ℓ ≥ 0`.

* `proposition_4_2`: the optimal contract inducing effort. For `ℓ ≤ π₀ ψ / Δπ` it is unique,
  (4.19)-(4.20), and leaves the rent `π₀ ψ / Δπ - ℓ`; for larger `ℓ` the first-best cost is attained
  by (4.12)-(4.13) and by a continuum of other contracts (`proposition_4_2_all`).
* `proposition_4_2_rent_printed_false`: at `ℓ = π₀ ψ / Δπ` the rent is zero, not positive.
* `proposition_4_2_binding_printed_false`: for `ℓ > π₀ ψ / Δπ` the incentive constraint need not
  bind at an optimal contract.
* `equation_4_22_4_23`, `proposition_4_3`: effort is induced less often than in the first best.
-/

namespace Incentives.MoralHazard

/-- The risk-neutral agent with **limited liability** (4.17)-(4.18) (pp. 156-157): transfers are at
least `-ell`. -/
def limitedLiability (ell : ℝ) : Utility := riskNeutral.restrict (-ell)

/-- The program of p. 157: the constraints (4.15)-(4.18), with zero reservation utility. -/
theorem ll_feasible_iff {B : Binary} {ell : ℝ} {c : Pair} :
    B.IncentiveFeasible (limitedLiability ell) 0 c ↔
      c.mean B.p0 ≤ c.mean B.p1 - B.psi ∧ 0 ≤ c.mean B.p1 - B.psi ∧ -ell ≤ c.hi ∧
        -ell ≤ c.lo := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2, h.1.1.2, h.1.2.2⟩
  · exact fun h => ⟨⟨⟨Set.mem_univ _, h.2.2.1⟩, ⟨Set.mem_univ _, h.2.2.2⟩⟩, h.1, h.2.1⟩

/-- **(4.17) is implied by (4.18)** (p. 157): inducing effort needs a positive wedge between the
transfers. -/
theorem claim_4_17_redundant {B : Binary} {ell : ℝ} {c : Pair}
    (h1 : c.mean B.p0 ≤ c.mean B.p1 - B.psi) (h2 : -ell ≤ c.lo) : -ell < c.hi := by
  have := Binary.level_ic_iff.1 h1
  linarith [B.spread_pos]

/-- The optimal contract **(4.19)-(4.20)** when limited liability binds: `t̲ = -ℓ` and
`t̄ = -ℓ + ψ / Δπ`. -/
noncomputable def Binary.llContract (B : Binary) (ell : ℝ) : Pair := ⟨-ell + B.psi / B.dp, -ell⟩

/-- The threshold `π₀ ψ / Δπ` of Proposition 4.2. -/
noncomputable def Binary.llThreshold (B : Binary) : ℝ := B.p0 / B.dp * B.psi

theorem Binary.llContract_mean (B : Binary) (ell : ℝ) :
    (B.llContract ell).mean B.p1 = B.psi + (B.llThreshold - ell) := by
  have h : (B.p1 - B.p0) * (B.psi / B.dp) = B.psi := B.dp_mul_spread
  have e : B.llThreshold = B.p0 * (B.psi / B.dp) := by unfold Binary.llThreshold; ring
  rw [e]
  simp only [Binary.llContract, Pair.mean]
  linear_combination h

/-- Every incentive-feasible contract costs at least `ψ + (π₀ ψ / Δπ - ℓ)`. -/
theorem ll_cost_lower {B : Binary} {ell : ℝ} {c : Pair}
    (hc : B.IncentiveFeasible (limitedLiability ell) 0 c) :
    (B.llContract ell).mean B.p1 ≤ c.mean B.p1 := by
  obtain ⟨h1, -, -, h4⟩ := ll_feasible_iff.1 hc
  have h1' := Binary.level_ic_iff.1 h1
  have e : c.mean B.p1 = c.lo + B.p1 * (c.hi - c.lo) := by unfold Pair.mean; ring
  have e' : (B.llContract ell).mean B.p1 = -ell + B.p1 * (B.psi / B.dp) := by
    simp only [Binary.llContract, Pair.mean]; ring
  rw [e, e']
  have := mul_le_mul_of_nonneg_left h1' B.p1_pos.le
  linarith

/-- **Proposition 4.2** (Laffont-Martimort, p. 157; proof in Appendix 4.1, p. 181). A risk-neutral
agent protected by limited liability, `ℓ ≥ 0`.

(i) For `ℓ ≥ π₀ ψ / Δπ` the transfers (4.12)-(4.13) are optimal among all contracts satisfying
(4.15)-(4.18), and the agent has no rent.

(ii) For `ℓ ≤ π₀ ψ / Δπ` the contract (4.19)-(4.20) is the **unique** optimal contract; constraints
(4.15) and (4.18) bind; the agent's rent is `-ℓ + π₀ ψ / Δπ ≥ 0`, positive if and only if
`ℓ < π₀ ψ / Δπ`. -/
theorem proposition_4_2 (B : Binary) (ell : ℝ) :
    (B.llThreshold ≤ ell →
      B.IsCostMin (limitedLiability ell) 0 (B.binding 0) ∧
      (B.binding 0).mean B.p1 - B.psi = 0) ∧
    (ell ≤ B.llThreshold →
      B.IsCostMin (limitedLiability ell) 0 (B.llContract ell) ∧
      (∀ c, B.IsCostMin (limitedLiability ell) 0 c → c = B.llContract ell) ∧
      (B.llContract ell).mean B.p0 = (B.llContract ell).mean B.p1 - B.psi ∧
      (B.llContract ell).lo = -ell ∧
      (B.llContract ell).mean B.p1 - B.psi = -ell + B.p0 / B.dp * B.psi ∧
      (0 < (B.llContract ell).mean B.p1 - B.psi ↔ ell < B.llThreshold)) := by
  constructor
  · intro h
    obtain ⟨b1, b2⟩ := B.binding_constraints 0
    have hlo : (B.binding 0).lo = -B.llThreshold := by
      rw [(equation_4_12_4_13 B).1]; unfold Binary.llThreshold; ring
    refine ⟨⟨ll_feasible_iff.2 ⟨b1.le, b2.ge, ?_, by rw [hlo]; linarith⟩, fun c hc => ?_⟩, b2⟩
    · exact (claim_4_17_redundant b1.le (by rw [hlo]; linarith)).le
    · have := (ll_feasible_iff.1 hc).2.1
      linarith
  · intro h
    have hic : (B.llContract ell).mean B.p0 = (B.llContract ell).mean B.p1 - B.psi := by
      have h1 := (B.llContract ell).mean_sub_mean B.p1 B.p0
      have h2 := B.dp_mul_spread
      have h3 : (B.llContract ell).hi - (B.llContract ell).lo = B.psi / B.dp := by
        simp only [Binary.llContract]; ring
      rw [h3] at h1; unfold Binary.dp at h1 h2; linarith
    have hrent : (B.llContract ell).mean B.p1 - B.psi = B.llThreshold - ell := by
      rw [B.llContract_mean]; ring
    have hf : B.IncentiveFeasible (limitedLiability ell) 0 (B.llContract ell) :=
      ll_feasible_iff.2 ⟨hic.le, by rw [hrent]; linarith,
        (claim_4_17_redundant hic.le (le_refl _)).le, le_refl _⟩
    have hmin : B.IsCostMin (limitedLiability ell) 0 (B.llContract ell) :=
      ⟨hf, fun c hc => ll_cost_lower hc⟩
    refine ⟨hmin, fun c hc => ?_, hic, rfl, by rw [hrent]; unfold Binary.llThreshold; ring, ?_⟩
    · obtain ⟨h1, -, -, h4⟩ := ll_feasible_iff.1 hc.1
      have h1' := Binary.level_ic_iff.1 h1
      have hle := hc.2 _ hf
      have e : c.mean B.p1 = c.lo + B.p1 * (c.hi - c.lo) := by unfold Pair.mean; ring
      have e' : (B.llContract ell).mean B.p1 = -ell + B.p1 * (B.psi / B.dp) := by
        simp only [Binary.llContract, Pair.mean]; ring
      rw [e, e'] at hle
      have hp := B.p1_pos
      have hm := mul_le_mul_of_nonneg_left h1' hp.le
      have hlo : c.lo = -ell := le_antisymm (by linarith) h4
      have hsp : c.hi - c.lo = B.psi / B.dp :=
        le_antisymm (le_of_mul_le_mul_left (by linarith) hp) h1'
      ext
      · simp only [Binary.llContract]; linarith
      · exact hlo
    · rw [hrent]; exact sub_pos

/-- **All optimal contracts when `ℓ ≥ π₀ ψ / Δπ`** (p. 157): exactly those with expected payment
`ψ`, spread at least `ψ / Δπ` and low transfer at least `-ℓ`. -/
theorem proposition_4_2_all {B : Binary} {ell : ℝ} (h : B.llThreshold ≤ ell) (c : Pair) :
    B.IsCostMin (limitedLiability ell) 0 c ↔
      c.mean B.p1 = B.psi ∧ B.psi / B.dp ≤ c.hi - c.lo ∧ -ell ≤ c.lo := by
  obtain ⟨h1, h2⟩ := (proposition_4_2 B ell).1 h
  constructor
  · intro hc
    have hf := ll_feasible_iff.1 hc.1
    refine ⟨le_antisymm ?_ (by linarith [hf.2.1]), Binary.level_ic_iff.1 hf.1, hf.2.2.2⟩
    linarith [hc.2 _ h1.1]
  · rintro ⟨hm, hs, hl⟩
    have hic := Binary.level_ic_iff.2 hs
    refine ⟨ll_feasible_iff.2 ⟨hic, by linarith, (claim_4_17_redundant hic hl).le, hl⟩,
      fun c' hc' => ?_⟩
    linarith [(ll_feasible_iff.1 hc').2.1]

/-- **Proposition 4.2, first case, as printed, is false.** The book says that for
`ℓ > π₀ ψ / Δπ` the incentive constraint (4.15) binds. At every such `ℓ` there is also an optimal
contract at which it is slack. -/
theorem proposition_4_2_binding_printed_false {B : Binary} {ell : ℝ} (h : B.llThreshold < ell) :
    ∃ c, B.IsCostMin (limitedLiability ell) 0 c ∧ c.mean B.p0 < c.mean B.p1 - B.psi := by
  set d := ell - B.llThreshold with hd
  have hd0 : 0 < d := sub_pos.2 h
  have hp := B.p1_pos
  have hlo : (B.binding 0).lo = -B.llThreshold := by
    rw [(equation_4_12_4_13 B).1]; unfold Binary.llThreshold; ring
  have hq : 0 < (1 - B.p1) * d / B.p1 :=
    div_pos (mul_pos (sub_pos.2 B.p1_lt_one) hd0) hp
  have hsp := B.binding_spread 0
  let c : Pair := ⟨(B.binding 0).hi + (1 - B.p1) * d / B.p1, (B.binding 0).lo - d⟩
  have hs : B.psi / B.dp < c.hi - c.lo := by simp only [c]; linarith
  have hm : c.mean B.p1 = B.psi := by
    have := B.binding_mean 0
    have e : c.mean B.p1 = (B.binding 0).mean B.p1 := by
      simp only [c, Pair.mean]; field_simp; ring
    rw [e, this]; ring
  refine ⟨c, (proposition_4_2_all h.le c).2 ⟨hm, hs.le, ?_⟩, ?_⟩
  · simp only [c]; rw [hlo]; linarith
  · have h1 := c.mean_sub_mean B.p1 B.p0
    rw [div_lt_iff₀ B.dp_pos] at hs
    unfold Binary.dp at hs; linarith

/-- **Proposition 4.2, second case, as printed, is false at the boundary** (p. 157, (4.21)): the
rent is said to be strictly positive for all `0 ≤ ℓ ≤ π₀ ψ / Δπ`, but at `ℓ = π₀ ψ / Δπ` the unique
optimal contract leaves no rent. -/
theorem proposition_4_2_rent_printed_false (B : Binary) :
    0 ≤ B.llThreshold ∧ ∀ c, B.IsCostMin (limitedLiability B.llThreshold) 0 c →
      c.mean B.p1 - B.psi = 0 := by
  refine ⟨mul_nonneg (div_nonneg B.p0_nonneg B.dp_pos.le) B.psi_pos.le, fun c hc => ?_⟩
  rw [((proposition_4_2_all le_rfl c).1 hc).1, sub_self]

/-- The second-best cost of effort under limited liability,
`C^SB = ψ + max (π₀ ψ / Δπ - ℓ) 0` (pp. 157-158). -/
noncomputable def Binary.llCost (B : Binary) (ell : ℝ) : ℝ := B.psi + max (B.llThreshold - ell) 0

/-- An optimal contract exists for every `ℓ`, and every one costs `C^SB`. As `ℓ` rises the rent
falls, and it vanishes for large `ℓ` (p. 158). -/
theorem ll_cost_min {B : Binary} (ell : ℝ) :
    (∃ c, B.IsCostMin (limitedLiability ell) 0 c) ∧
    (∀ c, B.IsCostMin (limitedLiability ell) 0 c → c.mean B.p1 = B.llCost ell) ∧
    Antitone B.llCost := by
  have key : ∃ c, B.IsCostMin (limitedLiability ell) 0 c ∧ c.mean B.p1 = B.llCost ell := by
    rcases le_total B.llThreshold ell with h | h
    · obtain ⟨h1, h2⟩ := (proposition_4_2 B ell).1 h
      refine ⟨_, h1, ?_⟩
      unfold Binary.llCost
      rw [max_eq_right (by linarith)]; linarith
    · refine ⟨_, ((proposition_4_2 B ell).2 h).1, ?_⟩
      unfold Binary.llCost
      rw [max_eq_left (by linarith), B.llContract_mean]
  obtain ⟨c, hc, hcost⟩ := key
  refine ⟨⟨c, hc⟩, fun c' hc' => ?_, fun a b hab => ?_⟩
  · rw [← hcost]; exact le_antisymm (hc'.2 _ hc.1) (hc.2 _ hc'.1)
  · unfold Binary.llCost
    have := max_le_max (sub_le_sub_left hab B.llThreshold) (le_refl (0 : ℝ))
    linarith

/-- The zero payment is admissible under limited liability with `ℓ ≥ 0`. -/
theorem ll_zero_level {ell : ℝ} (h : 0 ≤ ell) : (0 : ℝ) ∈ (limitedLiability ell).levels :=
  ⟨Set.mem_univ _, by simpa [riskNeutral] using h⟩

/-- **(4.22)-(4.23)** (p. 158), with `ℓ = 0`. Inducing effort gives the principal
`π₁ S̄ + (1 - π₁) S̲ - π₁ ψ / Δπ`; effort is second-best optimal exactly when
`Δπ ΔS ≥ π₁ ψ / Δπ`. The second-best cost is the disutility `ψ` plus the rent `π₀ ψ / Δπ`. -/
theorem equation_4_22_4_23 (B : Binary) (S : Pair) :
    B.IsCostMin (limitedLiability 0) 0 (B.llContract 0) ∧
    B.profit S true (B.llContract 0) = S.mean B.p1 - B.p1 * B.psi / B.dp ∧
    ((∃ c, B.IsSecondBest (limitedLiability 0) 0 S true c) ↔
      B.p1 * B.psi / B.dp ≤ B.benefit S) ∧
    B.p1 * B.psi / B.dp = B.psi + B.p0 * B.psi / B.dp := by
  have h0 := (proposition_4_2_rent_printed_false B).1
  have hmin := ((proposition_4_2 B 0).2 h0).1
  have hd := B.dp_pos.ne'
  have e2 : B.p1 * B.psi / B.dp = B.psi + B.p0 * B.psi / B.dp := by
    rw [div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd]; unfold Binary.dp; ring
  have e1 : (B.llContract 0).mean B.p1 = B.p1 * B.psi / B.dp := by
    rw [B.llContract_mean, e2]; unfold Binary.llThreshold; ring
  refine ⟨hmin, by rw [B.profit_eq]; change _ - (B.llContract 0).mean B.p1 = _; rw [e1]; rfl,
    ?_, e2⟩
  have := (Binary.second_best_effort (ll_zero_level le_rfl) hmin S).1
  rw [e1] at this
  simpa [limitedLiability, Utility.restrict, riskNeutral] using this

/-- **Proposition 4.3** (Laffont-Martimort, p. 159; Figure 4.3), made precise. Let `0 ≤ ℓ`.
(i) Whenever effort is induced at an optimum the agent keeps the expected rent
`max (π₀ ψ / Δπ - ℓ) 0`, positive exactly when `ℓ < π₀ ψ / Δπ`.
(ii) If effort is second-best optimal it is first-best optimal.
(iii) If the benefit of effort lies strictly between `ψ` and `C^SB = ψ + (π₀ ψ / Δπ - ℓ)`, then
effort 1 is the only first-best effort and effort 0 the only second-best effort; such benefits exist
when the rent is positive. The first best is that of a risk-neutral agent. -/
theorem proposition_4_3 {B : Binary} {ell : ℝ} (hell : 0 ≤ ell) :
    (∀ S c, B.IsSecondBest (limitedLiability ell) 0 S true c →
      c.mean B.p1 - B.psi = max (B.llThreshold - ell) 0) ∧
    (0 < max (B.llThreshold - ell) 0 ↔ ell < B.llThreshold) ∧
    (∀ S, (∃ c, B.IsSecondBest (limitedLiability ell) 0 S true c) →
      ∃ c, B.IsFirstBest riskNeutral 0 S true c) ∧
    (∀ S, B.psi < B.benefit S → B.benefit S < B.llCost ell →
      (∀ e c, B.IsFirstBest riskNeutral 0 S e c → e = true) ∧
      ∀ e c, B.IsSecondBest (limitedLiability ell) 0 S e c → e = false) ∧
    (ell < B.llThreshold → ∃ S, B.psi < B.benefit S ∧ B.benefit S < B.llCost ell) := by
  obtain ⟨⟨c0, hc0⟩, hcost, -⟩ := ll_cost_min (B := B) ell
  have hz : (limitedLiability ell).h 0 = 0 := rfl
  have hzr : riskNeutral.h 0 = 0 := rfl
  have hsb := fun S => Binary.second_best_effort (ll_zero_level hell) hc0 S
  have hfb := fun S => Binary.first_best_effort (B := B) (U := riskNeutral) (U0 := 0)
    (Set.mem_univ _) (Set.mem_univ _) S
  simp only [hcost c0 hc0, hz, sub_zero] at hsb
  have hfb1 : ∀ S, (∃ c, B.IsFirstBest riskNeutral 0 S true c) ↔ B.psi ≤ B.benefit S := by
    intro S; simpa [riskNeutral] using (hfb S).2.2.1
  have hfb0 : ∀ S, (∃ c, B.IsFirstBest riskNeutral 0 S false c) ↔ B.benefit S ≤ B.psi := by
    intro S; simpa [riskNeutral] using (hfb S).2.2.2
  refine ⟨fun S c hc => ?_, ?_, fun S h => ?_, fun S h1 h2 => ⟨fun e c hc => ?_, fun e c hc => ?_⟩,
    fun h => ?_⟩
  · have hmin : B.IsCostMin (limitedLiability ell) 0 c :=
      ⟨(B.induces_true_iff _ _ _).1 hc.1, fun c' hc' =>
        hc.cost_min c' ((B.induces_true_iff _ _ _).2 hc')⟩
    rw [hcost c hmin]; unfold Binary.llCost; ring
  · rw [lt_max_iff, sub_pos]; simp
  · rw [hfb1]
    refine le_trans ?_ ((hsb S).1.1 h)
    unfold Binary.llCost; linarith [le_max_right (B.llThreshold - ell) 0]
  · cases e
    · exact absurd ((hfb0 S).1 ⟨c, hc⟩) (not_le.2 h1)
    · rfl
  · cases e
    · rfl
    · exact absurd ((hsb S).1.1 ⟨c, hc⟩) (not_le.2 h2)
  · have hlt : B.psi < B.llCost ell := by
      unfold Binary.llCost; rw [max_eq_left (by linarith)]; linarith
    obtain ⟨x, hx1, hx2⟩ := exists_between hlt
    refine ⟨⟨x / B.dp, 0⟩, ?_⟩
    have : B.benefit ⟨x / B.dp, 0⟩ = x := by
      unfold Binary.benefit; rw [sub_zero, mul_div_cancel₀ _ B.dp_pos.ne']
    rw [this]; exact ⟨hx1, hx2⟩

/-- **Appendix 4.1, second case, as printed** (p. 181): the high transfer is written
`-ψ + (1 - π₁) ψ / Δπ`. With it the participation constraint fails; (4.13) is
`ψ + (1 - π₁) ψ / Δπ`. -/
theorem appendix_4_1_printed_false (B : Binary) :
    let c : Pair := ⟨-B.psi + (1 - B.p1) / B.dp * B.psi, -(B.p0 / B.dp) * B.psi⟩
    c.mean B.p1 - B.psi < 0 ∧
      (B.binding 0).hi = B.psi + (1 - B.p1) / B.dp * B.psi := by
  intro c
  have h := B.binding_mean 0
  have h2 : (B.binding 0).hi = B.psi + (1 - B.p1) / B.dp * B.psi := by
    simp only [Binary.binding]; ring
  refine ⟨?_, h2⟩
  have h1 : c.lo = (B.binding 0).lo := (equation_4_12_4_13 B).1.symm
  have h3 : c.hi = (B.binding 0).hi - 2 * B.psi := by rw [h2]; simp only [c]; ring
  have : c.mean B.p1 = (B.binding 0).mean B.p1 - B.p1 * (2 * B.psi) := by
    unfold Pair.mean; rw [h1, h3]; ring
  rw [this, h]
  have := mul_pos B.p1_pos B.psi_pos
  linarith

end Incentives.MoralHazard
