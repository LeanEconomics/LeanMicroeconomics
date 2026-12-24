/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.MultiTaskRiskAverse

/-!
# Which tasks the principal has the agent perform

Laffont and Martimort, Sections 5.3.3-5.3.5 (pp. 204-213), with the inverse utility
`h(u) = u + r u²/2`.

* `TwoTasks.equation_5_62`, `equation_5_63`: the least cost of effort on one task only, among all
  contracts on the four outcomes.
* `TwoTasks.figure_5_7`: the areas of dominance; `TwoTasks.claim_5_noisier`: more noise on task 2
  enlarges the area in which only task 1 is performed.
* `TwoTasks.claim_5_aggregate`: the cost of observing only the aggregate performance.
* `SymTasks.equation_5_45_5_50`: unrelated tasks; `SymTasks.equation_5_51_5_56` and
  `SymTasks.proposition_5_6`: substitutes; `SymTasks.claim_5_economies`: complements.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

variable {r : ℝ} {hr : 0 < r}

/-- One binding incentive constraint: if the covariance with the levels `v` is that of a constant
plus `A ≥ 0` times the score against effort `k'`, and the constraint of `k'` and participation
bind, then `v` has the least cost. -/
theorem quad_isLevelMin_of_score {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {k k' : κ}
    {v : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (hv : E.LevelFeasible (quadUtility r hr) 0 k v)
    (hpsi : 0 ≤ E.psi k)
    (hcov : ∀ w, E.mean k (fun i => v i * w i) =
      E.psi k * E.mean k w + A * (E.mean k w - E.mean k' w))
    (h1 : E.mean k v = E.psi k) (h2 : E.mean k' v = E.psi k') :
    E.IsLevelMin (quadUtility r hr) 0 k v := by
  refine ⟨hv, fun w hw => ?_⟩
  have step : E.mean k (fun i => (quadUtility r hr).h (v i)) +
      ((E.mean k w - E.mean k v) + r * (E.mean k (fun i => v i * w i) -
        E.mean k (fun i => v i * v i))) ≤ E.mean k (fun i => (quadUtility r hr).h (w i)) := by
    rw [← EffortTable.mean_sub, ← EffortTable.mean_sub, ← EffortTable.mean_mul,
      ← EffortTable.mean_add, ← EffortTable.mean_add]
    refine EffortTable.mean_mono _ fun o => ?_
    simp only [quadUtility]
    nlinarith [mul_nonneg hr.le (sq_nonneg (w o - v o))]
  rw [hcov, hcov, h1, h2] at step
  have i1 := hw.2.1 k'
  have i2 := hw.2.2
  have t0 := mul_nonneg (mul_nonneg hr.le hpsi) i2
  have t1 := mul_nonneg (mul_nonneg hr.le hA) (sub_nonneg.2 i1)
  linarith

namespace TwoTasks

variable (T : TwoTasks)

/-- The least cost of effort on task 1 only, (5.62). -/
noncomputable def cost1 (r : ℝ) : ℝ :=
  T.psi1 + r * T.psi1 ^ 2 / 2 + r * T.psi1 ^ 2 * (T.b1 * (1 - T.b1)) / (2 * (T.b1 - T.a1) ^ 2)

/-- The least cost of effort on task 2 only, (5.63). -/
noncomputable def cost2 (r : ℝ) : ℝ :=
  T.psi1 + r * T.psi1 ^ 2 / 2 + r * T.psi1 ^ 2 * (T.b2 * (1 - T.b2)) / (2 * (T.b2 - T.a2) ^ 2)

/-- The least cost of effort on both tasks when they are substitutes, (5.61). -/
noncomputable def costBoth (r : ℝ) : ℝ :=
  T.psi2 + r * T.psi2 ^ 2 / 2 + r * (T.psi2 - T.psi1) ^ 2 / 2 *
    (T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2 + T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2)

/-- The utility levels that induce effort on task 1 only. -/
noncomputable def levels1 (o : Bool × Bool) : ℝ := T.psi1 + T.psi1 / T.info1 * T.score1 o.1

/-- The utility levels that induce effort on task 2 only. -/
noncomputable def levels2 (o : Bool × Bool) : ℝ := T.psi1 + T.psi1 / T.info2 * T.score2 o.2

variable {T}

/-- **Equation (5.62)** (Laffont-Martimort, p. 212): the least cost of effort on task 1 only, among
all contracts on the four outcomes. The payment depends on the outcome of task 1 alone, and the
agent does not want to add or to switch to effort on task 2. -/
theorem equation_5_62 (hl : -(1 / r) ≤ T.psi1 - T.psi1 * (T.b1 / (T.b1 - T.a1))) :
    T.table.IsLevelMin (quadUtility r hr) 0 (true, false) T.levels1 ∧
      T.table.mean (true, false) (fun o => (quadUtility r hr).h (T.levels1 o)) = T.cost1 r := by
  obtain ⟨p1, p2, p3, p4⟩ := T.score1_facts
  have hx := T.info1_pos
  have h1 := T.psi1_pos
  have h2 := T.psi_lt
  have hb := T.b1_pos
  have hb' := sub_pos.2 T.b1_lt
  have hd := sub_pos.2 T.a1_lt
  have hA : 0 < T.psi1 / T.info1 := div_pos h1 hx
  have hAx : T.psi1 / T.info1 * T.info1 = T.psi1 := div_mul_cancel₀ _ hx.ne'
  have hf : T.psi1 / T.info1 * T.score1 false = -(T.psi1 * (T.b1 / (T.b1 - T.a1))) := by
    simp only [score1, info1, Bool.false_eq_true, ite_false]; field_simp
  have ht : 0 < T.score1 true := by simp only [score1, ite_true]; exact div_pos hd hb
  have hmean : ∀ e : Bool × Bool, T.table.mean e T.levels1 =
      T.psi1 + T.psi1 / T.info1 * (T.s1 e.1 * T.score1 true + (1 - T.s1 e.1) * T.score1 false) :=
    fun e => by rw [mean_eq]; simp only [levels1]; ring
  have m1 : ∀ e2, T.table.mean (true, e2) T.levels1 = T.psi1 := fun e2 => by
    rw [hmean]; simp only [s1, ite_true]; rw [p1, p2]; ring
  have m0 : ∀ e2, T.table.mean (false, e2) T.levels1 = 0 := fun e2 => by
    rw [hmean]; simp only [s1, Bool.false_eq_true, ite_false]; rw [p3]; linarith
  have hcov : ∀ w, T.table.mean (true, false) (fun o => T.levels1 o * w o) =
      T.table.psi (true, false) * T.table.mean (true, false) w + T.psi1 / T.info1 *
        (T.table.mean (true, false) w - T.table.mean (false, false) w) := fun w => by
    rw [psi_tf]
    simp only [mean_eq, levels1, s1, s2, ite_true, Bool.false_eq_true, ite_false]
    linear_combination T.psi1 / T.info1 *
      ((T.a2 * w (true, true) + (1 - T.a2) * w (true, false)) * p1 +
        (T.a2 * w (false, true) + (1 - T.a2) * w (false, false)) * p2)
  have hfeas : T.table.LevelFeasible (quadUtility r hr) 0 (true, false) T.levels1 := by
    refine ⟨fun o => ?_, fun k => ?_, ?_⟩
    · refine Set.mem_Ici.2 ?_
      unfold levels1
      cases o.1
      · linarith
      · have := mul_pos hA ht
        have h3 : -(1 / r) < 0 := neg_lt_zero.2 (by positivity)
        linarith
    · obtain ⟨k1, k2⟩ := k
      cases k1 <;> cases k2 <;> simp only [m1, m0, psi_tt, psi_tf, psi_ft, psi_ff] <;> linarith
    · rw [m1, psi_tf]; linarith
  have hmin := quad_isLevelMin_of_score hA.le hfeas h1.le hcov (m1 false) (m0 false)
  refine ⟨hmin, ?_⟩
  have e : (fun o => (quadUtility r hr).h (T.levels1 o)) =
      fun o => T.levels1 o + r / 2 * (T.levels1 o * T.levels1 o) := by
    funext o; simp only [quadUtility]; ring
  rw [e, EffortTable.mean_add, EffortTable.mean_mul, hcov, m1, m0, psi_tf]
  unfold cost1 info1; field_simp; ring

/-- **Equation (5.63)** (Laffont-Martimort, p. 212): the least cost of effort on task 2 only. -/
theorem equation_5_63 (hl : -(1 / r) ≤ T.psi1 - T.psi1 * (T.b2 / (T.b2 - T.a2))) :
    T.table.IsLevelMin (quadUtility r hr) 0 (false, true) T.levels2 ∧
      T.table.mean (false, true) (fun o => (quadUtility r hr).h (T.levels2 o)) = T.cost2 r := by
  obtain ⟨p1, p2, p3, p4⟩ := T.score2_facts
  have hx := T.info2_pos
  have h1 := T.psi1_pos
  have h2 := T.psi_lt
  have hb := T.b2_pos
  have hb' := sub_pos.2 T.b2_lt
  have hd := sub_pos.2 T.a2_lt
  have hA : 0 < T.psi1 / T.info2 := div_pos h1 hx
  have hAx : T.psi1 / T.info2 * T.info2 = T.psi1 := div_mul_cancel₀ _ hx.ne'
  have hf : T.psi1 / T.info2 * T.score2 false = -(T.psi1 * (T.b2 / (T.b2 - T.a2))) := by
    simp only [score2, info2, Bool.false_eq_true, ite_false]; field_simp
  have ht : 0 < T.score2 true := by simp only [score2, ite_true]; exact div_pos hd hb
  have hmean : ∀ e : Bool × Bool, T.table.mean e T.levels2 =
      T.psi1 + T.psi1 / T.info2 * (T.s2 e.2 * T.score2 true + (1 - T.s2 e.2) * T.score2 false) :=
    fun e => by rw [mean_eq]; simp only [levels2]; ring
  have m1 : ∀ e1, T.table.mean (e1, true) T.levels2 = T.psi1 := fun e1 => by
    rw [hmean]; simp only [s2, ite_true]; rw [p1, p2]; ring
  have m0 : ∀ e1, T.table.mean (e1, false) T.levels2 = 0 := fun e1 => by
    rw [hmean]; simp only [s2, Bool.false_eq_true, ite_false]; rw [p3]; linarith
  have hcov : ∀ w, T.table.mean (false, true) (fun o => T.levels2 o * w o) =
      T.table.psi (false, true) * T.table.mean (false, true) w + T.psi1 / T.info2 *
        (T.table.mean (false, true) w - T.table.mean (false, false) w) := fun w => by
    rw [psi_ft]
    simp only [mean_eq, levels2, s1, s2, ite_true, Bool.false_eq_true, ite_false]
    linear_combination T.psi1 / T.info2 *
      ((T.a1 * w (true, true) + (1 - T.a1) * w (false, true)) * p1 +
        (T.a1 * w (true, false) + (1 - T.a1) * w (false, false)) * p2)
  have hfeas : T.table.LevelFeasible (quadUtility r hr) 0 (false, true) T.levels2 := by
    refine ⟨fun o => ?_, fun k => ?_, ?_⟩
    · refine Set.mem_Ici.2 ?_
      unfold levels2
      cases o.2
      · linarith
      · have := mul_pos hA ht
        have h3 : -(1 / r) < 0 := neg_lt_zero.2 (by positivity)
        linarith
    · obtain ⟨k1, k2⟩ := k
      cases k1 <;> cases k2 <;> simp only [m1, m0, psi_tt, psi_tf, psi_ft, psi_ff] <;> linarith
    · rw [m1, psi_ft]; linarith
  have hmin := quad_isLevelMin_of_score hA.le hfeas h1.le hcov (m1 false) (m0 false)
  refine ⟨hmin, ?_⟩
  have e : (fun o => (quadUtility r hr).h (T.levels2 o)) =
      fun o => T.levels2 o + r / 2 * (T.levels2 o * T.levels2 o) := by
    funext o; simp only [quadUtility]; ring
  rw [e, EffortTable.mean_add, EffortTable.mean_mul, hcov, m1, m0, psi_ft]
  unfold cost2 info2; field_simp; ring

/-- No effort costs nothing: the constant utility level `0`. -/
theorem zero_isLevelMin {U : Utility} (hn : U.Normalized) :
    T.table.IsLevelMin U 0 (false, false) (fun _ => 0) ∧
      T.table.mean (false, false) (fun _ => U.h 0) = 0 := by
  have h1 := T.psi1_pos
  have h2 := T.psi2_pos
  have h0 : T.table.mean (false, false) (fun _ => U.h 0) = 0 := by
    rw [EffortTable.mean_const, hn.h_zero]
  have hz : 0 + T.table.psi (false, false) = 0 := by rw [psi_ff, add_zero]
  refine ⟨⟨⟨fun _ => hn.zero_level, fun k => ?_, ?_⟩, fun w hw => ?_⟩, h0⟩
  · rw [EffortTable.mean_const, EffortTable.mean_const]
    obtain ⟨k1, k2⟩ := k
    cases k1 <;> cases k2 <;> simp only [psi_tt, psi_tf, psi_ft, psi_ff] <;> linarith
  · rw [EffortTable.mean_const, psi_ff, sub_zero]
  · have := EffortTable.cost_ge_firstBest hw (by rw [hz]; exact hn.zero_level)
    rw [hz, hn.h_zero] at this
    exact h0.le.trans this

/-- The principal's return with asymmetric tasks. -/
def ret (S1 S2 : Pair) (o : Bool × Bool) : ℝ := S1.toFun o.1 + S2.toFun o.2

theorem mean_ret (S1 S2 : Pair) (e : Bool × Bool) :
    T.table.mean e (ret S1 S2) = S1.mean T.a1 + S2.mean T.a2 +
      ((if e.1 then (T.b1 - T.a1) * (S1.hi - S1.lo) else 0) +
        if e.2 then (T.b2 - T.a2) * (S2.hi - S2.lo) else 0) := by
  rw [mean_eq]
  obtain ⟨e1, e2⟩ := e
  cases e1 <;> cases e2 <;>
    simp only [ret, Pair.toFun, s1, s2, Pair.mean, ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- The condition on the lowest utility for two efforts implies those for one effort. -/
theorem lowest_one (hs : 2 * T.psi1 ≤ T.psi2)
    (hl : -(1 / r) ≤ T.psi2 - (T.psi2 - T.psi1) *
      (T.b1 / (T.b1 - T.a1) + T.b2 / (T.b2 - T.a2))) :
    -(1 / r) ≤ T.psi1 - T.psi1 * (T.b1 / (T.b1 - T.a1)) ∧
      -(1 / r) ≤ T.psi1 - T.psi1 * (T.b2 / (T.b2 - T.a2)) := by
  have g1 : 1 ≤ T.b1 / (T.b1 - T.a1) := by
    rw [le_div_iff₀ (sub_pos.2 T.a1_lt)]; linarith [T.a1_nonneg]
  have g2 : 1 ≤ T.b2 / (T.b2 - T.a2) := by
    rw [le_div_iff₀ (sub_pos.2 T.a2_lt)]; linarith [T.a2_nonneg]
  have h1 := T.psi_lt
  have k1 := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 g1)
  have k2 := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 g2)
  have k3 := mul_nonneg (by linarith : 0 ≤ T.psi2 - 2 * T.psi1) (by linarith :
    0 ≤ T.b1 / (T.b1 - T.a1))
  have k4 := mul_nonneg (by linarith : 0 ≤ T.psi2 - 2 * T.psi1) (by linarith :
    0 ≤ T.b2 / (T.b2 - T.a2))
  constructor <;> nlinarith

/-- **Diseconomies of scope**: for substitutes the cost of both efforts exceeds the sum of the
costs of one, `C₂^SB > C¹ + C²` (p. 212). -/
theorem costBoth_gt (hr : 0 < r) (hs : 2 * T.psi1 < T.psi2) :
    T.cost1 r + T.cost2 r < T.costBoth r := by
  have h1 := T.psi1_pos
  have g1 : 0 < T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2 :=
    div_pos (mul_pos T.b1_pos (sub_pos.2 T.b1_lt)) (pow_pos (sub_pos.2 T.a1_lt) 2)
  have g2 : 0 < T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2 :=
    div_pos (mul_pos T.b2_pos (sub_pos.2 T.b2_lt)) (pow_pos (sub_pos.2 T.a2_lt) 2)
  have e1 : T.cost1 r = T.psi1 + r * T.psi1 ^ 2 / 2 +
      r / 2 * T.psi1 ^ 2 * (T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2) := by
    have := (sub_pos.2 T.a1_lt).ne'
    unfold cost1; field_simp
  have e2 : T.cost2 r = T.psi1 + r * T.psi1 ^ 2 / 2 +
      r / 2 * T.psi1 ^ 2 * (T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2) := by
    have := (sub_pos.2 T.a2_lt).ne'
    unfold cost2; field_simp
  rw [e1, e2, costBoth]
  set u := T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2
  set v := T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2
  have q1 : T.psi1 ^ 2 < (T.psi2 - T.psi1) ^ 2 := by nlinarith
  have q2 : (2 * T.psi1) ^ 2 < T.psi2 ^ 2 := by nlinarith
  have k1 := mul_pos (mul_pos hr (sub_pos.2 q1)) (add_pos g1 g2)
  have k2 := mul_pos hr (sub_pos.2 q2)
  have k3 := mul_pos hr (pow_pos h1 2)
  linarith

/-- **Figure 5.7** (Laffont-Martimort, pp. 212-213): the areas of dominance for substitute tasks,
as a function of the benefits `B¹ = Δπ¹ ΔS¹` and `B² = Δπ² ΔS²`, among all efforts and contracts.
The point `A` is `(C¹, C²)` and the point `B` is `(C₂ - C², C₂ - C¹)`. -/
theorem figure_5_7 (hs : 2 * T.psi1 < T.psi2)
    (hl : -(1 / r) ≤ T.psi2 - (T.psi2 - T.psi1) *
      (T.b1 / (T.b1 - T.a1) + T.b2 / (T.b2 - T.a2))) (S1 S2 : Pair) :
    let B1 := (T.b1 - T.a1) * (S1.hi - S1.lo)
    let B2 := (T.b2 - T.a2) * (S2.hi - S2.lo)
    ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (true, true) t) ↔
        T.costBoth r - T.cost2 r ≤ B1 ∧ T.costBoth r - T.cost1 r ≤ B2) ∧
      ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (true, false) t) ↔
        T.cost1 r ≤ B1 ∧ B2 ≤ T.costBoth r - T.cost1 r ∧ T.cost1 r - T.cost2 r ≤ B1 - B2) ∧
      ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (false, true) t) ↔
        T.cost2 r ≤ B2 ∧ B1 ≤ T.costBoth r - T.cost2 r ∧ B1 - B2 ≤ T.cost1 r - T.cost2 r) ∧
      ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (false, false) t) ↔
        B1 ≤ T.cost1 r ∧ B2 ≤ T.cost2 r) := by
  intro B1 B2
  obtain ⟨hl1, hl2⟩ := T.lowest_one hs.le hl
  obtain ⟨a1, a2⟩ := T.equation_5_62 (hr := hr) hl1
  obtain ⟨b1, b2⟩ := T.equation_5_63 (hr := hr) hl2
  obtain ⟨c1, -, c2, -⟩ := T.proposition_5_7 (r := r) (hr := hr) hs rfl (by
    simp only [Bool.false_eq_true, ite_false]; linarith)
  obtain ⟨d1, d2⟩ := T.zero_isLevelMin (quadUtility_normalized hr)
  have hgt := T.costBoth_gt hr hs
  let v : Bool × Bool → Bool × Bool → ℝ := fun e =>
    if e = (true, true) then fun o => T.psi2 + (T.psi2 - T.psi1) *
      ((if o.1 then (1 - T.b1) / (T.b1 - T.a1) else -(T.b1 / (T.b1 - T.a1))) +
        if o.2 then (1 - T.b2) / (T.b2 - T.a2) else -(T.b2 / (T.b2 - T.a2)))
    else if e = (true, false) then T.levels1 else if e = (false, true) then T.levels2
    else fun _ => 0
  have hv : ∀ e, T.table.IsLevelMin (quadUtility r hr) 0 e (v e) := by
    rintro ⟨e1, e2⟩
    cases e1 <;> cases e2
    · simpa [v] using d1
    · simpa [v] using b1
    · simpa [v] using a1
    · simpa [v] using c1
  have ht : ∀ e, T.table.IsCostMin (quadUtility r hr) 0 e
      (fun o => (quadUtility r hr).h (v e o)) := fun e =>
    (EffortTable.isLevelMin_iff (hv e).1.1).2 (hv e)
  have hiff := fun k => EffortTable.secondBest_iff (fun e _ => ht e) (ret S1 S2) k
  have hf : ∀ e, (∃ s, T.table.Induces (quadUtility r hr) 0 e s) := fun e => ⟨_, (ht e).1⟩
  have m2 : T.table.mean (true, true) (fun o => (quadUtility r hr).h (v (true, true) o)) =
    T.costBoth r := by unfold costBoth; simpa [v] using c2
  have m1 : T.table.mean (true, false) (fun o => (quadUtility r hr).h (v (true, false) o)) =
    T.cost1 r := by simpa [v] using a2
  have m1' : T.table.mean (false, true) (fun o => (quadUtility r hr).h (v (false, true) o)) =
    T.cost2 r := by simpa [v] using b2
  have m0 : T.table.mean (false, false) (fun o => (quadUtility r hr).h (v (false, false) o)) =
    0 := by simpa [v] using d2
  simp only [hf, true_and, forall_const] at hiff
  simp only [hiff, mean_ret, Prod.forall, Bool.forall_bool, m2, m1, m1', m0, ite_true,
    Bool.false_eq_true, ite_false]
  change (_ ↔ _ ≤ B1 ∧ _ ≤ B2) ∧ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **A noisier second task** (Laffont-Martimort, p. 213). Let `T'` differ from `T` only by a larger
variance of the outcome of task 2, with the same effect `Δπ²` of effort. Then the cost of both
efforts increases by more than the cost of effort on task 2 alone; wherever effort on task 1 alone
is optimal it stays so, and wherever both efforts are optimal after the change they were so before.
The areas change strictly: the thresholds of both comparisons move. -/
theorem claim_5_noisier (hr : 0 < r) {T' : TwoTasks} (hs : 2 * T.psi1 < T.psi2)
    (ha1 : T'.a1 = T.a1) (hb1 : T'.b1 = T.b1) (h1 : T'.psi1 = T.psi1) (h2 : T'.psi2 = T.psi2)
    (hd : T'.b2 - T'.a2 = T.b2 - T.a2) (hn : T.b2 * (1 - T.b2) < T'.b2 * (1 - T'.b2)) :
    T'.cost1 r = T.cost1 r ∧ T.cost2 r < T'.cost2 r ∧
      T'.cost2 r - T.cost2 r < T'.costBoth r - T.costBoth r ∧
      ∀ B1 B2 : ℝ,
        ((T.cost1 r ≤ B1 ∧ B2 ≤ T.costBoth r - T.cost1 r ∧ T.cost1 r - T.cost2 r ≤ B1 - B2) →
          T'.cost1 r ≤ B1 ∧ B2 ≤ T'.costBoth r - T'.cost1 r ∧
            T'.cost1 r - T'.cost2 r ≤ B1 - B2) ∧
        ((T'.costBoth r - T'.cost2 r ≤ B1 ∧ T'.costBoth r - T'.cost1 r ≤ B2) →
          T.costBoth r - T.cost2 r ≤ B1 ∧ T.costBoth r - T.cost1 r ≤ B2) := by
  have hdp : 0 < (T.b2 - T.a2) ^ 2 := pow_pos (sub_pos.2 T.a2_lt) 2
  set k := (T'.b2 * (1 - T'.b2) - T.b2 * (1 - T.b2)) / (T.b2 - T.a2) ^ 2 with hk
  have hkpos : 0 < k := div_pos (sub_pos.2 hn) hdp
  have e0 : T'.cost1 r = T.cost1 r := by unfold cost1; rw [ha1, hb1, h1]
  have e1 : T'.cost2 r - T.cost2 r = r / 2 * T.psi1 ^ 2 * k := by
    unfold cost2; rw [hd, h1, hk]; field_simp; ring
  have e2 : T'.costBoth r - T.costBoth r = r / 2 * (T.psi2 - T.psi1) ^ 2 * k := by
    unfold costBoth; rw [hd, h1, h2, ha1, hb1, hk]; field_simp; ring
  have q1 : T.psi1 ^ 2 < (T.psi2 - T.psi1) ^ 2 := by nlinarith [T.psi1_pos]
  have k1 : 0 < r / 2 * T.psi1 ^ 2 * k :=
    mul_pos (mul_pos (by linarith) (pow_pos T.psi1_pos 2)) hkpos
  have k2 := mul_pos (mul_pos (by linarith : 0 < r / 2) (sub_pos.2 q1)) hkpos
  have k3 : r / 2 * T.psi1 ^ 2 * k < r / 2 * (T.psi2 - T.psi1) ^ 2 * k := by linarith
  refine ⟨e0, by linarith, by linarith, fun B1 B2 => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

/-- **Aggregate measures of performance** (Laffont-Martimort, p. 211). At the optimum the two
intermediate utility levels differ by `Δψ (1/Δπ¹ - 1/Δπ²)`. So a contract that cannot distinguish
which task succeeded reaches the least cost only if `Δπ¹ = Δπ²`; otherwise every such contract that
induces both efforts costs strictly more. -/
theorem claim_5_aggregate (hs : 2 * T.psi1 < T.psi2) {v : Bool × Bool → ℝ}
    (hv : v = fun o => T.psi2 + (T.psi2 - T.psi1) *
      ((if o.1 then (1 - T.b1) / (T.b1 - T.a1) else -(T.b1 / (T.b1 - T.a1))) +
        if o.2 then (1 - T.b2) / (T.b2 - T.a2) else -(T.b2 / (T.b2 - T.a2))))
    (hl : -(1 / r) ≤ v (false, false)) :
    v (true, false) - v (false, true) =
        (T.psi2 - T.psi1) * (1 / (T.b1 - T.a1) - 1 / (T.b2 - T.a2)) ∧
      (v (true, false) = v (false, true) ↔ T.b1 - T.a1 = T.b2 - T.a2) ∧
      (T.b1 - T.a1 < T.b2 - T.a2 → v (false, true) < v (true, false)) ∧
      (T.b1 - T.a1 ≠ T.b2 - T.a2 → ∀ w, T.table.LevelFeasible (quadUtility r hr) 0 (true, true) w →
        w (true, false) = w (false, true) →
          T.costBoth r < T.table.mean (true, true) fun o => (quadUtility r hr).h (w o)) := by
  obtain ⟨g1, g2, g3, -⟩ := T.proposition_5_7 (r := r) (hr := hr) hs hv hl
  have d1 := sub_pos.2 T.a1_lt
  have d2 := sub_pos.2 T.a2_lt
  have hD := sub_pos.2 T.psi_lt
  have e : v (true, false) - v (false, true) =
      (T.psi2 - T.psi1) * (1 / (T.b1 - T.a1) - 1 / (T.b2 - T.a2)) := by
    rw [hv]; simp only [ite_true, Bool.false_eq_true, ite_false]; field_simp; ring
  have e2 : v (true, false) = v (false, true) ↔ T.b1 - T.a1 = T.b2 - T.a2 := by
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hD.ne', sub_eq_zero,
      one_div, one_div, inv_inj]
  refine ⟨e, e2, fun h => ?_, fun hne w hw hww => ?_⟩
  · have := mul_pos hD (sub_pos.2 (one_div_lt_one_div_of_lt d1 h))
    linarith
  · have h1 := g1.2 w hw
    rw [g3] at h1
    refine lt_of_le_of_ne h1 fun heq => hne (e2.1 ?_)
    have h2 := g2 w ⟨hw, fun w' hw' => by
      rw [← heq]; have := g1.2 w' hw'; rwa [g3] at this⟩
    rw [← h2]; exact hww

/-- The numbers of `figure_5_7_instance`: task 2 has the same effect of effort as task 1 and a
probability of success `q` with effort. -/
noncomputable def asymExample (q : ℝ) (h1 : 1 / 4 ≤ q) (h2 : q < 1) : TwoTasks where
  a1 := 1 / 4
  b1 := 1 / 2
  a2 := q - 1 / 4
  b2 := q
  psi1 := 1
  psi2 := 3
  a1_nonneg := by norm_num
  a1_lt := by norm_num
  b1_lt := by norm_num
  a2_nonneg := by linarith
  a2_lt := by linarith
  b2_lt := h2
  psi1_pos := by norm_num
  psi_lt := by norm_num

/-- The assumptions of Figure 5.7 and of the comparison with a noisier second task hold for
`π₁² = 3/4` and `π₁² = 1/2`, with `r = 1/100`. -/
theorem figure_5_7_instance :
    let T := asymExample (3 / 4) (by norm_num) (by norm_num)
    let T' := asymExample (1 / 2) (by norm_num) (by norm_num)
    2 * T.psi1 < T.psi2 ∧
      -(1 / (1 / 100 : ℝ)) ≤ T.psi2 - (T.psi2 - T.psi1) *
        (T.b1 / (T.b1 - T.a1) + T.b2 / (T.b2 - T.a2)) ∧
      T'.b2 - T'.a2 = T.b2 - T.a2 ∧ T.b2 * (1 - T.b2) < T'.b2 * (1 - T'.b2) := by
  simp only [asymExample]
  norm_num

end TwoTasks

namespace SymTasks

variable (M : SymTasks)

/-- The agency cost per task, `r ψ₁² π₁ (1 - π₁)/(2 Δπ²)`, of (5.47). -/
noncomputable def agency (r : ℝ) : ℝ := r * M.psi1 ^ 2 * (M.p1 * (1 - M.p1)) / (2 * M.dp ^ 2)

variable {M}

/-- **The second-best efforts for symmetric tasks** in all regimes: the least costs are
`h(ψ₁) + r ψ₁² π₁ (1 - π₁)/(2 Δπ²)` for one effort, (5.47)-(5.48), and that of `optLevels` for two;
both efforts are optimal iff `Δπ ΔS ≥ max(C₂/2, C₂ - C₁)`, one iff `C₁ ≤ Δπ ΔS ≤ C₂ - C₁`. -/
theorem quad_second_best (hl : -(1 / r) ≤ M.optLevels (false, false))
    (hl1 : -(1 / r) ≤ M.psi1 - M.psi1 * (M.p1 / M.dp)) (S : Pair) :
    let C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    let C1 := (quadUtility r hr).h M.psi1 + M.agency r
    ((∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, true) s) ↔
        max (C2 / 2) (C2 - C1) ≤ M.dp * (S.hi - S.lo)) ∧
      ((∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, false) s) ↔
        C1 ≤ M.dp * (S.hi - S.lo) ∧ M.dp * (S.hi - S.lo) ≤ C2 - C1) ∧
      ((∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (false, false) s) ↔
        M.dp * (S.hi - S.lo) ≤ min C1 (C2 / 2)) := by
  intro C2 C1
  obtain ⟨a1, a2⟩ := M.two.equation_5_62 (hr := hr) hl1
  obtain ⟨b1, b2⟩ := M.two.equation_5_63 (hr := hr) hl1
  have c1 := (M.proposition_5_5 (hr := hr) hl).1
  obtain ⟨d1, d2⟩ := M.two.zero_isLevelMin (quadUtility_normalized hr)
  have e1 : M.two.cost1 r = C1 := rfl
  have e2 : M.two.cost2 r = C1 := rfl
  let v : Bool × Bool → Bool × Bool → ℝ := fun e =>
    if e = (true, true) then M.optLevels
    else if e = (true, false) then M.two.levels1 else if e = (false, true) then M.two.levels2
    else fun _ => 0
  have hv : ∀ e, M.table.IsLevelMin (quadUtility r hr) 0 e (v e) := by
    rintro ⟨e1, e2⟩
    cases e1 <;> cases e2
    · simpa [v] using d1
    · simpa [v] using b1
    · simpa [v] using a1
    · simpa [v] using c1
  refine second_best_choice (t := fun e o => (quadUtility r hr).h (v e o))
    (fun e => (EffortTable.isLevelMin_iff (hv e).1.1).2 (hv e)) ?_ ?_ ?_ ?_ S
  · simp [v, C2]
  · rw [← e1, ← a2]; simp [v]
  · rw [← e2, ← b2]; simp [v]
  · simpa [v] using d2

/-- **Equations (5.45)-(5.50)** (Laffont-Martimort, pp. 204-205): technologically unrelated tasks,
`ψ₂ = 2 ψ₁`. The first-best costs show participation diseconomies of scope, `C₂^FB = 2 C₁^FB +
r ψ₁²`; the second-best thresholds are the first-best ones plus the agency cost of one task, so that
the range of benefits with one effort has the same length `r ψ₁²`. -/
theorem equation_5_45_5_50 (h : M.psi2 = 2 * M.psi1) :
    let C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    let C1 := (quadUtility r hr).h M.psi1 + M.agency r
    let F2 := (quadUtility r hr).h M.psi2
    let F1 := (quadUtility r hr).h M.psi1
    F1 = M.psi1 + r * M.psi1 ^ 2 / 2 ∧ F2 - F1 = M.psi1 + 3 * r * M.psi1 ^ 2 / 2 ∧
      F2 - 2 * F1 = r * M.psi1 ^ 2 ∧ C2 = F2 + 2 * M.agency r ∧
      C2 - C1 = F2 - F1 + M.agency r ∧ C2 - 2 * C1 = F2 - 2 * F1 := by
  intro C2 C1 F2 F1
  have hd := M.dp_pos
  have e2 : C2 = F2 + 2 * M.agency r := by
    have := (M.equation_5_124_5_126 (hr := hr)).1 h.ge
    simp only [C2, this, F2, quadUtility, agency, h]
    field_simp; ring
  have e1 : C1 = F1 + M.agency r := rfl
  have f1 : F1 = M.psi1 + r * M.psi1 ^ 2 / 2 := rfl
  have f2 : F2 = 2 * M.psi1 + r * (2 * M.psi1) ^ 2 / 2 := by simp only [F2, h, quadUtility]
  refine ⟨f1, ?_, ?_, e2, ?_, ?_⟩ <;> linarith

/-- **Equations (5.51)-(5.56)** (Laffont-Martimort, pp. 206-207): substitutes. The first-best range
of benefits with one effort is nonempty by (5.52); the incremental cost of the second effort is
(5.54), above the cost (5.55) of the first; and the agency part of the incremental cost exceeds the
agency cost of one effort, (5.56), iff `ψ₂ > 2 ψ₁`. In the printed (5.55) and (5.56) the terms
`ψ²/2` stand for `ψ₁²/2`. -/
theorem equation_5_51_5_56 (h : 2 * M.psi1 < M.psi2) :
    let C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    let C1 := (quadUtility r hr).h M.psi1 + M.agency r
    let F2 := (quadUtility r hr).h M.psi2
    let F1 := (quadUtility r hr).h M.psi1
    2 * F1 < F2 ∧ C2 = F2 + r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 ∧
      C2 - C1 = F2 - F1 + r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
        ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) ∧
      C1 < C2 - C1 ∧ M.agency r < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
        ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) := by
  intro C2 C1 F2 F1
  have hd := M.dp_pos
  have h1 := M.psi1_pos
  have hk : 0 < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 :=
    div_pos (mul_pos hr (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))) (pow_pos hd 2)
  have e2 : C2 = F2 + r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 :=
    (M.equation_5_124_5_126 (hr := hr)).1 h.le
  have ea : M.agency r = r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 * (M.psi1 ^ 2 / 2) := by
    unfold agency; field_simp
  have e1 : C1 = F1 + M.agency r := rfl
  have f1 : F1 = M.psi1 + r * M.psi1 ^ 2 / 2 := rfl
  have f2 : F2 = M.psi2 + r * M.psi2 ^ 2 / 2 := rfl
  have q1 : M.psi1 ^ 2 < (M.psi2 - M.psi1) ^ 2 := by nlinarith
  have q2 : (2 * M.psi1) ^ 2 < M.psi2 ^ 2 := by nlinarith
  have k1 := mul_pos hr (sub_pos.2 q2)
  have k2 := mul_pos hr (pow_pos h1 2)
  have hF : 2 * F1 < F2 := by rw [f1, f2]; linarith
  have e3 : r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 =
      r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 * (M.psi2 - M.psi1) ^ 2 := by ring
  have hag : M.agency r < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
      ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) := by
    rw [ea]; exact mul_lt_mul_of_pos_left (by linarith) hk
  have e4 : C2 - C1 = F2 - F1 + r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
      ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) := by
    rw [e2, e1, e3, ea]; ring
  exact ⟨hF, e2, e4, by rw [e4, e1]; linarith, hag⟩

/-- **Equation (5.56)**: the agency diseconomy of scope appears if and only if the tasks are
substitutes. -/
theorem equation_5_56_iff (hr : 0 < r) :
    M.agency r < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
      ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) ↔ 2 * M.psi1 < M.psi2 := by
  have hd := M.dp_pos
  have hk : 0 < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 :=
    div_pos (mul_pos hr (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))) (pow_pos hd 2)
  have ea : M.agency r = r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 * (M.psi1 ^ 2 / 2) := by
    unfold agency; field_simp
  rw [ea, mul_lt_mul_iff_right₀ hk]
  have h1 := M.psi1_pos
  have h2 := M.psi_lt
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Proposition 5.6** (Laffont-Martimort, p. 208). For substitutes, under moral hazard, the
principal induces both efforts for fewer benefits than in the first best: whenever both efforts are
second-best optimal they are first-best optimal, and there are benefits for which they are
first-best but not second-best optimal. The range of benefits with one effort is longer than in the
first best. -/
theorem proposition_5_6 (h : 2 * M.psi1 < M.psi2)
    (hl : -(1 / r) ≤ M.optLevels (false, false)) :
    (∀ S, (∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, true) s) →
        ∃ s, M.table.IsFirstBest (quadUtility r hr) 0 (ret S) (true, true) s) ∧
      (∃ S, (∃ s, M.table.IsFirstBest (quadUtility r hr) 0 (ret S) (true, true) s) ∧
        ¬ ∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, true) s) ∧
      (quadUtility r hr).h M.psi2 - 2 * (quadUtility r hr).h M.psi1 <
        (M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)) -
          2 * ((quadUtility r hr).h M.psi1 + M.agency r) := by
  have hd := M.dp_pos
  have hr0 : -(1 / r) < 0 := neg_lt_zero.2 (by positivity)
  have l1 : M.psi1 ∈ (quadUtility r hr).levels := Set.mem_Ici.2 (by linarith [M.psi1_pos])
  have l2 : M.psi2 ∈ (quadUtility r hr).levels := Set.mem_Ici.2 (by linarith [M.psi2_pos])
  have hl1 : -(1 / r) ≤ M.psi1 - M.psi1 * (M.p1 / M.dp) := by
    refine (M.two.lowest_one h.le ?_).1
    rw [M.equation_5_111_5_113 h.le, sym_ff] at hl
    refine hl.trans (le_of_eq ?_)
    simp only [two, dp]; ring
  obtain ⟨a, b, c, d, e⟩ := M.equation_5_51_5_56 (hr := hr) h
  have hF := fun S => (M.first_best_choice (quadUtility_normalized hr) l1 l2 S).1
  have hS := fun S => (M.quad_second_best (hr := hr) hl hl1 S).1
  have hag : 0 < M.agency r := div_pos (mul_pos (mul_pos hr (pow_pos M.psi1_pos 2))
    (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))) (by positivity)
  set C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
  set F2 := (quadUtility r hr).h M.psi2
  set F1 := (quadUtility r hr).h M.psi1
  refine ⟨fun S hs => (hF S).2 ?_, ⟨⟨(F2 - F1) / M.dp, 0⟩, (hF _).2 ?_, fun hs => ?_⟩, by linarith⟩
  · have h1 := (max_le_iff.1 ((hS S).1 hs)).2
    exact max_le (by linarith) (by linarith)
  · rw [sub_zero, mul_div_cancel₀ _ hd.ne']
    exact max_le (by linarith) le_rfl
  · have h1 := (max_le_iff.1 ((hS _).1 hs)).2
    rw [sub_zero, mul_div_cancel₀ _ hd.ne'] at h1
    linarith

/-- **The remark on complements** (Laffont-Martimort, p. 208): for `ψ₂ < 2 ψ₁`, in both regimes of
Proposition 5.5, the agency cost of inducing both efforts is below twice that of one effort. -/
theorem claim_5_economies (h : M.psi2 < 2 * M.psi1) :
    (M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)) -
      (quadUtility r hr).h M.psi2 < 2 * M.agency r := by
  have hx := M.info_pos
  have h1 := M.psi1_pos
  have h2 := M.psi_lt
  have hd := M.dp_pos
  have hq : 0 < M.p1 * (1 - M.p1) := mul_pos M.p1_pos (sub_pos.2 M.p1_lt)
  have hC : (M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)) =
      M.psi2 + r * M.psi2 ^ 2 / 2 + r / 2 * (M.optA ^ 2 * M.info + M.optA ^ 2 * M.info +
        M.optB ^ 2 * (M.info * M.info)) := TwoTasks.contract_cost _ _ _ _
  have hF : (quadUtility r hr).h M.psi2 = M.psi2 + r * M.psi2 ^ 2 / 2 := rfl
  have ea : 2 * M.agency r = r / 2 * (2 * M.psi1 ^ 2 / M.info) := by
    have := M.p1_pos.ne'
    have := (sub_pos.2 M.p1_lt).ne'
    unfold agency info; field_simp
  rw [hC, hF, ea, add_sub_cancel_left]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  rw [lt_div_iff₀ hx]
  rcases le_or_gt ((M.info + 2) * M.psi1) ((M.info + 1) * M.psi2) with h3 | h3
  · obtain ⟨a, b⟩ := M.opt_cases.2.1 h3 h
    rw [a, b]
    generalize M.info = x at *
    have e : (((M.psi2 - M.psi1) / x) ^ 2 * x + ((M.psi2 - M.psi1) / x) ^ 2 * x +
        ((M.psi2 - 2 * M.psi1) / x ^ 2) ^ 2 * (x * x)) * x =
        2 * (M.psi2 - M.psi1) ^ 2 + (M.psi2 - 2 * M.psi1) ^ 2 / x := by field_simp; ring
    rw [e]
    have k1 : (2 * M.psi1 - M.psi2) * (x + 1) ≤ x * M.psi1 := by linarith
    have k2 : (M.psi2 - 2 * M.psi1) ^ 2 / x ≤ (2 * M.psi1 - M.psi2) * M.psi1 := by
      rw [div_le_iff₀ hx]
      have hp : 0 < 2 * M.psi1 - M.psi2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left k1 hp.le, mul_pos hp hp, mul_pos (mul_pos hp hp) hx]
    nlinarith
  · obtain ⟨a, b⟩ := M.opt_cases.2.2 h3
    rw [a, b]
    generalize M.info = x at *
    have e : ((M.psi2 / (x * (x + 2))) ^ 2 * x + (M.psi2 / (x * (x + 2))) ^ 2 * x +
        (-(M.psi2 / (x * (x + 2)))) ^ 2 * (x * x)) * x = M.psi2 ^ 2 / (x + 2) := by
      field_simp; ring
    rw [e, div_lt_iff₀ (by linarith)]
    have := mul_pos hx (pow_pos h1 2)
    nlinarith

end SymTasks

end Incentives.MoralHazardConstraints
