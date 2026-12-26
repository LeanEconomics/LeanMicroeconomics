/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.MultiTask
import IncentivesMoralHazard.Quadratic

/-!
# Two tasks with a risk-averse agent

Laffont and Martimort, Section 5.3.3 and 5.3.4, Appendices 5.1-5.3 (pp. 201-210 and 227-230): the
optimal contract that induces effort on both tasks, for the inverse utility `h(u) = u + r u²/2`.

* `TwoTasks.contract`: every profile of utility levels on the four outcomes is a constant, plus a
  multiple of the score of each task, plus a multiple of the product of the scores.
* `TwoTasks.contract_isLevelMin`: the sufficient conditions, with the multipliers written in terms
  of the coefficients of the scores; `TwoTasks.contract_cost`.
* `TwoTasks.proposition_5_7`: asymmetric substitutes, with (5.61) and (5.131)-(5.136).
* `SymTasks.proposition_5_5`: the three regimes and their exact boundaries;
  `SymTasks.equation_5_111_5_113`, `equation_5_118_5_120`, `equation_5_124`, `equation_5_126`.

The levels of utility must lie in the domain `u ≥ -1/r` on which `h` increases. The lowest one is
paid after two failures, so this is one condition on the parameters; the book does not state it.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

namespace TwoTasks

variable (T : TwoTasks)

/-- The score of the outcome of task 1: one minus the likelihood ratio of no effort to effort. -/
noncomputable def score1 (o : Bool) : ℝ :=
  if o then (T.b1 - T.a1) / T.b1 else -((T.b1 - T.a1) / (1 - T.b1))

/-- The score of the outcome of task 2. -/
noncomputable def score2 (o : Bool) : ℝ :=
  if o then (T.b2 - T.a2) / T.b2 else -((T.b2 - T.a2) / (1 - T.b2))

/-- The variance of the score of task 1, `(Δπ¹)²/(π₁¹ (1 - π₁¹))`: how informative the outcome of
this task is. -/
noncomputable def info1 : ℝ := (T.b1 - T.a1) ^ 2 / (T.b1 * (1 - T.b1))

/-- The variance of the score of task 2. -/
noncomputable def info2 : ℝ := (T.b2 - T.a2) ^ 2 / (T.b2 * (1 - T.b2))

/-- The profile of utility levels with mean `m` and coefficients `A1`, `A2`, `B` on the scores of
the two tasks and on their product. -/
noncomputable def contract (m A1 A2 B : ℝ) (o : Bool × Bool) : ℝ :=
  m + A1 * T.score1 o.1 + A2 * T.score2 o.2 + B * (T.score1 o.1 * T.score2 o.2)

variable {T}

theorem info1_pos : 0 < T.info1 :=
  div_pos (pow_pos (sub_pos.2 T.a1_lt) 2) (mul_pos T.b1_pos (sub_pos.2 T.b1_lt))

theorem info2_pos : 0 < T.info2 :=
  div_pos (pow_pos (sub_pos.2 T.a2_lt) 2) (mul_pos T.b2_pos (sub_pos.2 T.b2_lt))

theorem score1_facts : T.b1 * T.score1 true = T.b1 - T.a1 ∧
    (1 - T.b1) * T.score1 false = -(T.b1 - T.a1) ∧
    T.a1 * T.score1 true + (1 - T.a1) * T.score1 false = -T.info1 ∧
    T.b1 * T.score1 true ^ 2 + (1 - T.b1) * T.score1 false ^ 2 = T.info1 := by
  have h1 := T.b1_pos.ne'
  have h2 := (sub_pos.2 T.b1_lt).ne'
  simp only [score1, info1, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem score2_facts : T.b2 * T.score2 true = T.b2 - T.a2 ∧
    (1 - T.b2) * T.score2 false = -(T.b2 - T.a2) ∧
    T.a2 * T.score2 true + (1 - T.a2) * T.score2 false = -T.info2 ∧
    T.b2 * T.score2 true ^ 2 + (1 - T.b2) * T.score2 false ^ 2 = T.info2 := by
  have h1 := T.b2_pos.ne'
  have h2 := (sub_pos.2 T.b2_lt).ne'
  simp only [score2, info2, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The agent's expected utility levels from a contract under the four effort pairs. -/
theorem mean_contract (m A1 A2 B : ℝ) :
    T.table.mean (true, true) (T.contract m A1 A2 B) = m ∧
      T.table.mean (false, true) (T.contract m A1 A2 B) = m - A1 * T.info1 ∧
      T.table.mean (true, false) (T.contract m A1 A2 B) = m - A2 * T.info2 ∧
      T.table.mean (false, false) (T.contract m A1 A2 B) =
        m - A1 * T.info1 - A2 * T.info2 + B * (T.info1 * T.info2) := by
  have key : ∀ e : Bool × Bool, T.table.mean e (T.contract m A1 A2 B) =
      m + A1 * (T.s1 e.1 * T.score1 true + (1 - T.s1 e.1) * T.score1 false) +
        A2 * (T.s2 e.2 * T.score2 true + (1 - T.s2 e.2) * T.score2 false) +
        B * ((T.s1 e.1 * T.score1 true + (1 - T.s1 e.1) * T.score1 false) *
          (T.s2 e.2 * T.score2 true + (1 - T.s2 e.2) * T.score2 false)) := fun e => by
    rw [mean_eq]; simp only [contract]; ring
  obtain ⟨p1, p2, p3, -⟩ := T.score1_facts
  obtain ⟨q1, q2, q3, -⟩ := T.score2_facts
  have p4 : T.b1 * T.score1 true + (1 - T.b1) * T.score1 false = 0 := by rw [p1, p2]; ring
  have q4 : T.b2 * T.score2 true + (1 - T.b2) * T.score2 false = 0 := by rw [q1, q2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp only [s1, s2, ite_true, Bool.false_eq_true, ite_false, p3, p4, q3, q4] <;> ring

/-- The covariance of a contract with any profile `w`, from the likelihood ratios. -/
theorem mean_contract_mul (m A1 A2 B : ℝ) (w : Bool × Bool → ℝ) :
    T.table.mean (true, true) (fun o => T.contract m A1 A2 B o * w o) =
      m * T.table.mean (true, true) w +
        A1 * (T.table.mean (true, true) w - T.table.mean (false, true) w) +
        A2 * (T.table.mean (true, true) w - T.table.mean (true, false) w) +
        B * (T.table.mean (true, true) w - T.table.mean (false, true) w -
          T.table.mean (true, false) w + T.table.mean (false, false) w) := by
  obtain ⟨p1, p2, -⟩ := T.score1_facts
  obtain ⟨q1, q2, -⟩ := T.score2_facts
  simp only [mean_eq, contract, s1, s2, ite_true, Bool.false_eq_true, ite_false]
  generalize T.score1 true = u at *
  generalize T.score1 false = u' at *
  generalize T.score2 true = z at *
  generalize T.score2 false = z' at *
  linear_combination
    (A1 * T.b2 * w (true, true) + A1 * (1 - T.b2) * w (true, false) +
      B * T.b2 * z * w (true, true) + B * (1 - T.b2) * z' * w (true, false)) * p1 +
    (A1 * T.b2 * w (false, true) + A1 * (1 - T.b2) * w (false, false) +
      B * T.b2 * z * w (false, true) + B * (1 - T.b2) * z' * w (false, false)) * p2 +
    (A2 * T.b1 * w (true, true) + A2 * (1 - T.b1) * w (false, true) +
      B * (T.b1 - T.a1) * w (true, true) - B * (T.b1 - T.a1) * w (false, true)) * q1 +
    (A2 * T.b1 * w (true, false) + A2 * (1 - T.b1) * w (false, false) +
      B * (T.b1 - T.a1) * w (true, false) - B * (T.b1 - T.a1) * w (false, false)) * q2

variable {r : ℝ} {hr : 0 < r}

/-- The cost of a contract is `h(m)` plus `r/2` times the variance of the utility levels, as in
(5.123). -/
theorem contract_cost (m A1 A2 B : ℝ) :
    T.table.mean (true, true) (fun o => (quadUtility r hr).h (T.contract m A1 A2 B o)) =
      m + r * m ^ 2 / 2 +
        r / 2 * (A1 ^ 2 * T.info1 + A2 ^ 2 * T.info2 + B ^ 2 * (T.info1 * T.info2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.mean_contract m A1 A2 B
  have h5 := T.mean_contract_mul m A1 A2 B (T.contract m A1 A2 B)
  rw [h1, h2, h3, h4] at h5
  have e : (fun o => (quadUtility r hr).h (T.contract m A1 A2 B o)) =
      fun o => T.contract m A1 A2 B o +
        r / 2 * (T.contract m A1 A2 B o * T.contract m A1 A2 B o) := by
    funext o; simp only [quadUtility]; ring
  rw [e, EffortTable.mean_add, EffortTable.mean_mul, h5, h1]; ring

/-- The lowest utility is the one after two failures. -/
theorem contract_lowest {m A1 A2 B : ℝ} (hB : B ≤ 0) (h1 : 0 ≤ A1 + B) (h2 : 0 ≤ A2 + B)
    (o : Bool × Bool) : T.contract m A1 A2 B (false, false) ≤ T.contract m A1 A2 B o := by
  have a1 : 0 < T.score1 true := by
    simp only [score1, ite_true]; exact div_pos (sub_pos.2 T.a1_lt) T.b1_pos
  have a2 : 0 < T.score2 true := by
    simp only [score2, ite_true]; exact div_pos (sub_pos.2 T.a2_lt) T.b2_pos
  have b1 : T.score1 false < 0 := by
    simp only [score1, Bool.false_eq_true, ite_false]
    exact neg_lt_zero.2 (div_pos (sub_pos.2 T.a1_lt) (sub_pos.2 T.b1_lt))
  have b2 : T.score2 false < 0 := by
    simp only [score2, Bool.false_eq_true, ite_false]
    exact neg_lt_zero.2 (div_pos (sub_pos.2 T.a2_lt) (sub_pos.2 T.b2_lt))
  have c1 : T.score1 true ≤ 1 := by
    simp only [score1, ite_true]
    rw [div_le_one T.b1_pos]; linarith [T.a1_nonneg]
  have k1 : 0 ≤ (T.score1 true - T.score1 false) * (A1 + B * T.score2 false) :=
    mul_nonneg (by linarith) (by nlinarith)
  have k2 : 0 ≤ (T.score2 true - T.score2 false) * (A2 + B * T.score1 false) :=
    mul_nonneg (by linarith) (by nlinarith)
  have k3 : 0 ≤ (T.score2 true - T.score2 false) * (A2 + B * T.score1 true) :=
    mul_nonneg (by linarith) (by nlinarith)
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2 <;> simp only [contract] <;> linarith

/-- **The sufficient conditions** for problem `(P)` of p. 209. The multipliers of the local
constraints are `r (A1 + B)` and `r (A2 + B)`, that of the global constraint is `-r B` and that of
the participation constraint is `1 + r ψ₂`. A contract with nonnegative multipliers and
complementary slackness, whose lowest utility is in the domain of `h`, is the only solution, among
all contracts on the four outcomes. -/
theorem contract_isLevelMin {A1 A2 B : ℝ} (hB : B ≤ 0) (h1 : 0 ≤ A1 + B) (h2 : 0 ≤ A2 + B)
    (hl : -(1 / r) ≤ T.contract T.psi2 A1 A2 B (false, false))
    (l1 : T.psi2 - T.psi1 ≤ A1 * T.info1) (l2 : T.psi2 - T.psi1 ≤ A2 * T.info2)
    (lg : T.psi2 ≤ A1 * T.info1 + A2 * T.info2 - B * (T.info1 * T.info2))
    (s1 : (A1 + B) * (A1 * T.info1 - (T.psi2 - T.psi1)) = 0)
    (s2 : (A2 + B) * (A2 * T.info2 - (T.psi2 - T.psi1)) = 0)
    (sg : B * (A1 * T.info1 + A2 * T.info2 - B * (T.info1 * T.info2) - T.psi2) = 0) :
    T.table.IsLevelMin (quadUtility r hr) 0 (true, true) (T.contract T.psi2 A1 A2 B) ∧
      ∀ w, T.table.IsLevelMin (quadUtility r hr) 0 (true, true) w →
        w = T.contract T.psi2 A1 A2 B := by
  set v := T.contract T.psi2 A1 A2 B with hv
  obtain ⟨m1, m2, m3, m4⟩ := T.mean_contract T.psi2 A1 A2 B
  rw [← hv] at m1 m2 m3 m4
  have hfeas : T.table.LevelFeasible (quadUtility r hr) 0 (true, true) v := by
    refine feasible_iff.2 ⟨fun o => Set.mem_Ici.2 (hl.trans (contract_lowest hB h1 h2 o)),
      ?_, ?_, ?_, ?_⟩ <;> simp only [m1, m2, m3, m4] <;> linarith
  have hmin : T.table.IsLevelMin (quadUtility r hr) 0 (true, true) v := by
    refine ⟨hfeas, fun w hw => ?_⟩
    obtain ⟨-, i1, i2, i3, i4⟩ := feasible_iff.1 hw
    have e1 := T.mean_contract_mul T.psi2 A1 A2 B w
    have e2 := T.mean_contract_mul T.psi2 A1 A2 B v
    rw [← hv] at e1 e2
    rw [m1, m2, m3, m4] at e2
    have step : T.table.mean (true, true) (fun o => (quadUtility r hr).h (v o)) +
        ((T.table.mean (true, true) w - T.table.mean (true, true) v) +
          r * (T.table.mean (true, true) (fun o => v o * w o) -
            T.table.mean (true, true) (fun o => v o * v o))) ≤
        T.table.mean (true, true) (fun o => (quadUtility r hr).h (w o)) := by
      rw [← EffortTable.mean_sub, ← EffortTable.mean_sub, ← EffortTable.mean_mul,
        ← EffortTable.mean_add, ← EffortTable.mean_add]
      refine EffortTable.mean_mono _ fun o => ?_
      simp only [quadUtility]
      nlinarith [mul_nonneg hr.le (sq_nonneg (w o - v o))]
    rw [e1, e2, m1] at step
    have hp : 0 ≤ T.table.mean (true, true) w - T.psi2 := by linarith
    have t0 := mul_nonneg (mul_nonneg hr.le T.psi2_pos.le) hp
    have t1 := mul_nonneg (mul_nonneg hr.le h1) (sub_nonneg.2 i1)
    have t2 := mul_nonneg (mul_nonneg hr.le h2) (sub_nonneg.2 i2)
    have t3 := mul_nonneg (mul_nonneg hr.le (neg_nonneg.2 hB)) (sub_nonneg.2 i3)
    have s1' := congrArg (r * ·) s1
    have s2' := congrArg (r * ·) s2
    have sg' := congrArg (r * ·) sg
    simp only [mul_zero] at s1' s2' sg'
    linarith
  exact ⟨hmin, fun w hw => EffortTable.isLevelMin_unique (quadUtility_riskAverse hr) T.p_tt_pos
    hw hmin⟩

/-- **Proposition 5.7** with **(5.61)** (Laffont-Martimort, pp. 209-210 and Appendix 5.3). For
substitutes, `ψ₂ > 2 ψ₁`, and asymmetric tasks, the utility levels (5.133)-(5.136) are the only
solution; the two local incentive constraints and the participation constraint bind and the global
one is slack. In (5.134) the coefficient of task 2 is `-π₁²/Δπ²`. -/
theorem proposition_5_7 (hs : 2 * T.psi1 < T.psi2) {v : Bool × Bool → ℝ}
    (hv : v = fun o => T.psi2 + (T.psi2 - T.psi1) *
      ((if o.1 then (1 - T.b1) / (T.b1 - T.a1) else -(T.b1 / (T.b1 - T.a1))) +
        if o.2 then (1 - T.b2) / (T.b2 - T.a2) else -(T.b2 / (T.b2 - T.a2))))
    (hl : -(1 / r) ≤ v (false, false)) :
    T.table.IsLevelMin (quadUtility r hr) 0 (true, true) v ∧
      (∀ w, T.table.IsLevelMin (quadUtility r hr) 0 (true, true) w → w = v) ∧
      T.table.mean (true, true) (fun o => (quadUtility r hr).h (v o)) =
        T.psi2 + r * T.psi2 ^ 2 / 2 + r * (T.psi2 - T.psi1) ^ 2 / 2 *
          (T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2 + T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2) ∧
      T.table.mean (false, true) v - T.psi1 = T.table.mean (true, true) v - T.psi2 ∧
      T.table.mean (true, false) v - T.psi1 = T.table.mean (true, true) v - T.psi2 ∧
      T.table.mean (true, true) v = T.psi2 ∧
      T.table.mean (false, false) v < T.table.mean (true, true) v - T.psi2 := by
  have p1 := T.b1_pos.ne'
  have p2 := T.b2_pos.ne'
  have q1 := (sub_pos.2 T.b1_lt).ne'
  have q2 := (sub_pos.2 T.b2_lt).ne'
  have d1 := (sub_pos.2 T.a1_lt).ne'
  have d2 := (sub_pos.2 T.a2_lt).ne'
  have hD : 0 < T.psi2 - T.psi1 := sub_pos.2 T.psi_lt
  have i1 := T.info1_pos
  have i2 := T.info2_pos
  have hv2 : v = T.contract T.psi2 ((T.psi2 - T.psi1) / T.info1) ((T.psi2 - T.psi1) / T.info2) 0 :=
    by
      rw [hv]; funext o
      obtain ⟨o1, o2⟩ := o
      cases o1 <;> cases o2 <;> simp only [contract, score1, score2, info1, info2, ite_true,
        Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  have c1 : (T.psi2 - T.psi1) / T.info1 * T.info1 = T.psi2 - T.psi1 := div_mul_cancel₀ _ i1.ne'
  have c2 : (T.psi2 - T.psi1) / T.info2 * T.info2 = T.psi2 - T.psi1 := div_mul_cancel₀ _ i2.ne'
  rw [hv2] at hl ⊢
  obtain ⟨m1, m2, m3, m4⟩ := T.mean_contract T.psi2 ((T.psi2 - T.psi1) / T.info1)
    ((T.psi2 - T.psi1) / T.info2) 0
  obtain ⟨g1, g2⟩ := contract_isLevelMin (T := T) (r := r) (hr := hr)
    (A1 := (T.psi2 - T.psi1) / T.info1) (A2 := (T.psi2 - T.psi1) / T.info2) (B := 0) le_rfl
    (by rw [add_zero]; exact (div_pos hD i1).le) (by rw [add_zero]; exact (div_pos hD i2).le) hl
    c1.ge c2.ge (by rw [c1, c2]; linarith) (by rw [c1]; ring) (by rw [c2]; ring) (by ring)
  refine ⟨g1, g2, ?_, ?_, ?_, m1, ?_⟩
  · rw [contract_cost]
    simp only [info1, info2]; field_simp; ring
  · rw [m1, m2, c1]; ring
  · rw [m1, m3, c2]; ring
  · rw [m1, m4, c1, c2]; linarith

end TwoTasks

namespace SymTasks

variable (M : SymTasks)

/-- The informativeness of each outcome, `Δπ²/(π₁ (1 - π₁))`. -/
noncomputable def info : ℝ := M.dp ^ 2 / (M.p1 * (1 - M.p1))

open Classical in
/-- The coefficient of each score at the optimum: `(ψ₂ - ψ₁)/x` if the local constraints bind and
`ψ₂/(x (x + 2))` if only the global one does, with `x` the informativeness. -/
noncomputable def optA : ℝ :=
  if (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 then (M.psi2 - M.psi1) / M.info
  else M.psi2 / (M.info * (M.info + 2))

open Classical in
/-- The coefficient of the product of the scores at the optimum: `-r` times it is the multiplier of
the global constraint. -/
noncomputable def optB : ℝ :=
  if 2 * M.psi1 ≤ M.psi2 then 0
  else if (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 then (M.psi2 - 2 * M.psi1) / M.info ^ 2
  else -(M.psi2 / (M.info * (M.info + 2)))

/-- The utility levels of the optimal contract that induces effort on both tasks. -/
noncomputable def optLevels : Bool × Bool → ℝ := M.two.contract M.psi2 M.optA M.optA M.optB

variable {M} {r : ℝ} {hr : 0 < r}

theorem info_pos : 0 < M.info :=
  div_pos (pow_pos M.dp_pos 2) (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))

theorem info1_eq : M.two.info1 = M.info := rfl
theorem info2_eq : M.two.info2 = M.info := rfl

/-- The bound of the weak complements, `(Δπ² + 2 π₁ (1 - π₁))/(Δπ² + π₁ (1 - π₁))`, in terms of the
informativeness; it lies between 1 and 2. -/
theorem ratio_eq : (M.info + 2) / (M.info + 1) =
      (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)) / (M.dp ^ 2 + M.p1 * (1 - M.p1)) ∧
    1 < (M.info + 2) / (M.info + 1) ∧ (M.info + 2) / (M.info + 1) < 2 := by
  have h1 := M.p1_pos
  have h2 := sub_pos.2 M.p1_lt
  have h3 := M.dp_pos
  have hx := M.info_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold info; field_simp
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem ratio_mul_le : (M.info + 2) / (M.info + 1) * M.psi1 ≤ M.psi2 ↔
    (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 := by
  have hx := M.info_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_comm M.psi2]

/-- The values of the coefficients in the three regimes. -/
theorem opt_cases :
    (2 * M.psi1 ≤ M.psi2 → M.optA = (M.psi2 - M.psi1) / M.info ∧ M.optB = 0) ∧
    ((M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 → M.psi2 < 2 * M.psi1 →
      M.optA = (M.psi2 - M.psi1) / M.info ∧ M.optB = (M.psi2 - 2 * M.psi1) / M.info ^ 2) ∧
    ((M.info + 1) * M.psi2 < (M.info + 2) * M.psi1 →
      M.optA = M.psi2 / (M.info * (M.info + 2)) ∧
        M.optB = -(M.psi2 / (M.info * (M.info + 2)))) := by
  have hx := M.info_pos
  have h1 := M.psi1_pos
  have h2 := M.psi2_pos
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have h3 : (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 := by
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ M.info + 1)
      have := mul_pos hx h1
      linarith
    simp only [optA, optB, h, h3, ite_true, and_self]
  · simp only [optA, optB, h, not_le.2 h', ite_true, ite_false, and_self]
  · have h3 : ¬ 2 * M.psi1 ≤ M.psi2 := fun h4 => by
      have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ M.info + 1)
      have := mul_pos hx h1
      linarith
    simp only [optA, optB, h3, not_le.2 h, ite_false, and_self]

/-- **Proposition 5.5** (Laffont-Martimort, p. 203 and Appendix 5.1). Let
`ρ = (Δπ² + 2 π₁ (1 - π₁))/(Δπ² + π₁ (1 - π₁))`, a number between 1 and 2. If the lowest utility
level is in the domain of `h`, the levels `optLevels` are the only solution of `(P)`, among all
contracts on the four outcomes. The participation constraint binds. The local incentive constraints
bind iff `ψ₂ ≥ ρ ψ₁`, and the global one binds iff `ψ₂ ≤ 2 ψ₁`: hence only the local ones for
`ψ₂ > 2 ψ₁`, both for `ρ ψ₁ ≤ ψ₂ ≤ 2 ψ₁`, only the global one for `ψ₂ < ρ ψ₁`. -/
theorem proposition_5_5 (hl : -(1 / r) ≤ M.optLevels (false, false)) :
    M.table.IsLevelMin (quadUtility r hr) 0 (true, true) M.optLevels ∧
      (∀ w, M.table.IsLevelMin (quadUtility r hr) 0 (true, true) w → w = M.optLevels) ∧
      M.table.mean (true, true) M.optLevels - M.psi2 = 0 ∧
      (M.table.mean (true, false) M.optLevels - M.psi1 =
          M.table.mean (true, true) M.optLevels - M.psi2 ↔
        (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)) / (M.dp ^ 2 + M.p1 * (1 - M.p1)) * M.psi1 ≤ M.psi2) ∧
      (M.table.mean (false, false) M.optLevels =
          M.table.mean (true, true) M.optLevels - M.psi2 ↔ M.psi2 ≤ 2 * M.psi1) := by
  have hx := M.info_pos
  have h1 := M.psi1_pos
  have h2 := M.psi2_pos
  have hD := M.psi_lt
  obtain ⟨m1, -, m3, m4⟩ := M.two.mean_contract M.psi2 M.optA M.optA M.optB
  rw [info2_eq] at m3
  rw [info1_eq, info2_eq] at m4
  rw [← ratio_eq.1, ratio_mul_le]
  have hdp : 0 < M.info * (M.info + 2) := mul_pos hx (by linarith)
  have core : M.optB ≤ 0 ∧ 0 ≤ M.optA + M.optB ∧ M.psi2 - M.psi1 ≤ M.optA * M.info ∧
      M.psi2 ≤ M.optA * M.info + M.optA * M.info - M.optB * (M.info * M.info) ∧
      (M.optA + M.optB) * (M.optA * M.info - (M.psi2 - M.psi1)) = 0 ∧
      M.optB * (M.optA * M.info + M.optA * M.info - M.optB * (M.info * M.info) - M.psi2) = 0 ∧
      (M.optA * M.info = M.psi2 - M.psi1 ↔
        (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2) ∧
      (M.optA * M.info + M.optA * M.info - M.optB * (M.info * M.info) = M.psi2 ↔
        M.psi2 ≤ 2 * M.psi1) := by
    have k1 : (M.psi2 - M.psi1) / M.info * M.info = M.psi2 - M.psi1 := div_mul_cancel₀ _ hx.ne'
    rcases le_or_gt (2 * M.psi1) M.psi2 with h | h
    · obtain ⟨a, b⟩ := M.opt_cases.1 h
      have h3 : (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 := by
        have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ M.info + 1)
        have := mul_pos hx h1
        linarith
      rw [a, b, k1]
      refine ⟨le_rfl, ?_, le_rfl, by linarith, by ring, by ring, ⟨fun _ => h3, fun _ => rfl⟩,
        ⟨fun h4 => by linarith, fun h4 => by linarith⟩⟩
      rw [add_zero]; exact div_nonneg (by linarith) hx.le
    · rcases le_or_gt ((M.info + 2) * M.psi1) ((M.info + 1) * M.psi2) with h3 | h3
      · obtain ⟨a, b⟩ := M.opt_cases.2.1 h3 h
        have k2 : (M.psi2 - 2 * M.psi1) / M.info ^ 2 * (M.info * M.info) = M.psi2 - 2 * M.psi1 := by
          field_simp
        rw [a, b, k1, k2]
        refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity), ?_, le_rfl,
          by linarith, by ring, by ring, ⟨fun _ => h3, fun _ => rfl⟩,
          ⟨fun h4 => h.le, fun h4 => by linarith⟩⟩
        have e : (M.psi2 - M.psi1) / M.info + (M.psi2 - 2 * M.psi1) / M.info ^ 2 =
            ((M.info + 1) * M.psi2 - (M.info + 2) * M.psi1) / M.info ^ 2 := by
          field_simp; ring
        rw [e]; exact div_nonneg (by linarith) (by positivity)
      · obtain ⟨a, b⟩ := M.opt_cases.2.2 h3
        have hp : 0 < M.psi2 / (M.info * (M.info + 2)) := div_pos h2 hdp
        have k3 : M.psi2 / (M.info * (M.info + 2)) * M.info * (M.info + 2) = M.psi2 := by
          field_simp
        have k4 : M.psi2 - M.psi1 < M.psi2 / (M.info * (M.info + 2)) * M.info := by
          by_contra hcon
          have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by linarith : 0 ≤ M.info + 2)
          linarith
        rw [a, b]
        refine ⟨by linarith, by linarith, k4.le, by linarith, by ring, ?_,
          ⟨fun h4 => absurd h4 k4.ne', fun h4 => absurd h4 (not_le.2 h3)⟩,
          ⟨fun _ => h.le, fun _ => by linarith⟩⟩
        have : M.psi2 / (M.info * (M.info + 2)) * M.info +
          M.psi2 / (M.info * (M.info + 2)) * M.info -
          -(M.psi2 / (M.info * (M.info + 2))) * (M.info * M.info) - M.psi2 = 0 := by linarith
        rw [this, mul_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := core
  obtain ⟨g1, g2⟩ := TwoTasks.contract_isLevelMin (T := M.two) (hr := hr) c1 c2 c2 hl c3 c3 c4 c5
    c5 c6
  refine ⟨g1, g2, sub_eq_zero.2 m1, ?_, ?_⟩
  · unfold optLevels
    rw [m1, m3, ← c7]
    constructor <;> intro h <;> linarith
  · unfold optLevels
    rw [m1, m4, ← c8]
    constructor <;> intro h <;> linarith

/-- The same in transfers: the principal's least expected payment. -/
theorem opt_isCostMin (hl : -(1 / r) ≤ M.optLevels (false, false)) :
    M.table.IsCostMin (quadUtility r hr) 0 (true, true)
      (fun o => (quadUtility r hr).h (M.optLevels o)) := by
  have h := (proposition_5_5 (hr := hr) hl).1
  exact (EffortTable.isLevelMin_iff h.1.1).2 h

/-- **Equations (5.111)-(5.113)** (Laffont-Martimort, p. 228) for substitutes; (5.113) has `ψ₂` in
place of the printed `ψ`. -/
theorem equation_5_111_5_113 (h : 2 * M.psi1 ≤ M.psi2) :
    M.optLevels = sym (M.psi2 + 2 * (M.psi2 - M.psi1) * (1 - M.p1) / M.dp)
      (M.psi2 + (M.psi2 - M.psi1) * (1 - 2 * M.p1) / M.dp)
      (M.psi2 - 2 * (M.psi2 - M.psi1) * M.p1 / M.dp) := by
  obtain ⟨a, b⟩ := M.opt_cases.1 h
  have h1 := M.p1_pos.ne'
  have h2 := (sub_pos.2 M.p1_lt).ne'
  have h3 := M.dp_pos.ne'
  have h4 : M.two.score1 true = M.dp / M.p1 := rfl
  have h5 : M.two.score1 false = -(M.dp / (1 - M.p1)) := rfl
  have h6 : M.two.score2 true = M.dp / M.p1 := rfl
  have h7 : M.two.score2 false = -(M.dp / (1 - M.p1)) := rfl
  funext o
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2 <;> simp only [optLevels, a, b, TwoTasks.contract, info, h4, h5, h6, h7,
    sym_tt, sym_tf, sym_ft, sym_ff] <;> field_simp <;> ring

/-- **Equations (5.118)-(5.120)** (Laffont-Martimort, p. 228) for strong complements; (5.119) has
the factor `1 - π₁ - π₀` in place of the printed `1 - π₁ + π₀`. -/
theorem equation_5_118_5_120 (h : (M.info + 1) * M.psi2 < (M.info + 2) * M.psi1) :
    M.optLevels = sym
      (M.psi2 + M.psi2 * (M.p1 + M.p0) * (1 - M.p1) ^ 2 /
        (M.dp * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))))
      (M.psi2 + M.psi2 * (1 - M.p1 - M.p0) * M.p1 * (1 - M.p1) /
        (M.dp * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))))
      (M.psi2 - M.psi2 * (2 - M.p1 - M.p0) * M.p1 ^ 2 /
        (M.dp * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)))) := by
  obtain ⟨a, b⟩ := M.opt_cases.2.2 h
  have h1 := M.p1_pos
  have h2 := sub_pos.2 M.p1_lt
  have h3 := M.dp_pos
  have h4 : M.two.score1 true = M.dp / M.p1 := rfl
  have h5 : M.two.score1 false = -(M.dp / (1 - M.p1)) := rfl
  have h6 : M.two.score2 true = M.dp / M.p1 := rfl
  have h7 : M.two.score2 false = -(M.dp / (1 - M.p1)) := rfl
  have h8 : M.p0 = M.p1 - M.dp := by unfold dp; ring
  have h9 : 0 < M.dp ^ 2 + 2 * M.p1 * (1 - M.p1) := by positivity
  have e : M.psi2 / (M.info * (M.info + 2)) = M.psi2 * (M.p1 * (1 - M.p1)) ^ 2 /
      (M.dp ^ 2 * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))) := by
    unfold info; field_simp
  funext o
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2 <;> simp only [optLevels, a, b, e, TwoTasks.contract, h4, h5, h6, h7,
    sym_tt, sym_tf, sym_ft, sym_ff] <;> rw [h8] <;> field_simp <;> ring

/-- **Equations (5.124) and (5.126)** (Laffont-Martimort, p. 229) with the cost of the intermediate
case, which the book leaves out. The denominator of (5.126) is `2 Δπ² (Δπ² + 2 π₁ (1 - π₁))`. -/
theorem equation_5_124_5_126 :
    let C := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    (2 * M.psi1 ≤ M.psi2 → C = M.psi2 + r * M.psi2 ^ 2 / 2 +
      r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2) ∧
    ((M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 → M.psi2 < 2 * M.psi1 →
      C = M.psi2 + r * M.psi2 ^ 2 / 2 +
        r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 +
        r * (2 * M.psi1 - M.psi2) ^ 2 * (M.p1 * (1 - M.p1)) ^ 2 / (2 * M.dp ^ 4)) ∧
    ((M.info + 1) * M.psi2 < (M.info + 2) * M.psi1 → C = M.psi2 + r * M.psi2 ^ 2 / 2 +
      r * M.psi2 ^ 2 * M.p1 ^ 2 * (1 - M.p1) ^ 2 /
        (2 * M.dp ^ 2 * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)))) := by
  intro C
  have h1 := M.p1_pos
  have h2 := sub_pos.2 M.p1_lt
  have h3 := M.dp_pos
  have hC : C = M.psi2 + r * M.psi2 ^ 2 / 2 + r / 2 * (M.optA ^ 2 * M.info + M.optA ^ 2 * M.info +
      M.optB ^ 2 * (M.info * M.info)) := TwoTasks.contract_cost _ _ _ _
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := M.opt_cases.1 h
    rw [hC, a, b]; unfold info; field_simp; ring
  · obtain ⟨a, b⟩ := M.opt_cases.2.1 h h'
    rw [hC, a, b]; unfold info; field_simp; ring
  · obtain ⟨a, b⟩ := M.opt_cases.2.2 h
    have h9 : 0 < M.dp ^ 2 + 2 * M.p1 * (1 - M.p1) := by positivity
    have e : M.psi2 / (M.info * (M.info + 2)) = M.psi2 * (M.p1 * (1 - M.p1)) ^ 2 /
        (M.dp ^ 2 * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))) := by
      unfold info; field_simp
    rw [hC, a, b, e]; unfold info; field_simp; ring

/-- The technology `π₀ = 1/4`, `π₁ = 1/2`, `ψ₁ = 1`, with any `ψ₂ > 1`. -/
noncomputable def regimeExample (y : ℝ) (hy : 1 < y) : SymTasks where
  p0 := 1 / 4
  p1 := 1 / 2
  psi1 := 1
  psi2 := y
  p0_nonneg := by norm_num
  p0_lt := by norm_num
  p1_lt := by norm_num
  psi1_pos := by norm_num
  psi_lt := hy

/-- **The three regimes of Proposition 5.5 occur**, with all the assumptions satisfied: for
`π₀ = 1/4`, `π₁ = 1/2`, `ψ₁ = 1`, `r = 1/100` the bound is `ρ = 9/5`; `ψ₂ = 3` gives substitutes,
`ψ₂ = 19/10` weak complements and `ψ₂ = 3/2` strong complements. -/
theorem proposition_5_5_instance :
    (∀ (y : ℝ) (hy : 1 < y), (y = 3 ∨ y = 19 / 10 ∨ y = 3 / 2) →
      -(1 / (1 / 100 : ℝ)) ≤ (regimeExample y hy).optLevels (false, false)) ∧
    (regimeExample 3 (by norm_num)).info = 1 / 4 ∧
    (2 : ℝ) * 1 < 3 ∧ ((1 / 4 : ℝ) + 2) / (1 / 4 + 1) * 1 < 19 / 10 ∧ (19 / 10 : ℝ) < 2 * 1 ∧
      (3 / 2 : ℝ) < (1 / 4 + 2) / (1 / 4 + 1) * 1 := by
  have hi : ∀ y hy, (regimeExample y hy).info = 1 / 4 := fun y hy => by
    simp only [info, dp, regimeExample]; norm_num
  have hs1 : ∀ y hy, (regimeExample y hy).two.score1 false = -(1 / 2) := fun y hy => by
    simp only [TwoTasks.score1, two, regimeExample, Bool.false_eq_true, ite_false]; norm_num
  have hs2 : ∀ y hy, (regimeExample y hy).two.score2 false = -(1 / 2) := fun y hy => by
    simp only [TwoTasks.score2, two, regimeExample, Bool.false_eq_true, ite_false]; norm_num
  refine ⟨?_, hi _ _, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rintro y hy (h | h | h)
  · obtain ⟨a, b⟩ := (regimeExample y hy).opt_cases.1 (by simp only [regimeExample]; linarith)
    simp only [optLevels, TwoTasks.contract, a, b, hs1, hs2, hi]
    simp only [regimeExample, h]; norm_num
  · obtain ⟨a, b⟩ := (regimeExample y hy).opt_cases.2.1
      (by rw [hi]; simp only [regimeExample]; linarith) (by simp only [regimeExample]; linarith)
    simp only [optLevels, TwoTasks.contract, a, b, hs1, hs2, hi]
    simp only [regimeExample, h]; norm_num
  · obtain ⟨a, b⟩ := (regimeExample y hy).opt_cases.2.2
      (by rw [hi]; simp only [regimeExample]; linarith)
    simp only [optLevels, TwoTasks.contract, a, b, hs1, hs2, hi]
    simp only [regimeExample, h]; norm_num

end SymTasks

end Incentives.MoralHazardConstraints
