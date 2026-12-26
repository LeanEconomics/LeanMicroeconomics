/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.BasicModel

/-!
# Endogenous information structures (Section 9.9)

Laffont and Martimort, pp. 362-363. The agent does not know his type when he accepts the contract;
he can then learn it at the cost `c`. A contract is a set of options `(t, q)`: this includes menus
with two options and nonlinear schedules.

* `LearningPlan`, `LearningContract`: the agent's plan and the principal's problem.
* `equation_9_92`: when it is efficient to learn; `claim_9_information_value`: this is so for small
  positive costs.
* `claim_9_residual_schedule`: under `t(q) = S(q) - T` the agent learns iff (9.92) holds.
* `claim_9_information_gathering`: such a schedule is optimal among all contracts, with the fees of
  p. 363.
* `claim_9_information_optimal`: what every optimal contract does.

The survey of the literature on p. 363 is not formalised.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- The agent's plan (Figure 9.7, p. 362): whether to learn the type, and an option `(t, q)` for
each type. -/
structure LearningPlan where
  /-- Whether the agent learns his type. -/
  learn : Bool
  /-- The option of the type `θL`. -/
  optL : ℝ × ℝ
  /-- The option of the type `θH`. -/
  optH : ℝ × ℝ

/-- A contract is a set of options, with the plan that the agent follows. -/
structure LearningContract where
  /-- The options. -/
  options : Set (ℝ × ℝ)
  /-- The plan. -/
  plan : LearningPlan

/-- A plan is available if it uses options of the contract, the same for both types when the agent
does not learn his type. -/
def LearningPlan.Available (A : Set (ℝ × ℝ)) (P : LearningPlan) : Prop :=
  P.optL ∈ A ∧ P.optH ∈ A ∧ (P.learn = false → P.optL = P.optH)

variable (M : BasicModel) (c : ℝ)

/-- The agent's expected payoff before he learns anything. -/
def learnerPayoff (P : LearningPlan) : ℝ :=
  M.ν * (P.optL.1 - M.θL * P.optL.2) + (1 - M.ν) * (P.optH.1 - M.θH * P.optH.2) -
    if P.learn then c else 0

/-- The principal's expected payoff. -/
def learningValue (K : LearningContract) : ℝ :=
  M.ν * (M.S K.plan.optL.2 - K.plan.optL.1) + (1 - M.ν) * (M.S K.plan.optH.2 - K.plan.optH.1)

/-- The principal's problem: outputs are nonnegative, the plan is the best available one, and the
agent accepts the contract before he can learn his type. -/
structure LearningFeasible (K : LearningContract) : Prop where
  nonneg : ∀ x ∈ K.options, 0 ≤ x.2
  available : K.plan.Available K.options
  best : ∀ P : LearningPlan, P.Available K.options →
    learnerPayoff M c P ≤ learnerPayoff M c K.plan
  accept : 0 ≤ learnerPayoff M c K.plan

/-- The mean cost `E(θ) = ν θL + (1 - ν) θH`. -/
def meanCost : ℝ := M.ν * M.θL + (1 - M.ν) * M.θH

/-- The output `q̃` that is best without information. -/
noncomputable def qMean : ℝ := output M.S (meanCost M)

/-- The expected first-best surplus with information, before its cost. -/
noncomputable def informedSurplus : ℝ :=
  M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH)

/-- The best surplus without information. -/
noncomputable def uninformedSurplus : ℝ := M.S (qMean M) - meanCost M * qMean M

/-- The total surplus of a plan. -/
noncomputable def planSurplus (P : LearningPlan) : ℝ :=
  M.ν * (M.S P.optL.2 - M.θL * P.optL.2) + (1 - M.ν) * (M.S P.optH.2 - M.θH * P.optH.2) -
    if P.learn then c else 0

theorem meanCost_mem : M.θL < meanCost M ∧ meanCost M < M.θH := by
  have h1 := mul_pos M.ν_pos M.Δθ_pos
  have h2 := mul_pos M.one_sub_ν_pos M.Δθ_pos
  unfold BasicModel.Δθ at h1 h2
  unfold meanCost
  constructor <;> linarith

theorem qMean_spec : OutputMax (fun x => M.S x - meanCost M * x) (qMean M) :=
  M.surplus.output_spec (M.attain_of_le (meanCost_mem M).1.le)

/-- `S'(q̃) = E(θ)` characterises a positive `q̃` (Laffont-Martimort, p. 363). -/
theorem claim_9_uninformed_output {q : ℝ} (hq : 0 < q) :
    q = qMean M ↔ M.S' q = meanCost M := by
  rw [← M.surplus.output_iff_foc hq]
  constructor
  · rintro rfl; exact qMean_spec M
  · intro h; exact (M.surplus.output_eq h).symm

/-- **(9.92)** (Laffont-Martimort, p. 362): a principal who produces himself learns the cost iff the
expected surplus with information, net of `c`, is at least the best surplus without it. Both sides
are the values of the maximisation problems. -/
theorem equation_9_92 :
    (∀ a b, 0 ≤ a → 0 ≤ b → M.ν * (M.S a - M.θL * a) + (1 - M.ν) * (M.S b - M.θH * b) ≤
      informedSurplus M) ∧
    (∀ q, 0 ≤ q → M.S q - meanCost M * q ≤ uninformedSurplus M) ∧
    (informedSurplus M - c ≥ uninformedSurplus M ↔
      c ≤ informedSurplus M - uninformedSurplus M) := by
  refine ⟨fun a b ha hb => ?_, fun q hq => (qMean_spec M).2 q hq, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (M.qL_spec.2 a ha) M.ν_pos.le)
      (mul_le_mul_of_nonneg_left (M.qH_spec.2 b hb) M.one_sub_ν_pos.le)
  · constructor <;> intro h <;> linarith

theorem uninformedSurplus_eq : uninformedSurplus M =
    M.ν * (M.S (qMean M) - M.θL * qMean M) + (1 - M.ν) * (M.S (qMean M) - M.θH * qMean M) := by
  unfold uninformedSurplus meanCost; ring

/-- **The value of information** is positive when the efficient type's first-best output is; so
there are positive costs `c` for which (9.92) holds, and for larger costs it fails. -/
theorem claim_9_information_value :
    uninformedSurplus M ≤ informedSurplus M ∧
      (0 < M.qL → uninformedSurplus M < informedSurplus M) := by
  have h0 := (qMean_spec M).1
  have h1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h0) M.ν_pos.le
  have h2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h0) M.one_sub_ν_pos.le
  simp only at h1 h2
  rw [uninformedSurplus_eq]
  unfold informedSurplus
  refine ⟨by linarith, fun hq => ?_⟩
  have h3 := M.surplus.output_strictAnti (meanCost_mem M).1 M.qL_spec (qMean_spec M) hq
  have h4 := mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec h0 h3.ne) M.ν_pos
  linarith

variable {M c}

/-- The surplus of a plan is at most `max (I - c) U`, and the plans that attain it are efficient. -/
theorem planSurplus_le {A : Set (ℝ × ℝ)} (hA : ∀ x ∈ A, 0 ≤ x.2) {P : LearningPlan}
    (hP : P.Available A) :
    (P.learn = true → planSurplus M c P ≤ informedSurplus M - c ∧
      (informedSurplus M - c ≤ planSurplus M c P → P.optL.2 = M.qL ∧ P.optH.2 = M.qH)) ∧
    (P.learn = false → planSurplus M c P ≤ uninformedSurplus M ∧
      (uninformedSurplus M ≤ planSurplus M c P → P.optL.2 = qMean M ∧ P.optH.2 = qMean M)) := by
  have hL := hA _ hP.1
  have hH := hA _ hP.2.1
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hL) hν.le
    have h2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hH) hν'.le
    simp only at h1 h2
    unfold planSurplus informedSurplus
    simp only [h, ↓reduceIte]
    refine ⟨by linarith, fun h3 => ⟨?_, ?_⟩⟩
    · by_contra hne
      linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec hL hne) hν]
    · by_contra hne
      linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.θH).max_strict M.qH_spec hH hne) hν']
  · intro h
    have e := hP.2.2 h
    have e2 : planSurplus M c P = M.S P.optH.2 - meanCost M * P.optH.2 := by
      unfold planSurplus meanCost
      simp only [h, e, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [e2, e]
    refine ⟨(qMean_spec M).2 _ hH, fun h3 => ?_⟩
    have : P.optH.2 = qMean M := by
      by_contra hne
      exact absurd ((M.surplus.net (meanCost M)).max_strict (qMean_spec M) hH hne) h3.not_gt
    exact ⟨this, this⟩

theorem value_add_payoff (K : LearningContract) :
    learningValue M K + learnerPayoff M c K.plan = planSurplus M c K.plan := by
  unfold learningValue learnerPayoff planSurplus
  ring

variable (M c)

/-- The schedule `t(q) = S(q) - T`, for outputs `q ≥ 0`. -/
def residualOptions (T : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.2 ∧ x.1 = M.S x.2 - T}

/-- The best plan under the schedule `t(q) = S(q) - T`. -/
noncomputable def residualPlan (T : ℝ) (learn : Bool) : LearningPlan :=
  if learn then ⟨true, (M.S M.qL - T, M.qL), (M.S M.qH - T, M.qH)⟩
  else ⟨false, (M.S (qMean M) - T, qMean M), (M.S (qMean M) - T, qMean M)⟩

theorem residualPlan_facts (T : ℝ) (b : Bool) :
    (residualPlan M T b).Available (residualOptions M T) ∧
      learnerPayoff M c (residualPlan M T b) =
        (if b then informedSurplus M - c else uninformedSurplus M) - T := by
  cases b
  · refine ⟨⟨⟨(qMean_spec M).1, rfl⟩, ⟨(qMean_spec M).1, rfl⟩, fun _ => rfl⟩, ?_⟩
    simp only [residualPlan, learnerPayoff, Bool.false_eq_true, ↓reduceIte, uninformedSurplus_eq]
    ring
  · refine ⟨⟨⟨M.qL_spec.1, rfl⟩, ⟨M.qH_spec.1, rfl⟩, fun h => by cases h⟩, ?_⟩
    simp only [residualPlan, learnerPayoff, ↓reduceIte, informedSurplus]
    ring

/-- Under `t(q) = S(q) - T` the agent's payoff is the total surplus minus `T`. -/
theorem residual_payoff {T : ℝ} {P : LearningPlan} (hP : P.Available (residualOptions M T)) :
    learnerPayoff M c P = planSurplus M c P - T := by
  unfold learnerPayoff planSurplus
  rw [hP.1.2, hP.2.1.2]
  ring

/-- **The agent as residual claimant** (Laffont-Martimort, p. 363). Under the schedule `t(q) = S(q)
- T` the plan "learn, and produce the first-best outputs" is a best plan iff (9.92) holds, and the
plan "do not learn, and produce `q̃`" is a best plan iff the reverse inequality holds, for every
`T`. -/
theorem claim_9_residual_schedule (T : ℝ) :
    ((∀ P : LearningPlan, P.Available (residualOptions M T) →
        learnerPayoff M c P ≤ learnerPayoff M c (residualPlan M T true)) ↔
      informedSurplus M - c ≥ uninformedSurplus M) ∧
    ((∀ P : LearningPlan, P.Available (residualOptions M T) →
        learnerPayoff M c P ≤ learnerPayoff M c (residualPlan M T false)) ↔
      informedSurplus M - c ≤ uninformedSurplus M) := by
  have ht := residualPlan_facts M c T true
  have hf := residualPlan_facts M c T false
  simp only [↓reduceIte] at ht
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  have hb : ∀ P : LearningPlan, P.Available (residualOptions M T) →
      learnerPayoff M c P ≤ max (informedSurplus M - c) (uninformedSurplus M) - T := by
    intro P hP
    rw [residual_payoff M c hP]
    refine sub_le_sub_right ?_ T
    have h := planSurplus_le (M := M) (c := c) (fun x hx => hx.1) hP
    cases hl : P.learn
    · exact le_max_of_le_right (h.2 hl).1
    · exact le_max_of_le_left (h.1 hl).1
  refine ⟨⟨fun h => ?_, fun h P hP => ?_⟩, ⟨fun h => ?_, fun h P hP => ?_⟩⟩
  · have := h _ hf.1
    rw [ht.2, hf.2] at this
    linarith
  · have := hb P hP
    rw [max_eq_left h] at this
    rwa [ht.2]
  · have := h _ ht.1
    rw [ht.2, hf.2] at this
    linarith
  · have := hb P hP
    rw [max_eq_right h] at this
    rwa [hf.2]

theorem learningValue_le {K : LearningContract} (h : LearningFeasible M c K) :
    learningValue M K ≤ max (informedSurplus M - c) (uninformedSurplus M) := by
  have h1 := value_add_payoff (M := M) (c := c) K
  have h2 := h.accept
  have h3 := planSurplus_le (M := M) (c := c) h.nonneg h.available
  cases hl : K.plan.learn
  · exact le_max_of_le_right (by linarith [(h3.2 hl).1])
  · exact le_max_of_le_left (by linarith [(h3.1 hl).1])

/-- **The optimal schedule** (Laffont-Martimort, p. 363), among all sets of options. If (9.92)
holds, the schedule `t(q) = S(q) - T` with `T = ν (S(q̲*) - θL q̲*) + (1 - ν)(S(q̄*) - θH q̄*) - c`,
under which the agent learns, is optimal. Otherwise `t(q) = S(q) - T` with `T = S(q̃) - E(θ) q̃` is
optimal, and the agent does not learn. The principal gets the fee `T` and the agent gets nothing. -/
theorem claim_9_information_gathering :
    (informedSurplus M - c ≥ uninformedSurplus M →
      let T := informedSurplus M - c
      let K : LearningContract := ⟨residualOptions M T, residualPlan M T true⟩
      IsBest (LearningFeasible M c) (learningValue M) K ∧ learningValue M K = T ∧
        learnerPayoff M c K.plan = 0) ∧
    (informedSurplus M - c ≤ uninformedSurplus M →
      let T := uninformedSurplus M
      let K : LearningContract := ⟨residualOptions M T, residualPlan M T false⟩
      IsBest (LearningFeasible M c) (learningValue M) K ∧ learningValue M K = T ∧
        learnerPayoff M c K.plan = 0) := by
  constructor
  · intro h T K
    obtain ⟨h1, h2⟩ := residualPlan_facts M c T true
    simp only [↓reduceIte] at h2
    have h3 : learnerPayoff M c K.plan = 0 := by rw [h2]; exact sub_self _
    have h4 : learningValue M K = T := by
      simp only [learningValue, K, residualPlan, ↓reduceIte]
      ring
    refine ⟨⟨⟨fun x hx => hx.1, h1, ((claim_9_residual_schedule M c T).1).2 h, h3.ge⟩,
      fun K' hK' => ?_⟩, h4, h3⟩
    have := learningValue_le M c hK'
    rw [max_eq_left h] at this
    exact this.trans h4.ge
  · intro h T K
    obtain ⟨h1, h2⟩ := residualPlan_facts M c T false
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    have h3 : learnerPayoff M c K.plan = 0 := by rw [h2]; exact sub_self _
    have h4 : learningValue M K = T := by
      simp only [learningValue, K, residualPlan, Bool.false_eq_true, ↓reduceIte]
      ring
    refine ⟨⟨⟨fun x hx => hx.1, h1, ((claim_9_residual_schedule M c T).2).2 h, h3.ge⟩,
      fun K' hK' => ?_⟩, h4, h3⟩
    have := learningValue_le M c hK'
    rw [max_eq_right h] at this
    exact this.trans h4.ge

/-- **All optimal contracts** (Laffont-Martimort, p. 363). Under every optimal contract the
principal gets `max (I - c) U` and the agent gets nothing. If the agent learns, then (9.92) holds
and the outputs are the first-best ones; if not, the reverse inequality holds and both types produce
`q̃`. -/
theorem claim_9_information_optimal {K : LearningContract}
    (h : IsBest (LearningFeasible M c) (learningValue M) K) :
    learningValue M K = max (informedSurplus M - c) (uninformedSurplus M) ∧
      learnerPayoff M c K.plan = 0 ∧
      (K.plan.learn = true → informedSurplus M - c ≥ uninformedSurplus M ∧
        K.plan.optL.2 = M.qL ∧ K.plan.optH.2 = M.qH) ∧
      (K.plan.learn = false → informedSurplus M - c ≤ uninformedSurplus M ∧
        K.plan.optL.2 = qMean M ∧ K.plan.optH.2 = qMean M) := by
  obtain ⟨hA, hB⟩ := claim_9_information_gathering M c
  have h0 : max (informedSurplus M - c) (uninformedSurplus M) ≤ learningValue M K := by
    rcases le_total (uninformedSurplus M) (informedSurplus M - c) with h1 | h1
    · rw [max_eq_left h1, ← (hA h1).2.1]
      exact h.2 _ (hA h1).1.1
    · rw [max_eq_right h1, ← (hB h1).2.1]
      exact h.2 _ (hB h1).1.1
  have h1 := learningValue_le M c h.1
  have h2 := value_add_payoff (M := M) (c := c) K
  have h3 := h.1.accept
  have h4 := planSurplus_le (M := M) (c := c) h.1.nonneg h.1.available
  have hI := le_max_left (informedSurplus M - c) (uninformedSurplus M)
  have hU := le_max_right (informedSurplus M - c) (uninformedSurplus M)
  have h5 : planSurplus M c K.plan ≤ max (informedSurplus M - c) (uninformedSurplus M) := by
    cases hl : K.plan.learn
    · exact (h4.2 hl).1.trans hU
    · exact (h4.1 hl).1.trans hI
  refine ⟨le_antisymm h1 h0, by linarith, fun hl => ?_, fun hl => ?_⟩
  · have h6 := (h4.1 hl).1
    exact ⟨by linarith, (h4.1 hl).2 (by linarith)⟩
  · have h6 := (h4.2 hl).1
    exact ⟨by linarith, (h4.2 hl).2 (by linarith)⟩

end Incentives.LimitsExtensions
