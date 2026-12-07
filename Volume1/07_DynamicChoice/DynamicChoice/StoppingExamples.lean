/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.StoppingPaths
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The two literal stopping counterexamples

Kreps I, Appendix 6, pp. 497–499. `StoppingPaths` constructs actual conditional
path laws for every pure take/wait strategy, including choices after every live
history. Decision index n is the book's take in period n+1, so the first payoff
is `(n+2)/(n+3)`; never taking gives zero. The optimal value is one, approached
but never attained. Never taking is the unique conserving strategy, yet is
neither optimal nor unimprovable.

In the second example every take gives minus one and never taking gives zero.
Never taking is optimal at every history. Always taking is unimprovable and
strictly suboptimal at every live history. The even-date policy supplies a
distinct unimprovable example, through a general cofinal-taking result.
-/

namespace Kreps.DynamicChoice
open MeasureTheory ProbabilityTheory Filter Topology

/-- The literal increasing finite take payoff, with zero utility for never taking. -/
noncomputable def risingStopUtility : Option ℕ → EReal
  | none => 0
  | some n => (((n : ℝ) + 2) / ((n : ℝ) + 3) : ℝ)

/-- The literal loss of one upon any take, with zero utility for never taking. -/
noncomputable def lossStopUtility : Option ℕ → EReal
  | none => 0
  | some _ => -1

/-- Every complete history gives strictly less than the supremal utility one. -/
theorem risingStopUtility_lt_one (ω : Option ℕ) : risingStopUtility ω < 1 := by
  cases ω with
  | none => norm_num [risingStopUtility]
  | some n =>
      change ((((n : ℝ) + 2) / ((n : ℝ) + 3) : ℝ) : EReal) < ((1 : ℝ) : EReal)
      apply EReal.coe_lt_coe_iff.mpr
      apply (div_lt_one (by positivity)).mpr
      linarith

variable [MeasurableSpace (Option ℕ)] [MeasurableSingletonClass (Option ℕ)]
  [∀ t, MeasurableSpace (Option (Fin t))]
  [∀ t, MeasurableSingletonClass (Option (Fin t))]

/-- After stopping, all strategies have the same fixed value. -/
theorem stopping_optimal_stopped (u : Option ℕ → EReal) (t : ℕ) (n : Fin t) :
    signedOptimalValue stoppingProblem u t (some n) = u (some n.val) := by
  simp [signedOptimalValue, stoppingProblem_value, stoppingOutcome]

/-- No actual strategy attains one from a live history. -/
theorem rising_stopping_value_lt_one (σ : ℕ → Bool) (t : ℕ) :
    signedPathValue stoppingProblem risingStopUtility σ t none < 1 := by
  rw [stoppingProblem_value]
  exact risingStopUtility_lt_one _

/-- Taking sufficiently late approaches one, so the actual supremal conditional value is one. -/
theorem rising_stopping_optimal_value (t : ℕ) :
    signedOptimalValue stoppingProblem risingStopUtility t none = 1 := by
  apply le_antisymm
  · exact iSup_le fun σ => (rising_stopping_value_lt_one σ t).le
  · have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 2) / ((n : ℝ) + 3) : ℝ))
        atTop (𝓝 1) := by
      have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, add_assoc,
        show (2 : ℝ) + 1 = 3 from by norm_num] using h
    have he : Tendsto (fun n => risingStopUtility (some n)) atTop (𝓝 (1 : EReal)) := by
      simpa only [risingStopUtility, EReal.coe_one] using EReal.tendsto_coe.mpr hlim
    apply le_of_tendsto he
    filter_upwards [eventually_ge_atTop t] with n hn
    have hv := le_iSup (fun σ => signedPathValue stoppingProblem risingStopUtility σ t none)
      (fun k => decide (k = n))
    simpa only [signedOptimalValue, stoppingProblem_value, stoppingOutcome,
      firstTake_prescribed t n hn] using hv

/-- Never taking conserves the optimal continuation value at every history. -/
theorem rising_never_conserving :
    SignedConserving stoppingProblem risingStopUtility (fun _ => false) := by
  intro t h
  rw [stoppingProblem_next]
  cases h with
  | none => simp [stoppingOutcome, firstTake_never, stopObservation, rising_stopping_optimal_value]
  | some n =>
      simp [stopping_optimal_stopped, stoppingOutcome, stopObservation,
        show n.val < t + 1 by omega]

/-- The unique conserving strategy receives zero at every live history. -/
theorem rising_never_value (t : ℕ) :
    signedPathValue stoppingProblem risingStopUtility (fun _ => false) t none = 0 := by
  rw [stoppingProblem_value]
  simp [stoppingOutcome, firstTake_never, risingStopUtility]

/-- Never taking is the only conserving strategy in the first example. -/
theorem rising_conserving_iff (σ : ℕ → Bool) :
    SignedConserving stoppingProblem risingStopUtility σ ↔ σ = fun _ => false := by
  constructor
  · intro hs
    funext t
    cases ht : σ t with
    | false => rfl
    | true =>
        have hh := hs t none
        rw [rising_stopping_optimal_value, stoppingProblem_next] at hh
        change 1 = signedOptimalValue stoppingProblem risingStopUtility (t + 1)
          (stopObservation (t + 1) (firstTake σ t)) at hh
        rw [stopObservation_next_take σ t ht, stopping_optimal_stopped] at hh
        exact False.elim ((ne_of_lt (risingStopUtility_lt_one (some t))) hh.symm)
  · rintro rfl; exact rising_never_conserving

/-- No strategy is optimal from any live history in the first example. -/
theorem rising_no_optimum (σ : ℕ → Bool) (t : ℕ) :
    signedPathValue stoppingProblem risingStopUtility σ t none ≠
      signedOptimalValue stoppingProblem risingStopUtility t none := by
  rw [rising_stopping_optimal_value]
  exact (rising_stopping_value_lt_one σ t).ne

/-- Taking immediately improves upon the never-take strategy in one step. -/
theorem rising_never_not_unimprovable :
    ¬ SignedUnimprovable stoppingProblem risingStopUtility (fun _ => false) := by
  intro hs
  have h := hs (fun _ => true) 0 none
  rw [stoppingProblem_next, stoppingProblem_value] at h
  simp only [stoppingOutcome, firstTake_never, risingStopUtility] at h
  rw [stopObservation_next_take (fun _ => true) 0 rfl] at h
  norm_num [stoppingProblem_value, stoppingOutcome, firstTake_never, risingStopUtility] at h

/-- In the second example the optimal value at every live history is zero. -/
theorem loss_stopping_optimal_value (t : ℕ) :
    signedOptimalValue stoppingProblem lossStopUtility t none = 0 := by
  apply le_antisymm
  · apply iSup_le
    intro σ
    rw [stoppingProblem_value]
    cases stoppingOutcome σ t none <;> norm_num [lossStopUtility]
  · have h := le_iSup (fun σ => signedPathValue stoppingProblem lossStopUtility σ t none)
      (fun _ => false)
    simpa [signedOptimalValue, stoppingProblem_value, stoppingOutcome,
      firstTake_never, lossStopUtility] using h

/-- Never taking attains the optimal value at all live and stopped histories. -/
theorem loss_never_optimal (t : ℕ) (h : Option (Fin t)) :
    signedPathValue stoppingProblem lossStopUtility (fun _ => false) t h =
      signedOptimalValue stoppingProblem lossStopUtility t h := by
  cases h with
  | none => simp [stoppingProblem_value, stoppingOutcome, firstTake_never,
      lossStopUtility, loss_stopping_optimal_value]
  | some n => simp [stoppingProblem_value, stoppingOutcome, stopping_optimal_stopped]

/-- Always taking admits no profitable one-period deviation followed by that same plan. -/
theorem loss_always_unimprovable :
    SignedUnimprovable stoppingProblem lossStopUtility (fun _ => true) := by
  intro π t h
  rw [stoppingProblem_next, stoppingProblem_value]
  cases h with
  | none =>
      simp only [stoppingOutcome, lossStopUtility]
      cases ht : π t with
      | false =>
          rw [stopObservation_next_wait π t ht, stoppingProblem_value]
          simp [stoppingOutcome, firstTake_now, lossStopUtility]
      | true =>
          rw [stopObservation_next_take π t ht, stoppingProblem_value]
          simp [stoppingOutcome, firstTake_now, lossStopUtility]
  | some n =>
      simp [stoppingOutcome, stopObservation, show n.val < t + 1 by omega,
        stoppingProblem_value, lossStopUtility]

/-- The always-take strategy is strictly worse than the optimum at every live history. -/
theorem loss_always_not_optimal (t : ℕ) :
    signedPathValue stoppingProblem lossStopUtility (fun _ => true) t none <
      signedOptimalValue stoppingProblem lossStopUtility t none := by
  rw [loss_stopping_optimal_value, stoppingProblem_value]
  simp [stoppingOutcome, firstTake_now, lossStopUtility]

/-- Any plan that prescribes takes arbitrarily late incurs the loss at every live history. -/
theorem loss_cofinal_value {σ : ℕ → Bool}
    (hs : ∀ t, ∃ n, t ≤ n ∧ σ n = true) (t : ℕ) :
    signedPathValue stoppingProblem lossStopUtility σ t none = -1 := by
  rw [stoppingProblem_value]
  simp [stoppingOutcome, firstTake, hs t, lossStopUtility]

/-- Every cofinal-taking plan is unimprovable in the second example. -/
theorem loss_cofinal_unimprovable {σ : ℕ → Bool}
    (hs : ∀ t, ∃ n, t ≤ n ∧ σ n = true) :
    SignedUnimprovable stoppingProblem lossStopUtility σ := by
  have hv (t : ℕ) (h : Option (Fin t)) :
      signedPathValue stoppingProblem lossStopUtility σ t h = -1 := by
    cases h with
    | none => exact loss_cofinal_value hs t
    | some n => simp [stoppingProblem_value, stoppingOutcome, lossStopUtility]
  intro π t h
  rw [stoppingProblem_next, hv, hv]

/-- Taking on even decision indices is another unimprovable strategy, distinct from always
taking. -/
theorem loss_even_unimprovable :
    SignedUnimprovable stoppingProblem lossStopUtility (fun n => decide (n % 2 = 0)) ∧
      (fun n : ℕ => decide (n % 2 = 0)) ≠ (fun _ => true) := by
  constructor
  · apply loss_cofinal_unimprovable
    intro t
    exact ⟨2 * t, by omega, by simp⟩
  · intro he
    have hh := congrFun he 1
    norm_num at hh

end Kreps.DynamicChoice
