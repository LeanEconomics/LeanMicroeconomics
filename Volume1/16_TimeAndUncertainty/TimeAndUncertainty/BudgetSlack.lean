/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.Viability

/-!
# Slack contingency budgets

Kreps I, Problem 16.4, p.433. With two consumers, two dates, one state and no securities,
Alice does not value terminal consumption and discards her terminal endowment. Bob values
both dates. All of Assumption 16.1' holds, but Alice's terminal budget is strict.
-/

namespace Kreps.TimeAndUncertainty

/-- The two-date, one-state financial structure without securities. -/
def slackSecurities : Securities (Fin 2) (Fin 0) where
  predecessor n := if n = 0 then none else some 0
  trades _ _ := False
  price _ _ := 0
  dividend _ _ := 0

/-- Alice values date0 only; Bob values both dates. -/
def slackUtility (h : Fin 2) (x : Fin 2 → Fin 1 → ℝ) : ℝ :=
  x 0 0 + if h = 0 then 0 else x 1 0

/-- Alice has one unit at each date; Bob has one unit only at date0. -/
def slackEndowment (h n : Fin 2) (_ : Fin 1) : ℝ := if n = 0 ∨ h = 0 then 1 else 0

/-- Both consumers choose one unit at date0 and zero at date1. -/
def slackConsumption (_ n : Fin 2) (_ : Fin 1) : ℝ := if n = 0 then 1 else 0

/-- Every consumer in the counterexample has continuous, nondecreasing utility. -/
theorem slackUtility_regular (h : Fin 2) :
    Continuous (slackUtility h) ∧ Monotone (slackUtility h) := by
  constructor
  · unfold slackUtility
    split_ifs <;> fun_prop
  · intro x z hxz
    unfold slackUtility
    split_ifs
    · exact add_le_add (hxz 0 0) le_rfl
    · exact add_le_add (hxz 0 0) (hxz 1 0)

/-- Both consumers are locally insatiable on the full nonnegative consumption space. -/
theorem slackUtility_lns (h : Fin 2) : BundleLNS (slackUtility h) := by
  intro x hx ε hε
  let z : Fin 2 → Fin 1 → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => add_nonneg (hx n k) (by linarith), ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · dsimp [slackUtility, z]
    split_ifs <;> linarith

/-- Bob alone witnesses global insatiability separately at each contingency. -/
theorem slackUtility_contingency (n : Fin 2) : ContingencyInsatiable (slackUtility 1) n := by
  intro x hx
  let z : Fin 2 → Fin 1 → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, fun m k => ?_, fun m hm => ?_, ?_⟩
  · dsimp [z]
    split_ifs <;> linarith [hx m k]
  · funext k
    simp [z, hm]
  · fin_cases n <;> simp [slackUtility, z]

/-- The counterexample satisfies precisely the consumer assumptions maintained in §16.4. -/
theorem slack_regularConsumers : RegularConsumers slackUtility :=
  ⟨fun h => ⟨(slackUtility_regular h).1.continuousOn,
    (slackUtility_regular h).2.monotoneOn _, slackUtility_lns h⟩,
    fun n => ⟨1, slackUtility_contingency n⟩⟩

/-- The displayed consumption and zero trading plans form an actual EPPPE. -/
theorem slack_epppe : EPPPE slackSecurities slackUtility slackEndowment
    (fun _ _ => 1) slackConsumption (fun _ => 0) := by
  refine ⟨fun _ _ => by norm_num, fun h => ?_, fun h z v hv => ?_,
    fun n k => ?_, fun _ s => Fin.elim0 s⟩
  · refine ⟨legitimate_zero slackSecurities, fun n k => ?_, fun n => ?_⟩
    · simp [slackConsumption]
      split_ifs <;> norm_num
    · fin_cases h <;> fin_cases n <;>
        simp [slackConsumption, slackEndowment, dotProduct, transfer]
  · have h0 := hv.2.2 0
    have h1 := hv.2.2 1
    fin_cases h <;>
      simp [slackUtility, slackConsumption, slackEndowment, dotProduct,
        transfer] at h0 h1 ⊢ <;> linarith
  · fin_cases n <;> simp [slackConsumption, slackEndowment]

/-- **Problem 16.4, counterexample:** Alice's date1 budget is strict despite equilibrium
and all maintained consumer assumptions. -/
theorem problem_16_4_counterexample :
    RegularConsumers slackUtility ∧
      EPPPE slackSecurities slackUtility slackEndowment (fun _ _ => 1)
        slackConsumption (fun _ => 0) ∧
      (∑ k : Fin 1, (1 : ℝ) * slackConsumption 0 1 k) <
        (∑ k : Fin 1, (1 : ℝ) * slackEndowment 0 1 k) + transfer slackSecurities 0 1 := by
  refine ⟨slack_regularConsumers, slack_epppe, ?_⟩
  norm_num [slackConsumption, slackEndowment, transfer, Fin.sum_univ_one]

variable {N S K H : Type*} [Fintype K] [Fintype S] [Fintype H]

/-- A sufficient refinement: local insatiability using consumption at this node alone. -/
def ContingencyLNS (u : (N → K → ℝ) → ℝ) (n : N) : Prop :=
  ∀ x, NonnegativeBundle x → ∀ ε > 0, ∃ z, NonnegativeBundle z ∧
    (∀ m, m ≠ n → z m = x m) ∧ dist (z n) (x n) < ε ∧ u x < u z

/-- **Problem 16.4, sufficient condition:** node-specific local insatiability forces
that node's budget to bind, with the original portfolio unchanged. -/
theorem problem_16_4_budget_binds {A : Securities N S}
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ}
    {r : N → K → ℝ} {y : H → N → S → ℝ} (he : EPPPE A u e r x y)
    (h : H) (n : N) (hl : ContingencyLNS (u h) n) :
    r n ⬝ᵥ x h n = r n ⬝ᵥ e h n + transfer A (y h) n := by
  have hle := (he.feasible h).2.2 n
  by_contra hn
  have hlt := lt_of_le_of_ne hle hn
  have hop : IsOpen {v : K → ℝ | r n ⬝ᵥ v < r n ⬝ᵥ e h n + transfer A (y h) n} :=
    isOpen_lt (dotLinear (r n)).continuous_of_finiteDimensional continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop (x h n) hlt
  obtain ⟨z, hz, hsame, hdist, hu⟩ := hl (x h) (he.feasible h).2.1 ε hε
  have hf : FeasiblePlan A r (e h) z (y h) := by
    refine ⟨(he.feasible h).1, hz, fun m => ?_⟩
    by_cases hm : m = n
    · subst m
      exact (hb hdist).le
    · rw [hsame m hm]
      exact (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z (y h) hf)) hu

end Kreps.TimeAndUncertainty
