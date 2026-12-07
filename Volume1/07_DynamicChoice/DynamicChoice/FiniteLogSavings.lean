/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.LogAllocation

/-!
# Literal four-period consumption and savings

Kreps I, Appendix 6, Example 1, p. 486, and its solution on pp. 507–508.
Initial wealth is 1000, the gross interest factor is 1.05 and the utility discount
factor is 0.9. Sequential solvency is equivalent to the present-value budget.
The exact globally optimal consumption plan includes all nonnegative boundary plans
through the negative-infinite extension of logarithmic utility.
-/

namespace Kreps.DynamicChoice

open scoped BigOperators

/-- Positive prices enter the global logarithmic allocation condition through expenditure. -/
theorem priced_logAllocation_optimal {I : Type*} [Fintype I] (w p y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k)
    (hscale : ∀ i, w i = k * p i * y i) (x : I → ℝ) (hx : ∀ i, 0 < x i)
    (hbudget : (∑ i, p i * x i) ≤ ∑ i, p i * y i) :
    logAllocationUtility w x ≤ logAllocationUtility w y := by
  have hsum : (∑ i, w i * (Real.log (x i) - Real.log (y i))) ≤
      ∑ i, k * (p i * x i - p i * y i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (log_tangent_bound (hx i) (hy i)) (hw i)
    convert h using 1
    rw [hscale i]
    field_simp [(hy i).ne']
  have hb : k * ((∑ i, p i * x i) - ∑ i, p i * y i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hbudget)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold logAllocationUtility
  linarith

/-- The expenditure optimum dominates boundary allocations with negative-infinite utility. -/
theorem priced_extendedLogUtility_optimal {I : Type*} [Fintype I] (w p y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 < y i) {k : ℝ} (hk : 0 ≤ k)
    (hscale : ∀ i, w i = k * p i * y i) (x : I → ℝ)
    (hbudget : (∑ i, p i * x i) ≤ ∑ i, p i * y i) :
    extendedLogUtility w x ≤ extendedLogUtility w y := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · simpa [extendedLogUtility, hx, hy] using EReal.coe_le_coe
      (priced_logAllocation_optimal w p y hw hy hk hscale x hx hbudget)
  · simp [extendedLogUtility, hx]

/-- Literal four-date sequential solvency, with interest earned only on savings. -/
def FourDateSolvent (c : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ c 0 ≤ 1000 ∧ c 1 ≤ (21 / 20) * (1000 - c 0) ∧
    c 2 ≤ (21 / 20) * ((21 / 20) * (1000 - c 0) - c 1) ∧
    c 3 ≤ (21 / 20) * ((21 / 20) * ((21 / 20) * (1000 - c 0) - c 1) - c 2)

/-- The literal intertemporal budget in present-value units. -/
noncomputable def fourDateExpenditure (c : Fin 4 → ℝ) : ℝ :=
  ∑ i, (20 / 21 : ℝ) ^ i.val * c i

/-- Sequential solvency is exactly the printed present-value budget, including boundaries. -/
theorem fourDate_budget_iff (c : Fin 4 → ℝ) :
    FourDateSolvent c ↔ (∀ i, 0 ≤ c i) ∧ fourDateExpenditure c ≤ 1000 := by
  have he : fourDateExpenditure c = c 0 + (20 / 21) * c 1 + (400 / 441) * c 2 +
      (8000 / 9261) * c 3 := by
    norm_num [fourDateExpenditure, Fin.sum_univ_succ]
    ring
  rw [he]
  constructor
  · rintro ⟨hn, h0, h1, h2, h3⟩
    exact ⟨hn, by linarith⟩
  · rintro ⟨hn, hb⟩
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    have h3 := hn 3
    exact ⟨hn, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact optimal consumption: present-value spending is proportional to utility discount. -/
noncomputable def fourDateConsumption (i : Fin 4) : ℝ :=
  (1000000 / 3439) * (189 / 200 : ℝ) ^ i.val

/-- Every date's consumption in the proposed plan is strictly positive. -/
theorem fourDateConsumption_pos (i : Fin 4) : 0 < fourDateConsumption i := by
  unfold fourDateConsumption
  positivity

/-- The candidate spends all initial wealth in present-value units. -/
theorem fourDateConsumption_budget : fourDateExpenditure fourDateConsumption = 1000 := by
  norm_num [fourDateExpenditure, fourDateConsumption, Fin.sum_univ_succ]

/-- The exact plan can be implemented by the literal sequence of savings accounts. -/
theorem fourDateConsumption_solvent : FourDateSolvent fourDateConsumption :=
  (fourDate_budget_iff _).mpr ⟨fun i => (fourDateConsumption_pos i).le,
    fourDateConsumption_budget.le⟩

/-- **Example 1**, pp. 486 and 507: global optimum of the full four-date problem. -/
theorem example_1_consumption_optimal (c : Fin 4 → ℝ) (hc : FourDateSolvent c) :
    extendedLogUtility (fun i : Fin 4 => (9 / 10 : ℝ) ^ i.val) c ≤
      extendedLogUtility (fun i : Fin 4 => (9 / 10 : ℝ) ^ i.val) fourDateConsumption := by
  apply priced_extendedLogUtility_optimal _ (fun i => (20 / 21 : ℝ) ^ i.val)
    fourDateConsumption (fun i => by positivity) fourDateConsumption_pos
    (k := 3439 / 1000000) (by norm_num)
  · intro i
    fin_cases i <;> norm_num [fourDateConsumption]
  · change fourDateExpenditure c ≤ fourDateExpenditure fourDateConsumption
    rw [fourDateConsumption_budget]
    exact ((fourDate_budget_iff c).mp hc).2

/-- The two-period logarithmic Bellman objective, with the feasible boundary retained. -/
noncomputable def logSavingsObjective (β R wealth consume : ℝ) : EReal :=
  extendedLogUtility ![1, β] ![consume, R * (wealth - consume)]

/-- A global Bellman maximizer, valid for every positive continuation coefficient and return. -/
theorem logSavingsObjective_maximum {β R wealth : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hw : 0 < wealth) (consume : ℝ) :
    logSavingsObjective β R wealth consume ≤
      logSavingsObjective β R wealth (wealth / (1 + β)) := by
  have hd : 0 < 1 + β := by linarith
  have hs : wealth - wealth / (1 + β) = β * wealth / (1 + β) := by
    field_simp
    ring
  apply priced_extendedLogUtility_optimal ![1, β] ![1, 1 / R]
    ![wealth / (1 + β), R * (wealth - wealth / (1 + β))]
    (by intro i; fin_cases i <;> simp [hβ.le])
    (by
      intro i
      fin_cases i <;> dsimp
      · exact div_pos hw hd
      · rw [hs]; positivity)
    (k := (1 + β) / wealth) (by positivity)
  · intro i
    fin_cases i <;> dsimp
    · field_simp
    · rw [hs]; field_simp
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linarith

/-- The penultimate-date choice printed on p. 508 is globally optimal, not merely stationary. -/
theorem example_1_date_two {wealth : ℝ} (hw : 0 < wealth) (consume : ℝ) :
    logSavingsObjective (9 / 10) (21 / 20) wealth consume ≤
      logSavingsObjective (9 / 10) (21 / 20) wealth (wealth / (19 / 10)) := by
  convert logSavingsObjective_maximum (β := 9 / 10) (R := 21 / 20)
    (by norm_num) (by norm_num) hw consume using 1
  norm_num

/-- The wealth-independent constant produced by one logarithmic Bellman step. -/
noncomputable def logSavingsConstant (β R : ℝ) : ℝ :=
  Real.log (1 / (1 + β)) + β * Real.log (R * β / (1 + β))

/-- The maximized Bellman objective is affine in log wealth, with its exact constant. -/
theorem logSavingsObjective_value {β R wealth : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hw : 0 < wealth) :
    logSavingsObjective β R wealth (wealth / (1 + β)) =
      (((1 + β) * Real.log wealth + logSavingsConstant β R : ℝ) : EReal) := by
  have hd : 0 < 1 + β := by linarith
  have hs : R * (wealth - wealth / (1 + β)) = wealth * (R * β / (1 + β)) := by
    field_simp
    ring
  have hp : ∀ i : Fin 2, 0 < (![wealth / (1 + β),
      R * (wealth - wealth / (1 + β))] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> dsimp
    · positivity
    · rw [hs]; positivity
  simp only [logSavingsObjective, extendedLogUtility, ite_eq_left hp, logAllocationUtility,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  congr 1
  rw [hs, show wealth / (1 + β) = wealth * (1 / (1 + β)) by ring,
    Real.log_mul hw.ne' (ne_of_gt (by positivity : 0 < 1 / (1 + β))),
    Real.log_mul hw.ne' (ne_of_gt (by positivity : 0 < R * β / (1 + β)))]
  unfold logSavingsConstant
  ring

/-- An affine logarithmic continuation value, extended to negative infinity at zero wealth. -/
noncomputable def logAffineValue (A K wealth : ℝ) : EReal :=
  if 0 < wealth then ((A * Real.log wealth + K : ℝ) : EReal) else ⊥

/-- Discounting an affine logarithmic continuation gives the two-consumption objective. -/
theorem logAffine_bellman_identity {δ : ℝ} (hδ : 0 < δ) (A K R wealth consume : ℝ) :
    logAffineValue 1 0 consume + (δ : EReal) * logAffineValue A K (R * (wealth - consume)) =
      logSavingsObjective (δ * A) R wealth consume + ((δ * K : ℝ) : EReal) := by
  have hδ' : (0 : EReal) < δ := EReal.coe_pos.mpr hδ
  by_cases hc : 0 < consume <;> by_cases hs : 0 < R * (wealth - consume)
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs, logAllocationUtility, Fin.sum_univ_two, ← EReal.coe_mul, ← EReal.coe_add]
    ring
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs, EReal.mul_bot_of_pos hδ']
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs]
  · simp [logAffineValue, logSavingsObjective, extendedLogUtility, Fin.forall_fin_two,
      hc, hs, EReal.mul_bot_of_pos hδ']

/-- Coefficient on log wealth with `n + 1` dates of consumption remaining. -/
noncomputable def finiteSavingsWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + (9 / 10) * finiteSavingsWeight n

/-- Exact wealth-independent constants obtained by backward induction. -/
noncomputable def finiteSavingsConstant : ℕ → ℝ
  | 0 => 0
  | n + 1 => logSavingsConstant ((9 / 10) * finiteSavingsWeight n) (21 / 20) +
      (9 / 10) * finiteSavingsConstant n

/-- The value function for any remaining finite number of dates in Example 1. -/
noncomputable def finiteSavingsValue (n : ℕ) (wealth : ℝ) : EReal :=
  logAffineValue (finiteSavingsWeight n) (finiteSavingsConstant n) wealth

/-- Each backward value coefficient is positive. -/
theorem finiteSavingsWeight_pos (n : ℕ) : 0 < finiteSavingsWeight n := by
  induction n with
  | zero => norm_num [finiteSavingsWeight]
  | succ n ih => simp only [finiteSavingsWeight]; positivity

/-- The value at the last date is the logarithm of all remaining wealth. -/
theorem finiteSavingsValue_terminal (wealth : ℝ) :
    finiteSavingsValue 0 wealth = logAffineValue 1 0 wealth := rfl

/-- Every backward step attains the claimed value at its explicit consumption fraction. -/
theorem finiteSavings_step_attained (n : ℕ) {wealth : ℝ} (hw : 0 < wealth) :
    logAffineValue 1 0 (wealth / finiteSavingsWeight (n + 1)) +
      ((9 / 10 : ℝ) : EReal) * finiteSavingsValue n
        ((21 / 20) * (wealth - wealth / finiteSavingsWeight (n + 1))) =
      finiteSavingsValue (n + 1) wealth := by
  change logAffineValue 1 0 _ + ((9 / 10 : ℝ) : EReal) *
    logAffineValue _ _ _ = _
  rw [logAffine_bellman_identity (by norm_num)]
  have hβ : 0 < (9 / 10 : ℝ) * finiteSavingsWeight n := by
    exact mul_pos (by norm_num) (finiteSavingsWeight_pos n)
  rw [finiteSavingsWeight, logSavingsObjective_value hβ (by norm_num) hw]
  simp only [finiteSavingsValue, logAffineValue, ite_eq_left hw, finiteSavingsWeight,
    finiteSavingsConstant, ← EReal.coe_add]
  congr 1
  ring

/-- No feasible or boundary action improves on the explicit backward-induction choice. -/
theorem finiteSavings_step_maximum (n : ℕ) {wealth : ℝ} (hw : 0 < wealth)
    (consume : ℝ) :
    logAffineValue 1 0 consume + ((9 / 10 : ℝ) : EReal) *
      finiteSavingsValue n ((21 / 20) * (wealth - consume)) ≤
        finiteSavingsValue (n + 1) wealth := by
  rw [← finiteSavings_step_attained n hw]
  change logAffineValue 1 0 _ + ((9 / 10 : ℝ) : EReal) * logAffineValue _ _ _ ≤
    logAffineValue 1 0 _ + ((9 / 10 : ℝ) : EReal) * logAffineValue _ _ _
  rw [logAffine_bellman_identity (by norm_num), logAffine_bellman_identity (by norm_num)]
  exact add_le_add (logSavingsObjective_maximum
    (mul_pos (by norm_num) (finiteSavingsWeight_pos n)) (by norm_num) hw consume) le_rfl

/-- The backward-induction consumption fraction is feasible at every positive wealth. -/
theorem finiteSavings_choice_feasible (n : ℕ) {wealth : ℝ} (hw : 0 < wealth) :
    0 < wealth / finiteSavingsWeight (n + 1) ∧
      wealth / finiteSavingsWeight (n + 1) < wealth := by
  have hβ : 0 < (9 / 10 : ℝ) * finiteSavingsWeight n :=
    mul_pos (by norm_num) (finiteSavingsWeight_pos n)
  have hd : 0 < finiteSavingsWeight (n + 1) := finiteSavingsWeight_pos _
  refine ⟨div_pos hw hd, (div_lt_iff₀ hd).mpr ?_⟩
  rw [finiteSavingsWeight]
  nlinarith

/-- Exact Bellman equation over all feasible consumptions, including zero wealth. -/
theorem finiteSavings_bellman (n : ℕ) {wealth : ℝ} (hw : 0 ≤ wealth) :
    finiteSavingsValue (n + 1) wealth =
      ⨆ consume : ℝ, ⨆ (_ : 0 ≤ consume ∧ consume ≤ wealth),
        logAffineValue 1 0 consume + ((9 / 10 : ℝ) : EReal) *
          finiteSavingsValue n ((21 / 20) * (wealth - consume)) := by
  rcases hw.eq_or_lt with he | hp
  · subst wealth
    apply le_antisymm
    · simp [finiteSavingsValue, logAffineValue]
    · apply iSup_le
      intro consume
      apply iSup_le
      rintro ⟨hc, hc'⟩
      have he : consume = 0 := le_antisymm hc' hc
      subst consume
      norm_num [finiteSavingsValue, logAffineValue]
  · apply le_antisymm
    · obtain ⟨hc, hc'⟩ := finiteSavings_choice_feasible n hp
      rw [← finiteSavings_step_attained n hp]
      exact le_iSup_of_le (wealth / finiteSavingsWeight (n + 1))
        (le_iSup_of_le ⟨hc.le, hc'.le⟩ le_rfl)
    · exact iSup_le fun consume => iSup_le fun _ => finiteSavings_step_maximum n hp consume

/-- The four backward consumption fractions are exactly those of the source example. -/
theorem example_1_backward_weights :
    finiteSavingsWeight 0 = 1 ∧ finiteSavingsWeight 1 = 19 / 10 ∧
      finiteSavingsWeight 2 = 271 / 100 ∧ finiteSavingsWeight 3 = 3439 / 1000 := by
  norm_num [finiteSavingsWeight]

/-- Consuming all wealth is optimal at the last date, including zero wealth. -/
theorem finiteSavings_terminal_maximum {wealth consume : ℝ} (hcw : consume ≤ wealth) :
    logAffineValue 1 0 consume ≤ finiteSavingsValue 0 wealth := by
  rw [finiteSavingsValue_terminal]
  by_cases hp : 0 < consume
  · have hw : 0 < wealth := hp.trans_le hcw
    simpa only [logAffineValue, ite_eq_left hp, ite_eq_left hw, one_mul, add_zero] using
      EReal.coe_le_coe (Real.log_le_log hp hcw)
  · simp [logAffineValue, hp]

/-- The four actual account balances immediately before consumption in the optimal plan. -/
noncomputable def fourDateWealth : Fin 4 → ℝ :=
  ![1000,
    (21 / 20) * (1000 - fourDateConsumption 0),
    (21 / 20) * ((21 / 20) * (1000 - fourDateConsumption 0) - fourDateConsumption 1),
    (21 / 20) * ((21 / 20) * ((21 / 20) * (1000 - fourDateConsumption 0) -
      fourDateConsumption 1) - fourDateConsumption 2)]

/-- The globally optimal four-date plan coincides with every backward-induction prescription. -/
theorem fourDateConsumption_backward (i : Fin 4) :
    fourDateConsumption i = fourDateWealth i / finiteSavingsWeight (3 - i.val) := by
  fin_cases i <;> norm_num [fourDateConsumption, fourDateWealth, finiteSavingsWeight]

/-- The displayed penultimate value formula on p. 508, with the exact printed constant. -/
theorem example_1_date_two_value {wealth : ℝ} (hw : 0 < wealth) :
    finiteSavingsValue 1 wealth =
      (((19 / 10) * Real.log wealth + Real.log (10 / 19) +
        (9 / 10) * Real.log (189 / 380) : ℝ) : EReal) := by
  simp only [finiteSavingsValue, finiteSavingsWeight, finiteSavingsConstant,
    logSavingsConstant, logAffineValue, ite_eq_left hw]
  norm_num
  ac_rfl

end Kreps.DynamicChoice
