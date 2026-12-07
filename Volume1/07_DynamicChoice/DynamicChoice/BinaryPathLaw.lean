/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.ContingentSavings
import DynamicChoice.ConditionalPaths

/-!
# Infinite fair-return path laws

Kreps I, Appendix 6, Example 2, pp. 521–523. The finite binary expectations are
identified with actual expectations under a constructed infinite-history probability
law. Every transition appends one independent fair return signal. Nonnegative infinite
utility is then integrated by monotone convergence, retaining the source's full horizon.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

variable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)]

/-- A fair next return, preserving the entire observed return history. -/
noncomputable def fairHistoryTransition (t : ℕ) :
    Kernel (PartialHistory (fun _ => List Bool) t) (List Bool) where
  toFun := fun h => (2 : ℝ≥0∞)⁻¹ • Measure.dirac (false :: h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (true :: h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
  measurable' := measurable_of_countable _

/-- The literal half-half return transition is a probability kernel. -/
theorem fairHistoryTransition_isMarkov (t : ℕ) : IsMarkovKernel (fairHistoryTransition t) := by
  constructor
  intro h
  constructor
  norm_num [fairHistoryTransition, Measure.add_apply, Measure.smul_apply]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

attribute [instance] fairHistoryTransition_isMarkov

/-- Infinite fair-return histories constructed from their primitive transitions. -/
noncomputable def fairHistoryPathLaw (h : List Bool) : Measure (ℕ → List Bool) :=
  conditionalPathLaw fairHistoryTransition 0 (fun _ => h)

/-- The constructed infinite fair-return law has total mass one. -/
theorem fairHistoryPathLaw_probability (h : List Bool) :
    IsProbabilityMeasure (fairHistoryPathLaw h) :=
  inferInstanceAs (IsProbabilityMeasure (conditionalPathLaw fairHistoryTransition 0 (fun _ => h)))

attribute [instance] fairHistoryPathLaw_probability

/-- Extended nonnegative finite expectation under fair binary transitions. -/
noncomputable def binaryNonnegativeExpectation : ℕ → (List Bool → ℝ≥0∞) → List Bool → ℝ≥0∞
  | 0, f, h => f h
  | n + 1, f, h => (2 : ℝ≥0∞)⁻¹ * binaryNonnegativeExpectation n f (false :: h) +
      (2 : ℝ≥0∞)⁻¹ * binaryNonnegativeExpectation n f (true :: h)

omit [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)] in
/-- A finite real nonnegative binary expectation agrees with its extended counterpart. -/
theorem binaryExpectation_ofReal (n : ℕ) (f : List Bool → ℝ) (hf : ∀ h, 0 ≤ f h)
    (h : List Bool) :
    ENNReal.ofReal (binaryExpectation n f h) =
      binaryNonnegativeExpectation n (fun k => ENNReal.ofReal (f k)) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [binaryExpectation, ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_add (binaryExpectation_nonneg n hf _) (binaryExpectation_nonneg n hf _)]
      simp only [binaryNonnegativeExpectation, ih, ENNReal.ofReal_ofNat, div_eq_mul_inv]
      ring

/-- A constructed path's finite-date expectation is exactly repeated fair branching. -/
theorem fairHistoryPathLaw_coordinate (f : List Bool → ℝ≥0∞) (n a : ℕ)
    (h : PartialHistory (fun _ => List Bool) a) :
    (∫⁻ ω, f (ω (a + n)) ∂conditionalPathLaw fairHistoryTransition a h) =
      binaryNonnegativeExpectation n f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
  induction n generalizing a h with
  | zero =>
      have he : ∀ᵐ ω ∂conditionalPathLaw fairHistoryTransition a h,
          f (ω (a + 0)) = f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
        filter_upwards [conditionalPathLaw_support fairHistoryTransition a h] with ω hω
        exact congrArg f (congrFun hω ⟨a, Finset.mem_Iic.mpr le_rfl⟩)
      rw [lintegral_congr_ae he]
      simp [binaryNonnegativeExpectation]
  | succ n ih =>
      have hm : Measurable (fun ω : ℕ → List Bool => f (ω (a + (n + 1)))) :=
        (measurable_of_countable f).comp (measurable_pi_apply _)
      rw [conditionalPathLaw_lintegral fairHistoryTransition (Nat.le_succ a) h hm]
      have he : (fun k => ∫⁻ ω, f (ω (a + (n + 1)))
          ∂conditionalPathLaw fairHistoryTransition (a + 1) k) =
          fun k => binaryNonnegativeExpectation n f
            (k ⟨a + 1, Finset.mem_Iic.mpr le_rfl⟩) := by
        funext k
        rw [show a + (n + 1) = (a + 1) + n by omega]
        exact ih (a + 1) k
      rw [he]
      have hmap := congrArg
        (fun κ : Kernel (PartialHistory (fun _ => List Bool) a) (List Bool) => κ h)
        (Kernel.map_partialTraj_succ_self (X := fun _ => List Bool)
          (κ := fairHistoryTransition) a)
      rw [Kernel.map_apply _ (measurable_pi_apply _)] at hmap
      rw [← lintegral_map (measurable_of_countable _)
        (measurable_pi_apply _), hmap]
      change (∫⁻ k, binaryNonnegativeExpectation n f k
        ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac (false :: h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (true :: h ⟨a, Finset.mem_Iic.mpr le_rfl⟩))) = _
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      simp [binaryNonnegativeExpectation]

/-- The literal nonnegative infinite discounted square-root utility on complete return paths. -/
noncomputable def savingsPathUtility (P : ContingentSavingsPlan) (ω : ℕ → List Bool) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal ((9 / 10 : ℝ) ^ n * Real.sqrt (P.consumption (ω n)))

/-- Each path's infinite utility is measurable, without assuming a finite horizon. -/
theorem savingsPathUtility_measurable (P : ContingentSavingsPlan) :
    Measurable (savingsPathUtility P) := by
  apply Measurable.tsum
  intro n
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.continuous_sqrt.measurable.comp
      ((measurable_of_countable P.consumption).comp (measurable_pi_apply n))))

/-- Expected infinite path utility equals the convergent sum of finite fair-return expectations. -/
theorem savingsPathUtility_expectation (P : ContingentSavingsPlan) (h : List Bool) :
    (∫⁻ ω, savingsPathUtility P ω ∂fairHistoryPathLaw h) =
      ENNReal.ofReal (contingentSavingsValue P h) := by
  have hm n : Measurable (fun ω : ℕ → List Bool =>
      ENNReal.ofReal ((9 / 10 : ℝ) ^ n * Real.sqrt (P.consumption (ω n)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_sqrt.measurable.comp
        ((measurable_of_countable P.consumption).comp (measurable_pi_apply n))))
  simp only [savingsPathUtility]
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  rw [contingentSavingsValue, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (pow_nonneg (by norm_num) n)
      (binaryExpectation_nonneg n (fun _ => Real.sqrt_nonneg _) h))
    (contingentSavings_summable P h)]
  apply tsum_congr
  intro n
  simp_rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) n)]
  rw [lintegral_const_mul _ (by fun_prop)]
  have he := fairHistoryPathLaw_coordinate (fun k => ENNReal.ofReal (Real.sqrt (P.consumption k)))
    n 0 (fun _ => h)
  simp only [zero_add] at he
  change ENNReal.ofReal ((9 / 10 : ℝ) ^ n) *
      (∫⁻ ω, ENNReal.ofReal (Real.sqrt (P.consumption (ω n)))
        ∂conditionalPathLaw fairHistoryTransition 0 (fun _ => h)) = _
  rw [he, ← binaryExpectation_ofReal n (fun k => Real.sqrt (P.consumption k))
    (fun _ => Real.sqrt_nonneg _) h]

/-- The constructed fixed-fraction plan maximizes actual expected infinite path utility. -/
theorem example_2_path_optimal (P : ContingentSavingsPlan) :
    (∫⁻ ω, savingsPathUtility P ω ∂fairHistoryPathLaw []) ≤
      ∫⁻ ω, savingsPathUtility (fixedFractionPlan (P.wealth []) (P.wealth_nonneg [])) ω
        ∂fairHistoryPathLaw [] := by
  rw [savingsPathUtility_expectation, savingsPathUtility_expectation]
  exact ENNReal.ofReal_le_ofReal (example_2_contingent_optimal P)

/-- The exact value of the optimal strategy from any nonnegative initial wealth. -/
theorem example_2_path_value (initial : ℝ) (hi : 0 ≤ initial) :
    (∫⁻ ω, savingsPathUtility (fixedFractionPlan initial hi) ω ∂fairHistoryPathLaw []) =
      ENNReal.ofReal (sqrtSavingsLimit * Real.sqrt initial) := by
  rw [savingsPathUtility_expectation, fixedFractionPlan_value]
  rfl

/-- The same path-expectation optimum holds after every observed return history. -/
theorem example_2_conditional_path_optimal (P : ContingentSavingsPlan) (h : List Bool) :
    (∫⁻ ω, savingsPathUtility P ω ∂fairHistoryPathLaw h) ≤
      ∫⁻ ω, savingsPathUtility (fixedFractionPlan (P.wealth h) (P.wealth_nonneg h)) ω
        ∂fairHistoryPathLaw [] := by
  rw [savingsPathUtility_expectation, savingsPathUtility_expectation]
  exact ENNReal.ofReal_le_ofReal (example_2_conditional_optimal P h)

end Kreps.DynamicChoice
