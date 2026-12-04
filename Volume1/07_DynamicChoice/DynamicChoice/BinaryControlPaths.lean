/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.BinaryControl
import DynamicChoice.ConditionalPaths

/-!
# Probability laws for binary controlled histories

Kreps I, Appendix 6, pp. 492–494 and 514–516. Countable states may encode the
entire observed history and past actions. The infinite path law is constructed
from the transition probabilities, and finite expectations are identified with
its coordinate integrals. Nonnegative discounted rewards are integrated by Tonelli.
-/

namespace Kreps.DynamicChoice.BinaryControl

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

variable {H : Type*} [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H]
variable (q : H → Set.Icc (0 : ℝ) 1) (step : H → Bool → H)

/-- The probability kernel of the next binary observation and resulting controlled state. -/
noncomputable def transition (t : ℕ) :
    Kernel (PartialHistory (fun _ => H) t) H where
  toFun := fun h => ENNReal.ofReal (q (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) •
      Measure.dirac (step (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) false) +
    ENNReal.ofReal (1 - (q (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) : ℝ)) •
      Measure.dirac (step (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) true)
  measurable' := measurable_of_countable _

/-- Each controlled transition has total mass one. -/
theorem transition_isMarkov (t : ℕ) : IsMarkovKernel (transition q step t) := by
  constructor
  intro h
  constructor
  simp only [transition, Kernel.coe_mk, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (q _).property.1 (sub_nonneg.mpr (q _).property.2)]
  simp

attribute [instance] transition_isMarkov

/-- The infinite probability law starting from any observed controlled history. -/
noncomputable def pathLaw (h : H) : Measure (ℕ → H) :=
  conditionalPathLaw (transition q step) 0 (fun _ => h)

/-- The constructed path law is a probability measure. -/
theorem pathLaw_probability (h : H) : IsProbabilityMeasure (pathLaw q step h) :=
  inferInstanceAs
    (IsProbabilityMeasure (conditionalPathLaw (transition q step) 0 (fun _ => h)))

attribute [instance] pathLaw_probability

/-- Nonnegative finite expectation under the controlled binary transitions. -/
noncomputable def nonnegativeExpectation : ℕ → (H → ℝ≥0∞) → H → ℝ≥0∞
  | 0, f, h => f h
  | n + 1, f, h => ENNReal.ofReal (q h) * nonnegativeExpectation n f (step h false) +
      ENNReal.ofReal (1 - (q h : ℝ)) * nonnegativeExpectation n f (step h true)

omit [Countable H] [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- Real and extended nonnegative finite expectations agree. -/
theorem expectation_ofReal (n : ℕ) (f : H → ℝ) (hf : ∀ h, 0 ≤ f h) (h : H) :
    ENNReal.ofReal (expectation (fun k => q k) step n f h) =
      nonnegativeExpectation q step n (fun k => ENNReal.ofReal (f k)) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [expectation, ENNReal.ofReal_add
        (mul_nonneg (q h).property.1
          (expectation_nonneg (fun k => q k) step (fun k => (q k).property) n hf _))
        (mul_nonneg (sub_nonneg.mpr (q h).property.2)
          (expectation_nonneg (fun k => q k) step (fun k => (q k).property) n hf _))]
      simp only [ENNReal.ofReal_mul (q h).property.1,
        ENNReal.ofReal_mul (sub_nonneg.mpr (q h).property.2), nonnegativeExpectation, ih]

/-- A constructed path's finite-date expectation is exactly repeated controlled branching. -/
theorem pathLaw_coordinate (f : H → ℝ≥0∞) (n a : ℕ)
    (h : PartialHistory (fun _ => H) a) :
    (∫⁻ ω, f (ω (a + n)) ∂conditionalPathLaw (transition q step) a h) =
      nonnegativeExpectation q step n f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
  induction n generalizing a h with
  | zero =>
      have he : ∀ᵐ ω ∂conditionalPathLaw (transition q step) a h,
          f (ω (a + 0)) = f (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) := by
        filter_upwards [conditionalPathLaw_support (transition q step) a h] with ω hω
        exact congrArg f (congrFun hω ⟨a, Finset.mem_Iic.mpr le_rfl⟩)
      rw [lintegral_congr_ae he]
      simp [nonnegativeExpectation]
  | succ n ih =>
      have hm : Measurable (fun ω : ℕ → H => f (ω (a + (n + 1)))) :=
        (measurable_of_countable f).comp (measurable_pi_apply _)
      rw [conditionalPathLaw_lintegral (transition q step) (Nat.le_succ a) h hm]
      have he : (fun k => ∫⁻ ω, f (ω (a + (n + 1)))
          ∂conditionalPathLaw (transition q step) (a + 1) k) =
          fun k => nonnegativeExpectation q step n f
            (k ⟨a + 1, Finset.mem_Iic.mpr le_rfl⟩) := by
        funext k
        rw [show a + (n + 1) = (a + 1) + n by omega]
        exact ih (a + 1) k
      rw [he]
      have hmap := congrArg
        (fun κ : Kernel (PartialHistory (fun _ => H) a) (H) => κ h)
        (Kernel.map_partialTraj_succ_self (X := fun _ => H)
          (κ := (transition q step)) a)
      rw [Kernel.map_apply _ (measurable_pi_apply _)] at hmap
      rw [← lintegral_map (measurable_of_countable _)
        (measurable_pi_apply _), hmap]
      change (∫⁻ k, nonnegativeExpectation q step n f k
        ∂(ENNReal.ofReal (q (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩)) •
          Measure.dirac (step (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) false) +
          ENNReal.ofReal (1 - (q (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) : ℝ)) •
          Measure.dirac (step (h ⟨a, Finset.mem_Iic.mpr le_rfl⟩) true))) = _
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      simp [nonnegativeExpectation]


/-- A reward is realized at the next state, after the current random observation. -/
noncomputable def pathPayoff (δ : ℝ) (r : H → ℝ) (ω : ℕ → H) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (δ ^ n * r (ω (n + 1)))

/-- Actual expected infinite rewards equal the sum of conditional expected period rewards. -/
theorem pathPayoff_expectation {δ : ℝ} (hδ : 0 ≤ δ) (r : H → ℝ)
    (hr : ∀ h, 0 ≤ r h) (h : H)
    (hs : Summable (fun n => δ ^ n * expectation (fun k => q k) step n
      (fun k => (q k : ℝ) * r (step k false) +
        (1 - (q k : ℝ)) * r (step k true)) h)) :
    (∫⁻ ω, pathPayoff δ r ω ∂pathLaw q step h) =
      ENNReal.ofReal (∑' n, δ ^ n * expectation (fun k => q k) step n
        (fun k => (q k : ℝ) * r (step k false) +
          (1 - (q k : ℝ)) * r (step k true)) h) := by
  have hm n : Measurable (fun ω : ℕ → H =>
      ENNReal.ofReal (δ ^ n * r (ω (n + 1)))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_of_countable r).comp (measurable_pi_apply _)))
  have he n := pathLaw_coordinate q step (fun k => ENNReal.ofReal (r k)) (n + 1) 0
    (fun _ => h)
  simp only [zero_add] at he
  have hp k := (q k).property
  have hmean k : 0 ≤ (q k : ℝ) * r (step k false) +
      (1 - (q k : ℝ)) * r (step k true) :=
    add_nonneg (mul_nonneg (hp k).1 (hr _))
      (mul_nonneg (sub_nonneg.mpr (hp k).2) (hr _))
  simp only [pathPayoff]
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (pow_nonneg hδ n)
      (expectation_nonneg (fun k => q k) step hp n hmean h)) hs]
  apply tsum_congr
  intro n
  simp_rw [ENNReal.ofReal_mul (pow_nonneg hδ n)]
  rw [lintegral_const_mul _ (by fun_prop)]
  change ENNReal.ofReal (δ ^ n) *
      (∫⁻ ω, ENNReal.ofReal (r (ω (n + 1)))
        ∂conditionalPathLaw (transition q step) 0 (fun _ => h)) = _
  rw [he n, ← expectation_ofReal q step (n + 1) r hr h,
    expectation_succ_end]

end Kreps.DynamicChoice.BinaryControl
