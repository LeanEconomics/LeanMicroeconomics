/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.ClassicalDemand.WelfareBasic

/-!
# Equivalent and compensating variations

Kreps I, Definition 12.8 and Proposition 12.9, pp. 296–298. The signs make a welfare
gain positive. These results allow zero income and preserve the chapter's continuous
locally insatiable utility assumptions. Price comparisons also allow several prices
to move together in the same direction.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Definition 12.8:** income added at old prices to achieve the new-price utility. -/
noncomputable def EquivalentVariation (u : (Fin k → ℝ) → ℝ)
    (p₀ p₁ : Fin k → ℝ) (y : ℝ) : ℝ :=
  expenditure u p₀ (indirectUtility u p₁ y) - y

/-- **Definition 12.8:** income subtracted at new prices to retain old-price utility. -/
noncomputable def CompensatingVariation (u : (Fin k → ℝ) → ℝ)
    (p₀ p₁ : Fin k → ℝ) (y : ℝ) : ℝ :=
  y - expenditure u p₁ (indirectUtility u p₀ y)

/-- The expenditure required for the utility of the zero bundle is zero. -/
theorem expenditure_zero_bundle (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : expenditure u p (u 0) = 0 := by
  have hx : (0 : Fin k → ℝ) ∈ hicksianDemand u p (u 0) := by
    refine ⟨⟨fun _ => le_rfl, le_rfl⟩, fun x hx => ?_⟩
    rw [dotProduct_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx.1 i)
  simpa using expenditure_eq_of_mem hx

/-- Both variations vanish at zero income, since zero is the only affordable bundle. -/
theorem variations_zero (u : (Fin k → ℝ) → ℝ) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) :
    EquivalentVariation u p₀ p₁ 0 = 0 ∧ CompensatingVariation u p₀ p₁ 0 = 0 := by
  simp [EquivalentVariation, CompensatingVariation, exp_indirectUtility_zero_wealth u hp₀,
    exp_indirectUtility_zero_wealth u hp₁, expenditure_zero_bundle u hp₀,
    expenditure_zero_bundle u hp₁]

/-- **Proposition 12.9:** both variations are differences of expenditure at a fixed utility. -/
theorem proposition_12_9 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {y : ℝ} (hy : 0 ≤ y) :
    EquivalentVariation u p₀ p₁ y =
        expenditure u p₀ (indirectUtility u p₁ y) - expenditure u p₁ (indirectUtility u p₁ y) ∧
      CompensatingVariation u p₀ p₁ y =
        expenditure u p₀ (indirectUtility u p₀ y) - expenditure u p₁ (indirectUtility u p₀ y) := by
  rw [equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₀ hy,
    equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₁ hy]
  exact ⟨rfl, rfl⟩

/-- The equivalent variation satisfies the indifference equation in Definition 12.8. -/
theorem equivalentVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p₀ (y + EquivalentVariation u p₀ p₁ y) = indirectUtility u p₁ y := by
  rcases hy.eq_or_lt with heq | hpos
  · rw [← heq, (variations_zero u hp₀ hp₁).1, zero_add,
      exp_indirectUtility_zero_wealth u hp₀, exp_indirectUtility_zero_wealth u hp₁]
  · have h := (footnote_3_I_22 (representsOn_utilityPref _ u) hu hl hp₀ hp₁ hpos).1
    rwa [equation_3_I_1 (representsOn_utilityPref _ u) hu hl hp₀ hy] at h

/-- The compensating variation satisfies the indifference equation in Definition 12.8. -/
theorem compensatingVariation_indifference {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility u p₁ (y - CompensatingVariation u p₀ p₁ y) = indirectUtility u p₀ y := by
  rcases hy.eq_or_lt with heq | hpos
  · rw [← heq, (variations_zero u hp₀ hp₁).2, sub_zero,
      exp_indirectUtility_zero_wealth u hp₀, exp_indirectUtility_zero_wealth u hp₁]
  · have h := cv_indirectUtility (representsOn_utilityPref _ u) hu hl hp₀ hp₁ hpos
    rwa [equation_3_I_2 (representsOn_utilityPref _ u) hu hl hp₁ hy] at h

/-- Definition 12.8 determines the equivalent variation uniquely on feasible incomes. -/
theorem equivalentVariation_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) {y z : ℝ} (hz : 0 ≤ y + z)
    (heq : indirectUtility u p₀ (y + z) = indirectUtility u p₁ y) :
    z = EquivalentVariation u p₀ p₁ y := by
  unfold EquivalentVariation
  rw [← heq, equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₀ hz]
  ring

/-- Definition 12.8 determines the compensating variation uniquely on feasible incomes. -/
theorem compensatingVariation_unique {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₁ : StrictlyPositive p₁) {y z : ℝ} (hz : 0 ≤ y - z)
    (heq : indirectUtility u p₁ (y - z) = indirectUtility u p₀ y) :
    z = CompensatingVariation u p₀ p₁ y := by
  unfold CompensatingVariation
  rw [← heq, equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp₁ hz]
  ring

/-- Both measures are nonnegative when prices fall (Kreps I, p. 297). -/
theorem variations_nonneg_of_price_fall {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) (hprices : p₁ ≤ p₀)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ EquivalentVariation u p₀ p₁ y ∧ 0 ≤ CompensatingVariation u p₀ p₁ y := by
  obtain ⟨he, hc⟩ := proposition_12_9 hu hl hp₀ hp₁ hy
  rw [he, hc]
  exact ⟨sub_nonneg.mpr (proposition_3_E_2_ii_prices u hp₁ hprices _),
    sub_nonneg.mpr (proposition_3_E_2_ii_prices u hp₁ hprices _)⟩

/-- Both measures are nonpositive when prices rise (Kreps I, p. 297). -/
theorem variations_nonpos_of_price_rise {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p₀ p₁ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hp₁ : StrictlyPositive p₁) (hprices : p₀ ≤ p₁)
    {y : ℝ} (hy : 0 ≤ y) :
    EquivalentVariation u p₀ p₁ y ≤ 0 ∧ CompensatingVariation u p₀ p₁ y ≤ 0 := by
  obtain ⟨he, hc⟩ := proposition_12_9 hu hl hp₀ hp₁ hy
  rw [he, hc]
  exact ⟨sub_nonpos.mpr (proposition_3_E_2_ii_prices u hp₀ hprices _),
    sub_nonpos.mpr (proposition_3_E_2_ii_prices u hp₀ hprices _)⟩

end Kreps.ProducerConsumerSurplus
