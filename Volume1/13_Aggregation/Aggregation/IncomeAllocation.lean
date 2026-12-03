/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Optimal fixed-share income allocation

Kreps I, Problem 13.4(a), p. 327. Weighted AM–GM and its equality criterion
prove the prescribed unique maximizer. The proof includes zero weights and zero
total income, both explicitly allowed on the rendered source page. A zero exponent
contributes one; no positive-share restriction is imposed.
-/

namespace Kreps.Aggregation
open scoped BigOperators

/-- Problem 13.4(a): the weighted product of individual utility values at assigned incomes. -/
noncomputable def weightedIncomeProduct {ι : Type*} [Fintype ι]
    (α β y : ι → ℝ) : ℝ := ∏ i, (β i * y i) ^ α i

/-- Normalize income allocations by their fixed-share candidate; zero weights contribute one. -/
theorem incomeProduct_factor {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 < β i)
    (hy : ∀ i, 0 ≤ y i) (hY : 0 < Y) :
    weightedIncomeProduct α β y = weightedIncomeProduct α β (fun i => α i * Y) *
      ∏ i, (y i / (α i * Y)) ^ α i := by
  unfold weightedIncomeProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : α i = 0
  · simp [hi]
  · rw [← Real.mul_rpow (mul_nonneg (hβ i).le (mul_nonneg (hα i) hY.le))
      (div_nonneg (hy i) (mul_nonneg (hα i) hY.le))]
    congr 1
    field_simp

/-- At positive total income the fixed-share product is positive, including zero-share
consumers. -/
theorem incomeProduct_optimum_positive {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 < β i)
    (hY : 0 < Y) : 0 < weightedIncomeProduct α β (fun i => α i * Y) := by
  apply Finset.prod_pos
  intro i _
  by_cases hi : α i = 0
  · simp [hi]
  · exact Real.rpow_pos_of_pos (mul_pos (hβ i)
      (mul_pos (lt_of_le_of_ne (hα i) (Ne.symm hi)) hY)) _

/-- The weighted sum of normalized incomes is at most one; zero shares cannot increase it. -/
theorem incomeShare_ratio_sum_le {ι : Type*} [Fintype ι]
    {α y : ι → ℝ} {Y : ℝ} (hy : ∀ i, 0 ≤ y i)
    (hY : 0 < Y) (hs : ∑ i, y i ≤ Y) :
    ∑ i, α i * (y i / (α i * Y)) ≤ 1 := by
  calc
    _ ≤ ∑ i, y i / Y := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : α i = 0
      · simp only [hi, zero_mul, div_zero]
        exact div_nonneg (hy i) hY.le
      · have he : α i * (y i / (α i * Y)) = y i / Y := by field_simp
        exact he.le
    _ = (∑ i, y i) / Y := (Finset.sum_div _ _ _).symm
    _ ≤ 1 := (div_le_one hY).mpr hs

/-- Weighted AM–GM bounds every feasible allocation by the fixed-share income allocation. -/
theorem incomeProduct_max {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    (hβ : ∀ i, 0 < β i) (hy : ∀ i, 0 ≤ y i) (hY : 0 < Y) (hs : ∑ i, y i ≤ Y) :
    weightedIncomeProduct α β y ≤ weightedIncomeProduct α β (fun i => α i * Y) := by
  have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ α
    (fun i => y i / (α i * Y)) (fun i _ => hα i) hsα
    (fun i _ => div_nonneg (hy i) (mul_nonneg (hα i) hY.le))
  have hle := hg.trans (incomeShare_ratio_sum_le hy hY hs)
  rw [incomeProduct_factor hα hβ hy hY]
  exact mul_le_of_le_one_right (incomeProduct_optimum_positive hα hβ hY).le hle

/-- Equality in the income-product bound forces every income to equal its share, including zero
shares. -/
theorem incomeProduct_unique {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    (hβ : ∀ i, 0 < β i) (hy : ∀ i, 0 ≤ y i) (hY : 0 < Y) (hs : ∑ i, y i ≤ Y)
    (he : weightedIncomeProduct α β y = weightedIncomeProduct α β (fun i => α i * Y)) :
    y = fun i => α i * Y := by
  have hp := incomeProduct_optimum_positive hα hβ hY
  rw [incomeProduct_factor hα hβ hy hY] at he
  have hp1 : ∏ i, (y i / (α i * Y)) ^ α i = 1 := by nlinarith
  have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ α
    (fun i => y i / (α i * Y)) (fun i _ => hα i) hsα
    (fun i _ => div_nonneg (hy i) (mul_nonneg (hα i) hY.le))
  have hs1 : ∑ i, α i * (y i / (α i * Y)) = 1 :=
    le_antisymm (incomeShare_ratio_sum_le hy hY hs) (hp1 ▸ hg)
  have hsame := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ α
    (fun i => y i / (α i * Y)) (fun i _ => hα i) hsα
    (fun i _ => div_nonneg (hy i) (mul_nonneg (hα i) hY.le))).mp (hp1.trans hs1.symm)
  have hpos : ∀ i, α i ≠ 0 → y i = α i * Y := by
    intro i hi
    have hh := hsame i (Finset.mem_univ _) hi
    rw [hs1] at hh
    exact (div_eq_one_iff_eq (mul_ne_zero hi hY.ne')).mp hh
  have hle : ∀ i, α i * Y ≤ y i := by
    intro i
    by_cases hi : α i = 0
    · simpa [hi] using hy i
    · exact (hpos i hi).ge
  have hsum : ∑ i, α i * Y = ∑ i, y i := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ => hle i))
    simpa [← Finset.sum_mul, hsα] using hs
  funext i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ _)).symm

/-- Nonnegative individual incomes with total expenditure at most the available income. -/
def IncomeAllocations {ι : Type*} [Fintype ι] (Y : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ Y}

/-- Nonnegative shares summing to one give a feasible income allocation. -/
theorem incomeShares_feasible {ι : Type*} [Fintype ι]
    {α : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1) (hY : 0 ≤ Y) :
    (fun i => α i * Y) ∈ IncomeAllocations Y := by
  refine ⟨fun i => mul_nonneg (hα i) hY, ?_⟩
  rw [← Finset.sum_mul, hsα, one_mul]

/-- At zero total income the only feasible income allocation is zero. -/
theorem zero_income_allocation {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hy : y ∈ IncomeAllocations 0) : y = 0 := by
  funext i
  have h := Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
  exact le_antisymm (h.trans hy.2) (hy.1 i)

/-- Problem 13.4(a), p. 327: the unique maximizer is the fixed-share allocation, even at zero
income. -/
theorem problem_13_4a {ι : Type*} [Fintype ι]
    {α β y : ι → ℝ} {Y : ℝ} (hα : ∀ i, 0 ≤ α i) (hsα : ∑ i, α i = 1)
    (hβ : ∀ i, 0 < β i) (hY : 0 ≤ Y) :
    (y ∈ IncomeAllocations Y ∧
      ∀ z ∈ IncomeAllocations Y, weightedIncomeProduct α β z ≤ weightedIncomeProduct α β y) ↔
      y = fun i => α i * Y := by
  have hf := incomeShares_feasible hα hsα hY
  by_cases hY0 : Y = 0
  · subst Y
    simp only [mul_zero]
    constructor
    · exact fun h => zero_income_allocation h.1
    · intro he
      subst y
      refine ⟨by simpa only [mul_zero] using hf, fun z hz => ?_⟩
      rw [zero_income_allocation hz]
      exact le_rfl
  have hYp : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
  constructor
  · rintro ⟨hy, hm⟩
    exact incomeProduct_unique hα hsα hβ hy.1 hYp hy.2
      (le_antisymm (incomeProduct_max hα hsα hβ hy.1 hYp hy.2) (hm _ hf))
  · rintro rfl
    exact ⟨hf, fun z hz => incomeProduct_max hα hsα hβ hz.1 hYp hz.2⟩

end Kreps.Aggregation
