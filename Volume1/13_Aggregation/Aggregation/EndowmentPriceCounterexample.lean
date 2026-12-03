/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.EndowmentDemand

/-!
# Endowment income and price monotonicity

The paragraph following Proposition 13.4 (Kreps p. 315) says that endowment-based
indirect utility is nonincreasing in prices. The statement is false at fixed endowment:
with utility `u(x)=x₁` and endowment `(0,1)`, raising prices from `(1,1)` to `(1,2)`
increases indirect utility from 1 to 2. The utility is continuous and locally insatiable.
This does not contradict the fixed-money-income result in Chapter 3.
-/

namespace Kreps.Aggregation.EndowmentPriceCounterexample

open Consumer

/-- Only the first commodity enters utility. -/
def utility (x : NonnegativeOrthant 2) : ℝ := x.val 0

/-- Initial prices. -/
def firstPrices : PositivePrices 2 := ⟨![1, 1], by intro i; fin_cases i <;> norm_num⟩

/-- The price of the endowed good rises. -/
def secondPrices : PositivePrices 2 := ⟨![1, 2], by intro i; fin_cases i <;> norm_num⟩

/-- One unit of the second good and none of the first. -/
def endowment : NonnegativeOrthant 2 := ⟨![0, 1], by intro i; fin_cases i <;> norm_num⟩

/-- A nonnegative amount of the first good, with no second good. -/
def firstGood (a : ℝ) (ha : 0 ≤ a) : NonnegativeOrthant 2 :=
  ⟨![a, 0], by
    intro i
    fin_cases i
    · exact ha
    · exact le_rfl⟩

/-- The utility satisfies the continuity hypothesis of the CP-E. -/
theorem utility_continuous : Continuous utility :=
  (continuous_apply 0).comp continuous_subtype_val

/-- Increasing all coordinates by an arbitrarily small amount proves local insatiability. -/
theorem utility_locallyInsatiable : LocallyInsatiable (UtilityPref utility) := by
  intro x ε hε
  let y : NonnegativeOrthant 2 := ⟨fun i => x.val i + ε / 2,
    fun i => add_nonneg (x.property i) (by positivity)⟩
  refine ⟨y, ?_, ?_⟩
  · change dist y.val x.val ≤ ε
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    change dist (x.val i + ε / 2) (x.val i) ≤ ε
    rw [Real.dist_eq]
    have h : x.val i + ε / 2 - x.val i = ε / 2 := by ring
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  · change x.val 0 ≤ x.val 0 + ε / 2 ∧ ¬ x.val 0 + ε / 2 ≤ x.val 0
    constructor <;> linarith

/-- At the initial prices, selling the entire endowment buys one unit of the useful good. -/
theorem first_optimal :
    firstGood 1 (by norm_num) ∈ EndowmentDemand utility firstPrices endowment := by
  refine ⟨?_, ?_⟩
  · change Expenditure firstPrices (firstGood 1 _) ≤ Expenditure firstPrices endowment
    norm_num [Expenditure, firstPrices, endowment,
      firstGood, Fin.sum_univ_two]
  · intro x hx
    change Expenditure firstPrices x ≤ Expenditure firstPrices endowment at hx
    have hb : x.val 0 + x.val 1 ≤ 1 := by
      simpa [Expenditure, firstPrices, endowment,
        Fin.sum_univ_two] using hx
    have hn : 0 ≤ x.val 1 := x.property 1
    change x.val 0 ≤ 1
    linarith

/-- At the higher endowment price, the same endowment buys two units of the useful good. -/
theorem second_optimal :
    firstGood 2 (by norm_num) ∈ EndowmentDemand utility secondPrices endowment := by
  refine ⟨?_, ?_⟩
  · change Expenditure secondPrices (firstGood 2 _) ≤ Expenditure secondPrices endowment
    norm_num [Expenditure, secondPrices, endowment,
      firstGood, Fin.sum_univ_two]
  · intro x hx
    change Expenditure secondPrices x ≤ Expenditure secondPrices endowment at hx
    have hb : x.val 0 + 2 * x.val 1 ≤ 2 := by
      simpa [Expenditure, secondPrices, endowment,
        Fin.sum_univ_two] using hx
    have hn : 0 ≤ x.val 1 := x.property 1
    change x.val 0 ≤ 2
    linarith

/-- **Correction to the p. 315 paragraph**: componentwise higher prices can strictly
increase endowment-based indirect utility, even for continuous locally insatiable utility. -/
theorem price_increase_raises_value :
    firstPrices.val ≤ secondPrices.val ∧
      EndowmentValue utility firstPrices endowment = 1 ∧
      EndowmentValue utility secondPrices endowment = 2 := by
  refine ⟨?_, indirectUtility_eq_of_mem first_optimal, indirectUtility_eq_of_mem second_optimal⟩
  intro i
  fin_cases i <;> norm_num [firstPrices, secondPrices]

/-- There is no general antitonicity theorem in prices at fixed endowment. -/
theorem endowmentValue_not_antitone :
    ¬ Antitone (fun p : PositivePrices 2 => EndowmentValue utility p endowment) := by
  intro h
  have hv := h price_increase_raises_value.1
  change EndowmentValue utility secondPrices endowment ≤
    EndowmentValue utility firstPrices endowment at hv
  rw [price_increase_raises_value.2.1, price_increase_raises_value.2.2] at hv
  norm_num at hv

end Kreps.Aggregation.EndowmentPriceCounterexample
