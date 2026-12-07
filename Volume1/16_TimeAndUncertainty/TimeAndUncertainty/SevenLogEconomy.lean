/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.GeneralEquilibrium.LogExchangeDemand

/-!
# The seven-contingency logarithmic exchange economy

Kreps I, Problem 16.9(a), pp. 434–435. The exact states, probabilities and
endowments give the displayed expenditure shares. The actual Chapter 14 economy
has strictly positive consumption, since ordinary logarithms are defined there.
Its equilibrium prices are derived to be positive and unique up to a common
positive scale; consumption is unique. The source's uniqueness claim therefore
requires a price normalization. No demand or clearing formula is assumed.

For the existing EPPPE model on the nonnegative orthant, sevenOrdinalUtility
provides the continuous product representation. Its log is exactly four times
source expected utility at positive bundles; every boundary bundle has utility
zero and every interior bundle has positive utility. Supporting inequalities cover
all nonnegative feasible alternatives without using Mathlib's log(0) convention
as economic utility. The positive-domain logarithmic theorem remains explicit.
-/

namespace Kreps.TimeAndUncertainty

open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- The normalized expenditure shares from the four equiprobable log-utility paths. -/
noncomputable def sevenShares : Fin 7 → ℝ :=
  ![1 / 3, 1 / 6, 1 / 6, 1 / 12, 1 / 12, 1 / 12, 1 / 12]

/-- The literal two consumers' seven contingent endowments in Problem 16.9. -/
def sevenEndowment : Fin 2 → Fin 7 → ℝ :=
  ![![1, 2, 6, 9, 9, 9, 9], ![1, 6, 2, 9, 9, 9, 9]]

/-- The Walrasian prices normalized to one at the initial contingency. -/
noncomputable def sevenPrices : Fin 7 → ℝ :=
  ![1, 1 / 8, 1 / 8, 1 / 36, 1 / 36, 1 / 36, 1 / 36]

/-- The unique Walrasian consumption vector for each consumer. -/
def sevenConsumption : Fin 7 → ℝ := ![1, 4, 4, 9, 9, 9, 9]

/-- One third of the book's expected log utility, used only on positive consumption. -/
noncomputable def sevenUtility : (Fin 7 → ℝ) → ℝ := logExchangeUtility sevenShares

/-- Every contingent good has strictly positive utility weight. -/
theorem sevenShares_positive : ∀ i, 0 < sevenShares i := by
  intro i
  fin_cases i <;> norm_num [sevenShares]

/-- The normalized expenditure shares sum to one. -/
theorem sevenShares_total : ∑ i, sevenShares i = 1 := by
  norm_num [sevenShares, Fin.sum_univ_succ]

/-- Every endowment coordinate is strictly positive. -/
theorem sevenEndowment_positive : ∀ h i, 0 < sevenEndowment h i := by
  intro h i
  fin_cases h <;> fin_cases i <;> norm_num [sevenEndowment]

/-- Every normalized equilibrium price is strictly positive. -/
theorem sevenPrices_positive : ∀ i, 0 < sevenPrices i := by
  intro i
  fin_cases i <;> norm_num [sevenPrices]

/-- Every equilibrium consumption coordinate lies in the true logarithmic domain. -/
theorem sevenConsumption_positive : ∀ i, 0 < sevenConsumption i := by
  intro i
  fin_cases i <;> norm_num [sevenConsumption]

/-- The literal exchange economy in the existing Chapter 14 model, with the strictly positive
domain required for ordinary logarithms. -/
noncomputable def sevenEconomy : Economy (Fin 2) Empty 7 where
  consumption := fun _ => positiveLogDomain 7
  utility := fun _ => sevenUtility
  endowment := sevenEndowment
  endowment_mem := sevenEndowment_positive
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Each consumer has wealth three at the normalized equilibrium prices. -/
theorem sevenWealth_formula (h : Fin 2) :
    wealth sevenEconomy sevenPrices (fun f => nomatch f) h = 3 := by
  fin_cases h <;> norm_num [wealth, sevenEconomy, sevenEndowment, sevenPrices,
    dotProduct, Fin.sum_univ_succ]

/-- The proposed allocation is exactly the existing expenditure-share demand. -/
theorem sevenConsumption_share : sevenConsumption = logShareBundle sevenShares sevenPrices 3 := by
  funext i
  fin_cases i <;> norm_num [sevenConsumption, logShareBundle, sevenShares, sevenPrices]

/-- Problem 16.9(a), p. 434: the proposed price/allocation pair is an actual Walrasian
equilibrium. -/
theorem problem_16_9a_existence :
    WalrasianEquilibrium sevenEconomy sevenPrices (fun _ => sevenConsumption)
      (fun f => nomatch f) := by
  refine ⟨fun _ => sevenConsumption_positive, ?_, ?_, (fun f => nomatch f),
    (fun f => nomatch f), ?_⟩
  · intro h
    rw [sevenWealth_formula, sevenConsumption_share,
      logShareBundle_budget sevenPrices_positive sevenShares_total]
  · intro h y hy hb
    rw [sevenWealth_formula] at hb
    change logExchangeUtility sevenShares y ≤ logExchangeUtility sevenShares sevenConsumption
    rw [sevenConsumption_share]
    exact logShareBundle_optimal sevenShares_positive sevenPrices_positive (by norm_num)
      sevenShares_total hy hb
  · intro i
    fin_cases i <;> norm_num [sevenEconomy, sevenEndowment, sevenConsumption, Fin.sum_univ_two]

/-- Positive weighted logarithms are locally insatiable on their true domain. -/
theorem sevenUtility_lns : LocallyInsatiableOn (positiveLogDomain 7) sevenUtility := by
  intro x hx ε hε
  obtain ⟨hy, hu⟩ := logExchange_desirable sevenShares_positive 0 x hx (ε / 2) (half_pos hε)
  refine ⟨_, hy, ?_, hu⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · simpa [hi] using hε

/-- Strict desirability derives positive prices in every equilibrium, without assuming them. -/
theorem seven_walras_prices_positive {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) : ∀ i, 0 < p i := by
  intro i
  exact proposition_14_5_part1 (h := 0) he (logExchange_desirable sevenShares_positive i)

/-- Every equilibrium consumer chooses the existing unique logarithmic share bundle. -/
theorem seven_walras_demand {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) (h : Fin 2) :
    x h = logShareBundle sevenShares p (p ⬝ᵥ sevenEndowment h) := by
  have hp := seven_walras_prices_positive he
  have hw : 0 < p ⬝ᵥ sevenEndowment h :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (sevenEndowment_positive h i)) Finset.univ_nonempty
  apply logShareBundle_unique sevenShares_positive hp hw sevenShares_total (he.consumption_mem h)
  · simpa [wealth, sevenEconomy] using he.budget h
  · intro y hy hb
    apply he.consumer_optimal h y hy
    simpa [wealth, sevenEconomy] using hb

/-- Exact clearing identifies each good's share of total wealth. -/
theorem seven_walras_aggregate {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) (i : Fin 7) :
    p i * (sevenEndowment 0 i + sevenEndowment 1 i) =
      sevenShares i * (p ⬝ᵥ sevenEndowment 0 + p ⬝ᵥ sevenEndowment 1) := by
  have hp := seven_walras_prices_positive he
  have hc := positive_prices_exact_clearing he hp (fun _ => sevenUtility_lns) i
  simp only [Fin.sum_univ_two, Fintype.sum_empty, add_zero, sevenEconomy] at hc
  rw [← hc, mul_add, seven_walras_demand he 0, seven_walras_demand he 1,
    logShareBundle_value hp, logShareBundle_value hp, mul_add]

/-- The Walrasian allocation is unique and prices are unique up to their positive root
normalization. -/
theorem problem_16_9a_unique {p : Fin 7 → ℝ} {x : Fin 2 → Fin 7 → ℝ}
    (he : WalrasianEquilibrium sevenEconomy p x (fun f => nomatch f)) :
    p = p 0 • sevenPrices ∧ x = fun _ => sevenConsumption := by
  have hp := seven_walras_prices_positive he
  have hroot := seven_walras_aggregate he 0
  norm_num [sevenEndowment, sevenShares] at hroot
  have hprice : p = p 0 • sevenPrices := by
    funext i
    have hi := seven_walras_aggregate he i
    fin_cases i <;> norm_num [sevenEndowment, sevenShares, sevenPrices] at hi ⊢ <;> linarith
  refine ⟨hprice, ?_⟩
  funext h i
  rw [seven_walras_demand he h]
  have hw : p ⬝ᵥ sevenEndowment h = 3 * p 0 := by
    rw [hprice, smul_dotProduct]
    fin_cases h <;> norm_num [dotProduct, sevenPrices, sevenEndowment, Fin.sum_univ_succ]
    <;> ring
  rw [show (logShareBundle sevenShares p (p ⬝ᵥ sevenEndowment h)) i =
    sevenShares i * (p ⬝ᵥ sevenEndowment h) / p i from rfl, hw]
  rw [show p i = p 0 * sevenPrices i from congrFun hprice i]
  fin_cases i <;> norm_num [sevenShares, sevenPrices, sevenConsumption]
  all_goals field_simp [(hp 0).ne'] <;> ring

/-- Integer exponents obtained by multiplying the normalized log weights by twelve. -/
def sevenPowers : Fin 7 → ℕ := ![4, 2, 2, 1, 1, 1, 1]

/-- The continuous nonnegative-orthant ordinal extension: a product of positive integer powers. -/
noncomputable def sevenOrdinalUtility (x : Fin 7 → ℝ) : ℝ := ∏ i, x i ^ sevenPowers i

/-- Every factor has a positive integer exponent. -/
theorem sevenPowers_positive (i : Fin 7) : 0 < sevenPowers i := by
  fin_cases i <;> decide

/-- The ordinal utility is strictly positive at every positive bundle. -/
theorem sevenOrdinalUtility_positive {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i) :
    0 < sevenOrdinalUtility x :=
  Finset.prod_pos (fun i _ => pow_pos (hx i) _)

/-- Any zero consumption coordinate gives the boundary utility zero. -/
theorem sevenOrdinalUtility_zero {x : Fin 7 → ℝ} {i : Fin 7} (hx : x i = 0) :
    sevenOrdinalUtility x = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hx, (sevenPowers_positive i).ne']

/-- On the positive domain, the logarithm of the ordinal utility is twelve times the normalized
log utility. -/
theorem sevenOrdinalUtility_log {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (sevenOrdinalUtility x) = 12 * sevenUtility x := by
  rw [sevenOrdinalUtility, Real.log_prod (fun i _ => (pow_pos (hx i) _).ne')]
  simp only [Real.log_pow, sevenUtility, logExchangeUtility, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> norm_num [sevenPowers, sevenShares] <;> ring

/-- The log supporting inequality proves global ordinal optimality including all nonnegative
boundary alternatives. -/
theorem sevenOrdinalUtility_support {x y : Fin 7 → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 ≤ y i)
    (hb : ∑ i, (sevenShares i / x i) * (y i - x i) ≤ 0) :
    sevenOrdinalUtility y ≤ sevenOrdinalUtility x := by
  by_cases hyp : ∀ i, 0 < y i
  · apply (Real.log_le_log_iff (sevenOrdinalUtility_positive hyp)
      (sevenOrdinalUtility_positive hx)).mp
    rw [sevenOrdinalUtility_log hyp, sevenOrdinalUtility_log hx]
    exact mul_le_mul_of_nonneg_left (logExchange_support sevenShares_positive hx hyp hb)
      (by norm_num)
  · push Not at hyp
    obtain ⟨i, hi⟩ := hyp
    rw [sevenOrdinalUtility_zero (le_antisymm hi (hy i))]
    exact (sevenOrdinalUtility_positive hx).le

/-- The literal equal-probability sum over the four three-date state paths is three times the
normalized log utility. -/
theorem seven_expected_utility (x : Fin 7 → ℝ) :
    (Real.log (x 0) + Real.log (x 1) + Real.log (x 3)) / 4 +
      (Real.log (x 0) + Real.log (x 1) + Real.log (x 4)) / 4 +
      (Real.log (x 0) + Real.log (x 2) + Real.log (x 5)) / 4 +
      (Real.log (x 0) + Real.log (x 2) + Real.log (x 6)) / 4 = 3 * sevenUtility x := by
  simp [sevenUtility, logExchangeUtility, sevenShares, Fin.sum_univ_succ]
  ring

/-- The product and logarithmic utilities have exactly the same weak preferences on the
positive domain, preserving the book's expected-utility comparisons. -/
theorem sevenOrdinalUtility_order {x y : Fin 7 → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    sevenOrdinalUtility x ≤ sevenOrdinalUtility y ↔ sevenUtility x ≤ sevenUtility y := by
  rw [← Real.log_le_log_iff (sevenOrdinalUtility_positive hx) (sevenOrdinalUtility_positive hy),
    sevenOrdinalUtility_log hx, sevenOrdinalUtility_log hy]
  constructor <;> intro h <;> linarith

end Kreps.TimeAndUncertainty
