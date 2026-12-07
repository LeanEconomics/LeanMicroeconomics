/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.LogExchangeDemand

/-!
# Alice and Bob's logarithmic exchange economy

Kreps I, Problem 14.2, p. 355. Alice's weights are `(0.4,0.6)` and Bob's are
`(0.5,0.5)`, with endowments `(10,10)` and `(5,10)`. The full equilibrium set,
including the positive price scale, is derived from primitive consumer optimality.
Ordinary logarithms are used only on their strictly positive consumption domain,
as in Chapter 3's positive logarithmic demand problem.
-/

namespace Kreps.GeneralEquilibrium

/-- The literal utility coefficients, represented by exact rational real numbers. -/
noncomputable def aliceBobWeights (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then ![2 / 5, 3 / 5] else ![1 / 2, 1 / 2]

/-- The unequal endowments specified in Problem 14.2. -/
def aliceBobEndowment (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then ![10, 10] else ![5, 10]

/-- Both logarithmic utility weights are positive. -/
theorem aliceBobWeights_positive (h i : Fin 2) : 0 < aliceBobWeights h i := by
  fin_cases h <;> fin_cases i <;> norm_num [aliceBobWeights]

/-- Each consumer's utility weights sum to one. -/
theorem aliceBobWeights_sum (h : Fin 2) : ∑ i, aliceBobWeights h i = 1 := by
  fin_cases h <;> norm_num [aliceBobWeights, Fin.sum_univ_two]

/-- The literal exchange economy with the true domain of its ordinary logarithms. -/
noncomputable def aliceBobEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => positiveLogDomain 2
  utility := fun h => logExchangeUtility (aliceBobWeights h)
  endowment := aliceBobEndowment
  endowment_mem := by
    intro h i
    fin_cases h <;> fin_cases i <;> norm_num [aliceBobEndowment]
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The unique equilibrium consumption allocation. -/
noncomputable def aliceBobAllocation (h : Fin 2) : Fin 2 → ℝ :=
  if h = 0 then ![70 / 9, 210 / 17] else ![65 / 9, 130 / 17]

/-- Logarithmic monotonicity forces every equilibrium price to be strictly positive. -/
theorem aliceBob_prices_positive {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) : ∀ i, 0 < p i := by
  intro i
  exact proposition_14_5_part1 he (h := 0)
    (logExchange_desirable (aliceBobWeights_positive 0) i)

/-- Positive prices give strictly positive wealth to both endowed consumers. -/
theorem aliceBob_wealth_positive {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (z : Empty → Fin 2 → ℝ) (h : Fin 2) : 0 < wealth aliceBobEconomy p z h := by
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases h <;> norm_num [wealth, aliceBobEconomy, aliceBobEndowment, dotProduct,
    Fin.sum_univ_two] <;> positivity

/-- Equilibrium optimality implies the full expenditure-share demand formula. -/
theorem aliceBob_equilibrium_demand {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) (h : Fin 2) :
    x h = logShareBundle (aliceBobWeights h) p (wealth aliceBobEconomy p z h) :=
  logShareBundle_unique (aliceBobWeights_positive h) (aliceBob_prices_positive he)
    (aliceBob_wealth_positive (aliceBob_prices_positive he) z h)
    (aliceBobWeights_sum h) (he.consumption_mem h) (he.budget h) (he.consumer_optimal h)

/-- The four equilibrium expenditure equations, prior to imposing market clearing. -/
theorem aliceBob_equilibrium_values {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) (h i : Fin 2) :
    p i * x h i = aliceBobWeights h i * wealth aliceBobEconomy p z h := by
  rw [aliceBob_equilibrium_demand he h]
  exact logShareBundle_value (aliceBob_prices_positive he) i

/-- Both market inequalities force the unique relative price, `p₁/p₂ = 18/17`. -/
theorem aliceBob_equilibrium_price_ratio {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) : 17 * p 0 = 18 * p 1 := by
  have hp := aliceBob_prices_positive he
  have h00 := aliceBob_equilibrium_values he 0 0
  have h10 := aliceBob_equilibrium_values he 1 0
  have h01 := aliceBob_equilibrium_values he 0 1
  have h11 := aliceBob_equilibrium_values he 1 1
  norm_num [aliceBobWeights, wealth, aliceBobEconomy, aliceBobEndowment,
    dotProduct, Fin.sum_univ_two] at h00 h10 h01 h11
  have hc0 : x 0 0 + x 1 0 ≤ 15 := by
    have hh := he.clearing 0
    norm_num [aliceBobEconomy, aliceBobEndowment, Fin.sum_univ_two] at hh
    exact hh
  have hc1 : x 0 1 + x 1 1 ≤ 20 := by
    have hh := he.clearing 1
    norm_num [aliceBobEconomy, aliceBobEndowment, Fin.sum_univ_two] at hh
    exact hh
  have hm0 := mul_le_mul_of_nonneg_left hc0 (hp 0).le
  have hm1 := mul_le_mul_of_nonneg_left hc1 (hp 1).le
  nlinarith

/-- The equilibrium allocation is fixed, independently of the positive price scale. -/
theorem aliceBob_equilibrium_allocation {p x z}
    (he : WalrasianEquilibrium aliceBobEconomy p x z) : x = aliceBobAllocation := by
  have hp := aliceBob_prices_positive he
  have hr := aliceBob_equilibrium_price_ratio he
  funext h i
  have hv := aliceBob_equilibrium_values he h i
  apply mul_left_cancel₀ (hp i).ne'
  fin_cases h <;> fin_cases i <;>
    norm_num [aliceBobWeights, wealth, aliceBobEconomy, aliceBobEndowment,
      dotProduct, Fin.sum_univ_two] at hv
  · change p 0 * x 0 0 = p 0 * (70 / 9)
    nlinarith
  · change p 1 * x 0 1 = p 1 * (210 / 17)
    nlinarith
  · change p 0 * x 1 0 = p 0 * (65 / 9)
    nlinarith
  · change p 1 * x 1 1 = p 1 * (130 / 17)
    nlinarith

/-- At the representative prices `(18,17)`, the explicit allocation is equilibrium. -/
theorem aliceBob_representative_equilibrium (z : Empty → Fin 2 → ℝ) :
    WalrasianEquilibrium aliceBobEconomy ![18, 17] aliceBobAllocation z := by
  have hp : ∀ i : Fin 2, 0 < (![18, 17] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hd (h : Fin 2) : aliceBobAllocation h =
      logShareBundle (aliceBobWeights h) ![18, 17] (wealth aliceBobEconomy ![18, 17] z h) := by
    funext i
    fin_cases h <;> fin_cases i <;> norm_num [aliceBobAllocation, aliceBobWeights,
      logShareBundle, wealth, aliceBobEconomy, aliceBobEndowment, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h
    rw [hd h]
    exact logShareBundle_positive (aliceBobWeights_positive h) hp
      (aliceBob_wealth_positive hp z h)
  · intro h
    rw [hd h]
    exact (logShareBundle_budget hp (aliceBobWeights_sum h)).le
  · intro h y hy hb
    change logExchangeUtility (aliceBobWeights h) y ≤
      logExchangeUtility (aliceBobWeights h) (aliceBobAllocation h)
    rw [hd h]
    exact logShareBundle_optimal (aliceBobWeights_positive h) hp
      (aliceBob_wealth_positive hp z h) (aliceBobWeights_sum h) hy hb
  · intro i
    fin_cases i <;> norm_num [aliceBobAllocation, aliceBobEconomy, aliceBobEndowment,
      Fin.sum_univ_two]

/-- **Problem 14.2:** every equilibrium, and every positive price rescaling of the solution. -/
theorem problem_14_2 (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (z : Empty → Fin 2 → ℝ) :
    WalrasianEquilibrium aliceBobEconomy p x z ↔
      ∃ t : ℝ, 0 < t ∧ p = ![18 * t, 17 * t] ∧ x = aliceBobAllocation := by
  constructor
  · intro he
    refine ⟨p 0 / 18, div_pos (aliceBob_prices_positive he 0) (by norm_num), ?_,
      aliceBob_equilibrium_allocation he⟩
    have hr := aliceBob_equilibrium_price_ratio he
    funext i
    fin_cases i
    · change p 0 = 18 * (p 0 / 18)
      ring
    · change p 1 = 17 * (p 0 / 18)
      linarith
  · rintro ⟨t, ht, rfl, rfl⟩
    have he := proposition_14_4a (aliceBob_representative_equilibrium z) ht
    convert he using 1
    funext i
    fin_cases i <;> simp <;> ring

end Kreps.GeneralEquilibrium
