/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.AliceBob

/-!
# Independent equity payouts complete the two-state market

Kreps I, pp. 428–430. Distinct equity dividends in the two terminal states make
savings and equity span all terminal transfers. The portfolio is constructed from
the desired consumption vector. Its date-zero budget is exactly the state-price
budget, including initial half-share ownership. Identical payouts at shutdown
cannot move wealth between the two terminal states.
-/

namespace Kreps.TimeAndUncertainty

/-- Savings and distinct equity dividends replicate any desired terminal transfer vector. -/
theorem terminal_equity_replication (d : Fin 2 → ℝ) (hd : d 0 ≠ d 1) (v : Fin 2 → ℝ) :
    ∃ saving equity : ℝ, ∀ n, saving + equity * d n = v n := by
  let equity := (v 0 - v 1) / (d 0 - d 1)
  refine ⟨v 1 - equity * d 1, equity, ?_⟩
  intro n
  fin_cases n
  · dsimp [equity]
    field_simp [sub_ne_zero.mpr hd]
    ring
  · change v 1 - equity * d 1 + equity * d 1 = v 1
    ring

/-- Distinct dividends give the exact consolidated budget, with actual portfolios constructed. -/
theorem equityFeasible_iff_consolidated (e : Fin 3 → ℝ) (d : Fin 2 → ℝ)
    (hd : d 0 ≠ d 1) (p₁ p₂ : ℝ) (h₁ : 0 ≤ p₁) (h₂ : 0 ≤ p₂) (x : Fin 3 → ℝ) :
    (∃ saving equity : ℝ,
      EquityFeasible e d (p₁ + p₂) (p₁ * d 0 + p₂ * d 1) x saving equity) ↔
      (∀ n, 0 ≤ x n) ∧
        x 0 + p₁ * x 1 + p₂ * x 2 ≤
          e 0 + p₁ * e 1 + p₂ * e 2 + (p₁ * d 0 + p₂ * d 1) / 2 := by
  constructor
  · rintro ⟨saving, equity, hx, hb⟩
    refine ⟨hx, ?_⟩
    have hb0 := hb 0
    have hb1 := mul_le_mul_of_nonneg_left (hb 1) h₁
    have hb2 := mul_le_mul_of_nonneg_left (hb 2) h₂
    norm_num [equityConsumption] at hb0 hb1 hb2
    nlinarith
  · rintro ⟨hx, hb⟩
    obtain ⟨saving, equity, hp⟩ := terminal_equity_replication d hd
      ![x 1 - e 1, x 2 - e 2]
    have hp0 := hp 0
    have hp1 := hp 1
    norm_num at hp0 hp1
    refine ⟨saving, equity, hx, ?_⟩
    intro n
    fin_cases n
    · norm_num [equityConsumption]
      nlinarith [congrArg (fun z => p₁ * z) hp0, congrArg (fun z => p₂ * z) hp1]
    · norm_num [equityConsumption]
      linarith
    · norm_num [equityConsumption]
      linarith

/-- At shutdown, every portfolio leaves the terminal consumption difference unchanged. -/
theorem shutdown_terminal_difference (e : Fin 3 → ℝ) (q equityPrice saving equity : ℝ) :
    equityConsumption e 0 q equityPrice saving equity 1 -
      equityConsumption e 0 q equityPrice saving equity 2 = e 1 - e 2 := by
  simp [equityConsumption]

/-- Alice cannot attain the desired equal terminal quantities using only the shutdown securities. -/
theorem shutdown_cannot_equalize :
    ¬ ∃ saving equity : ℝ,
      equityConsumption (aliceBobEndowment 0) 0 (121 / 21) 0 saving equity 1 = 10 ∧
      equityConsumption (aliceBobEndowment 0) 0 (121 / 21) 0 saving equity 2 = 10 := by
  rintro ⟨saving, equity, h1, h2⟩
  have he := shutdown_terminal_difference (aliceBobEndowment 0) (121 / 21) 0 saving equity
  rw [h1, h2] at he
  norm_num [aliceBobEndowment] at he

/-- The destructive equity payout has the distinct dividends needed for completeness. -/
theorem destruction_completes :
    ∀ x : Fin 3 → ℝ,
      (∃ saving equity : ℝ,
        EquityFeasible (aliceBobEndowment 0) destructionDividend
          destructionSavingsPrice destructionEquityPrice x saving equity) ↔
        (∀ n, 0 ≤ x n) ∧
          x 0 + (1100 / 2199) * x 1 + (1 / 2) * x 2 ≤
            10 + (1100 / 2199) * 20 + destructionEquityPrice / 2 := by
  intro x
  convert equityFeasible_iff_consolidated (aliceBobEndowment 0) destructionDividend
    (by norm_num [destructionDividend]) (1100 / 2199) (1 / 2)
    (by norm_num) (by norm_num) x using 1 <;>
    norm_num [aliceBobEndowment, destructionDividend,
      destructionSavingsPrice, destructionEquityPrice]

end Kreps.TimeAndUncertainty
