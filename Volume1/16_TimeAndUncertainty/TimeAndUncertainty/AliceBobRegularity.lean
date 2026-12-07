/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.AliceBob

/-!
# Consumer assumptions and the useless firm's technology

Kreps I, pp. 427–430. The exact utility satisfies all maintained consumer
assumptions, including at the boundary. The sole firm's technology is the negative
orthant: shutdown maximizes profit at positive prices, and the proposed destruction
is strictly worse for profit, despite the separately proved shareholder welfare gain.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

/-- The literal utility in the common one-good contingent-bundle convention. -/
noncomputable def aliceBobBundleUtility (x : Fin 3 → Unit → ℝ) : ℝ :=
  aliceBobUtility (fun n => x n ())

/-- The literal consumer's preferences are continuous on all nonnegative contingent bundles. -/
theorem aliceBobBundle_continuous :
    ContinuousOn aliceBobBundleUtility {x | NonnegativeBundle x} := by
  have hc : Continuous (fun x : Fin 3 → Unit → ℝ => fun n => x n ()) := by fun_prop
  exact (shiftedLogUtility_continuous (β := aliceBobWeights) (by norm_num : (0 : ℝ) < 1)).comp
    hc.continuousOn (fun x hx n => hx n ())

/-- The literal consumer is nondecreasing in every contingent commodity. -/
theorem aliceBobBundle_monotone :
    MonotoneOn aliceBobBundleUtility {x | NonnegativeBundle x} := by
  intro x hx y hy hxy
  exact shiftedLogUtility_monotone (fun n => (aliceBobWeights_positive n).le)
    (by norm_num : (0 : ℝ) < 1) (fun n => hx n ()) (fun n => hy n ()) (fun n => hxy n ())

/-- Arbitrarily small positive commodity additions improve the literal consumer's utility. -/
theorem aliceBobBundle_lns : BundleLNS aliceBobBundleUtility := by
  intro x hx ε hε
  let z : Fin 3 → Unit → ℝ := fun n k => x n k + ε / 2
  refine ⟨z, fun n k => by dsimp [z]; linarith [hx n k], ?_, ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro n
    apply (dist_pi_lt_iff hε).mpr
    intro k
    simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  · change shiftedLogUtility aliceBobWeights 1 (fun m => x m ()) <
      shiftedLogUtility aliceBobWeights 1 (fun m => z m ())
    apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
      (fun n => hx n ()) (j := 0)
    · intro n
      dsimp [z]
      linarith
    · dsimp [z]
      linarith

/-- One extra unit in any contingency proves global insatiability there. -/
theorem aliceBobBundle_contingency (n : Fin 3) : ContingencyInsatiable aliceBobBundleUtility n := by
  classical
  intro x hx
  let z : Fin 3 → Unit → ℝ := fun m k => x m k + if m = n then 1 else 0
  refine ⟨z, ?_, ?_, ?_⟩
  · intro m k
    dsimp [z]
    split_ifs <;> linarith [hx m k]
  · intro m hm
    funext k
    simp [z, hm]
  · change shiftedLogUtility aliceBobWeights 1 (fun m => x m ()) <
      shiftedLogUtility aliceBobWeights 1 (fun m => z m ())
    apply shiftedLogUtility_strict aliceBobWeights_positive (by norm_num : (0 : ℝ) < 1)
      (fun m => hx m ()) (j := n)
    · intro m
      dsimp [z]
      split_ifs <;> linarith
    · simp [z]

/-- Both consumers satisfy all maintained regularity and contingency-insatiability assumptions. -/
theorem aliceBob_regular : RegularConsumers (fun _ : Fin 2 => aliceBobBundleUtility) :=
  ⟨fun _ => ⟨aliceBobBundle_continuous, aliceBobBundle_monotone, aliceBobBundle_lns⟩,
    fun n => ⟨0, aliceBobBundle_contingency n⟩⟩

/-- The sole firm's literal production set permits only destruction or shutdown. -/
def aliceBobTechnology : Set (Fin 3 → ℝ) := Set.Iic 0

/-- Nonnegative prices make shutdown weakly more profitable than every feasible production plan. -/
theorem aliceBob_shutdown_profit {p z : Fin 3 → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hz : z ∈ aliceBobTechnology) : p ⬝ᵥ z ≤ p ⬝ᵥ 0 := by
  simp only [dotProduct_zero]
  apply Finset.sum_nonpos
  intro n _
  exact mul_nonpos_of_nonneg_of_nonpos (hp n) (hz n)

/-- The proposed plan is feasible destruction and has strictly negative discounted profit. -/
theorem aliceBob_destruction_profit :
    (![0, -1 / 100, 0] : Fin 3 → ℝ) ∈ aliceBobTechnology ∧
      (![1, 1100 / 2199, 1 / 2] : Fin 3 → ℝ) ⬝ᵥ ![0, -1 / 100, 0] =
        destructionEquityPrice ∧ destructionEquityPrice < 0 := by
  refine ⟨?_, ?_, destruction_price_signs.1⟩
  · intro n
    fin_cases n <;> norm_num
  · norm_num [dotProduct, Fin.sum_univ_succ, destructionEquityPrice]

end Kreps.TimeAndUncertainty
