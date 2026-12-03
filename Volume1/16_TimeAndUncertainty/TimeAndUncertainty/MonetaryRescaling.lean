/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.CashClaims

/-!
# Independent monetary units at every contingency

Kreps I, pp. 398–400 and 417–418. Rescaling each contingency's monetary unit
rescales spot prices and nominal claim holdings at that contingency. Root claim
prices adjust by the ratio of the two units. All budgets and equilibrium allocations
are preserved, and all-at-once prices change only by the root's common scalar.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K : Type*}

/-- Spot prices in the independently chosen contingency monetary units. -/
def scaledMoneySpot (r : Option N → K → ℝ) (a : Option N → ℝ) : Option N → K → ℝ :=
  fun n k => a n * r n k

/-- A claim's root price converts between the root and payoff monetary units. -/
noncomputable def scaledMoneyClaims (q : N → ℝ) (a : Option N → ℝ) : N → ℝ :=
  fun n => a none * q n / a (some n)

/-- The nominal payoff position scales with the monetary unit at the payoff contingency. -/
def scaledMoneyPosition (y : N → ℝ) (a : Option N → ℝ) : N → ℝ :=
  fun n => a (some n) * y n

variable [Fintype N] [Fintype K]

/-- Root expenditure on claims scales with the root's monetary unit. -/
theorem scaledMoney_claim_cost (q y : N → ℝ) {a : Option N → ℝ}
    (ha : ∀ n, 0 < a n) :
    scaledMoneyClaims q a ⬝ᵥ scaledMoneyPosition y a = a none * (q ⬝ᵥ y) := by
  simp only [dotProduct, scaledMoneyClaims, scaledMoneyPosition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  field_simp [(ha (some n)).ne']

omit [Fintype N] in
/-- Spot expenditure scales at exactly the corresponding contingency's factor. -/
theorem scaledMoney_spot_value (r x : Option N → K → ℝ) (a : Option N → ℝ)
    (n : Option N) : scaledMoneySpot r a n ⬝ᵥ x n = a n * (r n ⬝ᵥ x n) := by
  simp [scaledMoneySpot, dotProduct, Finset.mul_sum, mul_assoc]

/-- The literal monetary-claims budget is invariant under independent changes of units. -/
theorem cashClaims_budget_rescale (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) (y : N → ℝ) {a : Option N → ℝ}
    (ha : ∀ n, 0 < a n) :
    CashClaimsBudget (scaledMoneySpot r a) (scaledMoneyClaims q a) e x
      (scaledMoneyPosition y a) ↔ CashClaimsBudget r q e x y := by
  simp only [CashClaimsBudget, scaledMoney_spot_value, scaledMoney_claim_cost q y ha,
    scaledMoneyPosition, ← mul_add, mul_le_mul_iff_right₀ (ha none),
    mul_le_mul_iff_right₀ (ha (some _))]

omit [Fintype N] [Fintype K] in
/-- The associated all-at-once commodity prices change by the root scalar alone. -/
theorem cashClaims_prices_rescale (r : Option N → K → ℝ) (q : N → ℝ)
    {a : Option N → ℝ} (ha : ∀ n, 0 < a n) :
    CashClaimsPrices (scaledMoneySpot r a) (scaledMoneyClaims q a) =
      fun n k => a none * CashClaimsPrices r q n k := by
  funext n k
  cases n with
  | none => rfl
  | some n =>
    simp only [CashClaimsPrices, scaledMoneyClaims, scaledMoneySpot,
      Pi.smul_apply, smul_eq_mul]
    field_simp [(ha (some n)).ne']

variable {H : Type*} [Fintype H]

/-- Equilibrium, including exact claim clearing, is preserved by the explicit monetary rescaling. -/
theorem cashClaims_equilibrium_rescale {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y)
    {a : Option N → ℝ} (ha : ∀ n, 0 < a n) :
    CashClaimsEquilibrium u e (scaledMoneySpot r a) (scaledMoneyClaims q a) x
      (fun h => scaledMoneyPosition (y h) a) := by
  refine ⟨fun n k => mul_nonneg (ha n).le (he.spot_nonnegative n k),
    fun n => div_nonneg (mul_nonneg (ha none).le (he.claims_nonnegative n)) (ha (some n)).le,
    fun h => (cashClaims_budget_rescale r q (e h) (x h) (y h) ha).mpr (he.feasible h),
    ?_, he.goods_clearing, ?_⟩
  · intro h z v hv
    let v' : N → ℝ := fun n => v n / a (some n)
    have heq : scaledMoneyPosition v' a = v := by
      funext n
      dsimp [scaledMoneyPosition, v']
      field_simp [(ha (some n)).ne']
    apply he.optimal h z v'
    apply (cashClaims_budget_rescale r q (e h) z v' ha).mp
    rw [heq]
    exact hv
  · intro n
    simp [scaledMoneyPosition, ← Finset.mul_sum, he.claims_clearing n]

end Kreps.TimeAndUncertainty
