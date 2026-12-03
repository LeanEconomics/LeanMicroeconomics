/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ReverseEquilibrium

/-!
# Literal contingent wheat-futures budgets

Kreps I, Definition 16.3 and Proposition 16.4, pp. 393–398. `none` is the initial
contingency and `some n` ranges over arbitrary finitely many future contingencies.
The positions have unrestricted signs. The exact two lines of (16.1) are equivalent
to the all-at-once budget at the book's rescaled prices. The constructive reverse
implication gives the literal net-expenditure divided by wheat-price portfolio.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- Definition 16.3(e): root purchases plus futures costs, and every future spot budget. -/
def FuturesBudget (w : K) (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) (y : N → ℝ) : Prop :=
  NonnegativeBundle x ∧
    r none ⬝ᵥ x none + q ⬝ᵥ y ≤ r none ⬝ᵥ e none ∧
      ∀ n, r (some n) ⬝ᵥ x (some n) ≤
        r (some n) ⬝ᵥ e (some n) + r (some n) w * y n

/-- Proposition 16.4: future spot prices multiplied by the futures-to-wheat-price ratio. -/
noncomputable def FuturesPrices (w : K) (r : Option N → K → ℝ) (q : N → ℝ) : Option N → K → ℝ
  | none => r none
  | some n => (q n / r (some n) w) • r (some n)

/-- Proposition 16.4: the literal net-expenditure divided by wheat-price position. -/
noncomputable def FuturesPosition (w : K) (r : Option N → K → ℝ)
    (e x : Option N → K → ℝ) (n : N) : ℝ :=
  (r (some n) ⬝ᵥ (x (some n) - e (some n))) / r (some n) w

/-- Split the all-at-once bundle value into its root and future-contingency terms. -/
theorem futures_value (w : K) (r : Option N → K → ℝ) (q : N → ℝ)
    (x : Option N → K → ℝ) :
    contingentValue (FuturesPrices w r q) x =
      r none ⬝ᵥ x none + ∑ n, q n / r (some n) w * (r (some n) ⬝ᵥ x (some n)) := by
  simp [contingentValue, Fintype.sum_option, FuturesPrices, smul_dotProduct]

/-- The canonical futures portfolio accounts for exactly the present value of net trades. -/
theorem futures_net_value (w : K) (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) :
    contingentValue (FuturesPrices w r q) x - contingentValue (FuturesPrices w r q) e =
      r none ⬝ᵥ x none - r none ⬝ᵥ e none + q ⬝ᵥ FuturesPosition w r e x := by
  rw [futures_value, futures_value]
  have hd : q ⬝ᵥ FuturesPosition w r e x =
      ∑ n, q n / r (some n) w *
        (r (some n) ⬝ᵥ x (some n) - r (some n) ⬝ᵥ e (some n)) := by
    apply Finset.sum_congr rfl
    intro n _
    dsimp [FuturesPosition]
    rw [dotProduct_sub]
    ring
  rw [hd]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- Every feasible futures plan satisfies the associated all-at-once budget. -/
theorem futures_budget_implies_consolidated {w : K} {r : Option N → K → ℝ} {q : N → ℝ}
    (hw : ∀ n, 0 < r (some n) w) (hq : ∀ n, 0 ≤ q n)
    {e x : Option N → K → ℝ} {y : N → ℝ} (hb : FuturesBudget w r q e x y) :
    contingentValue (FuturesPrices w r q) x ≤ contingentValue (FuturesPrices w r q) e := by
  have hy : ∀ n, FuturesPosition w r e x n ≤ y n := by
    intro n
    rw [FuturesPosition, div_le_iff₀ (hw n), dotProduct_sub]
    linarith [hb.2.2 n]
  have hsum : q ⬝ᵥ FuturesPosition w r e x ≤ q ⬝ᵥ y :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hy n) (hq n)
  have hn := futures_net_value w r q e x
  linarith [hb.2.1]

/-- The canonical position finances every all-at-once affordable bundle. -/
theorem futures_position_feasible {w : K} {r : Option N → K → ℝ} {q : N → ℝ}
    (hw : ∀ n, 0 < r (some n) w) {e x : Option N → K → ℝ}
    (hx : NonnegativeBundle x)
    (hb : contingentValue (FuturesPrices w r q) x ≤ contingentValue (FuturesPrices w r q) e) :
    FuturesBudget w r q e x (FuturesPosition w r e x) := by
  refine ⟨hx, ?_, fun n => ?_⟩
  · linarith [futures_net_value w r q e x]
  · simp only [FuturesPosition, dotProduct_sub]
    rw [mul_div_cancel₀ _ (hw n).ne']
    linarith

/-- Both budget descriptions have exactly the same affordable consumption plans. -/
theorem futures_budget_iff {w : K} {r : Option N → K → ℝ} {q : N → ℝ}
    (hw : ∀ n, 0 < r (some n) w) (hq : ∀ n, 0 ≤ q n)
    (e x : Option N → K → ℝ) :
    (∃ y, FuturesBudget w r q e x y) ↔ NonnegativeBundle x ∧
      contingentValue (FuturesPrices w r q) x ≤ contingentValue (FuturesPrices w r q) e := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨hy.1, futures_budget_implies_consolidated hw hq hy⟩
  · rintro ⟨hx, hb⟩
    exact ⟨_, futures_position_feasible hw hx hb⟩

end Kreps.TimeAndUncertainty
