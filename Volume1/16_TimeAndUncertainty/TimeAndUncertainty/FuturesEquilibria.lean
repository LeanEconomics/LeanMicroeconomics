/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FuturesBudgets

/-!
# Equilibrium correspondence for contingent wheat futures

Kreps I, Proposition 16.4, pp. 395–398, and Problem 16.1(c), p. 432. Both directions
use the exact price and portfolio formulas. Positive wheat and futures prices are
derived from the primitive contingency-wheat insatiability assumption. Walras' law
and market clearing prove exact zero-supply futures clearing. Independent positive
rescaling of future spot markets preserves budgets, prices and equilibrium allocations.
`WheatRegularConsumers` is the utility formulation of Assumption 16.1; its implication
to Assumption 16.1' is explicit. No arbitrary-commodity positivity is added.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- Assumption 16.1: improve utility by changing only wheat at the specified contingency. -/
def WheatInsatiable (u : (Option N → K → ℝ) → ℝ) (w : K) (n : Option N) : Prop :=
  ∀ x, NonnegativeBundle x → ∃ z, NonnegativeBundle z ∧
    (∀ m, m ≠ n → z m = x m) ∧ (∀ i, i ≠ w → z n i = x n i) ∧ u x < u z

variable (w : K) (u : H → (Option N → K → ℝ) → ℝ)
    (e : H → Option N → K → ℝ) (r : Option N → K → ℝ) (q : N → ℝ)
    (x : H → Option N → K → ℝ) (y : H → N → ℝ)

/-- Definition 16.3: nonnegative prices, optimal feasible plans and exact futures clearing. -/
structure FuturesEquilibrium : Prop where
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  futures_nonnegative : ∀ n, 0 ≤ q n
  feasible : ∀ h, FuturesBudget w r q (e h) (x h) (y h)
  optimal : ∀ h z v, FuturesBudget w r q (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  futures_clearing : ∀ n, ∑ h, y h n = 0

/-- Changing only a zero-priced coordinate leaves total spot expenditure unchanged. -/
theorem dot_eq_of_zero_price {p x z : K → ℝ} {w : K} (hp : p w = 0)
    (hz : ∀ i, i ≠ w → z i = x i) : p ⬝ᵥ z = p ⬝ᵥ x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = w
  · subst i; simp [hp]
  · rw [hz i hi]

/-- Problem 16.1(c): insatiability in contingency wheat excludes a zero spot price. -/
theorem futures_wheat_positive {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) (n : Option N) : 0 < r n w := by
  by_contra hn
  have hz0 : r n w = 0 := le_antisymm (le_of_not_gt hn) (he.spot_nonnegative n w)
  obtain ⟨h, hh⟩ := hi n
  obtain ⟨z, hz, hsame, hw, hbetter⟩ := hh (x h) (he.feasible h).1
  have hv : ∀ m, r m ⬝ᵥ z m = r m ⬝ᵥ x h m := by
    intro m
    by_cases hm : m = n
    · subst m; exact dot_eq_of_zero_price hz0 hw
    · rw [hsame m hm]
  have hf : FuturesBudget w r q (e h) z (y h) := by
    refine ⟨hz, ?_, fun m => ?_⟩
    · rw [hv]; exact (he.feasible h).2.1
    · rw [hv]; exact (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z (y h) hf)) hbetter

/-- Proposition 16.2, exchange case: every contingency wheat price is strictly positive. -/
theorem walrasian_wheat_positive {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (he : WalrasianExchange u e p x) (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n)
    (n : Option N) : 0 < p n w := by
  by_contra hn
  have hz0 : p n w = 0 := le_antisymm (le_of_not_gt hn) (he.price_nonnegative n w)
  obtain ⟨h, hh⟩ := hi n
  obtain ⟨z, hz, hsame, hw, hbetter⟩ := hh (x h) (he.consumption_nonnegative h)
  have hv : contingentValue p z = contingentValue p (x h) := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m = n
    · subst m; exact dot_eq_of_zero_price hz0 hw
    · rw [hsame m hm]
  exact (not_lt_of_ge (he.optimal h z hz (hv ▸ he.budget h))) hbetter

/-- Proposition 16.4, reverse direction, under only the needed insatiability hypotheses. -/
theorem futures_to_walrasian {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) :
    WalrasianExchange u e (FuturesPrices w r q) x := by
  have hw : ∀ n, 0 < r (some n) w := fun n => futures_wheat_positive he hi (some n)
  refine ⟨?_, fun h => (he.feasible h).1,
    fun h => futures_budget_implies_consolidated hw he.futures_nonnegative (he.feasible h),
    ?_, he.goods_clearing⟩
  · intro n k
    cases n with
    | none => exact he.spot_nonnegative none k
    | some n =>
      exact mul_nonneg (div_nonneg (he.futures_nonnegative n) (hw n).le)
        (he.spot_nonnegative (some n) k)
  · intro h z hz hb
    exact he.optimal h z _ (futures_position_feasible hw hz hb)

omit [Fintype N] [Fintype K] in
/-- The forward conversion recovers the original all-at-once price vector exactly. -/
theorem futuresPrices_of_wheat {w : K} {p : Option N → K → ℝ}
    (hp : ∀ n, 0 < p (some n) w) : FuturesPrices w p (fun n => p (some n) w) = p := by
  funext n
  cases n with
  | none => rfl
  | some n => simp [FuturesPrices, (hp n).ne']

/-- Proposition 16.4: construct the exact market-clearing futures positions. -/
theorem walrasian_to_futures {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h))
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) :
    FuturesEquilibrium w u e p (fun n => p (some n) w) x
      (fun h => FuturesPosition w p (e h) (x h)) := by
  have hw : ∀ n, 0 < p (some n) w := fun n => walrasian_wheat_positive he hi (some n)
  have hp := futuresPrices_of_wheat hw
  refine ⟨he.price_nonnegative, fun n => (hw n).le, ?_, ?_, he.clearing, ?_⟩
  · intro h
    apply futures_position_feasible hw (he.consumption_nonnegative h)
    rw [hp]; exact he.budget h
  · intro h z v hv
    apply he.optimal h z hv.1
    have hb := futures_budget_implies_consolidated hw (fun n => (hw n).le) hv
    rwa [hp] at hb
  · intro n
    have hz : (∑ h, fun m => p m ⬝ᵥ (x h m - e h m)) = 0 := by
      apply required_transfers_sum_zero (π := fun _ => 1) (fun _ => one_pos)
        he.price_nonnegative
      · simpa only [one_mul] using he
      · exact hl
    have hz' := congrFun hz (some n)
    simp only [Finset.sum_apply, Pi.zero_apply] at hz'
    simp only [FuturesPosition, ← Finset.sum_div, hz', zero_div]


/-- Problem 16.1(c): a free futures contract would finance a strict improvement. -/
theorem futures_price_positive {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (hi : ∀ n, ∃ h, WheatInsatiable (u h) w n) (n : N) : 0 < q n := by
  classical
  by_contra hn
  have hq0 : q n = 0 := le_antisymm (le_of_not_gt hn) (he.futures_nonnegative n)
  have hrw := futures_wheat_positive he hi (some n)
  obtain ⟨h, hh⟩ := hi (some n)
  obtain ⟨z, hz, hsame, _, hbetter⟩ := hh (x h) (he.feasible h).1
  let d := (r (some n) ⬝ᵥ z (some n) - r (some n) ⬝ᵥ x h (some n)) / r (some n) w
  let v : N → ℝ := fun m => y h m + if m = n then d else 0
  have hcost : q ⬝ᵥ v = q ⬝ᵥ y h := by
    simp [dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, hq0]
  have hf : FuturesBudget w r q (e h) z v := by
    refine ⟨hz, ?_, fun m => ?_⟩
    · rw [hsame none (by simp), hcost]
      exact (he.feasible h).2.1
    · by_cases hm : m = n
      · subst m
        have hd : r (some n) w * d =
            r (some n) ⬝ᵥ z (some n) - r (some n) ⬝ᵥ x h (some n) := by
          dsimp [d]
          rw [mul_div_cancel₀ _ hrw.ne']
        dsimp [v]
        rw [ite_eq_left rfl, mul_add, hd]
        linarith [(he.feasible h).2.2 n]
      · rw [hsame (some m) (by simpa using hm)]
        simpa [v, hm] using (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z v hf)) hbetter

/-- Assumption 16.1 in the continuous-utility vocabulary used throughout this chapter. -/
def WheatRegularConsumers (w : K) (u : H → (Option N → K → ℝ) → ℝ) : Prop :=
  (∀ h, ContinuousOn (u h) {x | NonnegativeBundle x} ∧
    MonotoneOn (u h) {x | NonnegativeBundle x} ∧ BundleLNS (u h)) ∧
    ∀ n, ∃ h, WheatInsatiable (u h) w n

omit [Fintype H] in
/-- Problem 16.2(a): Assumption 16.1 implies the weaker Assumption 16.1'. -/
theorem wheatRegularConsumers_regular {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    (h : WheatRegularConsumers w u) : RegularConsumers u := by
  refine ⟨h.1, fun n => ?_⟩
  obtain ⟨i, hi⟩ := h.2 n
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨z, hz, hm, _, hu⟩ := hi x hx
  exact ⟨z, hz, hm, hu⟩

/-- Proposition 16.4: the primitive-assumption Walrasian-to-futures construction. -/
theorem proposition_16_4_forward {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (hu : WheatRegularConsumers w u) (he : WalrasianExchange u e p x) :
    FuturesEquilibrium w u e p (fun n => p (some n) w) x
      (fun h => FuturesPosition w p (e h) (x h)) :=
  walrasian_to_futures he (fun h => (hu.1 h).2.2) hu.2

/-- Proposition 16.4: positivity and the exact futures-to-Walrasian conversion. -/
theorem proposition_16_4_reverse {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (hu : WheatRegularConsumers w u)
    (he : FuturesEquilibrium w u e r q x y) :
    (∀ n, 0 < r n w) ∧ (∀ n, 0 < q n) ∧
      WalrasianExchange u e (FuturesPrices w r q) x :=
  ⟨futures_wheat_positive he hu.2, futures_price_positive he hu.2, futures_to_walrasian he hu.2⟩


/-- Rescale each future spot market independently while retaining root prices. -/
def RescaledFutureSpot (r : Option N → K → ℝ) (a : N → ℝ) : Option N → K → ℝ
  | none => r none
  | some n => a n • r (some n)

/-- Positive future spot rescaling leaves the precise wheat-futures budgets unchanged. -/
theorem futures_budget_rescale {w : K} (r : Option N → K → ℝ) (q : N → ℝ)
    (a : N → ℝ) (ha : ∀ n, 0 < a n) (e x : Option N → K → ℝ) (y : N → ℝ) :
    FuturesBudget w (RescaledFutureSpot r a) q e x y ↔ FuturesBudget w r q e x y := by
  simp only [FuturesBudget, RescaledFutureSpot, smul_dotProduct, smul_eq_mul, Pi.smul_apply]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  rw [mul_assoc, ← mul_add, mul_le_mul_iff_right₀ (ha n)]

omit [Fintype N] [Fintype K] in
/-- The all-at-once price vector is invariant under future spot-market rescaling. -/
theorem futures_prices_rescale {w : K} (r : Option N → K → ℝ) (q : N → ℝ)
    (a : N → ℝ) (ha : ∀ n, 0 < a n) :
    FuturesPrices w (RescaledFutureSpot r a) q = FuturesPrices w r q := by
  funext n k
  cases n with
  | none => rfl
  | some n =>
    dsimp [FuturesPrices, RescaledFutureSpot]
    by_cases hw : r (some n) w = 0
    · simp [hw]
    · field_simp [(ha n).ne', hw]

/-- All plans and futures prices remain an equilibrium after future spot rescaling. -/
theorem futures_equilibrium_rescale {w : K} {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : FuturesEquilibrium w u e r q x y)
    (a : N → ℝ) (ha : ∀ n, 0 < a n) :
    FuturesEquilibrium w u e (RescaledFutureSpot r a) q x y := by
  refine ⟨?_, he.futures_nonnegative, ?_, ?_, he.goods_clearing, he.futures_clearing⟩
  · intro n k
    cases n with
    | none => exact he.spot_nonnegative none k
    | some n => exact mul_nonneg (ha n).le (he.spot_nonnegative (some n) k)
  · intro h
    exact (futures_budget_rescale r q a ha (e h) (x h) (y h)).mpr (he.feasible h)
  · intro h z v hv
    exact he.optimal h z v ((futures_budget_rescale r q a ha (e h) z v).mp hv)

end Kreps.TimeAndUncertainty
