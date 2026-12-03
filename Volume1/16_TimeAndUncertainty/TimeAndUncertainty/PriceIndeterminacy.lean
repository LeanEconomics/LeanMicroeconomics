/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.CashClaims

/-!
# Arbitrary positive prices for full contingent financial claims

Kreps I, the italicized claim on p. 417 and Problem 16.12, p. 436. Starting with an
equilibrium, every strictly positive vector of claim prices supports the same
consumption allocation. Future spot prices are rescaled and new clearing positions
are explicitly constructed from net expenditures. The nominal units, not the real
allocation or preferences, change.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*}

/-- Spot prices implementing a prescribed positive claim-price vector. -/
noncomputable def claimAdjustedSpot (p : Option N → K → ℝ) (q : N → ℝ) : Option N → K → ℝ
  | none => p none
  | some n => fun k => p (some n) k / q n

/-- Adjusting future spot units exactly offsets the chosen monetary claim prices. -/
theorem claimAdjustedSpot_prices (p : Option N → K → ℝ) {q : N → ℝ}
    (hq : ∀ n, 0 < q n) : CashClaimsPrices (claimAdjustedSpot p q) q = p := by
  funext n k
  cases n with
  | none => rfl
  | some n =>
    simp only [CashClaimsPrices, claimAdjustedSpot, Pi.smul_apply, smul_eq_mul]
    field_simp [(hq n).ne']

variable [Fintype N] [Fintype K] [Fintype H]

/-- Any prescribed positive claim prices support a Walrasian allocation, with explicit
spot prices and exactly clearing portfolios. No separate equilibrium existence is assumed. -/
theorem walrasian_to_cashClaims_at_prices {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ} {q : N → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h))
    (hq : ∀ n, 0 < q n) :
    CashClaimsEquilibrium u e (claimAdjustedSpot p q) q x
      (fun h => CashClaimsPosition (claimAdjustedSpot p q) (e h) (x h)) := by
  let r := claimAdjustedSpot p q
  have hr : ∀ n k, 0 ≤ r n k := by
    intro n k
    cases n with
    | none => exact he.price_nonnegative none k
    | some n => exact div_nonneg (he.price_nonnegative (some n) k) (hq n).le
  have hp := claimAdjustedSpot_prices p hq
  refine ⟨hr, fun n => (hq n).le, ?_, ?_, he.clearing, ?_⟩
  · intro h
    apply cashClaims_position_feasible (he.consumption_nonnegative h)
    rw [hp]
    exact he.budget h
  · intro h z v hv
    apply he.optimal h z hv.1
    have hb := cashClaims_budget_implies_consolidated (fun n => (hq n).le) hv
    rwa [hp] at hb
  · intro n
    let π : Option N → ℝ := Option.elim' 1 q
    have hπ : ∀ m, 0 < π m := by
      intro m
      cases m with
      | none => exact zero_lt_one
      | some m => exact hq m
    have hfactor : (fun m k => π m * r m k) = CashClaimsPrices r q := by
      funext m k
      cases m <;> simp [π, CashClaimsPrices]
    have hwal : WalrasianExchange u e (fun m k => π m * r m k) x := by
      rw [hfactor]
      change WalrasianExchange u e (CashClaimsPrices (claimAdjustedSpot p q) q) x
      rw [hp]
      exact he
    have hz := congrFun (required_transfers_sum_zero hπ hr hwal hl) (some n)
    simpa only [Finset.sum_apply, Pi.zero_apply, CashClaimsPosition] using hz

/-- **Problem 16.12:** full contingent financial claims can have any strictly positive
prices in an equilibrium with exactly the original consumption allocation. -/
theorem problem_16_12 {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q q' : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y)
    (hu : RegularConsumers u) (hq' : ∀ n, 0 < q' n) :
    CashClaimsEquilibrium u e (claimAdjustedSpot (CashClaimsPrices r q) q') q' x
      (fun h => CashClaimsPosition (claimAdjustedSpot (CashClaimsPrices r q) q') (e h) (x h)) :=
  walrasian_to_cashClaims_at_prices (cashClaims_to_walrasian he)
    (fun h => (hu.1 h).2.2) hq'

end Kreps.TimeAndUncertainty
