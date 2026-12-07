/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ReverseEquilibrium

/-!
# Contingent claims denominated in money

Kreps I, pp. 398–400 and Problem 16.2(b,c), p. 432. A claim pays one unit of the
future spot-market currency. The budget equivalence, both equilibrium conversions,
exact clearing portfolios and strictly positive claim prices are proved. The weaker
Assumption 16.1' suffices: no designated commodity price needs to be positive.
Forward conversion uses spot prices equal to all-at-once prices and claim prices one.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- The financial-claims version of (16.1), with unit monetary future payoff. -/
def CashClaimsBudget (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) (y : N → ℝ) : Prop :=
  NonnegativeBundle x ∧
    r none ⬝ᵥ x none + q ⬝ᵥ y ≤ r none ⬝ᵥ e none ∧
      ∀ n, r (some n) ⬝ᵥ x (some n) ≤ r (some n) ⬝ᵥ e (some n) + y n

/-- All-at-once future prices are claim prices times future spot prices. -/
def CashClaimsPrices (r : Option N → K → ℝ) (q : N → ℝ) : Option N → K → ℝ
  | none => r none
  | some n => q n • r (some n)

/-- The monetary claim position equals future net spot expenditure. -/
def CashClaimsPosition (r : Option N → K → ℝ)
    (e x : Option N → K → ℝ) (n : N) : ℝ := r (some n) ⬝ᵥ (x (some n) - e (some n))

/-- Monetary claim costs equal the present value of future net expenditures. -/
theorem cashClaims_net_value (r : Option N → K → ℝ) (q : N → ℝ)
    (e x : Option N → K → ℝ) :
    contingentValue (CashClaimsPrices r q) x - contingentValue (CashClaimsPrices r q) e =
      r none ⬝ᵥ x none - r none ⬝ᵥ e none + q ⬝ᵥ CashClaimsPosition r e x := by
  simp only [contingentValue, Fintype.sum_option, CashClaimsPrices, smul_dotProduct,
    smul_eq_mul]
  have hd : q ⬝ᵥ CashClaimsPosition r e x =
      ∑ n, q n * (r (some n) ⬝ᵥ x (some n) - r (some n) ⬝ᵥ e (some n)) := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [CashClaimsPosition, dotProduct_sub]
  rw [hd]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- Every financial-claims budget implies the all-at-once budget. -/
theorem cashClaims_budget_implies_consolidated {r : Option N → K → ℝ} {q : N → ℝ}
    (hq : ∀ n, 0 ≤ q n) {e x : Option N → K → ℝ} {y : N → ℝ}
    (hb : CashClaimsBudget r q e x y) :
    contingentValue (CashClaimsPrices r q) x ≤ contingentValue (CashClaimsPrices r q) e := by
  have hy : ∀ n, CashClaimsPosition r e x n ≤ y n := by
    intro n
    dsimp [CashClaimsPosition]
    rw [dotProduct_sub]
    linarith [hb.2.2 n]
  have hsum : q ⬝ᵥ CashClaimsPosition r e x ≤ q ⬝ᵥ y :=
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hy n) (hq n)
  linarith [cashClaims_net_value r q e x, hb.2.1]

/-- The net-expenditure claim position finances every affordable contingent plan. -/
theorem cashClaims_position_feasible {r : Option N → K → ℝ} {q : N → ℝ}
    {e x : Option N → K → ℝ} (hx : NonnegativeBundle x)
    (hb : contingentValue (CashClaimsPrices r q) x ≤ contingentValue (CashClaimsPrices r q) e) :
    CashClaimsBudget r q e x (CashClaimsPosition r e x) := by
  refine ⟨hx, ?_, fun n => ?_⟩
  · linarith [cashClaims_net_value r q e x]
  · simp [CashClaimsPosition, dotProduct_sub]

/-- The exact financial-claims and all-at-once affordable sets coincide. -/
theorem cashClaims_budget_iff {r : Option N → K → ℝ} {q : N → ℝ}
    (hq : ∀ n, 0 ≤ q n) (e x : Option N → K → ℝ) :
    (∃ y, CashClaimsBudget r q e x y) ↔ NonnegativeBundle x ∧
      contingentValue (CashClaimsPrices r q) x ≤ contingentValue (CashClaimsPrices r q) e := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨hy.1, cashClaims_budget_implies_consolidated hq hy⟩
  · rintro ⟨hx, hb⟩
    exact ⟨_, cashClaims_position_feasible hx hb⟩

variable (u : H → (Option N → K → ℝ) → ℝ)
    (e : H → Option N → K → ℝ) (r : Option N → K → ℝ) (q : N → ℝ)
    (x : H → Option N → K → ℝ) (y : H → N → ℝ)

/-- Equilibrium with unit monetary contingent claims and exact zero claim supply. -/
structure CashClaimsEquilibrium : Prop where
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  claims_nonnegative : ∀ n, 0 ≤ q n
  feasible : ∀ h, CashClaimsBudget r q (e h) (x h) (y h)
  optimal : ∀ h z v, CashClaimsBudget r q (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  claims_clearing : ∀ n, ∑ h, y h n = 0

/-- Problem 16.2(b,c): every financial-claims equilibrium gives a Walrasian allocation. -/
theorem cashClaims_to_walrasian {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y) :
    WalrasianExchange u e (CashClaimsPrices r q) x := by
  refine ⟨?_, fun h => (he.feasible h).1,
    fun h => cashClaims_budget_implies_consolidated he.claims_nonnegative (he.feasible h),
    ?_, he.goods_clearing⟩
  · intro n k
    cases n with
    | none => exact he.spot_nonnegative none k
    | some n => exact mul_nonneg (he.claims_nonnegative n) (he.spot_nonnegative (some n) k)
  · intro h z hz hb
    exact he.optimal h z _ (cashClaims_position_feasible hz hb)

omit [Fintype N] [Fintype K] in
/-- With unit claim prices the all-at-once and spot price vectors coincide. -/
theorem cashClaimsPrices_one (r : Option N → K → ℝ) : CashClaimsPrices r (fun _ => 1) = r := by
  funext n
  cases n <;> simp [CashClaimsPrices]

/-- Problem 16.2(b,c): construct exactly clearing monetary positions from net trades. -/
theorem walrasian_to_cashClaims {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (he : WalrasianExchange u e p x) (hl : ∀ h, BundleLNS (u h)) :
    CashClaimsEquilibrium u e p (fun _ => 1) x (fun h => CashClaimsPosition p (e h) (x h)) := by
  have hp := cashClaimsPrices_one p
  refine ⟨he.price_nonnegative, fun _ => zero_le_one, ?_, ?_, he.clearing, ?_⟩
  · intro h
    apply cashClaims_position_feasible (he.consumption_nonnegative h)
    rw [hp]; exact he.budget h
  · intro h z v hv
    apply he.optimal h z hv.1
    have hb := cashClaims_budget_implies_consolidated (fun _ => zero_le_one) hv
    rwa [hp] at hb
  · intro n
    have hz : (∑ h, fun m => p m ⬝ᵥ (x h m - e h m)) = 0 := by
      apply required_transfers_sum_zero (π := fun _ => 1) (fun _ => one_pos)
        he.price_nonnegative
      · simpa only [one_mul] using he
      · exact hl
    have hz' := congrFun hz (some n)
    simpa only [Finset.sum_apply, Pi.zero_apply, CashClaimsPosition] using hz'

/-- Contingency-specific insatiability excludes zero monetary claim prices. -/
theorem cashClaims_price_positive {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (he : CashClaimsEquilibrium u e r q x y)
    (hi : ∀ n, ∃ h, ContingencyInsatiable (u h) n) (n : N) : 0 < q n := by
  classical
  by_contra hn
  have hq0 : q n = 0 := le_antisymm (le_of_not_gt hn) (he.claims_nonnegative n)
  obtain ⟨h, hh⟩ := hi (some n)
  obtain ⟨z, hz, hsame, hbetter⟩ := hh (x h) (he.feasible h).1
  let d := r (some n) ⬝ᵥ z (some n) - r (some n) ⬝ᵥ x h (some n)
  let v : N → ℝ := fun m => y h m + if m = n then d else 0
  have hcost : q ⬝ᵥ v = q ⬝ᵥ y h := by
    simp [dotProduct, v, mul_add, Finset.sum_add_distrib, mul_ite, hq0]
  have hf : CashClaimsBudget r q (e h) z v := by
    refine ⟨hz, ?_, fun m => ?_⟩
    · rw [hsame none (by simp), hcost]
      exact (he.feasible h).2.1
    · by_cases hm : m = n
      · subst m
        dsimp [v]
        rw [ite_eq_left rfl]
        dsimp [d]
        linarith [(he.feasible h).2.2 n]
      · rw [hsame (some m) (by simpa using hm)]
        simpa [v, hm] using (he.feasible h).2.2 m
  exact (not_lt_of_ge (he.optimal h z v hf)) hbetter

/-- The financial-claims forward construction needs only Assumption 16.1'. -/
theorem problem_16_2bc_forward {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {p : Option N → K → ℝ}
    (hu : RegularConsumers u) (he : WalrasianExchange u e p x) :
    CashClaimsEquilibrium u e p (fun _ => 1) x (fun h => CashClaimsPosition p (e h) (x h)) :=
  walrasian_to_cashClaims he (fun h => (hu.1 h).2.2)

/-- Assumption 16.1' gives strict claim prices and the reverse Walrasian conversion. -/
theorem problem_16_2bc_reverse {u : H → (Option N → K → ℝ) → ℝ}
    {e x : H → Option N → K → ℝ} {r : Option N → K → ℝ} {q : N → ℝ}
    {y : H → N → ℝ} (hu : RegularConsumers u) (he : CashClaimsEquilibrium u e r q x y) :
    (∀ n, 0 < q n) ∧ WalrasianExchange u e (CashClaimsPrices r q) x :=
  ⟨cashClaims_price_positive he hu.2, cashClaims_to_walrasian he⟩

end Kreps.TimeAndUncertainty
