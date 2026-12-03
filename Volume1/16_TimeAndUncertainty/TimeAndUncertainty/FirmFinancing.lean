/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ReverseEquilibrium

/-!
# Firms' financing and dividend plans

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436. A firm chooses an
operating cash flow, a legitimate portfolio in the exogenous securities, and
nonnegative dividends. Its books must clear at every contingency. Complete
markets finance exactly the dividend schedules with the same present value;
one may distribute all value at any chosen terminal node. The fixed-price
Modigliani–Miller cash-flow identity and fixed-shareholder budget independence
are proved, using the existing transfer space and consolidated-budget results.

These are building blocks for the general firms theorem, not a complete
dynamic production equilibrium correspondence. Consumer/firm market clearing,
endogenous equity quotes, initial-owner optimality and the subsequent-owner
technology caveat must still be assembled and verified in that theorem.
-/

namespace Kreps.TimeAndUncertainty

variable {N S K : Type*} [Fintype N] [Fintype S] [Fintype K]

/-- A firm trades legitimately, distributes nonnegative dividends, and clears its operating and
financing cash flows exactly at every contingency. -/
def FirmBooksClear (A : Securities N S) (cash dividend : N → ℝ)
    (finance : N → S → ℝ) : Prop :=
  Legitimate A finance ∧ (∀ n, 0 ≤ dividend n) ∧
    ∀ n, cash n + transfer A finance n = dividend n

/-- Cleared books imply that the dividend stream and operating cash flow have the same state-
price value. -/
theorem firmBooksClear_value {A : Securities N S} {π cash dividend : N → ℝ}
    {finance : N → S → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hf : FirmBooksClear A cash dividend finance) : π ⬝ᵥ dividend = π ⬝ᵥ cash := by
  have hzero := hπ.2 _ ((mem_transferSpace A _).mpr ⟨finance, hf.1, rfl⟩)
  have he : dividend = cash + transfer A finance := funext (fun n => (hf.2.2 n).symm)
  rw [he, dotProduct_add, hzero, add_zero]

/-- A nonnegative dividend schedule financed without an external injection requires nonnegative
operating present value. -/
theorem firmBooksClear_nonnegative_value {A : Securities N S} {π cash dividend : N → ℝ}
    {finance : N → S → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hf : FirmBooksClear A cash dividend finance) : 0 ≤ π ⬝ᵥ cash := by
  rw [← firmBooksClear_value hπ hf]
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (hπ.1 n).le (hf.2.1 n))

/-- Complete exogenous markets finance exactly the nonnegative dividend schedules with the same
present value as operating cash flow. -/
theorem firmBooksClear_iff [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (cash dividend : N → ℝ) :
    (∃ finance, FirmBooksClear A cash dividend finance) ↔
      (∀ n, 0 ≤ dividend n) ∧ π ⬝ᵥ dividend = π ⬝ᵥ cash := by
  constructor
  · rintro ⟨finance, hf⟩
    exact ⟨hf.2.1, firmBooksClear_value hπ hf⟩
  · rintro ⟨hnonneg, hvalue⟩
    have hmem : dividend - cash ∈ transferSpace A := by
      apply (complete_mem_iff hπ hd _).mpr
      rw [dotProduct_sub, hvalue, sub_self]
    obtain ⟨finance, hfinance, he⟩ := (mem_transferSpace A _).mp hmem
    refine ⟨finance, hfinance, hnonneg, ?_⟩
    intro n
    rw [he]
    simp

open Classical in
/-- Any nonnegative-value operating plan can be financed with its whole dividend paid at any
designated node, including a terminal contingency. -/
theorem firmBooksClear_single_payout {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (cash : N → ℝ) (hcash : 0 ≤ π ⬝ᵥ cash) (payout : N) :
    ∃ finance, FirmBooksClear A cash (Pi.single payout ((π ⬝ᵥ cash) / π payout)) finance := by
  classical
  let : Nonempty N := ⟨payout⟩
  apply (firmBooksClear_iff hπ hd _ _).mpr
  refine ⟨?_, ?_⟩
  · intro n
    by_cases hn : n = payout <;>
      simp [hn, div_nonneg hcash (hπ.1 payout).le]
  · simp [dotProduct_single, mul_div_cancel₀ _ (hπ.1 payout).ne']

/-- A production cash flow admits legitimate financing and nonnegative dividends exactly when
its state-price value is nonnegative. -/
theorem firmBooksClear_exists_iff [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (cash : N → ℝ) :
    (∃ dividend finance, FirmBooksClear A cash dividend finance) ↔ 0 ≤ π ⬝ᵥ cash := by
  constructor
  · rintro ⟨dividend, finance, hf⟩
    exact firmBooksClear_nonnegative_value hπ hf
  · intro hc
    obtain ⟨n⟩ := ‹Nonempty N›
    obtain ⟨finance, hf⟩ := firmBooksClear_single_payout hπ hd cash hc n
    exact ⟨_, finance, hf⟩

/-- The cash-flow part of Modigliani–Miller, pp. 426–427: at fixed prices, every
financing/dividend plan clearing the same operating books has the same present value. -/
theorem firmBooksClear_modigliani_miller {A : Securities N S}
    {π cash d₁ d₂ : N → ℝ} {f₁ f₂ : N → S → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (h₁ : FirmBooksClear A cash d₁ f₁) (h₂ : FirmBooksClear A cash d₂ f₂) :
    π ⬝ᵥ d₁ = π ⬝ᵥ d₂ := (firmBooksClear_value hπ h₁).trans (firmBooksClear_value hπ h₂).symm

/-- Spot-market cash flow from a contingency-stamped production plan. -/
noncomputable def firmOperatingCash (r : N → K → ℝ) (z : N → K → ℝ) : N → ℝ :=
  fun n => r n ⬝ᵥ z n

/-- Valuing operating cash flow at state prices equals the existing all-at-once contingent-
commodity valuation. -/
theorem firmOperatingCash_contingentValue (π : N → ℝ) (r z : N → K → ℝ) :
    π ⬝ᵥ firmOperatingCash r z = contingentValue (fun n k => π n * r n k) z := by
  simp only [firmOperatingCash, contingentValue, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The existing individual dynamic budget augmented by an exogenous contingency income stream,
with legitimate trading and nonnegative consumption. -/
def IncomeFeasiblePlan (A : Securities N S) (r : N → K → ℝ) (e x : N → K → ℝ)
    (income : N → ℝ) (y : N → S → ℝ) : Prop :=
  Legitimate A y ∧ NonnegativeBundle x ∧
    ∀ n, r n ⬝ᵥ x n ≤ r n ⬝ᵥ e n + income n + transfer A y n

/-- Complete exogenous markets consolidate every income-augmented household budget into the
exact present-value inequality. -/
theorem incomeFeasiblePlan_iff [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) (income : N → ℝ) :
    (∃ y, IncomeFeasiblePlan A r e x income y) ↔ NonnegativeBundle x ∧
      contingentValue (fun n k => π n * r n k) x ≤
        contingentValue (fun n k => π n * r n k) e + π ⬝ᵥ income := by
  have hvalue : π ⬝ᵥ (fun n => r n ⬝ᵥ x n - r n ⬝ᵥ e n - income n) =
      contingentValue (fun n k => π n * r n k) x -
        contingentValue (fun n k => π n * r n k) e - π ⬝ᵥ income := by
    change π ⬝ᵥ (firmOperatingCash r x - firmOperatingCash r e - income) = _
    rw [dotProduct_sub, dotProduct_sub, firmOperatingCash_contingentValue,
      firmOperatingCash_contingentValue]
  constructor
  · rintro ⟨y, hy, hx, hb⟩
    refine ⟨hx, ?_⟩
    have hv := (proposition_16_9a hπ hd
      (fun n => r n ⬝ᵥ x n - r n ⬝ᵥ e n - income n)).mp
      ⟨transfer A y, (mem_transferSpace _ _).mpr ⟨y, hy, rfl⟩,
        fun n => by linarith [hb n]⟩
    rw [hvalue] at hv
    linarith
  · rintro ⟨hx, hb⟩
    have hv : π ⬝ᵥ (fun n => r n ⬝ᵥ x n - r n ⬝ᵥ e n - income n) ≤ 0 := by
      rw [hvalue]
      linarith
    obtain ⟨m, hm, hbound⟩ := (proposition_16_9a hπ hd _).mpr hv
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A m).mp hm
    exact ⟨y, hy, hx, fun n => by linarith [hbound n]⟩

/-- Higher income present value expands the set of consumption bundles attainable through
legitimate trading. -/
theorem incomeFeasiblePlan_monotone [Nonempty N] {A : Securities N S} {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) {a b : N → ℝ}
    (hab : π ⬝ᵥ a ≤ π ⬝ᵥ b) :
    (∃ y, IncomeFeasiblePlan A r e x a y) → ∃ y, IncomeFeasiblePlan A r e x b y := by
  rw [incomeFeasiblePlan_iff hπ hd, incomeFeasiblePlan_iff hπ hd]
  exact fun h => ⟨h.1, h.2.trans (add_le_add le_rfl hab)⟩

/-- A fixed shareholder's attainable consumption set is unchanged by replacing one cleared
financing/dividend plan by another for the same operating cash flow. -/
theorem financed_shareholder_budget_independent [Nonempty N] {A : Securities N S}
    {π cash d₁ d₂ : N → ℝ} {f₁ f₂ : N → S → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (h₁ : FirmBooksClear A cash d₁ f₁) (h₂ : FirmBooksClear A cash d₂ f₂)
    (r : N → K → ℝ) (e x : N → K → ℝ) (share : ℝ) :
    (∃ y, IncomeFeasiblePlan A r e x (share • d₁) y) ↔
      ∃ y, IncomeFeasiblePlan A r e x (share • d₂) y := by
  rw [incomeFeasiblePlan_iff hπ hd, incomeFeasiblePlan_iff hπ hd]
  rw [dotProduct_smul, dotProduct_smul, firmBooksClear_modigliani_miller hπ h₁ h₂]

/-- Nonnegative initial shareholders can finance every old attainable bundle when operating
present value increases, regardless of either cleared financing plan. -/
theorem financed_shareholder_budget_monotone [Nonempty N] {A : Securities N S}
    {π c₁ c₂ d₁ d₂ : N → ℝ} {f₁ f₂ : N → S → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (h₁ : FirmBooksClear A c₁ d₁ f₁) (h₂ : FirmBooksClear A c₂ d₂ f₂)
    (hprofit : π ⬝ᵥ c₁ ≤ π ⬝ᵥ c₂) (r : N → K → ℝ) (e x : N → K → ℝ)
    {share : ℝ} (hshare : 0 ≤ share) :
    (∃ y, IncomeFeasiblePlan A r e x (share • d₁) y) →
      ∃ y, IncomeFeasiblePlan A r e x (share • d₂) y := by
  apply incomeFeasiblePlan_monotone hπ hd r e x
  rw [dotProduct_smul, dotProduct_smul, firmBooksClear_value hπ h₁,
    firmBooksClear_value hπ h₂]
  exact mul_le_mul_of_nonneg_left hprofit hshare

/-- Profit in initial-contingency units, exactly the normalized objective on pp. 426–427. -/
noncomputable def firmNetPresentProfit (π : N → ℝ) (r z : N → K → ℝ) (root : N) : ℝ :=
  (π ⬝ᵥ firmOperatingCash r z) / π root

/-- Normalization at a positive root state price preserves the exact ordering of production
profits in the Chapter 14 contingent-commodity valuation. -/
theorem firmNetPresentProfit_order (π : N → ℝ) (r z w : N → K → ℝ) (root : N)
    (hroot : 0 < π root) :
    firmNetPresentProfit π r z root ≤ firmNetPresentProfit π r w root ↔
      contingentValue (fun n k => π n * r n k) z ≤
        contingentValue (fun n k => π n * r n k) w := by
  simp only [firmNetPresentProfit, div_le_div_iff_of_pos_right hroot,
    firmOperatingCash_contingentValue]

/-- Multiplying all state prices by the same positive factor leaves the firm's normalized
profit exactly unchanged. -/
theorem firmNetPresentProfit_scale (π : N → ℝ) (r z : N → K → ℝ) (root : N)
    {a : ℝ} (ha : 0 < a) : firmNetPresentProfit (a • π) r z root =
      firmNetPresentProfit π r z root := by
  simp only [firmNetPresentProfit, smul_dotProduct, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha.ne'

end Kreps.TimeAndUncertainty
