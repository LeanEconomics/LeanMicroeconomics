/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.CompleteMarkets

/-!
# Dynamic exchange economies and equilibrium

Kreps I, Definition 16.6, pp. 404–405, and Proposition 16.8(b), pp. 406–407.
The model retains each consumer's trading plan and every contingency budget.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

variable {N S K H : Type*} [Fintype S] [Fintype K]

/-- A nonnegative contingent consumption bundle. -/
def NonnegativeBundle (x : N → K → ℝ) : Prop := ∀ n k, 0 ≤ x n k

/-- Assumption 16.1': utility can improve by changing consumption only at contingency `n`. -/
def ContingencyInsatiable (u : (N → K → ℝ) → ℝ) (n : N) : Prop :=
  ∀ x, NonnegativeBundle x → ∃ z, NonnegativeBundle z ∧
    (∀ m, m ≠ n → z m = x m) ∧ u x < u z

/-- Definition 16.6(e–f): legitimate holdings and the exact local budget inequalities. -/
def FeasiblePlan (A : Securities N S) (r : N → K → ℝ) (e x : N → K → ℝ)
    (y : N → S → ℝ) : Prop :=
  Legitimate A y ∧ NonnegativeBundle x ∧
    ∀ n, r n ⬝ᵥ x n ≤ r n ⬝ᵥ e n + transfer A y n

variable [Fintype H]

variable (A : Securities N S) (u : H → (N → K → ℝ) → ℝ)
    (e : H → N → K → ℝ) (r : N → K → ℝ)
    (x : H → N → K → ℝ) (y : H → N → S → ℝ)

/-- Definition 16.6: equilibrium of plans, spot/security prices, and price expectations. -/
structure EPPPE : Prop where
  spot_nonnegative : ∀ n k, 0 ≤ r n k
  feasible : ∀ h, FeasiblePlan A r (e h) (x h) (y h)
  optimal : ∀ h z v, FeasiblePlan A r (e h) z v → u h z ≤ u h (x h)
  goods_clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k
  securities_clearing : ∀ n s, ∑ h, y h n s = 0

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

open Module

variable {N S K H : Type*} [Fintype S] [Fintype K] [Fintype H]

/-- **Proposition 16.8(b), equilibrium direction:** an arbitrage could finance a strict
improvement at a node where some consumer is globally insatiable, contradicting optimality. -/
theorem epppe_noArbitrage {A : Securities N S} {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {r : N → K → ℝ} {y : H → N → S → ℝ}
    (he : EPPPE A u e r x y) (hi : ∀ n, ∃ h, ContingencyInsatiable (u h) n) :
    NoArbitrage (transferSpace A) := by
  classical
  intro ξ hξ hnonneg
  by_contra hn
  have hex : ∃ n, 0 < ξ n := by
    by_contra h
    push Not at h
    exact hn (funext fun n => le_antisymm (h n) (hnonneg n))
  obtain ⟨n, hnpos⟩ := hex
  obtain ⟨h, hh⟩ := hi n
  obtain ⟨z, hz, hsame, hbetter⟩ := hh (x h) (he.feasible h).2.1
  obtain ⟨v, hv, hvξ⟩ := (mem_transferSpace A ξ).mp hξ
  let a := max (r n ⬝ᵥ z n - r n ⬝ᵥ x h n) 0 / ξ n
  have ha : 0 ≤ a := div_nonneg (le_max_right _ _) hnpos.le
  have hgain : r n ⬝ᵥ z n - r n ⬝ᵥ x h n ≤ a * ξ n := by
    dsimp [a]
    rw [div_mul_cancel₀ _ hnpos.ne']
    exact le_max_left _ _
  have htrans : ∀ m, transfer A (y h + a • v) m = transfer A (y h) m + a * ξ m := by
    intro m
    have hl := congrFun ((transferLinear A).map_add (y h) (a • v)) m
    simpa only [map_smul, transferLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvξ] using hl
  have hf : FeasiblePlan A r (e h) z (y h + a • v) := by
    refine ⟨legitimate_add A (he.feasible h).1 (legitimate_smul A a hv), hz, fun m => ?_⟩
    rw [htrans]
    have hb := (he.feasible h).2.2 m
    by_cases hm : m = n
    · subst m
      linarith
    · rw [hsame m hm]
      linarith [mul_nonneg ha (hnonneg m)]
  exact (not_lt_of_ge (he.optimal h z (y h + a • v) hf)) hbetter

variable [Fintype N]

/-- Under completeness, every consumer's budget is precisely the consolidated budget. -/
theorem feasiblePlan_iff_consolidated [Nonempty N] {A : Securities N S}
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) :
    (∃ y, FeasiblePlan A r e x y) ↔
      NonnegativeBundle x ∧ π ⬝ᵥ (fun n => r n ⬝ᵥ (x n - e n)) ≤ 0 := by
  constructor
  · rintro ⟨y, hy, hx, hb⟩
    refine ⟨hx, (proposition_16_9a hπ hd _).mp ?_⟩
    refine ⟨transfer A y, (mem_transferSpace A _).mpr ⟨y, hy, rfl⟩, fun n => ?_⟩
    rw [dotProduct_sub]
    linarith [hb n]
  · rintro ⟨hx, hb⟩
    obtain ⟨m, hm, hbound⟩ := (proposition_16_9a hπ hd _).mpr hb
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A m).mp hm
    refine ⟨y, hy, hx, fun n => ?_⟩
    have := hbound n
    rw [dotProduct_sub] at this
    linarith

end Kreps.TimeAndUncertainty
