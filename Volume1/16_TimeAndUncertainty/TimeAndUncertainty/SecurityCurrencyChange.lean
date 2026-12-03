/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.MartingalePricing

/-!
# Changing the monetary unit at each contingency

Kreps I, Problem 16.8, p. 434, and the normalization discussion on p. 419.
Dividing quotes and dividends by positive node factors divides actual transfers
by those factors and transforms pricing vectors reciprocally. The existing
proportional-pricing criterion proves completeness is preserved. These identities
retain the original securities, legitimate portfolios and transfer-space model.
-/

namespace Kreps.TimeAndUncertainty

open Matrix

/-- Change the monetary unit at each node by dividing both quotes and dividends by the same
factor. -/
noncomputable def securityCurrencyChange {N S : Type*} (A : Securities N S) (a : N → ℝ) :
    Securities N S :=
  { A with price := fun n s => A.price n s / a n,
           dividend := fun n s => A.dividend n s / a n }

/-- A currency change divides each actual portfolio cash flow by that node's factor. -/
theorem securityCurrencyChange_transfer {N S : Type*} [Fintype S]
    (A : Securities N S) (a : N → ℝ) (y : N → S → ℝ) (n : N) :
    transfer (securityCurrencyChange A a) y n = transfer A y n / a n := by
  simp only [transfer, securityCurrencyChange, inherited, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Positive currency changes transform pricing vectors by the exact reciprocal factors. -/
theorem securityCurrencyChange_pricing {N S : Type*} [Fintype N] [Fintype S]
    (A : Securities N S) (a : N → ℝ) (ha : ∀ n, 0 < a n) (σ : N → ℝ) :
    σ ∈ PricingVectors (transferSpace (securityCurrencyChange A a)) ↔
      (fun n => σ n / a n) ∈ PricingVectors (transferSpace A) := by
  have hpos : (∀ n, 0 < σ n) ↔ ∀ n, 0 < σ n / a n := by
    simp only [div_pos_iff_of_pos_right (ha _)]
  have hdot (y : N → S → ℝ) :
      σ ⬝ᵥ transfer (securityCurrencyChange A a) y =
        (fun n => σ n / a n) ⬝ᵥ transfer A y := by
    simp only [dotProduct, securityCurrencyChange_transfer]
    apply Finset.sum_congr rfl
    intro n _
    ring
  constructor
  · intro h
    refine ⟨hpos.mp h.1, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A z).mp hz
    rw [← hdot]
    exact h.2 _ ((mem_transferSpace _ _).mpr ⟨y, hy, rfl⟩)
  · intro h
    refine ⟨hpos.mpr h.1, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_transferSpace _ z).mp hz
    rw [hdot]
    exact h.2 _ ((mem_transferSpace _ _).mpr ⟨y, hy, rfl⟩)

/-- A positive currency change preserves completeness and replaces unit state prices by the
given positive factors. -/
theorem securityCurrencyChange_complete {N S : Type*} [Fintype N] [Fintype S]
    (A : Securities N S) (a : N → ℝ) (ha : ∀ n, 0 < a n)
    (hπ : (fun _ => (1 : ℝ)) ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) (root : N) :
    a ∈ PricingVectors (transferSpace (securityCurrencyChange A a)) ∧
    Module.finrank ℝ (transferSpace (securityCurrencyChange A a)) = Fintype.card N - 1 := by
  have hpa : a ∈ PricingVectors (transferSpace (securityCurrencyChange A a)) := by
    apply (securityCurrencyChange_pricing A a ha a).mpr
    simpa only [div_self (ha _).ne'] using hπ
  refine ⟨hpa, complete_of_pricing_proportional hpa root ?_⟩
  intro σ hσ
  have he := complete_pricing_proportional hπ
    ((securityCurrencyChange_pricing A a ha σ).mp hσ) hd root
  funext n
  have hn := congrFun he n
  simp only [Pi.smul_apply, smul_eq_mul, div_one, mul_one] at hn
  exact (div_eq_iff (ha n).ne').mp hn

end Kreps.TimeAndUncertainty
