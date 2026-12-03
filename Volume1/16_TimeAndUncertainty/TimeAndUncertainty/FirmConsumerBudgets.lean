/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FirmFinancing
import TimeAndUncertainty.InitialEquity
import TimeAndUncertainty.StampedProduction

/-!
# Full household budgets with initial equity

Kreps I, §16.7, pp. 425–427, and Problem 16.15, p. 436.

Exact household-budget equivalence uses the existing Chapter 14 economy and its ownership and
wealth definitions.
-/

namespace Kreps.TimeAndUncertainty

variable {N S F K H : Type*} [Fintype N] [Fintype S] [Fintype F] [Fintype K] [Fintype H]

/-- A household trades exogenous securities and actual firm shares, including its initial
ownership in each local consumption budget. -/
def FirmConsumerPlan (A : Securities N S) (B : Securities N F) (r : N → K → ℝ)
    (e x : N → K → ℝ) (initial : F → ℝ) (y : N → S → ℝ) (stock : N → F → ℝ) : Prop :=
  LegitimateEquity B initial stock ∧
    IncomeFeasiblePlan A r e x (initialEquityCash B initial stock) y

/-- Complete exogenous markets consolidate the full household budget, including arbitrary
legitimate equity trading, into endowment and initial dividend wealth. -/
theorem firmConsumerPlan_iff [Nonempty N] {A : Securities N S} {B : Securities N F}
    {π : N → ℝ} (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) (initial : F → ℝ) :
    (∃ y stock, FirmConsumerPlan A B r e x initial y stock) ↔ NonnegativeBundle x ∧
      contingentValue (fun n k => π n * r n k) x ≤
        contingentValue (fun n k => π n * r n k) e +
          ∑ f, initial f * (π ⬝ᵥ (fun n => B.dividend n f)) := by
  constructor
  · rintro ⟨y, stock, hstock, hy⟩
    have h := (incomeFeasiblePlan_iff hA hd r e x _).mp ⟨y, hy⟩
    rw [initialEquityCash_value B initial stock hB hstock] at h
    exact h
  · rintro ⟨hx, hbudget⟩
    have hstock := initialEquity_constant_legitimate B initial
    have hbudget' : NonnegativeBundle x ∧
        contingentValue (fun n k => π n * r n k) x ≤
          contingentValue (fun n k => π n * r n k) e +
            π ⬝ᵥ initialEquityCash B initial (fun _ => initial) := by
      rw [initialEquityCash_value B initial _ hB hstock]
      exact ⟨hx, hbudget⟩
    obtain ⟨y, hy⟩ := (incomeFeasiblePlan_iff hA hd r e x _).mpr hbudget'
    exact ⟨y, (fun _ => initial), hstock, hy⟩

/-- Cleared firm books replace dividend wealth by the present value of actual production. -/
theorem firmConsumerPlan_production_iff [Nonempty N] {A : Securities N S}
    {B : Securities N F} {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (e x : N → K → ℝ) (initial : F → ℝ)
    (z : F → N → K → ℝ) (finance : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (z f)) (fun n => B.dividend n f)
      (finance f)) :
    (∃ y stock, FirmConsumerPlan A B r e x initial y stock) ↔ NonnegativeBundle x ∧
      contingentValue (fun n k => π n * r n k) x ≤
        contingentValue (fun n k => π n * r n k) e +
          ∑ f, initial f * contingentValue (fun n k => π n * r n k) (z f) := by
  rw [firmConsumerPlan_iff hA hB hd]
  simp_rw [firmBooksClear_value hA (hf _), firmOperatingCash_contingentValue]

open Kreps.TimeAndUncertainty.GeneralEquilibrium

/-- The dynamic household budget is exactly the attributed Chapter 14 budget, with the original
economy, ownership shares and endogenous profit income. -/
theorem firmConsumerPlan_walrasian_budget [Nonempty N] (E : Economy H F (Fintype.card (N × K)))
    {A : Securities N S} {B : Securities N F} {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB : π ∈ PricingVectors (transferSpace B))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (hX : ∀ h, E.consumption h = Set.Ici 0) (r : N → K → ℝ)
    (z : F → Fin (Fintype.card (N × K)) → ℝ) (finance : F → N → S → ℝ)
    (hf : ∀ f, FirmBooksClear A (firmOperatingCash r (relabelConsumption.symm (z f)))
      (fun n => B.dividend n f) (finance f))
    (h : H) (x : Fin (Fintype.card (N × K)) → ℝ) :
    (∃ y stock, FirmConsumerPlan A B r (relabelConsumption.symm (E.endowment h))
      (relabelConsumption.symm x) (E.share h) y stock) ↔
    x ∈ E.consumption h ∧ relabelConsumption (fun n k => π n * r n k) ⬝ᵥ x ≤
      wealth E (relabelConsumption (fun n k => π n * r n k)) z h := by
  rw [firmConsumerPlan_production_iff hA hB hd r _ _ _ _ finance hf]
  have hv (v : Fin (Fintype.card (N × K)) → ℝ) :
      contingentValue (fun n k => π n * r n k) (relabelConsumption.symm v) =
        relabelConsumption (fun n k => π n * r n k) ⬝ᵥ v := by
    rw [← contingentValue_relabel, Equiv.apply_symm_apply]
  have hn : NonnegativeBundle (relabelConsumption.symm x) ↔ x ∈ E.consumption h := by
    rw [← relabelConsumption_nonnegative, Equiv.apply_symm_apply, hX]
    rfl
  simp only [hn, hv, wealth]


/-- Increasing every firm's operating present value weakly expands every initial owner's
attainable consumption set, for any cleared financing plans and fairly priced equity. -/
theorem initial_shareholder_profit_monotone [Nonempty N]
    (E : Economy H F (Fintype.card (N × K))) {A : Securities N S}
    {B₁ B₂ : Securities N F} {π : N → ℝ}
    (hA : π ∈ PricingVectors (transferSpace A))
    (hB₁ : π ∈ PricingVectors (transferSpace B₁))
    (hB₂ : π ∈ PricingVectors (transferSpace B₂))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    (r : N → K → ℝ) (z₁ z₂ : F → N → K → ℝ)
    (finance₁ finance₂ : F → N → S → ℝ)
    (hf₁ : ∀ f, FirmBooksClear A (firmOperatingCash r (z₁ f))
      (fun n => B₁.dividend n f) (finance₁ f))
    (hf₂ : ∀ f, FirmBooksClear A (firmOperatingCash r (z₂ f))
      (fun n => B₂.dividend n f) (finance₂ f))
    (hz : ∀ f, contingentValue (fun n k => π n * r n k) (z₁ f) ≤
      contingentValue (fun n k => π n * r n k) (z₂ f)) (h : H) (v : N → K → ℝ) :
    (∃ y stock, FirmConsumerPlan A B₁ r (relabelConsumption.symm (E.endowment h))
      v (E.share h) y stock) →
    ∃ y stock, FirmConsumerPlan A B₂ r (relabelConsumption.symm (E.endowment h))
      v (E.share h) y stock := by
  rw [firmConsumerPlan_production_iff hA hB₁ hd r _ _ _ z₁ finance₁ hf₁,
    firmConsumerPlan_production_iff hA hB₂ hd r _ _ _ z₂ finance₂ hf₂]
  rintro ⟨hv, hb⟩
  refine ⟨hv, hb.trans (add_le_add (le_refl _) ?_)⟩
  exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hz f) (E.share_nonneg h f)

end Kreps.TimeAndUncertainty
