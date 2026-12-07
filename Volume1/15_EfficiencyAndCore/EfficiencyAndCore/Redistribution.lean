/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.WelfareSupport

/-!
# Actual endowment and ownership redistribution

Kreps I, Proposition 15.6, pp. 364–366. Consumers receive proportional shares of the
aggregate commodity endowment and of every firm. If total supporting value is zero,
uniform weights work; otherwise the weights are each consumer's share of total expenditure.
The resulting economy is constructed explicitly, rather than assuming feasible transfers.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Nonnegative individual expenditures can be expressed as shares of their sum, including
the zero-total-value boundary; the latter uses equal shares. -/
theorem exists_balancing_weights [Nonempty H] (c : H → ℝ) (hc : ∀ h, 0 ≤ c h) :
    ∃ β : H → ℝ, (∀ h, 0 ≤ β h) ∧ (∑ h, β h) = 1 ∧
      ∀ h, β h * (∑ j, c j) = c h := by
  classical
  by_cases hzero : (∑ h, c h) = 0
  · have hn : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
    refine ⟨fun _ => (Fintype.card H : ℝ)⁻¹, fun _ => inv_nonneg.mpr hn.le, ?_, ?_⟩
    · simp
    · intro h
      have hle : c h ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ h)
      rw [hzero] at hle ⊢
      simp [le_antisymm hle (hc h)]
  · have hpos : 0 < ∑ h, c h :=
      lt_of_le_of_ne (Finset.sum_nonneg fun h _ => hc h) (Ne.symm hzero)
    refine ⟨fun h => c h / (∑ j, c j), fun h => div_nonneg (hc h) hpos.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hzero]
    · intro h
      exact div_mul_cancel₀ _ hzero

variable (E : Economy H F k) (hX : ∀ h, E.consumption h = nonnegOrthant k)
  (β : H → ℝ) (hβ : ∀ h, 0 ≤ β h) (hβsum : ∑ h, β h = 1)

/-- Proportional redistribution: unchanged utility, consumption sets and technologies,
with each consumer owning the same fraction of the social endowment and every firm. -/
noncomputable def proportionalEconomy : Economy H F k where
  consumption := E.consumption
  utility := E.utility
  endowment := fun h => β h • ∑ j, E.endowment j
  endowment_mem := by
    intro h
    rw [hX h]
    intro i
    change 0 ≤ β h * (∑ j, E.endowment j) i
    simp only [Finset.sum_apply]
    exact mul_nonneg (hβ h) (Finset.sum_nonneg fun j _ => (hX j ▸ E.endowment_mem j) i)
  production := E.production
  production_nonempty := E.production_nonempty
  share := fun h _ => β h
  share_nonneg := fun h _ => hβ h
  share_sum := fun _ => hβsum

/-- Proportional redistribution preserves every commodity of the social endowment. -/
theorem proportionalEconomy_total_endowment :
    (∑ h, (proportionalEconomy E hX β hβ hβsum).endowment h) = ∑ h, E.endowment h := by
  change (∑ h, β h • ∑ j, E.endowment j) = ∑ h, E.endowment h
  rw [← Finset.sum_smul, hβsum, one_smul]

/-- Endogenous wealth in the redistributed economy is the prescribed fraction of total value. -/
theorem proportionalEconomy_wealth (p : Fin k → ℝ) (z : F → Fin k → ℝ) (h : H) :
    wealth (proportionalEconomy E hX β hβ hβsum) p z h =
      β h * ((∑ j, p ⬝ᵥ E.endowment j) + ∑ f, p ⬝ᵥ z f) := by
  simp only [wealth, proportionalEconomy, dotProduct_smul, smul_eq_mul, dotProduct_sum,
    ← Finset.mul_sum, mul_add]

variable {E hX β hβ hβsum}

/-- **Proposition 15.6:** a Pareto optimum with convex technologies and convex locally
insatiable preferences is a Walrasian quasi-equilibrium after actual redistribution of
endowments and shares. The commodity total, preferences and production sets are unchanged. -/
theorem proposition_15_6 [Nonempty H] {E : Economy H F k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, PrefConvex (E.consumption h) (utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hx : ParetoEfficient E x) :
    ∃ E' : Economy H F k, E'.consumption = E.consumption ∧ E'.utility = E.utility ∧
      E'.production = E.production ∧ (∑ h, E'.endowment h) = (∑ h, E.endowment h) ∧
      ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), 0 ≤ p ∧ QuasiEquilibrium E' p x z := by
  obtain ⟨p, z, hp, hp0, hz, hclear, hfirm, hsupport, htotal⟩ :=
    efficient_supporting_prices hY hc hu hx
  have hcost : ∀ h, 0 ≤ p ⬝ᵥ x h := fun h =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) ((hX h ▸ hx.1.1 h) i)
  obtain ⟨β, hβ, hβsum, hβvalue⟩ := exists_balancing_weights (fun h => p ⬝ᵥ x h) hcost
  let E' := proportionalEconomy E hX β hβ hβsum
  have hsocial : (∑ h, E'.endowment h) = ∑ h, E.endowment h :=
    proportionalEconomy_total_endowment E hX β hβ hβsum
  have hwealth : ∀ h, wealth E' p z h = p ⬝ᵥ x h := by
    intro h
    rw [proportionalEconomy_wealth, ← htotal]
    exact hβvalue h
  refine ⟨E', rfl, rfl, rfl, hsocial, p, z, hp0, hp, hx.1.1, hz, hfirm, ?_, ?_, ?_⟩
  · intro h
    rw [hwealth]
  · intro h y hy hi
    rw [hwealth]
    exact hsupport h y hy hi
  · intro i
    have hcoord := congrFun hsocial i
    simp only [Finset.sum_apply] at hcoord
    rw [hcoord]
    exact hclear i

end Kreps.EfficiencyAndCore
