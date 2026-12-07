/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ProductionExcessDemand
import GeneralEquilibrium.BoundedEconomy

/-!
# A positive-profit witness for production aggregation

An explicit one-good household/firm economy satisfies every hypothesis of
the pp. 346–347 construction. At unit price, the firm earns one, household wealth
is two, and consuming two while producing one is a Walrasian equilibrium.
This verifies the distributed-profit term rather than only pure exchange.
-/

namespace Kreps.GeneralEquilibrium
open Consumer Filter Topology

/-- A one-good economy with one household, one firm, unit endowment and production between zero
and one. -/
def profitAggregationExample : Economy Unit Unit 1 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ x => x 0
  endowment := fun _ => 1
  endowment_mem := fun _ => by intro j; norm_num
  production := fun _ => Set.Icc 0 1
  production_nonempty := fun _ => ⟨0, le_rfl, by intro j; norm_num⟩
  share := fun _ _ => 1
  share_nonneg := fun _ _ => zero_le_one
  share_sum := fun _ => by simp

/-- The positive-profit example satisfies every primitive aggregation hypothesis. -/
theorem profitAggregationExample_hyp : ProductionAggregationHyp profitAggregationExample := by
  constructor
  · intro h; rfl
  · intro h; exact (continuous_apply 0).continuousOn
  · intro h
    change QuasiconcaveOn ℝ (Set.Ici (0 : Fin 1 → ℝ)) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      dotProduct_quasiconcave (convex_Ici (0 : Fin 1 → ℝ)) (fun _ => 1)
  · intro h x hx ε hε
    refine ⟨x + (fun _ => ε / 2), ?_, ?_, ?_⟩
    · intro j
      exact add_nonneg (hx j) (half_pos hε).le
    · rw [dist_eq_norm, add_sub_cancel_left, pi_norm_const, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
    · change x 0 < x 0 + ε / 2
      linarith
  · intro f; exact isClosed_Icc
  · intro f; exact convex_Icc 0 1
  · intro f; exact ⟨le_rfl, by intro j; norm_num⟩
  · intro f
    apply Production.recession_of_finitePositiveProfit
    intro p hp
    refine ⟨p 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [dotProduct, Fin.sum_univ_one]
    exact (mul_le_mul_of_nonneg_left (hz.2 0) (hp 0).le).trans_eq (mul_one _)

/-- The firm optimally produces one unit at unit price. -/
theorem profitAggregationExample_supply :
    (1 : Fin 1 → ℝ) ∈ Production.supply (profitAggregationExample.production ()) 1 := by
  refine ⟨⟨by intro j; norm_num, le_rfl⟩, ?_⟩
  intro y hy
  simpa only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul] using hy.2 0

/-- Profit is one and household wealth is two, explicitly including ownership income. -/
theorem profitAggregationExample_profit_wealth :
    Production.profit (profitAggregationExample.production ()) 1 = 1 ∧
      profitWealth profitAggregationExample 1 () = 2 := by
  have hp := Production.profit_eq_of_supply profitAggregationExample_supply
  have hv : Production.profit (profitAggregationExample.production ()) 1 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul] using hp
  refine ⟨hv, ?_⟩
  simp only [profitWealth, profitAggregationExample, Finset.univ_unique,
    Finset.sum_singleton, dotProduct, Pi.one_apply, one_mul] at hv ⊢
  linarith

/-- Consuming two units and producing one is an equilibrium of the original economy definition. -/
theorem profitAggregationExample_equilibrium :
    WalrasianEquilibrium profitAggregationExample 1 (fun _ => 2) (fun _ => 1) := by
  have hw : wealth profitAggregationExample 1 (fun _ => 1) () = 2 := by
    rw [← profitWealth_eq_wealth _ (fun _ => profitAggregationExample_supply)]
    exact profitAggregationExample_profit_wealth.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h j; norm_num
  · intro h
    cases h
    rw [hw]
    norm_num [dotProduct, Fin.sum_univ_one]
  · intro h y _ hb
    cases h
    rw [hw] at hb
    change y 0 ≤ 2
    simpa only [dotProduct, Fin.sum_univ_one, Pi.one_apply, one_mul] using hb
  · intro f; exact profitAggregationExample_supply.1
  · intro f; exact profitAggregationExample_supply.2
  · intro j
    norm_num [profitAggregationExample]

end Kreps.GeneralEquilibrium
