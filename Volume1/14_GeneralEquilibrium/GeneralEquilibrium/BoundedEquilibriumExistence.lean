/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.BoundedEconomy

/-!
# Walrasian equilibrium from bounded economic primitives

Kreps I, Proposition 14.9, pp. 342–344. All generalized-game hypotheses are derived from
the compact convex economic primitives and interior endowments. The auctioneer's optimality
and the aggregate budget inequality then establish commodity-by-commodity market clearing.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The auctioneer/household/firm game satisfies Proposition 14.8 under the primitive
hypotheses of the bounded economy theorem. -/
theorem boundedGame_nash_exists {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (hk : 0 < k) :
    ∃ a, GeneralizedNash (boundedActions E) (boundedConstraints E) (boundedPayoff E) a := by
  have hAc : ∀ i, IsCompact (boundedActions E i) := by
    rintro (_ | (h | f))
    · exact priceSimplex_isCompact k
    · exact hE.consumption_compact h
    · exact hE.production_compact f
  have hSc : IsCompact (strategySet (boundedActions E)) := isCompact_univ_pi hAc
  refine proposition_14_8 (boundedActions E) (boundedConstraints E) (boundedPayoff E)
    ?_ hAc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | (h | f))
    · exact priceSimplex_nonempty hk
    · exact ⟨E.endowment h, E.endowment_mem h⟩
    · exact E.production_nonempty f
  · rintro (_ | (h | f))
    · exact priceSimplex_convex k
    · exact hE.consumption_convex h
    · exact hE.production_convex f
  · rintro (_ | (h | f)) a _ y hy
    · exact hy
    · exact hy.1
    · exact hy
  · rintro (_ | (h | f)) a ha
    · exact priceSimplex_nonempty hk
    · obtain ⟨x, hx, hc⟩ := boundedWealth_strictly_affordable hE h (ha none (Set.mem_univ _))
      exact ⟨x, hx, hc.le⟩
    · exact E.production_nonempty f
  · rintro (_ | (h | f)) a _
    · exact priceSimplex_convex k
    · exact linearBudget_convex (hE.consumption_convex h) _ _
    · exact hE.production_convex f
  · rintro (_ | (h | f))
    · exact hSc.isClosed.prod (priceSimplex_isClosed k)
    · have hbudget := linearBudget_closedGraph (hE.consumption_compact h).isClosed
        (priceSimplex_isClosed k) (boundedWealth_continuous hE h)
      refine IsSeqClosed.isClosed fun s a hs ha => ?_
      have hstate := hSc.isClosed.mem_of_tendsto ((continuous_fst.tendsto a).comp ha)
        (Eventually.of_forall fun n => (hs n).1)
      have hp : Continuous (fun v : ((EconomyPlayer H F → Fin k → ℝ) × (Fin k → ℝ)) =>
          (v.1 none, v.2)) := by fun_prop
      have hb := hbudget.mem_of_tendsto ((hp.tendsto a).comp ha)
        (Eventually.of_forall fun n =>
          ⟨(hs n).1 none (Set.mem_univ _), (hs n).2⟩)
      exact ⟨hstate, hb.2⟩
    · exact hSc.isClosed.prod (hE.production_compact f).isClosed
  · rintro (_ | (h | f)) a a₀ ha ha₀ hlim b hb
    · exact ⟨fun _ => b, Eventually.of_forall fun _ => hb, tendsto_const_nhds⟩
    · apply linearBudget_companion (hE.consumption_convex h)
        (boundedWealth_continuous hE h).continuousOn
        (fun n => ha n none (Set.mem_univ _)) (ha₀ none (Set.mem_univ _))
        (((continuous_apply none).tendsto a₀).comp hlim) hb
      exact boundedWealth_strictly_affordable hE h (ha₀ none (Set.mem_univ _))
    · exact ⟨fun _ => b, Eventually.of_forall fun _ => hb, tendsto_const_nhds⟩
  · rintro (_ | (h | f))
    · change ContinuousOn
        (fun v : (EconomyPlayer H F → Fin k → ℝ) × (Fin k → ℝ) =>
          v.2 ⬝ᵥ (-excessSupply E (gameConsumption v.1) (gameProduction v.1))) _
      have hc : Continuous (fun v : (EconomyPlayer H F → Fin k → ℝ) × (Fin k → ℝ) =>
          v.2 ⬝ᵥ (-excessSupply E (gameConsumption v.1) (gameProduction v.1))) := by
        unfold excessSupply gameConsumption gameProduction
        fun_prop
      exact hc.continuousOn
    · exact (hE.utility_continuous h).comp continuousOn_snd (fun _ hx => hx.2)
    · dsimp only [boundedPayoff]
      fun_prop
  · rintro (_ | (h | f)) a _
    · let v := -excessSupply E (gameConsumption a) (gameProduction a)
      change QuasiconcaveOn ℝ (priceSimplex k) (fun p => p ⬝ᵥ v)
      have heq : (fun p => p ⬝ᵥ v) = (fun p => v ⬝ᵥ p) :=
        funext fun p => dotProduct_comm p v
      rw [heq]
      exact dotProduct_quasiconcave (priceSimplex_convex k) v
    · exact hE.utility_quasiconcave h
    · exact dotProduct_quasiconcave (hE.production_convex f) (a none)

/-- At a Nash profile every firm's action realizes its maximized profit, so the two
wealth formulas agree. -/
theorem boundedGame_wealth_eq {E : Economy H F k} (hE : BoundedEconomyHyp E)
    {a : EconomyPlayer H F → Fin k → ℝ}
    (ha : GeneralizedNash (boundedActions E) (boundedConstraints E) (boundedPayoff E) a)
    (h : H) : boundedWealth E h (a none) = wealth E (a none) (gameProduction a) h := by
  unfold boundedWealth wealth
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  have hf := ha.2 (some (Sum.inr f))
  rw [boundedProfit_eq_of_max hE hf.1 hf.2]
  rfl

/-- Nash equilibria of the bounded game are Walrasian equilibria: maximizers solve the
individual problems, and the auctioneer's simplex deviations enforce market clearing. -/
theorem boundedGame_isWalrasian {E : Economy H F k} (hE : BoundedEconomyHyp E)
    {a : EconomyPlayer H F → Fin k → ℝ}
    (ha : GeneralizedNash (boundedActions E) (boundedConstraints E) (boundedPayoff E) a) :
    WalrasianEquilibrium E (a none) (gameConsumption a) (gameProduction a) := by
  have hbudget : ∀ h, a none ⬝ᵥ gameConsumption a h ≤
      wealth E (a none) (gameProduction a) h := by
    intro h
    have hb := (ha.2 (some (Sum.inl h))).1.2
    rw [← boundedGame_wealth_eq hE ha h]
    exact hb
  constructor
  · intro h
    exact (ha.2 (some (Sum.inl h))).1.1
  · exact hbudget
  · intro h y hy hb
    apply (ha.2 (some (Sum.inl h))).2 y
    refine ⟨hy, ?_⟩
    rw [boundedGame_wealth_eq hE ha h]
    exact hb
  · intro f
    exact (ha.2 (some (Sum.inr f))).1
  · intro f y hy
    exact (ha.2 (some (Sum.inr f))).2 y hy
  · intro i
    have hsum := Finset.sum_le_sum (fun h (_ : h ∈ Finset.univ) => hbudget h)
    rw [aggregate_wealth] at hsum
    have hvalue : a none ⬝ᵥ (-excessSupply E (gameConsumption a) (gameProduction a)) ≤ 0 := by
      rw [dotProduct_neg, value_excessSupply]
      linarith
    have hmax : a none ∈ auctioneerPrices
        (-excessSupply E (gameConsumption a) (gameProduction a)) := ha.2 none
    have hi := (coordinate_le_auctioneer_value hmax i).trans hvalue
    change -(excessSupply E (gameConsumption a) (gameProduction a) i) ≤ 0 at hi
    exact sub_nonneg.mp (neg_nonpos.mp hi)

/-- Proposition 14.9: the bounded economy has a Walrasian equilibrium, derived entirely
from compactness, convexity, continuous convex preferences and interior endowments. -/
theorem proposition_14_9 {E : Economy H F k} (hE : BoundedEconomyHyp E) (hk : 0 < k) :
    ∃ p ∈ priceSimplex k, ∃ x z, WalrasianEquilibrium E p x z := by
  obtain ⟨a, ha⟩ := boundedGame_nash_exists hE hk
  exact ⟨a none, ha.1 none (Set.mem_univ _), gameConsumption a, gameProduction a,
    boundedGame_isWalrasian hE ha⟩

end Kreps.GeneralEquilibrium
