/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.BoundedBudgetContinuity
import GeneralEquilibrium.GeneralizedGames
import GeneralEquilibrium.PriceProperties

/-!
# The bounded economy's generalized game

Kreps I, Proposition 14.9, pp. 342–344. The players are an auctioneer, the households and
the firms. Household budgets use maximized profits, as in the source, rather than profits
at the current actions of the firm players. Compactness supplies finite attained profit
maxima, and their continuity follows from the maximum theorem.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- The economic primitive hypotheses of Proposition 14.9. -/
structure BoundedEconomyHyp (E : Economy H F k) : Prop where
  /-- Compact consumption spaces. -/
  consumption_compact : ∀ h, IsCompact (E.consumption h)
  /-- Convex consumption spaces. -/
  consumption_convex : ∀ h, Convex ℝ (E.consumption h)
  /-- Endowments are interior to consumption spaces. -/
  endowment_interior : ∀ h, E.endowment h ∈ interior (E.consumption h)
  /-- Utilities are continuous on their consumption spaces. -/
  utility_continuous : ∀ h, ContinuousOn (E.utility h) (E.consumption h)
  /-- Preferences are convex, represented by quasi-concave utility. -/
  utility_quasiconcave : ∀ h, QuasiconcaveOn ℝ (E.consumption h) (E.utility h)
  /-- Compact technologies. -/
  production_compact : ∀ f, IsCompact (E.production f)
  /-- Convex technologies. -/
  production_convex : ∀ f, Convex ℝ (E.production f)
  /-- Doing nothing is feasible for every firm. -/
  production_zero : ∀ f, (0 : Fin k → ℝ) ∈ E.production f

/-- The maximal profit used in the consumer players' budget constraints. -/
noncomputable def boundedProfit (E : Economy H F k) (f : F) (p : Fin k → ℝ) : ℝ :=
  sSup ((fun y => p ⬝ᵥ y) '' E.production f)

/-- Compact nonempty technologies make the profit supremum finite and attained. -/
theorem boundedProfit_attained {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (f : F) (p : Fin k → ℝ) : ∃ y ∈ E.production f,
    boundedProfit E f p = p ⬝ᵥ y ∧ ∀ z ∈ E.production f, p ⬝ᵥ z ≤ p ⬝ᵥ y :=
  (hE.production_compact f).exists_sSup_image_eq_and_ge (E.production_nonempty f)
    (by fun_prop)

/-- A maximizing plan realizes the profit function. -/
theorem boundedProfit_eq_of_max {E : Economy H F k} (hE : BoundedEconomyHyp E)
    {f : F} {p z : Fin k → ℝ} (hz : z ∈ E.production f)
    (hm : ∀ y ∈ E.production f, p ⬝ᵥ y ≤ p ⬝ᵥ z) : boundedProfit E f p = p ⬝ᵥ z := by
  obtain ⟨y, hy, hv, hbest⟩ := boundedProfit_attained hE f p
  rw [hv]
  exact le_antisymm (hm y hy) (hbest z hz)

/-- The zero production plan guarantees nonnegative maximized profits at every price. -/
theorem boundedProfit_nonnegative {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (f : F) (p : Fin k → ℝ) : 0 ≤ boundedProfit E f p := by
  obtain ⟨y, _, hv, hm⟩ := boundedProfit_attained hE f p
  rw [hv]
  simpa only [dotProduct_zero] using hm 0 (hE.production_zero f)

/-- Maximized profit is continuous for a compact fixed technology. -/
theorem boundedProfit_continuous {E : Economy H F k} (hE : BoundedEconomyHyp E) (f : F) :
    Continuous (boundedProfit E f) :=
  (hE.production_compact f).continuous_sSup (by fun_prop)

/-- Endogenous wealth based on maximized profits, as specified on p. 342. -/
noncomputable def boundedWealth (E : Economy H F k) (h : H) (p : Fin k → ℝ) : ℝ :=
  p ⬝ᵥ E.endowment h + ∑ f, E.share h f * boundedProfit E f p

/-- This maximized-profit wealth is continuous in prices. -/
theorem boundedWealth_continuous {E : Economy H F k} (hE : BoundedEconomyHyp E) (h : H) :
    Continuous (boundedWealth E h) := by
  apply Continuous.add (by fun_prop)
  exact continuous_finsetSum _ fun f _ => continuous_const.mul (boundedProfit_continuous hE f)

/-- Nonnegative profit distributions make the endowment affordable. -/
theorem endowment_value_le_boundedWealth {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (h : H) (p : Fin k → ℝ) : p ⬝ᵥ E.endowment h ≤ boundedWealth E h p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (E.share_nonneg h f) (boundedProfit_nonnegative hE f p))

/-- Every consumer player has a strictly affordable bundle at every normalized price. -/
theorem boundedWealth_strictly_affordable {E : Economy H F k} (hE : BoundedEconomyHyp E)
    (h : H) {p : Fin k → ℝ} (hp : p ∈ priceSimplex k) :
    ∃ x ∈ E.consumption h, p ⬝ᵥ x < boundedWealth E h p :=
  interior_endowment_strictly_affordable (hE.endowment_interior h) hp
    (endowment_value_le_boundedWealth hE h p)

/-- The auctioneer, household and firm players in the game of Proposition 14.9. -/
abbrev EconomyPlayer (H F : Type*) := Option (H ⊕ F)

/-- The strategy sets: price simplex, consumption spaces and technologies. -/
def boundedActions (E : Economy H F k) : EconomyPlayer H F → Set (Fin k → ℝ)
  | none => priceSimplex k
  | some (Sum.inl h) => E.consumption h
  | some (Sum.inr f) => E.production f

/-- The household allocation extracted from a strategy profile. -/
def gameConsumption (a : EconomyPlayer H F → Fin k → ℝ) (h : H) : Fin k → ℝ :=
  a (some (Sum.inl h))

/-- The production plans extracted from a strategy profile. -/
def gameProduction (a : EconomyPlayer H F → Fin k → ℝ) (f : F) : Fin k → ℝ :=
  a (some (Sum.inr f))

/-- Constraints use maximized profits, while firms and the auctioneer are unconstrained
beyond their respective full strategy sets. -/
def boundedConstraints (E : Economy H F k) : EconomyPlayer H F →
    (EconomyPlayer H F → Fin k → ℝ) → Set (Fin k → ℝ)
  | none, _ => priceSimplex k
  | some (Sum.inl h), a => linearBudget (E.consumption h) (boundedWealth E h) (a none)
  | some (Sum.inr f), _ => E.production f

/-- The utilities of the auctioneer, households and firms, p. 342. -/
noncomputable def boundedPayoff (E : Economy H F k) : EconomyPlayer H F →
    (EconomyPlayer H F → Fin k → ℝ) → (Fin k → ℝ) → ℝ
  | none, a, p => p ⬝ᵥ (-excessSupply E (gameConsumption a) (gameProduction a))
  | some (Sum.inl h), _, x => E.utility h x
  | some (Sum.inr _), a, z => a none ⬝ᵥ z

/-- A linear dot-product objective is quasi-concave on every convex feasible domain. -/
theorem dotProduct_quasiconcave {X : Set (Fin k → ℝ)} (hX : Convex ℝ X)
    (p : Fin k → ℝ) : QuasiconcaveOn ℝ X (fun x => p ⬝ᵥ x) := by
  apply quasiconcaveOn_iff_min_le.mpr
  refine ⟨hX, fun x _ y _ a b ha hb hab => ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  change min (p ⬝ᵥ x) (p ⬝ᵥ y) ≤ a * (p ⬝ᵥ x) + b * (p ⬝ᵥ y)
  calc min (p ⬝ᵥ x) (p ⬝ᵥ y) =
      a * min (p ⬝ᵥ x) (p ⬝ᵥ y) + b * min (p ⬝ᵥ x) (p ⬝ᵥ y) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

end Kreps.GeneralEquilibrium
