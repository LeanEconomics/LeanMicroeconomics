/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.PriceProperties
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The zero-price limit in Proposition 14.14

Kreps I, p. 354 and Problem 14.11, p. 357. Without normalizing prices or restricting the
codomain to nonzero prices, the equilibrium correspondence need not have closed graph.
This one-consumer, one-good, no-firm economy has continuous strictly increasing utility.
For every positive endowment its equilibrium price is necessarily strictly positive, but the
prices `1/(n+1)` converge to zero. See `docs/corrections.md`.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- One consumer values the single good; there are no firms. -/
def oneGoodEconomy (e : ℝ) (he : 0 ≤ e) : Economy Unit Empty 1 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ x => x 0
  endowment := fun _ _ => e
  endowment_mem := fun _ _ => he
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- There are no production plans to specify in a pure-exchange economy. -/
def noFirms : Empty → Fin 1 → ℝ := fun f => nomatch f

/-- The good is strictly desirable on the nonnegative orthant. -/
theorem oneGood_desirable (e : ℝ) (he : 0 ≤ e) :
    StrictlyDesirableGood ((oneGoodEconomy e he).consumption ())
      ((oneGoodEconomy e he).utility ()) 0 := by
  intro y hy t ht
  have hsingle : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) = fun _ => 1 := by
    ext i
    fin_cases i
    simp
  rw [hsingle]
  constructor
  · intro i
    exact add_nonneg (hy i) (by simpa using ht.le)
  · change y 0 < y 0 + t * 1
    linarith

/-- All strictly positive prices support consumption of the entire endowment. -/
theorem oneGood_equilibrium (e : ℝ) (he : 0 ≤ e) (p : ℝ) (hp : 0 < p) :
    WalrasianEquilibrium (oneGoodEconomy e he) (fun _ => p) (fun _ _ => e) noFirms := by
  constructor
  · exact fun _ _ => he
  · intro h
    simp [wealth, oneGoodEconomy]
  · intro h y _ hb
    simp only [wealth, oneGoodEconomy, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      dotProduct, Fin.sum_univ_one] at hb
    exact (mul_le_mul_iff_right₀ hp).mp hb
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro i
    simp [oneGoodEconomy]

/-- The hypothesis on equilibrium prices in Proposition 14.14 holds for this entire family. -/
theorem oneGood_all_equilibrium_prices_positive (e : ℝ) (he : 0 ≤ e) {p x z}
    (hw : WalrasianEquilibrium (oneGoodEconomy e he) p x z) : 0 < p 0 :=
  proposition_14_5_part1 hw (oneGood_desirable e he)

/-- Zero prices cannot be equilibrium prices for this family. -/
theorem oneGood_zero_not_equilibrium (e : ℝ) (he : 0 ≤ e) (x : Unit → Fin 1 → ℝ) :
    ¬ WalrasianEquilibrium (oneGoodEconomy e he) 0 x noFirms := by
  intro hw
  exact lt_irrefl (0 : ℝ) (oneGood_all_equilibrium_prices_positive e he hw)

/-- The explicit equilibrium prices used in the counterexample. -/
noncomputable def vanishingPrices (n : ℕ) : Fin 1 → ℝ := fun _ => 1 / ((n : ℝ) + 1)

/-- Every price in the sequence is an equilibrium price at the same endowment and allocation. -/
theorem vanishingPrices_equilibrium (n : ℕ) :
    WalrasianEquilibrium (oneGoodEconomy 1 zero_le_one) (vanishingPrices n)
      (fun _ _ => 1) noFirms :=
  oneGood_equilibrium 1 zero_le_one (1 / ((n : ℝ) + 1)) (by positivity)

/-- The sequence converges to the zero vector in commodity-price space. -/
theorem vanishingPrices_tendsto_zero : Tendsto vanishingPrices atTop (𝓝 0) := by
  exact tendsto_pi_nhds.mpr fun _ => tendsto_one_div_add_atTop_nhds_zero_nat

/-- Proposition 14.14 fails in the unrestricted price codomain: even a fixed economy's
set of equilibrium prices and the fixed allocation is not closed. -/
theorem proposition_14_14_unnormalized_counterexample :
    ¬ IsClosed {p : Fin 1 → ℝ |
      WalrasianEquilibrium (oneGoodEconomy 1 zero_le_one) p (fun _ _ => 1) noFirms} := by
  intro hc
  have hz := hc.mem_of_tendsto vanishingPrices_tendsto_zero
    (Eventually.of_forall vanishingPrices_equilibrium)
  exact oneGood_zero_not_equilibrium 1 zero_le_one _ hz

end Kreps.GeneralEquilibrium
