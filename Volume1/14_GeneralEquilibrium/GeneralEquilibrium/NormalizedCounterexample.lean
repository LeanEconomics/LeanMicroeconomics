/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.CorrespondenceCounterexample
import GeneralEquilibrium.ExcessDemandExistence

/-!
# Normalization alone does not repair Proposition 14.14

Kreps I, p. 354 and Problem 14.11. Endowments in the source are nonnegative, so
wealth can vanish at a nonzero normalized price. One consumer values only the second
of two goods and owns `(0,1)`. Positive normalized second prices support her endowment;
their limit `(1,0)` makes her desirable good free and destroys optimality.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A two-good pure-exchange family with continuous utility equal to the second coordinate. -/
def secondGoodEconomy (e : Fin 2 → ℝ) (he : 0 ≤ e) : Economy Unit Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ x => x 1
  endowment := fun _ => e
  endowment_mem := fun _ => he
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The source's utility continuity assumption holds on the entire commodity space. -/
theorem secondGood_utility_continuous (e : Fin 2 → ℝ) (he : 0 ≤ e) :
    Continuous ((secondGoodEconomy e he).utility ()) := continuous_apply 1

/-- Increasing the second good strictly improves utility throughout the orthant. -/
theorem secondGood_desirable (e : Fin 2 → ℝ) (he : 0 ≤ e) :
    StrictlyDesirableGood ((secondGoodEconomy e he).consumption ())
      ((secondGoodEconomy e he).utility ()) 1 := by
  intro y hy t ht
  constructor
  · intro j
    change 0 ≤ y j + t * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) j
    exact add_nonneg (hy j) (mul_nonneg ht.le (by by_cases hj : j = 1 <;> simp [hj]))
  · change y 1 < y 1 + t * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1
    simpa using ht

/-- Every equilibrium in the family has nonnegative prices and a strictly positive
second price, so the source hypothesis holds for all endowments, including zero ones. -/
theorem secondGood_equilibrium_price_conditions (e : Fin 2 → ℝ) (he : 0 ≤ e) {p x z}
    (hW : WalrasianEquilibrium (secondGoodEconomy e he) p x z) :
    (∀ i, 0 ≤ p i) ∧ 0 < p 1 := by
  have hd := secondGood_desirable e he
  have hu : GloballyInsatiableOn ((secondGoodEconomy e he).consumption ())
      ((secondGoodEconomy e he).utility ()) := by
    intro y hy
    exact ⟨y + (1 : ℝ) • Pi.single 1 1, (hd y hy 1 zero_lt_one).1,
      (hd y hy 1 zero_lt_one).2⟩
  exact ⟨fun i => proposition_14_4d_consumer hW rfl hu
    (fun _ _ _ _ hle => hle 1) i, proposition_14_5_part1 hW hd⟩

/-- The literal fixed endowment used in the normalized counterexample. -/
def freeGoodEndowment : Fin 2 → ℝ := ![0, 1]

/-- This endowment is admissible in the source's nonnegative orthant. -/
theorem freeGoodEndowment_nonneg : 0 ≤ freeGoodEndowment := by
  intro i
  fin_cases i <;> norm_num [freeGoodEndowment]

/-- At any nonnegative first price and positive second price, keeping this endowment is optimal. -/
theorem secondGood_equilibrium {p : Fin 2 → ℝ} (hp₀ : 0 ≤ p 0) (hp₁ : 0 < p 1) :
    WalrasianEquilibrium (secondGoodEconomy freeGoodEndowment freeGoodEndowment_nonneg)
      p (fun _ => freeGoodEndowment) (fun f => nomatch f) := by
  constructor
  · exact fun _ => freeGoodEndowment_nonneg
  · intro h
    simp [wealth, secondGoodEconomy]
  · intro h y hy hb
    have hfirst : 0 ≤ p 0 * y 0 := mul_nonneg hp₀ (hy 0)
    simp only [wealth, secondGoodEconomy, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, dotProduct, Fin.sum_univ_two, freeGoodEndowment,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      mul_one, zero_add] at hb ⊢
    nlinarith
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro i
    simp [secondGoodEconomy]

/-- A normalized equilibrium price sequence with a nonzero boundary limit. -/
noncomputable def boundaryEquilibriumPrices (n : ℕ) : Fin 2 → ℝ :=
  ![1 - 1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1)]

/-- Every price of the sequence lies in the closed normalized simplex. -/
theorem boundaryEquilibriumPrices_mem (n : ℕ) :
    boundaryEquilibriumPrices n ∈ priceSimplex 2 := by
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  constructor
  · intro i
    fin_cases i
    · change 0 ≤ 1 - 1 / ((n : ℝ) + 1)
      linarith
    · change 0 ≤ 1 / ((n : ℝ) + 1)
      positivity
  · simp [boundaryEquilibriumPrices, Fin.sum_univ_two]

/-- The normalized price sequence supports the same allocation in the same economy. -/
theorem boundaryEquilibriumPrices_equilibrium (n : ℕ) :
    WalrasianEquilibrium (secondGoodEconomy freeGoodEndowment freeGoodEndowment_nonneg)
      (boundaryEquilibriumPrices n) (fun _ => freeGoodEndowment) (fun f => nomatch f) :=
  secondGood_equilibrium ((boundaryEquilibriumPrices_mem n).1 0) (by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity)

/-- The limit price is the nonzero normalized vector `(1,0)`. -/
theorem boundaryEquilibriumPrices_limit :
    Tendsto boundaryEquilibriumPrices atTop (𝓝 (![1, 0] : Fin 2 → ℝ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ))
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Even the normalized equilibrium-price set at fixed endowment and allocation is not closed. -/
theorem proposition_14_14_normalized_counterexample :
    ¬ IsClosed {p : Fin 2 → ℝ | p ∈ priceSimplex 2 ∧
      WalrasianEquilibrium (secondGoodEconomy freeGoodEndowment freeGoodEndowment_nonneg)
        p (fun _ => freeGoodEndowment) (fun f => nomatch f)} := by
  intro hc
  have hw := (hc.mem_of_tendsto boundaryEquilibriumPrices_limit
    (Eventually.of_forall fun n => ⟨boundaryEquilibriumPrices_mem n,
      boundaryEquilibriumPrices_equilibrium n⟩)).2
  have hpos := (secondGood_equilibrium_price_conditions _ _ hw).2
  norm_num at hpos

end Kreps.GeneralEquilibrium
