/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.EquilibriumSets

/-!
# The literal Leontief economy

Kreps I, p. 352. Alice and Bob have the common utility `min(x₁,x₂)` and complementary unit
endowments `(1,0)` and `(0,1)`. Every price in the closed normalized simplex is an equilibrium
price, including its endpoints. This is the book's entire example, not a selected price.
-/

namespace Kreps.GeneralEquilibrium

/-- Alice and Bob each own one unit of a different good and both have Leontief utility. -/
def leontiefEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => Set.Ici 0
  utility := fun _ y => min (y 0) (y 1)
  endowment := fun h => Pi.single h 1
  endowment_mem := by
    intro h i
    by_cases hi : i = h <;> simp [hi]
  production := fun f => nomatch f
  production_nonempty := fun f => nomatch f
  share := fun _ f => nomatch f
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Leontief utility is continuous, as asserted in the example's economic primitives. -/
theorem leontief_utility_continuous (h : Fin 2) : Continuous (leontiefEconomy.utility h) :=
  (continuous_apply 0).min (continuous_apply 1)

/-- The diagonal bundle spends exactly the household's wealth at normalized prices. -/
theorem leontief_budget {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex 2) (h : Fin 2) :
    p ⬝ᵥ (fun _ => p h) = p h := by
  change (∑ i, p i * p h) = p h
  rw [← Finset.sum_mul, hp.2, one_mul]

/-- The Leontief utility of any affordable bundle is at most the value of the endowment. -/
theorem leontief_optimal {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex 2)
    (h : Fin 2) {y : Fin 2 → ℝ} (hb : p ⬝ᵥ y ≤ p h) : min (y 0) (y 1) ≤ p h := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  calc min (y 0) (y 1) = p 0 * min (y 0) (y 1) + p 1 * min (y 0) (y 1) := by
        rw [← add_mul, hsum, one_mul]
    _ ≤ p 0 * y 0 + p 1 * y 1 := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hp.1 0))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (hp.1 1))
    _ ≤ p h := by simpa [dotProduct, Fin.sum_univ_two] using hb

/-- The example on p. 352: every nonnegative normalized price supports the allocation
`xᴬ=(p₁,p₁)`, `xᴮ=(p₂,p₂)`. Zero prices at either endpoint are included. -/
theorem leontief_every_simplex_price {p : Fin 2 → ℝ} (hp : p ∈ priceSimplex 2) :
    WalrasianEquilibrium leontiefEconomy p (fun h _ => p h) (fun f => nomatch f) := by
  constructor
  · intro h i
    exact hp.1 h
  · intro h
    simp only [wealth, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      leontiefEconomy, dotProduct_single, mul_one, leontief_budget hp]
    exact le_rfl
  · intro h y _ hb
    simp only [wealth, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      leontiefEconomy, dotProduct_single, mul_one] at hb
    simpa only [leontiefEconomy, min_self] using leontief_optimal hp h hb
  · intro f; exact nomatch f
  · intro f; exact nomatch f
  · intro i
    change (∑ h, p h) ≤ (∑ h : Fin 2, (Pi.single h (1 : ℝ) : Fin 2 → ℝ) i) + ∑ f : Empty, _
    rw [hp.2]
    fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- The simplex of equilibrium prices contains distinct boundary prices. -/
theorem leontief_multiple_equilibrium_prices :
    (Pi.single (0 : Fin 2) (1 : ℝ)) ∈ priceSimplex 2 ∧
      (Pi.single (1 : Fin 2) (1 : ℝ)) ∈ priceSimplex 2 ∧
      (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ Pi.single 1 1 := by
  refine ⟨priceSimplex_vertex 0, priceSimplex_vertex 1, ?_⟩
  intro heq
  have := congrFun heq 0
  norm_num at this

end Kreps.GeneralEquilibrium
