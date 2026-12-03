/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.GeneralEquilibrium.PriceProperties
import TimeAndUncertainty.ProductionWelfare
import TimeAndUncertainty.ExchangeWelfare

/-!
# Contingency-stamped production economies

Kreps I, §16.2, Proposition 16.2 and Problem 16.1(a), pp. 389–391 and 432.
An explicit coordinate bijection relabels contingency × commodity as the finite
commodity space of Chapters 14–15. The production economy, ownership, endogenous
wealth, profit maximization and feasibility notions are the attributed copies of
those chapters. The four conclusions of Proposition 16.2 follow from primitive
Assumption 16.1, starting with unrestricted prices.
-/

namespace Kreps.TimeAndUncertainty

open _root_.Kreps.TimeAndUncertainty.GeneralEquilibrium
open scoped BigOperators

variable {N K : Type*} [Fintype N] [Fintype K]

/-- Enumerate every contingency-stamped commodity exactly once. -/
noncomputable def stampedCommodity (N K : Type*) [Fintype N] [Fintype K] :
    (N × K) ≃ Fin (Fintype.card (N × K)) := Fintype.equivFin (N × K)

/-- The designated wheat commodity in each contingency has its own coordinate. -/
noncomputable def stampedWheat (w : K) (n : N) : Fin (Fintype.card (N × K)) :=
  stampedCommodity N K (n, w)

/-- Distinct contingencies have distinct wheat coordinates. -/
theorem stampedWheat_injective (w : K) : Function.Injective (stampedWheat (N := N) w) := by
  intro n m h
  exact congrArg Prod.fst ((stampedCommodity N K).injective h)

/-- The stamped commodity space has exactly the source's product dimension. -/
theorem stamped_commodity_dimension : Fintype.card (N × K) = Fintype.card N * Fintype.card K :=
  Fintype.card_prod N K

/-- The curried contingency bundles and the Chapter 14 commodity vectors are equivalent. -/
noncomputable def relabelConsumption : (N → K → ℝ) ≃ (Fin (Fintype.card (N × K)) → ℝ) where
  toFun x i := x ((stampedCommodity N K).symm i).1 ((stampedCommodity N K).symm i).2
  invFun x n k := x (stampedCommodity N K (n, k))
  left_inv x := by funext n k; simp
  right_inv x := by funext i; simp

/-- Relabeling preserves the full nonnegative consumption space. -/
theorem relabelConsumption_nonnegative (x : N → K → ℝ) :
    0 ≤ relabelConsumption x ↔ NonnegativeBundle x := by
  constructor
  · intro hx n k
    have h := hx (stampedCommodity N K (n, k))
    simpa [relabelConsumption] using h
  · intro hx i
    exact hx _ _

/-- Relabeling preserves every price-times-quantity sum, hence all individual budget values. -/
theorem contingentValue_relabel (p x : N → K → ℝ) :
    relabelConsumption p ⬝ᵥ relabelConsumption x = contingentValue p x := by
  change (∑ i, p ((stampedCommodity N K).symm i).1 ((stampedCommodity N K).symm i).2 *
      x ((stampedCommodity N K).symm i).1 ((stampedCommodity N K).symm i).2) = _
  rw [(stampedCommodity N K).symm.sum_comp (fun a : N × K => p a.1 a.2 * x a.1 a.2)]
  exact Fintype.sum_prod_type _

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Global insatiability in one coordinate, without changing any other commodity. -/
def CommodityInsatiable (X : Set (Fin k → ℝ)) (u : (Fin k → ℝ) → ℝ) (i : Fin k) : Prop :=
  ∀ x ∈ X, ∃ z ∈ X, (∀ j, j ≠ i → z j = x j) ∧ u x < u z

/-- Assumption 16.1 for the Chapter 14 production economy with designated wheat coordinates. -/
def ProductionRegularConsumers (E : Economy H F k) (wheat : N → Fin k) : Prop :=
  (∀ h, E.consumption h = Set.Ici 0 ∧
    ContinuousOn (E.utility h) (E.consumption h) ∧
    MonotoneOn (E.utility h) (E.consumption h) ∧
    LocallyInsatiableOn (E.consumption h) (E.utility h)) ∧
    ∀ n, ∃ h, CommodityInsatiable (E.consumption h) (E.utility h) (wheat n)

omit [Fintype N] [Fintype K] in
/-- Global insatiability in wheat forces its price to be positive, with firms and profit income. -/
theorem production_wheat_price_positive {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : ∀ i, 0 ≤ p i) {h : H} {i : Fin k}
    (hi : CommodityInsatiable (E.consumption h) (E.utility h) i) : 0 < p i := by
  by_contra hn
  have hz : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  obtain ⟨v, hv, hs, hu⟩ := hi (x h) (he.consumption_mem h)
  have hc : p ⬝ᵥ v = p ⬝ᵥ x h := dot_eq_of_zero_price hz hs
  exact (not_lt_of_ge (he.consumer_optimal h v hv (hc ▸ he.budget h))) hu

omit [Fintype N] [Fintype K] in
/-- The four conclusions of Proposition 16.2 for any enumeration of wheat coordinates. -/
theorem production_equilibrium_consequences [Nonempty H] {E : Economy H F k} {p x z}
    {wheat : N → Fin k} (he : WalrasianEquilibrium E p x z)
    (hu : ProductionRegularConsumers E wheat) :
    (∀ i, 0 ≤ p i) ∧ (∀ n, 0 < p (wheat n)) ∧
      (∀ h, p ⬝ᵥ x h = wealth E p z h) ∧ ProductionWelfare.ParetoEfficient E x := by
  obtain ⟨h⟩ := ‹Nonempty H›
  have hl : ∀ i, LocallyInsatiableOn (E.consumption i) (E.utility i) :=
    fun i => (hu.1 i).2.2.2
  have hp : ∀ i, 0 ≤ p i := proposition_14_4d_consumer he (hu.1 h).1
    (hl h).globally (hu.1 h).2.2.1
  refine ⟨hp, ?_, fun i => proposition_14_4b he (hl i),
    ProductionWelfare.proposition_15_2 he hp hl⟩
  intro n
  obtain ⟨i, hi⟩ := hu.2 n
  exact production_wheat_price_positive he hp hi

/-- **Proposition 16.2; Problem 16.1(a):** the full production-economy result,
on the literal finite contingency × commodity space, with unrestricted initial prices. -/
theorem proposition_16_2 [Nonempty H]
    {E : Economy H F (Fintype.card (N × K))} {p x z} {w : K}
    (he : WalrasianEquilibrium E p x z)
    (hu : ProductionRegularConsumers E (stampedWheat (N := N) w)) :
    (∀ i, 0 ≤ p i) ∧ (∀ n, 0 < p (stampedWheat w n)) ∧
      (∀ h, p ⬝ᵥ x h = wealth E p z h) ∧ ProductionWelfare.ParetoEfficient E x :=
  production_equilibrium_consequences he hu

end Kreps.TimeAndUncertainty
