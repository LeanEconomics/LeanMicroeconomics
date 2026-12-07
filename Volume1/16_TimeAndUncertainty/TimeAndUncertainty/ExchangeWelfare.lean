/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.RealDividends

/-!
# Primitive price signs and welfare in the contingent exchange economy

Kreps I, Proposition 16.2 and Problem 16.1(a,b), pp. 391 and 432, pure-exchange case.
Prices initially have unrestricted sign. Nondecreasing and locally insatiable
preferences rule out a negative price; welfare follows from local insatiability.
The production-economy wrapper is a separate remaining source obligation.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K]

/-- A negative price would let the consumer finance any improvement by accepting
enough of that good. Nondecreasing preferences preserve the improvement. -/
theorem optimal_price_nonnegative {u : (N → K → ℝ) → ℝ} {x p : N → K → ℝ}
    {W : ℝ} (hx : NonnegativeBundle x)
    (hm : MonotoneOn u {z | NonnegativeBundle z}) (hl : BundleLNS u)
    (ho : ∀ z, NonnegativeBundle z → contingentValue p z ≤ W → u z ≤ u x) :
    ∀ n k, 0 ≤ p n k := by
  classical
  intro n k
  by_contra hneg
  have hp : p n k < 0 := lt_of_not_ge hneg
  obtain ⟨z, hz, _, hu⟩ := hl x hx 1 zero_lt_one
  let a := max 0 ((W - contingentValue p z) / p n k)
  have ha : 0 ≤ a := le_max_left _ _
  let v : N → K → ℝ := fun m j => z m j + if m = n ∧ j = k then a else 0
  have hzv : z ≤ v := by
    intro m j
    dsimp [v]
    split_ifs <;> linarith
  have hv : NonnegativeBundle v := fun m j => (hz m j).trans (hzv m j)
  have hval : contingentValue p v = contingentValue p z + p n k * a := by
    simp [contingentValue, dotProduct, v, mul_add, Finset.sum_add_distrib,
      ite_and, mul_ite]
  have hcost : p n k * a ≤ W - contingentValue p z := by
    have hmul := mul_le_mul_of_nonpos_left (le_max_right 0
      ((W - contingentValue p z) / p n k)) hp.le
    simpa [a, mul_div_cancel₀ _ hp.ne] using hmul
  have hbetter : u x < u v := hu.trans_le (hm hz hv hzv)
  exact (not_lt_of_ge (ho v hv (by rw [hval]; linarith))) hbetter

variable [Fintype H]
variable (u : H → (N → K → ℝ) → ℝ) (e : H → N → K → ℝ)
    (p : N → K → ℝ) (x : H → N → K → ℝ)

/-- Exchange equilibrium before deriving the sign of its announced commodity prices. -/
structure UnrestrictedWalrasianExchange : Prop where
  consumption_nonnegative : ∀ h, NonnegativeBundle (x h)
  budget : ∀ h, contingentValue p (x h) ≤ contingentValue p (e h)
  optimal : ∀ h z, NonnegativeBundle z →
    contingentValue p z ≤ contingentValue p (e h) → u h z ≤ u h (x h)
  clearing : ∀ n k, (∑ h, x h n k) ≤ ∑ h, e h n k

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N K H : Type*} [Fintype N] [Fintype K] [Fintype H]

/-- Nonnegative prices are a consequence, rather than a premise, of unrestricted equilibrium. -/
theorem unrestricted_to_walrasian [Nonempty H] {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ}
    (he : UnrestrictedWalrasianExchange u e p x) (hu : RegularConsumers u) :
    WalrasianExchange u e p x := by
  obtain ⟨h⟩ := ‹Nonempty H›
  exact ⟨optimal_price_nonnegative (he.consumption_nonnegative h) (hu.1 h).2.1
    (hu.1 h).2.2 (he.optimal h), he.consumption_nonnegative, he.budget,
    he.optimal, he.clearing⟩

/-- A weakly preferred bundle cannot cost less than the consumer's wealth. -/
theorem weakly_preferred_expenditure_ge {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ} (he : WalrasianExchange u e p x)
    {h : H} (hl : BundleLNS (u h)) {z : N → K → ℝ} (hz : NonnegativeBundle z)
    (hu : u h (x h) ≤ u h z) : contingentValue p (e h) ≤ contingentValue p z := by
  by_contra hn
  have hlt : contingentValue p z < contingentValue p (e h) := lt_of_not_ge hn
  have hop : IsOpen {v | contingentValue p v < contingentValue p (e h)} :=
    isOpen_lt (contingentValue_continuous p) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop z hlt
  obtain ⟨v, hv, hd, huv⟩ := hl z hz ε hε
  exact (not_lt_of_ge (he.optimal h v hv (hb hd).le)) (hu.trans_lt huv)

/-- Pure-exchange Pareto efficiency follows from individual local insatiability. -/
theorem walrasian_exchange_pareto {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ} (he : WalrasianExchange u e p x)
    (hl : ∀ h, BundleLNS (u h)) :
    ¬ ∃ z : H → N → K → ℝ, (∀ h, NonnegativeBundle (z h)) ∧
      (∀ n k, (∑ h, z h n k) ≤ ∑ h, e h n k) ∧
      (∀ h, u h (x h) ≤ u h (z h)) ∧ ∃ h, u h (x h) < u h (z h) := by
  rintro ⟨z, hz, hf, hw, h, hh⟩
  have hge : ∀ i, contingentValue p (e i) ≤ contingentValue p (z i) :=
    fun i => weakly_preferred_expenditure_ge he (hl i) (hz i) (hw i)
  have hgt : contingentValue p (e h) < contingentValue p (z h) := by
    by_contra hn
    exact (not_lt_of_ge (he.optimal h (z h) (hz h) (le_of_not_gt hn))) hh
  have hs : (∑ i, contingentValue p (e i)) < ∑ i, contingentValue p (z i) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨h, Finset.mem_univ h, hgt⟩
  have hv : (∑ i, contingentValue p (z i)) ≤ ∑ i, contingentValue p (e i) := by
    simp only [contingentValue, dotProduct]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i n => ∑ k, p n k * e i n k)]
    apply Finset.sum_le_sum
    intro n _
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => p n k * e i n k)]
    apply Finset.sum_le_sum
    intro k _
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf n k) (he.price_nonnegative n k)
  exact (not_lt_of_ge hv) hs

/-- Proposition 16.2 in pure exchange, starting with unrestricted prices: signs,
strict wheat prices, budget exhaustion and Pareto efficiency all follow. -/
theorem proposition_16_2_exchange [Nonempty H] {w : K}
    {u : H → (Option N → K → ℝ) → ℝ} {e x : H → Option N → K → ℝ}
    {p : Option N → K → ℝ} (he : UnrestrictedWalrasianExchange u e p x)
    (hu : WheatRegularConsumers w u) :
    WalrasianExchange u e p x ∧ (∀ n, 0 < p n w) ∧
      (∀ h, contingentValue p (x h) = contingentValue p (e h)) ∧
      ¬ ∃ z : H → Option N → K → ℝ, (∀ h, NonnegativeBundle (z h)) ∧
        (∀ n k, (∑ h, z h n k) ≤ ∑ h, e h n k) ∧
        (∀ h, u h (x h) ≤ u h (z h)) ∧ ∃ h, u h (x h) < u h (z h) := by
  have hw := unrestricted_to_walrasian he (wheatRegularConsumers_regular hu)
  exact ⟨hw, walrasian_wheat_positive hw hu.2,
    walrasian_budget_equality hw (fun h => (hu.1 h).2.2),
    walrasian_exchange_pareto hw (fun h => (hu.1 h).2.2)⟩

end Kreps.TimeAndUncertainty
