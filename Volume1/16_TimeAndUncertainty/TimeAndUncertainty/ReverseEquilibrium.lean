/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.EquilibriumConsequences
import TimeAndUncertainty.SecurityPricing

/-!
# Constructing equilibrium portfolios under complete markets

Kreps I, Proposition 16.12, pp. 412–413. Local insatiability gives Walras' law.
The required wealth transfers then sum to zero. A portfolio correction assigned to
one consumer clears every security market while retaining every consumer's transfers.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators
open Module

/-- Preimages of a zero-sum family can themselves be chosen to sum to zero. -/
theorem zeroSum_preimages {H V W : Type*} [Fintype H] [Nonempty H]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) (x : H → W) (hx : ∀ h, x h ∈ LinearMap.range L)
    (hs : ∑ h, x h = 0) : ∃ y : H → V, (∀ h, L (y h) = x h) ∧ ∑ h, y h = 0 := by
  classical
  choose v hv using hx
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let total := ∑ h, v h
  have ht : L total = 0 := by simp [total, map_sum, hv, hs]
  let y : H → V := fun h => v h - if h = h₀ then total else 0
  refine ⟨y, fun h => ?_, ?_⟩
  · dsimp [y]
    rw [map_sub]
    split_ifs <;> simp [hv, ht]
  · simp [y, Finset.sum_sub_distrib, total]

variable {N K H S : Type*} [Fintype N] [Fintype K] [Fintype H] [Fintype S]

/-- Contingent-bundle valuation is continuous. -/
theorem contingentValue_continuous (p : N → K → ℝ) : Continuous (contingentValue p) := by
  unfold contingentValue
  apply continuous_finsetSum
  intro n _
  exact (dotLinear (p n)).continuous_of_finiteDimensional.comp (continuous_apply n)

/-- The full contingent-commodity budget binds under ordinary local insatiability. -/
theorem walrasian_budget_equality {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {p : N → K → ℝ} (he : WalrasianExchange u e p x)
    (hl : ∀ h, BundleLNS (u h)) (h : H) :
    contingentValue p (x h) = contingentValue p (e h) := by
  by_contra hn
  have hlt := lt_of_le_of_ne (he.budget h) hn
  have hop : IsOpen {z | contingentValue p z < contingentValue p (e h)} :=
    isOpen_lt (contingentValue_continuous p) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop (x h) hlt
  obtain ⟨z, hz, hd, hu⟩ := hl h (x h) (he.consumption_nonnegative h) ε hε
  exact (not_lt_of_ge (he.optimal h z hz (hb hd).le)) hu

/-- Nonpositive contingency excess expenditures with zero positive weighted sum each vanish. -/
theorem weighted_zero_of_nonpositive {π c : N → ℝ} (hπ : ∀ n, 0 < π n)
    (hc : ∀ n, c n ≤ 0) (hs : π ⬝ᵥ c = 0) : c = 0 := by
  funext n
  have hn := (Finset.sum_eq_zero_iff_of_nonpos
    (fun m (_ : m ∈ Finset.univ) => mul_nonpos_of_nonneg_of_nonpos (hπ m).le (hc m))).mp hs
      n (Finset.mem_univ n)
  exact (mul_eq_zero.mp hn).resolve_left (hπ n).ne'

/-- Required spot-market transfers sum to zero when Walrasian budgets bind. -/
theorem required_transfers_sum_zero {u : H → (N → K → ℝ) → ℝ}
    {e x : H → N → K → ℝ} {r : N → K → ℝ} {π : N → ℝ}
    (hπ : ∀ n, 0 < π n) (hr : ∀ n k, 0 ≤ r n k)
    (he : WalrasianExchange u e (fun n k => π n * r n k) x)
    (hl : ∀ h, BundleLNS (u h)) :
    (∑ h, fun n => r n ⬝ᵥ (x h n - e h n)) = 0 := by
  apply weighted_zero_of_nonpositive hπ
  · intro n
    simp only [Finset.sum_apply, dotProduct, Pi.sub_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro k _
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (he.clearing n k) (hr n k))
  · rw [dotProduct_sum]
    apply Finset.sum_eq_zero
    intro h _
    rw [← contingentValue_sub, walrasian_budget_equality he hl h, sub_self]

/-- Construct an EPPPE at any fixed viable complete security market and its positive
state prices, from the corresponding Walrasian allocation. -/
theorem walrasian_to_epppe [Nonempty N] [Nonempty H] {A : Securities N S}
    {π : N → ℝ} (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : finrank ℝ (transferSpace A) = Fintype.card N - 1)
    {u : H → (N → K → ℝ) → ℝ} {e x : H → N → K → ℝ} {r : N → K → ℝ}
    (hr : ∀ n k, 0 ≤ r n k)
    (he : WalrasianExchange u e (fun n k => π n * r n k) x)
    (hl : ∀ h, BundleLNS (u h)) : ∃ y, EPPPE A u e r x y := by
  classical
  let m : H → N → ℝ := fun h n => r n ⬝ᵥ (x h n - e h n)
  let L : tradingSpace A →ₗ[ℝ] (N → ℝ) :=
    (transferLinear A).comp (tradingSpace A).subtype
  have hm : ∀ h, m h ∈ LinearMap.range L := by
    intro h
    have hv : π ⬝ᵥ m h = 0 := by
      change π ⬝ᵥ (fun n => r n ⬝ᵥ (x h n - e h n)) = 0
      rw [← contingentValue_sub, walrasian_budget_equality he hl h, sub_self]
    have hmem := (complete_mem_iff hπ hd (m h)).mpr hv
    obtain ⟨v, hv, hvm⟩ := (mem_transferSpace A (m h)).mp hmem
    exact ⟨⟨v, hv⟩, hvm⟩
  obtain ⟨v, hv, hsum⟩ := zeroSum_preimages L m hm
    (required_transfers_sum_zero hπ.1 hr he hl)
  let y : H → N → S → ℝ := fun h => (v h).val
  have htrans : ∀ h, transfer A (y h) = m h := hv
  refine ⟨y, hr, fun h => ?_, fun h z w hw => ?_, he.clearing, fun n s => ?_⟩
  · refine ⟨(v h).property, he.consumption_nonnegative h, fun n => ?_⟩
    rw [htrans]
    dsimp [m]
    rw [dotProduct_sub]
    linarith
  · have hb := ((feasiblePlan_iff_consolidated hπ hd r (e h) z).mp ⟨w, hw⟩).2
    rw [← contingentValue_sub] at hb
    exact he.optimal h z hw.2.1 (by linarith)
  · have hs := congrArg (fun z : tradingSpace A => (z.val n s)) hsum
    simpa [y] using hs

end Kreps.TimeAndUncertainty
