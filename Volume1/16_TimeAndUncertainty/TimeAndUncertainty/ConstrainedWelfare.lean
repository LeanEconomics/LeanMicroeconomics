/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FinancialMarkets

/-!
# Incomplete markets conducted all at once

Kreps I, Definition 16.14 and Proposition 16.15, pp. 422–423; Problem 16.13.
Net trades lie in a fixed subspace. Prices are a linear functional on that subspace.
The welfare proof uses only constrained local insatiability and nonnegative prices.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N H : Type*} [Fintype N]

/-- Net trades feasible given an endowment and the subspace of tradable commodities. -/
def netTradeSet (M : Submodule ℝ (N → ℝ)) (e : N → ℝ) : Set M :=
  {z | ∀ n, 0 ≤ e n + (z : N → ℝ) n}

/-- Definition 16.14(c): local insatiability relative to the feasible subspace. -/
def ConstrainedLNS {M : Submodule ℝ (N → ℝ)} (X : Set M) (u : M → ℝ) : Prop :=
  ∀ x ∈ X, ∀ ε > 0, ∃ z ∈ X, dist z x < ε ∧ u x < u z

/-- Using a strict radius or a weak radius gives the same constrained local insatiability. -/
theorem constrainedLNS_iff_le {M : Submodule ℝ (N → ℝ)} (X : Set M) (u : M → ℝ) :
    ConstrainedLNS X u ↔ ∀ x ∈ X, ∀ ε > 0, ∃ z ∈ X, dist z x ≤ ε ∧ u x < u z := by
  constructor
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx ε hε
    exact ⟨z, hz, hd.le, hu⟩
  · intro h x hx ε hε
    obtain ⟨z, hz, hd, hu⟩ := h x hx (ε / 2) (half_pos hε)
    exact ⟨z, hz, hd.trans_lt (by linarith), hu⟩

/-- Definition 16.14(b): a nonnegative linear price on the tradable subspace. -/
def NonnegativePrice {M : Submodule ℝ (N → ℝ)} (p : M →ₗ[ℝ] ℝ) : Prop :=
  ∀ m : M, (∀ n, 0 ≤ (m : N → ℝ) n) → 0 ≤ p m

variable [Fintype H]

variable (M : Submodule ℝ (N → ℝ)) (e : H → N → ℝ)
    (u : H → M → ℝ) (p : M →ₗ[ℝ] ℝ) (z : H → M)

/-- Definition 16.14(a), with utilities evaluated on net trades in the subspace. -/
structure ConstrainedEquilibrium : Prop where
  feasible : ∀ h, z h ∈ netTradeSet M (e h)
  budget : ∀ h, p (z h) ≤ 0
  optimal : ∀ h x, x ∈ netTradeSet M (e h) → p x ≤ 0 → u h x ≤ u h (z h)
  clearing : ∀ n, (∑ h, ((z h : M) : N → ℝ) n) ≤ 0

end Kreps.TimeAndUncertainty

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N H : Type*} [Fintype N] [Fintype H]

/-- At an optimum, every feasible weak improvement has nonnegative cost.
A strictly negative cost would leave room for a nearby strict improvement. -/
theorem weak_improvement_nonnegative {M : Submodule ℝ (N → ℝ)} {X : Set M}
    {u : M → ℝ} {p : M →ₗ[ℝ] ℝ} {z : M}
    (hl : ConstrainedLNS X u) (ho : ∀ x ∈ X, p x ≤ 0 → u x ≤ u z)
    {x : M} (hx : x ∈ X) (hu : u z ≤ u x) : 0 ≤ p x := by
  by_contra hn
  have hn' : p x < 0 := lt_of_not_ge hn
  have hopen : IsOpen {v : M | p v < 0} :=
    isOpen_lt p.continuous_of_finiteDimensional continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hn'
  obtain ⟨v, hv, hdist, huv⟩ := hl x hx ε hε
  have hpv : p v < 0 := hball hdist
  exact (not_lt_of_ge (ho v hv hpv.le)) (hu.trans_lt huv)

/-- **Proposition 16.15** and **Problem 16.13:** no feasible collection of constrained
net trades Pareto dominates an equilibrium. The subspace need not contain every good. -/
theorem proposition_16_15 {M : Submodule ℝ (N → ℝ)} {e : H → N → ℝ}
    {u : H → M → ℝ} {p : M →ₗ[ℝ] ℝ} {z : H → M}
    (he : ConstrainedEquilibrium M e u p z) (hp : NonnegativePrice p)
    (hl : ∀ h, ConstrainedLNS (netTradeSet M (e h)) (u h))
    {w : H → M} (hw : ∀ h, w h ∈ netTradeSet M (e h))
    (hc : ∀ n, (∑ h, ((w h : M) : N → ℝ) n) ≤ 0) :
    ¬ ((∀ h, u h (z h) ≤ u h (w h)) ∧ ∃ h, u h (z h) < u h (w h)) := by
  rintro ⟨hweak, j, hstrict⟩
  have hn : ∀ h, 0 ≤ p (w h) := fun h =>
    weak_improvement_nonnegative (hl h) (he.optimal h) (hw h) (hweak h)
  have hj : 0 < p (w j) := by
    by_contra h
    exact (not_lt_of_ge (he.optimal j (w j) (hw j) (le_of_not_gt h))) hstrict
  have hs : 0 < ∑ h, p (w h) :=
    Finset.sum_pos' (fun h _ => hn h) ⟨j, Finset.mem_univ j, hj⟩
  have hm : ∀ n, 0 ≤ ((-(∑ h, w h) : M) : N → ℝ) n := by
    intro n
    simpa using neg_nonneg.mpr (hc n)
  have hprice := hp (-(∑ h, w h)) hm
  simp only [map_neg, map_sum] at hprice
  linarith

end Kreps.TimeAndUncertainty
