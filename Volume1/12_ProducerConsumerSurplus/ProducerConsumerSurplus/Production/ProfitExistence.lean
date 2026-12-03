/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Production.Recession
import ProducerConsumerSurplus.Production.FiniteProductionData

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/ProfitExistence.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Existence of optimal production plans

Kreps, Proposition 9.7 and the compact-generator construction of pp. 206–209.
Local finiteness of profits supplies compact upper sections even for unbounded technologies.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice Filter Topology
open scoped Pointwise

variable {k : ℕ}

/-- Local finiteness of profit bounds every upper profit section coordinatewise. -/
theorem bounded_profit_upper_section {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) (L : ℝ) :
    ∃ R : ℝ, ∀ z ∈ Z, L ≤ p ⬝ᵥ z → ∀ i, |z i| ≤ R := by
  have hn : ∀ᶠ q in 𝓝 p, BddBelow ((fun x => q ⬝ᵥ x) '' (-Z)) :=
    hb.mono fun q hq => (bddAbove_iff_bddBelow_neg Z q).mp hq
  obtain ⟨R, hR⟩ := supportFn_bounded_sublevel hn (-L)
  refine ⟨R, fun z hz hL i => ?_⟩
  have hz' : -z ∈ -Z := by simpa only [Set.mem_neg, neg_neg] using hz
  have hL' : p ⬝ᵥ (-z) ≤ -L := by rw [dotProduct_neg]; exact neg_le_neg hL
  simpa only [Pi.neg_apply, abs_neg] using hR (-z) hz' hL' i

/-- Upper profit sections of a closed technology are compact wherever profit is locally finite. -/
theorem compact_profit_upper_section {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) (L : ℝ) :
    IsCompact (Z ∩ {z | L ≤ p ⬝ᵥ z}) := by
  obtain ⟨R, hR⟩ := bounded_profit_upper_section hb L
  apply (isCompact_closedBall (0 : Fin k → ℝ) (max R 0)).of_isClosed_subset
  · exact hcl.inter (isClosed_le continuous_const (by fun_prop))
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro i
    rw [Real.norm_eq_abs]
    exact (hR z hz.1 hz.2 i).trans (le_max_left R 0)

/-- A nonempty closed technology attains profit whenever profit is finite in a neighborhood. -/
theorem supply_nonempty_of_locally_finite {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hne : Z.Nonempty) {p : Fin k → ℝ}
    (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) : (supply Z p).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hK := compact_profit_upper_section hcl hb (p ⬝ᵥ z₀)
  have hn : (Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}).Nonempty :=
    ⟨z₀, hz₀, by change p ⬝ᵥ z₀ ≤ p ⬝ᵥ z₀; exact le_rfl⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hn
    (by fun_prop : Continuous fun z => p ⬝ᵥ z).continuousOn
  refine ⟨z, hz.1, fun y hy => ?_⟩
  by_cases h : p ⬝ᵥ z₀ ≤ p ⬝ᵥ y
  · exact hmax ⟨hy, h⟩
  · exact (not_le.mp h).le.trans hz.2

/-- Positive-price finiteness holds locally inside the open positive orthant. -/
theorem finitePositiveProfit_eventually {Z : Set (Fin k → ℝ)} (hfin : FinitePositiveProfit Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) := by
  filter_upwards [(relations_isOpen_strictlyPositive k).mem_nhds hp] with q hq
  exact hfin q hq

/-- Proposition 9.7: for a nonempty closed technology, the exact recession condition is
necessary and sufficient for existence at every strictly positive price. -/
theorem proposition_9_7 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty) :
    (∀ p : Fin k → ℝ, StrictlyPositive p → (supply Z p).Nonempty) ↔ RecessionProperty Z := by
  constructor
  · intro h
    apply recession_of_finitePositiveProfit
    intro p hp
    obtain ⟨z, hz⟩ := h p hp
    exact ⟨p ⬝ᵥ z, by rintro _ ⟨y, hy, rfl⟩; exact hz.2 y hy⟩
  · intro h p hp
    exact supply_nonempty_of_locally_finite hcl hne
      (finitePositiveProfit_eventually (finitePositiveProfit_of_recession h) hp)

/-- The compact-generator condition of pp. 206–207 implies the recession condition. -/
theorem recession_of_compact_generator {Z K : Set (Fin k → ℝ)} (hK : IsCompact K)
    (hdom : ∀ z ∈ Z, ∃ w ∈ K, z ≤ w) : RecessionProperty Z := by
  apply recession_of_finitePositiveProfit
  intro p hp
  obtain ⟨M, hM⟩ := (hK.image (by fun_prop : Continuous fun w => p ⬝ᵥ w)).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hzw⟩ := hdom z hz
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzw i) (hp i).le).trans
    (hM ⟨w, hw, rfl⟩)

/-- Proposition 9.11, remaining recession conclusion for the finite-data hull. -/
theorem proposition_9_11_recession {I : Type*} [Finite I] (z : I → Fin k → ℝ) :
    RecessionProperty (FreeDisposalHull (Set.range z)) :=
  recession_of_compact_generator ((Set.finite_range z).isCompact_convexHull ℝ)
    (fun _ hz => hz)

end Kreps.ProducerConsumerSurplus.Production
