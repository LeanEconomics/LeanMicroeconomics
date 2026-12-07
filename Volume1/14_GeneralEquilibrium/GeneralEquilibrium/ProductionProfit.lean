/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ProductionRecession
import Mathlib.Analysis.Convex.Continuous

/-!
# Finite profit functions on the positive-price domain

Kreps I, §14.4, pp. 346--348; Chapter 9, pp. 204--207. The recession condition
provides finite profits. Their supremum is convex, hence continuous on the open
positive-price domain. These proofs use the actual unbounded technologies.
-/

namespace Kreps.GeneralEquilibrium.Production

open Filter Topology

variable {k : ℕ}

/-- Maximal profit, meaningful on the nonempty finite-profit domain. -/
noncomputable def profit (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) : ℝ :=
  sSup ((fun z => p ⬝ᵥ z) '' Z)

/-- The native set of globally profit-maximizing netputs. -/
def supply (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ Z ∧ ∀ y ∈ Z, p ⬝ᵥ y ≤ p ⬝ᵥ z}

/-- Attainment identifies the supremum with the maximizing plan's profit. -/
theorem profit_eq_of_supply {Z : Set (Fin k → ℝ)} {p z : Fin k → ℝ}
    (hz : z ∈ supply Z p) : profit Z p = p ⬝ᵥ z :=
  IsGreatest.csSup_eq ⟨⟨z, hz.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hz.2 y hy⟩

/-- The positive-price orthant is open. -/
theorem positive_prices_open : IsOpen {p : Fin k → ℝ | StrictlyPositive p} := by
  have heq : {p : Fin k → ℝ | StrictlyPositive p} = ⋂ i, {p | 0 < p i} := by
    ext p
    simp [StrictlyPositive]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The positive-price orthant is convex, including mixtures with a zero coefficient. -/
theorem positive_prices_convex : Convex ℝ {p : Fin k → ℝ | StrictlyPositive p} := by
  intro p hp q hq a b ha hb hab i
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hq i
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hp i))
      (mul_nonneg hb (hq i).le)

/-- Finite positive-price profits remain finite throughout a neighborhood of each positive price. -/
theorem finite_profit_eventually {Z : Set (Fin k → ℝ)} (hfin : FinitePositiveProfit Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) := by
  filter_upwards [positive_prices_open.mem_nhds hp] with q hq
  exact hfin q hq

/-- Supremum profit is convex on every convex region where it is finite. -/
theorem profit_convexOn {Z S : Set (Fin k → ℝ)} (hne : Z.Nonempty) (hS : Convex ℝ S)
    (hfin : ∀ p ∈ S, BddAbove ((fun z => p ⬝ᵥ z) '' Z)) : ConvexOn ℝ S (profit Z) := by
  refine ⟨hS, ?_⟩
  intro p hp q hq a b ha hb hab
  apply csSup_le (hne.image _)
  rintro _ ⟨z, hz, rfl⟩
  have hpz : p ⬝ᵥ z ≤ profit Z p := le_csSup (hfin p hp) ⟨z, hz, rfl⟩
  have hqz : q ⬝ᵥ z ≤ profit Z q := le_csSup (hfin q hq) ⟨z, hz, rfl⟩
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using
    add_le_add (mul_le_mul_of_nonneg_left hpz ha) (mul_le_mul_of_nonneg_left hqz hb)

/-- Convex finite profits are continuous on the entire open positive-price orthant. -/
theorem profit_continuousOn_of_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) :
    ContinuousOn (profit Z) {p : Fin k → ℝ | StrictlyPositive p} :=
  (profit_convexOn hne positive_prices_convex hfin).continuousOn positive_prices_open

/-- Finiteness in a neighborhood implies continuity at its center. -/
theorem profit_continuousAt_of_locally_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ContinuousAt (profit Z) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
  have hc : ConvexOn ℝ (Metric.ball p ε) (profit Z) :=
    profit_convexOn hne (convex_ball p ε) (fun _ hq => hball hq)
  exact (hc.continuousOn Metric.isOpen_ball).continuousAt (Metric.ball_mem_nhds p hε)

end Kreps.GeneralEquilibrium.Production
