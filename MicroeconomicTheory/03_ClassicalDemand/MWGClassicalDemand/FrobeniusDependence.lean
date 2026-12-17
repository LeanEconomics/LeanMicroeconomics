/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.ODEParameter

/-!
# Frobenius' theorem: parameter-differentiability interface

The economics-independent analysis lives in `ODEParameter`. This module retains the original
Frobenius-facing names as thin scalar-interval wrappers, so the variational-equation construction
in `FrobeniusTheorem` is unchanged.
-/

namespace MWG.ClassicalDemand

open Filter Topology

/-- Scalar-valued form of `uniform_taylor_on_compact_convex` retained for the Frobenius modules. -/
theorem frob_uniform_taylor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℝ} (hG : ContDiff ℝ 1 G) {K : Set V} (hK : IsCompact K) (hKc : Convex ℝ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ ρ →
      ‖G b - G a - fderiv ℝ G a (b - a)‖ ≤ ε * ‖b - a‖ :=
  uniform_taylor_on_compact_convex hG hK hKc hε

/-- Scalar-state, unit-interval specialization of the general ODE parameter-dependence theorem. -/
theorem frob_hasFDerivAt_endpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {G : ℝ × E × ℝ → ℝ} (hG : ContDiff ℝ 1 G) {Y : E → ℝ → ℝ} {q₁ : E}
    {B : ℝ} (hY : ∀ q, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Y q) (G (s, q, Y q s)) s)
    (hY0 : ∀ q, Y q 0 = Y q₁ 0)
    (hB : ∀ q ∈ Metric.closedBall q₁ 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |Y q s| ≤ B)
    {D : ℝ → E →L[ℝ] ℝ} (hD0 : D 0 = 0)
    (hD : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => D t k) (fderiv ℝ G (s, q₁, Y q₁ s) (0, k, D s k)) s) :
    HasFDerivAt (fun q => Y q 1) (D 1) q₁ :=
  hasFDerivAt_endpoint_of_parametric_ode hG zero_le_one hY hY0
    (fun q hq s hs => by simpa only [Real.norm_eq_abs] using hB q hq s hs) hD0 hD

end MWG.ClassicalDemand
