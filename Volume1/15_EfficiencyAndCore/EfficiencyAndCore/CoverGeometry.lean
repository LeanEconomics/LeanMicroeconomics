/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.CoreSeparation

/-!
# Geometry of the front-cover construction

Kreps I, Problem 15.12, p. 385; the author's public Chapter 15 student guide,
pp. SG15.8–9, identifies the translated improving-net-trade picture. These identities
explain the opposite net trades, their zero midpoint, and the supporting budget line.
-/

namespace Kreps.EfficiencyAndCore

variable {k : ℕ}

/-- In a two-person allocation without disposal, the two net-trade vectors are opposites. -/
theorem cover_opposite_trades {x e : Fin 2 → Fin k → ℝ}
    (hc : ∀ i, x 0 i + x 1 i = e 0 i + e 1 i) : x 0 - e 0 = -(x 1 - e 1) := by
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply]
  linarith [hc i]

/-- Their equal-weight average is the origin, the point used in the cover's separation picture. -/
theorem cover_zero_midpoint {x e : Fin 2 → Fin k → ℝ}
    (hc : ∀ i, x 0 i + x 1 i = e 0 i + e 1 i) :
    (1 / 2 : ℝ) • (x 0 - e 0) + (1 / 2 : ℝ) • (x 1 - e 1) = 0 := by
  rw [cover_opposite_trades hc]
  simp only [smul_neg, neg_add_cancel]

/-- Translating an exhausted budget by its endowment produces a hyperplane through zero. -/
theorem cover_budget_translation (p x e : Fin k → ℝ) :
    p ⬝ᵥ x = p ⬝ᵥ e ↔ p ⬝ᵥ (x - e) = 0 := by
  rw [dotProduct_sub, sub_eq_zero]

end Kreps.EfficiencyAndCore
