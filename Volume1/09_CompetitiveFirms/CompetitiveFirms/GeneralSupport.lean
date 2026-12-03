/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CandidateProfit

/-!
# General support functions

Kreps, Proposition 9.20 and Problem 9.9, pp. 217–218, 231. The price domain here
is the entire vector space; no free-disposal assumption enters the results.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- Closing the ordinary convex hull preserves support at every price, of either sign. -/
theorem profitFn_closedConvexHull (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    profitFn (closure (convexHull ℝ Z)) p = profitFn Z p := by
  have hge := profitFn_mono ((subset_convexHull ℝ Z).trans subset_closure) p
  by_cases hb : BddAbove ((fun z => p ⬝ᵥ z) '' Z)
  · rcases Z.eq_empty_or_nonempty with hZ | hne
    · subst hZ
      simp [profitFn]
    have hbnd : closure (convexHull ℝ Z) ⊆ {z | p ⬝ᵥ z ≤ profit Z p} :=
      closure_minimal (convexHull_min (fun z hz => le_csSup hb ⟨z, hz, rfl⟩)
        (by simpa only [halfSpace, neg_dotProduct, neg_le_neg_iff] using
          convex_halfSpace (-p) (-profit Z p)))
        (isClosed_le (by fun_prop) continuous_const)
    apply le_antisymm _ hge
    rw [profitFn_eq_coe hne hb]
    exact profitFn_le fun z hz => EReal.coe_le_coe_iff.mpr (hbnd hz)
  · rw [profitFn_eq_top hb] at hge ⊢
    exact le_antisymm le_top hge

/-- The upper-support halfspaces recover the ordinary closed convex hull. -/
theorem upper_halfspace_inter_eq_closure (Z : Set (Fin k → ℝ)) :
    {z | ∀ p : Fin k → ℝ, ((p ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z p} =
      closure (convexHull ℝ Z) := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hn
    obtain ⟨q, c, hqz, hq⟩ := separation_section_3_F isClosed_closure
      (convex_convexHull ℝ Z).closure hn
    have hb : profitFn Z (-q) ≤ (-c : ℝ) := profitFn_le fun x hx => by
      apply EReal.coe_le_coe_iff.mpr
      rw [neg_dotProduct]
      exact neg_le_neg (hq x (subset_closure (subset_convexHull ℝ Z hx)))
    have h := (hz (-q)).trans hb
    have hreal := EReal.coe_le_coe_iff.mp h
    rw [neg_dotProduct] at hreal
    linarith
  · intro z hz p
    rw [← profitFn_closedConvexHull Z p]
    exact le_profitFn hz

/-- Proposition 9.20a: all-price support functions identify ordinary closed convex hulls. -/
theorem proposition_9_20_a (Z W : Set (Fin k → ℝ)) :
    (∀ p, profitFn Z p = profitFn W p) ↔
      closure (convexHull ℝ Z) = closure (convexHull ℝ W) := by
  constructor
  · intro h
    rw [← upper_halfspace_inter_eq_closure, ← upper_halfspace_inter_eq_closure]
    simp_rw [h]
  · intro h p
    rw [← profitFn_closedConvexHull Z p, h, profitFn_closedConvexHull W p]

/-- Finiteness at every price bounds a set by finitely many coordinate support inequalities. -/
theorem bounded_of_all_profits_finite {Z : Set (Fin k → ℝ)}
    (hfin : ∀ p : Fin k → ℝ, BddAbove ((fun z => p ⬝ᵥ z) '' Z)) : Bornology.IsBounded Z := by
  obtain ⟨R, hR⟩ := bounded_profit_upper_section (p := 0)
    (Filter.Eventually.of_forall hfin) 0
  apply Bornology.IsBounded.subset (isCompact_closedBall (0 : Fin k → ℝ) (max R 0)).isBounded
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro i
  rw [Real.norm_eq_abs]
  exact (hR z hz (by simp) i).trans (le_max_left R 0)

/-- Proposition 9.20b: a closed set has finite upper support at all prices iff it is compact.
The real-valued interpretation excludes the empty set; the bounded-above formulation includes it. -/
theorem proposition_9_20_b {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) :
    (∀ p : Fin k → ℝ, BddAbove ((fun z => p ⬝ᵥ z) '' Z)) ↔ IsCompact Z := by
  constructor
  · intro h
    exact Metric.isCompact_of_isClosed_isBounded hcl (bounded_of_all_profits_finite h)
  · intro h p
    exact (h.image (by fun_prop : Continuous fun z => p ⬝ᵥ z)).bddAbove

end Kreps.CompetitiveFirms
