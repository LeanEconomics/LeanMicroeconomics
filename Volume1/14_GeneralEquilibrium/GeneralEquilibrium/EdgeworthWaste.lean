/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.EdgeworthEfficiency

/-!
# Pareto improvements with disposal

Kreps I, §14.3, p. 338. By continuity, a small proportional disposal from any
strict improvement preserves both consumers' gains. An explicit continuous,
strictly increasing utility example shows why the no-waste box alone cannot
depict every Pareto improvement.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A sufficiently small proportional disposal preserves both strict utility gains. -/
theorem edgeworth_small_disposal {e x : Fin 2 → Fin 2 → ℝ}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} (hu : ∀ h, Continuous (u h))
    (hg : ∀ h, u h (e h) < u h (x h)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ h, u h (e h) < u h (t • x h) := by
  have hc (h : Fin 2) : Continuous (fun t : ℝ => u h (t • x h)) :=
    (hu h).comp (by fun_prop)
  have he (h : Fin 2) : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), u h (e h) < u h (t • x h) :=
    (hc h).continuousAt.eventually (lt_mem_nhds (by simpa using hg h))
  have hall : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      (0 < t ∧ u 0 (e 0) < u 0 (t • x 0)) ∧ u 1 (e 1) < u 1 (t • x 1) :=
    ((eventually_gt_nhds zero_lt_one).and (he 0) |>.and (he 1)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, ht, hlt⟩ := (hall.and self_mem_nhdsWithin).exists
  refine ⟨t, ht.1.1, hlt, fun h => ?_⟩
  fin_cases h
  · exact ht.1.2
  · exact ht.2

/-- From a strict no-waste improvement, continuity produces a feasible strict improvement
that discards a positive amount of each initially available good. -/
theorem edgeworth_wasteful_improvement {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hu : ∀ h, Continuous (u h)) (hx : ∀ h, 0 ≤ x h)
    (hclear : x 0 + x 1 = edgeworthTotal e)
    (hT : ∀ i, 0 < edgeworthTotal e i) (hg : ∀ h, u h (e h) < u h (x h)) :
    ∃ y : Fin 2 → Fin 2 → ℝ, SociallyFeasible (edgeworthEconomy e he u) y ∧
      (∀ h, u h (e h) < u h (y h)) ∧ ∀ i, y 0 i + y 1 i < edgeworthTotal e i := by
  obtain ⟨t, ht, ht1, hg⟩ := edgeworth_small_disposal hu hg
  let y : Fin 2 → Fin 2 → ℝ := fun h => t • x h
  have hsum : y 0 + y 1 = t • edgeworthTotal e := by
    change t • x 0 + t • x 1 = _
    rw [← smul_add, hclear]
  have hlt : ∀ i, y 0 i + y 1 i < edgeworthTotal e i := by
    intro i
    have hh := congrFun hsum i
    change y 0 i + y 1 i = t * edgeworthTotal e i at hh
    rw [hh]
    exact mul_lt_of_lt_one_left (hT i) ht1
  refine ⟨y, (edgeworth_feasible_iff e he u y).mpr ⟨?_, fun i => (hlt i).le⟩, hg, hlt⟩
  intro h i
  exact mul_nonneg ht.le (hx h i)

/-- A simple utility strictly increasing in both nonnegative coordinates. -/
def shiftedProductUtility (q : Fin 2 → ℝ) : ℝ := q 0 * q 1 + q 0 + q 1

/-- The explicit waste example uses continuous preferences. -/
theorem shiftedProductUtility_continuous : Continuous shiftedProductUtility := by
  unfold shiftedProductUtility
  fun_prop

/-- Raising any coordinate of a nonnegative bundle strictly improves the example utility. -/
theorem shiftedProductUtility_strictMono : StrictMonoOn shiftedProductUtility (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := Pi.lt_def.mp hxy |>.2
  have hm := mul_le_mul (hxy.le 0) (hxy.le 1) (hx 1) (hy 0)
  unfold shiftedProductUtility
  fin_cases i
  · change x 0 < y 0 at hi
    linarith [hxy.le 1]
  · change x 1 < y 1 at hi
    linarith [hxy.le 0]

/-- The literal final warning has a concrete witness: both consumers gain while both goods
are discarded, even though utility is continuous and strictly increasing. -/
theorem edgeworth_waste_example :
    ∃ (e y : Fin 2 → Fin 2 → ℝ) (he : ∀ h, 0 ≤ e h),
      SociallyFeasible (edgeworthEconomy e he (fun _ => shiftedProductUtility)) y ∧
      (∀ h, shiftedProductUtility (e h) < shiftedProductUtility (y h)) ∧
      ∀ i, y 0 i + y 1 i < edgeworthTotal e i := by
  let e : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  let y : Fin 2 → Fin 2 → ℝ := fun _ => ![9 / 20, 9 / 20]
  have he : ∀ h, 0 ≤ e h := by intro h i; fin_cases h <;> fin_cases i <;> norm_num [e]
  refine ⟨e, y, he, (edgeworth_feasible_iff e he _ y).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h i
    fin_cases i <;> norm_num [y]
  · intro i
    fin_cases i <;> norm_num [y, e, edgeworthTotal]
  · intro h
    fin_cases h <;> norm_num [shiftedProductUtility, e, y]
  · intro i
    fin_cases i <;> norm_num [y, e, edgeworthTotal]

end Kreps.GeneralEquilibrium
