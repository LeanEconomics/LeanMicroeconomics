/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.EdgeworthEfficiency
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Interior tangency in the Edgeworth box

Kreps I, §14.3, pp. 336--338. At an interior efficient allocation, unequal regular
indifference-curve slopes would permit a small trade improving both consumers.
The result explicitly requires interior consumption and nonzero marginal utility
in the coordinate used to express the slope. It asserts no tangency at box edges.
-/

namespace Kreps.GeneralEquilibrium

open Filter Topology

/-- A positive directional derivative gives strict utility improvement for small positive trades. -/
theorem positive_directional_improvement {u : (Fin 2 → ℝ) → ℝ} {x d : Fin 2 → ℝ}
    {g : (Fin 2 → ℝ) →L[ℝ] ℝ} (hu : HasFDerivAt u g x) (hg : 0 < g d) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u x < u (x + t • d) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    convert! (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const d) using 1
    simp
  have hh : HasDerivAt (fun t : ℝ => u (x + t • d)) (g d) 0 := by
    simpa only [Function.comp_def] using hu.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hs := hh.tendsto_slope_zero_right.eventually_const_lt hg
  filter_upwards [hs, self_mem_nhdsWithin] with t ht ht0
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have ht0' : 0 < t := ht0
  by_contra hn
  have hn' : u (x + t • d) - u x ≤ 0 := sub_nonpos.mpr (le_of_not_gt hn)
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht0').le hn') ht

/-- Interior bundles stay nonnegative along every sufficiently small signed trade. -/
theorem interior_trade_feasible {x : Fin 2 → ℝ} (hx : ∀ i, 0 < x i) (d : Fin 2 → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 ≤ x + t • d := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun t : ℝ => x i + t * d i) := by fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < x i + t * d i :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using hx i))
  exact hh.mono fun _ ht => ht.le

/-- At an interior efficient allocation, no trade has positive marginal gain for both consumers. -/
theorem edgeworth_no_common_improving_direction {e : Fin 2 → Fin 2 → ℝ}
    {he : ∀ h, 0 ≤ e h} {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x) (hi : ∀ h i, 0 < x h i)
    {gA gB : (Fin 2 → ℝ) →L[ℝ] ℝ} (hA : HasFDerivAt (u 0) gA (x 0))
    (hB : HasFDerivAt (u 1) gB (x 1)) (d : Fin 2 → ℝ) : ¬ (0 < gA d ∧ 0 < gB (-d)) := by
  rintro ⟨hgA, hgB⟩
  have ha := positive_directional_improvement hA hgA
  have hb := positive_directional_improvement hB hgB
  have hfa : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ x 0 + t • d :=
    (interior_trade_feasible (hi 0) d).filter_mono nhdsWithin_le_nhds
  have hfb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ x 1 + t • (-d) :=
    (interior_trade_feasible (hi 1) (-d)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hgain, hfeas⟩ := ((ha.and hb).and (hfa.and hfb)).exists
  let y : Fin 2 → Fin 2 → ℝ := ![x 0 + t • d, x 1 + t • (-d)]
  have hy : SociallyFeasible (edgeworthEconomy e he u) y := by
    apply (edgeworth_feasible_iff e he u y).mpr
    constructor
    · intro h
      fin_cases h
      · exact hfeas.1
      · exact hfeas.2
    · have hh : y 0 + y 1 = x 0 + x 1 := by
        change (x 0 + t • d) + (x 1 + t • (-d)) = _
        rw [smul_neg]
        abel
      rw [hh]
      exact (edgeworth_feasible_iff e he u x).mp hx.1 |>.2
  have hg : ∀ h, (edgeworthEconomy e he u).utility h (x h) ≤
      (edgeworthEconomy e he u).utility h (y h) := by
    intro h
    fin_cases h
    · exact hgain.1.le
    · exact hgain.2.le
  exact not_lt_of_ge (hx.2 y hy hg 0) hgain.1

/-- A two-coordinate linear functional is determined by its marginal values. -/
theorem two_coordinate_functional (g : (Fin 2 → ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    g ![a, b] = a * g ![1, 0] + b * g ![0, 1] := by
  have hh : (![a, b] : Fin 2 → ℝ) = a • ![1, 0] + b • ![0, 1] := by
    funext i
    fin_cases i <;> simp
  rw [hh, map_add, map_smul, map_smul]
  rfl

/-- Unequal regular marginal rates yield a direction improving the first consumer and its
opposite improving the second. -/
theorem unequal_slopes_common_direction {gA gB : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hA : 0 < gA ![0, 1]) (hB : 0 < gB ![0, 1])
    (hne : gA ![1, 0] / gA ![0, 1] ≠ gB ![1, 0] / gB ![0, 1]) :
    ∃ d : Fin 2 → ℝ, 0 < gA d ∧ 0 < gB (-d) := by
  let m := (gA ![1, 0] / gA ![0, 1] + gB ![1, 0] / gB ![0, 1]) / 2
  rcases lt_or_gt_of_ne hne with hh | hh
  · have hmA : gA ![1, 0] / gA ![0, 1] < m := by dsimp [m]; linarith
    have hmB : m < gB ![1, 0] / gB ![0, 1] := by dsimp [m]; linarith
    have ha := (div_lt_iff₀ hA).mp hmA
    have hb := (lt_div_iff₀ hB).mp hmB
    refine ⟨![-1, m], ?_, ?_⟩
    · rw [two_coordinate_functional]
      linarith
    · rw [map_neg, two_coordinate_functional]
      linarith
  · have hmA : m < gA ![1, 0] / gA ![0, 1] := by dsimp [m]; linarith
    have hmB : gB ![1, 0] / gB ![0, 1] < m := by dsimp [m]; linarith
    have ha := (lt_div_iff₀ hA).mp hmA
    have hb := (div_lt_iff₀ hB).mp hmB
    refine ⟨![1, -m], ?_, ?_⟩
    · rw [two_coordinate_functional]
      linarith
    · rw [map_neg, two_coordinate_functional]
      linarith

/-- The two regular indifference-curve slopes coincide at interior efficient allocations.
Quasi-concavity is unnecessary for this necessary local condition. -/
theorem edgeworth_interior_tangency {e : Fin 2 → Fin 2 → ℝ} {he : ∀ h, 0 ≤ e h}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ} {x : Fin 2 → Fin 2 → ℝ}
    (hx : ExchangeEfficient (edgeworthEconomy e he u) x) (hi : ∀ h i, 0 < x h i)
    {gA gB : (Fin 2 → ℝ) →L[ℝ] ℝ} (hA : HasFDerivAt (u 0) gA (x 0))
    (hB : HasFDerivAt (u 1) gB (x 1)) (hA1 : 0 < gA ![0, 1]) (hB1 : 0 < gB ![0, 1]) :
    gA ![1, 0] / gA ![0, 1] = gB ![1, 0] / gB ![0, 1] := by
  by_contra hn
  obtain ⟨d, hd⟩ := unequal_slopes_common_direction hA1 hB1 hn
  exact edgeworth_no_common_improving_direction hx hi hA hB d hd

end Kreps.GeneralEquilibrium
