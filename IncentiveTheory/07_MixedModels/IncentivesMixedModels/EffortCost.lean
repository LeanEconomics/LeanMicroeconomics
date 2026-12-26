/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The disutility of effort in models of false moral hazard (Section 7.2.4)

Laffont and Martimort, p. 275: `ψ' > 0`, `ψ'' > 0`, `ψ''' ≥ 0`. Mimicking a less efficient type can
require a negative effort, so `ψ` has to be defined there. `EffortCost ψ ψ'` asks for a disutility
on the whole line whose derivative is nonnegative, increasing and convex. This covers the book's
assumptions on the line (`expEffort`) and also a disutility that is zero for `e ≤ 0`, where the
agent can always inflate the cost for free (`quadraticEffort`).
-/

namespace Incentives.MixedModels

/-- The disutility of effort `ψ` with derivative `ψ'` nonnegative, weakly increasing and convex on
the real line. -/
structure EffortCost (ψ ψ' : ℝ → ℝ) : Prop where
  deriv : ∀ e, HasDerivAt ψ (ψ' e) e
  nonneg : ∀ e, 0 ≤ ψ' e
  mono : Monotone ψ'
  convex : ConvexOn ℝ Set.univ ψ'

namespace EffortCost

variable {ψ ψ' : ℝ → ℝ}

theorem continuous_deriv (h : EffortCost ψ ψ') : Continuous ψ' :=
  continuousOn_univ.1 (h.convex.continuousOn isOpen_univ)

theorem monotone (h : EffortCost ψ ψ') : Monotone ψ :=
  monotone_of_hasDerivAt_nonneg h.deriv h.nonneg

/-- A marginal disutility that has started to increase keeps increasing strictly. -/
theorem lt_of_lt (h : EffortCost ψ ψ') {a b c : ℝ} (hab : ψ' a < ψ' b) (hbc : b < c) :
    ψ' b < ψ' c := by
  have hlt : a < b := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hab)
  have := h.convex.slope_mono_adjacent (Set.mem_univ a) (Set.mem_univ c) hlt hbc
  have h1 : 0 < (ψ' b - ψ' a) / (b - a) := div_pos (by linarith) (by linarith)
  have h2 := h1.trans_le this
  rw [div_pos_iff_of_pos_right (by linarith)] at h2
  linarith

/-- If the marginal disutility is lower somewhere than at `b`, it is lower at every point to the
left of `b`. -/
theorem lt_of_exists (h : EffortCost ψ ψ') {b c : ℝ} (ha : ∃ a, ψ' a < ψ' b) (hc : c < b) :
    ψ' c < ψ' b := by
  obtain ⟨a, ha⟩ := ha
  rcases lt_or_ge (ψ' a) (ψ' c) with h1 | h1
  · exact h.lt_of_lt h1 hc
  · exact h1.trans_lt ha

/-- Increments of the marginal disutility over intervals of length `d ≥ 0` increase. -/
theorem increment_mono (h : EffortCost ψ ψ') {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun e => ψ' e - ψ' (e - d) := by
  intro x y hxy
  rcases hd.eq_or_lt with rfl | hd
  · simp
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hD : 0 < y - x + d := by linarith
  have p1 : 0 ≤ (y - x) / (y - x + d) := div_nonneg (by linarith) hD.le
  have p2 : 0 ≤ d / (y - x + d) := div_nonneg hd.le hD.le
  have e3 : (y - x) / (y - x + d) + d / (y - x + d) = 1 := by field_simp
  have a1 := h.convex.2 (Set.mem_univ (x - d)) (Set.mem_univ y) p1 p2 e3
  have a2 := h.convex.2 (Set.mem_univ (x - d)) (Set.mem_univ y) p2 p1 (by rw [add_comm, e3])
  simp only [smul_eq_mul] at a1 a2
  have e1 : (y - x) / (y - x + d) * (x - d) + d / (y - x + d) * y = x := by
    field_simp; ring
  have e2 : d / (y - x + d) * (x - d) + (y - x) / (y - x + d) * y = y - d := by
    field_simp; ring
  rw [e1] at a1
  rw [e2] at a2
  have : (y - x) / (y - x + d) * (ψ' (x - d) + ψ' y) + d / (y - x + d) * (ψ' (x - d) + ψ' y) =
      ψ' (x - d) + ψ' y := by rw [← add_mul, e3, one_mul]
  simp only
  linarith

/-- For `0 ≤ ρ ≤ 1` the function `ψ'(e) - ρ ψ'(ρ e)` is increasing. -/
theorem scaled_mono (h : EffortCost ψ ψ') {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    MonotoneOn (fun e => ψ' e - ρ * ψ' (ρ * e)) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have k1 : ρ * x ≤ x := by nlinarith
  have k2 : ρ * (y - x) ≤ y - x := by nlinarith
  have s1 := h.increment_mono (d := ρ * (y - x)) (mul_nonneg h0.le (by linarith))
    (show ρ * y ≤ x + ρ * (y - x) by nlinarith)
  simp only [show ρ * y - ρ * (y - x) = ρ * x by ring, add_sub_cancel_right] at s1
  have s2 := h.mono (show x + ρ * (y - x) ≤ y by linarith)
  have s3 : 0 ≤ ψ' (ρ * y) - ψ' (ρ * x) :=
    sub_nonneg.2 (h.mono (mul_le_mul_of_nonneg_left hxy h0.le))
  simp only
  nlinarith

end EffortCost

/-- A function with an increasing derivative is minimal exactly where the derivative vanishes. -/
theorem min_iff_deriv_zero {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hm : Monotone f')
    (x : ℝ) : (∀ y, f x ≤ f y) ↔ f' x = 0 := by
  constructor
  · intro h
    exact IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall h) (hd x)
  · intro h0 y
    have hc : ConvexOn ℝ Set.univ f := by
      refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
      rwa [show deriv f = f' from funext fun x => (hd x).deriv]
    rcases lt_trichotomy x y with h | rfl | h
    · have := hc.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h (hd x)
      rw [h0, slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
      linarith
    · exact le_rfl
    · have := hc.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h (hd x)
      rw [h0, slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
      linarith

/-- A quadratic disutility `e²/2` for positive efforts and zero for negative ones. -/
theorem quadraticEffort : EffortCost (fun e => max e 0 ^ 2 / 2) (fun e => max e 0) where
  deriv := by
    intro e
    rcases lt_trichotomy e 0 with h | rfl | h
    · have : (fun e : ℝ => max e 0 ^ 2 / 2) =ᶠ[nhds e] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h] with x hx
        rw [max_eq_right hx.le]; norm_num
      rw [max_eq_right h.le]
      exact (hasDerivAt_const e (0 : ℝ)).congr_of_eventuallyEq this
    · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
      have hO : (fun x : ℝ => max (0 + x) 0 ^ 2 / 2 - max 0 0 ^ 2 / 2 - x • (0 : ℝ)) =O[nhds 0]
          fun x : ℝ => x ^ 2 := by
        refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
        simp only [zero_add, max_self, smul_zero, sub_zero, one_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (by simpa using div_nonneg (sq_nonneg (max x 0)) zero_le_two),
          abs_of_nonneg (sq_nonneg x)]
        rcases le_total x 0 with h | h
        · rw [max_eq_right h]; nlinarith [sq_nonneg x]
        · rw [max_eq_left h]; nlinarith [sq_nonneg x]
      exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
    · have : (fun e : ℝ => max e 0 ^ 2 / 2) =ᶠ[nhds e] fun e => e ^ 2 / 2 := by
        filter_upwards [lt_mem_nhds h] with x hx
        rw [max_eq_left hx.le]
      rw [max_eq_left h.le]
      refine HasDerivAt.congr_of_eventuallyEq ?_ this
      have := (hasDerivAt_pow 2 e).div_const 2
      refine this.congr_deriv ?_
      norm_num
  nonneg := fun e => le_max_right _ _
  mono := fun _ _ h => max_le_max_right 0 h
  convex := (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

/-- The exponential disutility `exp e - 1`: all derivatives are positive, as in the book. -/
theorem expEffort : EffortCost (fun e => Real.exp e - 1) Real.exp where
  deriv := fun e => (Real.hasDerivAt_exp e).sub_const 1
  nonneg := fun e => (Real.exp_pos e).le
  mono := Real.exp_monotone
  convex := convexOn_exp

end Incentives.MixedModels
