/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Two facts about functions of one variable

Used for the envelope theorem of Börgers, *An Introduction to the Theory of Mechanism Design*,
Proposition 11.4 (pp. 212-213).

* `envelope_countable`: if `U(r) - U(s) ≥ v(s) (r - s) - ε |r - s|` for all `s`, `r` close to a
  point, for every `ε > 0` and around every point of an open interval, then `U' = v` except in at
  most countably many points. The functions `U` that are the largest of a family with uniformly
  continuous derivatives have this property. For convex functions one can take `ε = 0`.
* `envelope_lipschitz_ftc`: a Lipschitz function is the integral of its derivative, in the form that
  the envelope theorem needs.
-/

namespace Borgers.DynamicDesign

open MeasureTheory

/-- The points `x` such that the values of `v` just to the right of `x` are bounded away from `v x`
from above are countable in number. -/
theorem envelope_countable_right (v : ℝ → ℝ) :
    {x | ∃ z, v x < z ∧ ∃ d, x < d ∧ ∀ y ∈ Set.Ioo x d, z ≤ v y}.Countable := by
  refine (Set.countable_iUnion fun p : ℚ =>
    countable_image_lt_image_Ioi_within (Set.Iio (p : ℝ)) v).mono ?_
  rintro x ⟨z, hz, d, hd, h⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hd
  exact Set.mem_iUnion.2 ⟨p, hp1, z, hz, fun y hy hxy => h y ⟨hxy, hy.trans hp2⟩⟩

theorem envelope_hasDerivWithinAt_right {U v : ℝ → ℝ} {x : ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s r, |s - x| < δ → |r - x| < δ →
      v s * (r - s) - ε * |r - s| ≤ U r - U s)
    (hx : ¬∃ z, v x < z ∧ ∃ d, x < d ∧ ∀ y ∈ Set.Ioo x d, z ≤ v y) :
    HasDerivWithinAt U (v x) (Set.Ici x) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hU⟩ := h (c / 4) (by positivity)
  have : ∃ y₀ ∈ Set.Ioo x (x + δ), v y₀ < v x + c / 4 := by
    by_contra hcon
    push Not at hcon
    exact hx ⟨v x + c / 4, by linarith, x + δ, by linarith, hcon⟩
  obtain ⟨y₀, hy₀, hv⟩ := this
  have hn : Set.Ico x y₀ ∈ nhdsWithin x (Set.Ici x) := Ico_mem_nhdsGE hy₀.1
  filter_upwards [hn] with y hy
  have ax : |x - x| < δ := by simpa using hδ
  have ay : |y - x| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2, hy₀.2]⟩
  have ay₀ : |y₀ - x| < δ := abs_lt.2 ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have h1 := hU x y ax ay
  have h2 := hU y x ay ax
  have h3 := hU y y₀ ay ay₀
  have h4 := hU y₀ y ay₀ ay
  rw [abs_of_nonneg (sub_nonneg.2 hy.1)] at h1
  rw [abs_of_nonpos (sub_nonpos.2 hy.1)] at h2
  rw [abs_of_pos (sub_pos.2 hy.2)] at h3
  rw [abs_of_neg (sub_neg.2 hy.2)] at h4
  have h5 : v y ≤ v y₀ + c / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) (sub_pos.2 hy.2)]
  have h6 : v y ≤ v x + 3 * c / 4 := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 hy.1)
  have h8 := mul_nonneg hc.le (sub_nonneg.2 hy.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1), smul_eq_mul, abs_le]
  constructor <;> nlinarith

/-- **Differentiability except at countably many points.** See the header of the module. -/
theorem envelope_countable {U v : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Set.Ioo a b, ∀ ε > 0, ∃ δ > 0, ∀ s r, |s - x| < δ → |r - x| < δ →
      v s * (r - s) - ε * |r - s| ≤ U r - U s) :
    {x ∈ Set.Ioo a b | ¬HasDerivAt U (v x) x}.Countable := by
  have c1 := envelope_countable_right v
  have c2 := (envelope_countable_right fun x => -v (-x)).preimage (neg_injective (G := ℝ))
  refine (c1.union c2).mono ?_
  rintro x ⟨hx, hd⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  refine hd ?_
  have d1 := envelope_hasDerivWithinAt_right (h x hx) hcon.1
  have d2 : HasDerivWithinAt (fun y => U (-y)) (-v (- -x)) (Set.Ici (-x)) (-x) := by
    refine envelope_hasDerivWithinAt_right (v := fun y => -v (-y)) (fun ε hε => ?_) hcon.2
    obtain ⟨δ, hδ, hU⟩ := h x hx ε hε
    refine ⟨δ, hδ, fun s r hs hr => ?_⟩
    have e : ∀ w : ℝ, |-w - x| = |w - -x| := fun w => by
      rw [← abs_neg]; congr 1; ring
    have := hU (-s) (-r) (by rwa [e]) (by rwa [e])
    have e2 : |-r - -s| = |r - s| := by rw [← abs_neg]; congr 1; ring
    rw [e2] at this
    linarith
  have d3 : HasDerivWithinAt U (v x) (Set.Iic x) x := by
    have hm : Set.MapsTo (fun y : ℝ => -y) (Set.Iic x) (Set.Ici (-x)) := fun y hy =>
      Set.mem_Ici.2 (neg_le_neg (Set.mem_Iic.1 hy))
    have := d2.comp x (hasDerivAt_neg' x).hasDerivWithinAt hm
    simpa [Function.comp_def] using this
  have := d3.union d1
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- A Lipschitz function `W` on `[a, b]` whose derivative is `w` wherever it exists in the open
interval is the integral of `w`. -/
theorem envelope_lipschitz_ftc {W w : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hL : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |W x - W y| ≤ L * |x - y|)
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ W x → deriv W x = w x) :
    AbsolutelyContinuousOnInterval W a b ∧ IntervalIntegrable w volume a b ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∫ s in x..y, w s = W y - W x := by
  have hlip : LipschitzOnWith L.toNNReal W (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact (hL x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
  have hac := hlip.absolutelyContinuousOnInterval
  have hae : ∀ᵐ x, x ∈ Set.Ioc a b → deriv W x = w x := by
    have h1 : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
    filter_upwards [hac.ae_differentiableAt, h1] with x hx hxb hm
    refine hd x ⟨hm.1, lt_of_le_of_ne hm.2 hxb⟩ (hx ?_)
    rw [Set.uIcc_of_le hab]
    exact Set.Ioc_subset_Icc_self hm
  have hi : IntervalIntegrable (deriv W) volume a b := hac.intervalIntegrable_deriv
  refine ⟨hac, ?_, fun x hx y hy => ?_⟩
  · refine hi.congr_ae ?_
    rw [Set.uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hae
  · have hsub : Set.uIcc x y ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact Set.uIcc_subset_Icc hx hy
    rw [← (hac.mono hsub).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hm
    exact (hs ⟨(le_min hx.1 hy.1).trans_lt hm.1, hm.2.trans (max_le hx.2 hy.2)⟩).symm

end Borgers.DynamicDesign
