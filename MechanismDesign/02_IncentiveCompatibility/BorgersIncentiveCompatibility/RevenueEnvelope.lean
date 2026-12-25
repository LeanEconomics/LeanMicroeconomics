/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Order.Monotone

/-!
# An envelope theorem for suprema of convex functions on an interval

Tools for Proposition 5.8 (Börgers, *An Introduction to the Theory of Mechanism Design*, p. 109).
`W` is the value of a family of convex continuous functions `φ z` on `[0, 1]`, with `φ z` optimal at
`z`. No bound on slopes is assumed, so `W` need not be Lipschitz; it is continuous up to the end
points because it is convex and the family is continuous. Then `W 1 - W 0` is the integral of any
selection of subgradients of the optimal functions, in particular of their right derivatives.
-/

namespace Borgers.IncentiveCompatibility

/-- If `W` is differentiable with derivative `g` off a countable set and `σ (W r - c r)` is monotone
for `σ = 1` or `σ = -1`, then `g` is integrable. -/
theorem revenue_integrable_of_monotone {W g : ℝ → ℝ} {a b σ c : ℝ} (hab : a ≤ b) {C : Set ℝ}
    (hC : C.Countable) (hd : ∀ x ∈ Set.Ioo a b \ C, HasDerivAt W (g x) x) (hσ : σ * σ = 1)
    (hm : MonotoneOn (fun r => σ * (W r - c * r)) (Set.Icc a b)) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  rw [← Set.uIcc_of_le hab] at hm
  have h1 := ((hm.intervalIntegrable_deriv).const_mul σ).add
    (intervalIntegrable_const (c := c) (μ := MeasureTheory.volume))
  refine h1.congr_ae ?_
  rw [Set.uIoc_of_le hab]
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [(hC.union (Set.countable_singleton b)).ae_notMem MeasureTheory.volume]
    with x hx hxI
  have hxb : x ≠ b := fun h => hx (Or.inr h)
  have hxC : x ∉ C := fun h => hx (Or.inl h)
  have h2 := ((hd x ⟨⟨hxI.1, lt_of_le_of_ne hxI.2 hxb⟩, hxC⟩).sub
    ((hasDerivAt_id x).const_mul c)).const_mul σ
  have h3 : deriv (fun r => σ * (W r - c * r)) x = σ * (g x - c * 1) := h2.deriv
  simp only [h3]
  linear_combination (g x - c) * hσ

/-- A continuous function on `[0, 1]` is the integral of any selection of its subgradients at the
interior points. The selection may be unbounded near the end points. -/
theorem revenue_integral_of_subgradient {W g : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc 0 1))
    (hg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, W s + g s * (r - s) ≤ W r) :
    IntervalIntegrable g MeasureTheory.volume 0 1 ∧ ∫ s in (0 : ℝ)..1, g s = W 1 - W 0 := by
  have hsub : ∀ {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 :=
    fun h => Set.Ioo_subset_Icc_self h
  have hmono : MonotoneOn g (Set.Ioo 0 1) := by
    intro s hs r hr hsr
    rcases hsr.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h1 := hg s hs r (hsub hr)
    have h2 := hg r hr s (hsub hs)
    by_contra h
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) (sub_pos.2 hlt)]
  let C : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt g (Set.Ioo 0 1) x}
  have hC : C.Countable := hmono.countable_not_continuousWithinAt
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1 \ C, HasDerivAt W (g x) x := by
    rintro x ⟨hx, hxC⟩
    have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have hc : ContinuousAt g x := by
      by_contra h
      exact hxC ⟨hx, fun h' => h (h'.continuousAt hnhds)⟩
    have hc' : Filter.Tendsto g (nhdsWithin x {x}ᶜ) (nhds (g x)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmin := (tendsto_const_nhds (x := g x)).min hc'
    have hmax := (tendsto_const_nhds (x := g x)).max hc'
    rw [min_self] at hmin
    rw [max_self] at hmax
    rw [hasDerivAt_iff_tendsto_slope]
    have hev : ∀ᶠ r in nhdsWithin x {x}ᶜ,
        min (g x) (g r) ≤ slope W x r ∧ slope W x r ≤ max (g x) (g r) := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with r hr hne
      have h1 := hg x hx r (hsub hr)
      have h2 := hg r hr x (hsub hx)
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (show r ≠ x from hne) with hlt | hlt
      · have h3 : r - x < 0 := sub_neg.2 hlt
        refine ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_left _ _)⟩
        · rw [le_div_iff_of_neg h3]; linarith
        · rw [div_le_iff_of_neg h3]; linarith
      · have h3 : 0 < r - x := sub_pos.2 hlt
        refine ⟨(min_le_left _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩
        · rw [le_div_iff₀ h3]; linarith
        · rw [div_le_iff₀ h3]; linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax (hev.mono fun _ h => h.1)
      (hev.mono fun _ h => h.2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hI1 : IntervalIntegrable g MeasureTheory.volume 0 (1 / 2) := by
    refine revenue_integrable_of_monotone (σ := -1) (c := g (1 / 2)) (by norm_num) hC
      (fun x hx => hd x ⟨⟨hx.1.1, hx.1.2.trans hhalf.2⟩, hx.2⟩) (by norm_num) ?_
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hyI : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hlt, hy.2.trans_lt hhalf.2⟩
    have h1 := hg y hyI x ⟨hx.1, hx.2.trans hhalf.2.le⟩
    have h2 := hmono hyI hhalf hy.2
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hxy)]
  have hI2 : IntervalIntegrable g MeasureTheory.volume (1 / 2) 1 := by
    refine revenue_integrable_of_monotone (σ := 1) (c := g (1 / 2)) (by norm_num) hC
      (fun x hx => hd x ⟨⟨hhalf.1.trans hx.1.1, hx.1.2⟩, hx.2⟩) (by norm_num) ?_
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hhalf.1.trans_le hx.1, hlt.trans_le hy.2⟩
    have h1 := hg x hxI y ⟨hhalf.1.le.trans hy.1, hy.2⟩
    have h2 := hmono hhalf hxI hx.1
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hxy)]
  exact ⟨hI1.trans hI2, MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le W g
    zero_le_one hC hW hd (hI1.trans hI2)⟩

/-- The right derivative of a convex function on `[0, 1]` at an interior point is a subgradient. -/
theorem revenue_rightDeriv_subgradient {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {s r : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    f s + derivWithin f (Set.Ioi s) s * (r - s) ≤ f r := by
  have hsi : s ∈ interior (Set.Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  rcases lt_trichotomy s r with h | rfl | h
  · have h1 := hf.rightDeriv_le_slope_of_mem_interior hsi hr h
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp
  · have h1 := (hf.slope_le_leftDeriv_of_mem_interior hr hsi h).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hsi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- The upper envelope `W` of a family of convex continuous functions on `[0, 1]`, attained by `φ z`
at `z`, is convex and continuous on the closed interval. -/
theorem revenue_envelope_continuousOn {W : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hconv : ∀ z ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Icc 0 1) (φ z))
    (hcont : ∀ z ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (φ z) (Set.Icc 0 1))
    (heq : ∀ z ∈ Set.Icc (0 : ℝ) 1, φ z z = W z)
    (hle : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, φ z r ≤ W r) :
    ConvexOn ℝ (Set.Icc 0 1) W ∧ ContinuousOn W (Set.Icc 0 1) := by
  have hW : ConvexOn ℝ (Set.Icc 0 1) W := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    rw [← heq _ hz]
    exact ((hconv _ hz).2 hx hy ha hb hab).trans
      (add_le_add (smul_le_smul_of_nonneg_left (hle _ hz x hx) ha)
        (smul_le_smul_of_nonneg_left (hle _ hz y hy) hb))
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hchord : ∀ r ∈ Set.Icc (0 : ℝ) 1, W r ≤ (1 - r) * W 0 + r * W 1 := by
    intro r hr
    have h := hW.2 h0 h1 (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using h
  -- at an end point `W` lies between the optimal function there and the chord
  have hend : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 - x) * W 0 + x * W 1 = W x →
      ContinuousWithinAt W (Set.Icc 0 1) x := by
    intro x hx hxe
    have hl : Filter.Tendsto (φ x) (nhdsWithin x (Set.Icc 0 1)) (nhds (W x)) :=
      heq x hx ▸ hcont x hx x hx
    have hu : Filter.Tendsto (fun r : ℝ => (1 - r) * W 0 + r * W 1)
        (nhdsWithin x (Set.Icc 0 1)) (nhds (W x)) := by
      have h : Continuous fun r : ℝ => (1 - r) * W 0 + r * W 1 := by fun_prop
      exact hxe ▸ h.continuousWithinAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (eventually_nhdsWithin_of_forall fun r hr => hle x hx r hr)
      (eventually_nhdsWithin_of_forall hchord)
  refine ⟨hW, fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact hend 0 h0 (by ring)
  rcases hx.2.eq_or_lt with rfl | hx1
  · exact hend 1 h1 (by ring)
  have hi := hW.continuousOn_interior
  rw [interior_Icc] at hi
  exact (hi.continuousAt (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩)).continuousWithinAt

end Borgers.IncentiveCompatibility
