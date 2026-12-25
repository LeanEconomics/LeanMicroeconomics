/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos
import BorgersScreening.BundlingMechanisms

/-!
# Bundling: the largest expected revenue

Börgers, Section 2.4, pp. 27-29. The book restricts the seller to three prices "only to make our
analysis easily tractable". This module shows that for the uniform distribution nothing is lost: no
incentive-compatible and individually rational direct mechanism, deterministic or random, earns more
than `(12 + 2√2)/27`, and a mechanism earns that much exactly when the buyer's utility is
`max(0, v_A - 2/3, v_B - 2/3, v_A + v_B - (4 - √2)/3)`, the utility from the prices (2.42).

The proof splits the square along the diagonal. In each half the revenue formula of
`BundlingMechanisms` is bounded row by row, using only that `u ≥ 0` and that `u` has slopes at most
one in each valuation; what remains is an integral of an explicit function of one variable.
-/

namespace Borgers.Screening

open MeasureTheory

/-- The bundle price of (2.42), `(4 - √2)/3`. -/
noncomputable def bundlingBundlePrice : ℝ := (4 - √2) / 3

/-- Bounds on `√2` used for the comparisons of prices. -/
theorem bundling_sqrt_bounds : 1.4142 < √2 ∧ √2 < 1.4143 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The bundle price lies strictly between `0.8619` and `0.8620` (Börgers, p. 28: about `0.862`). -/
theorem bundlingBundlePrice_bounds :
    0.8619 < bundlingBundlePrice ∧ bundlingBundlePrice < 0.862 := by
  have := bundling_sqrt_bounds
  unfold bundlingBundlePrice
  constructor <;> linarith [this.1, this.2]

/-- The buyer's utility from the prices (2.42). -/
noncomputable def bundlingOptimalUtility (x y : ℝ) : ℝ :=
  max 0 (max (max (x - 2 / 3) (y - 2 / 3)) (x + y - bundlingBundlePrice))

/-- The threshold for the larger valuation above which a buyer with smaller valuation `y` buys. -/
noncomputable def bundlingCut (y : ℝ) : ℝ := min (2 / 3) (bundlingBundlePrice - y)

/-- The lower end of the part of a row on which the slope constraint is used. -/
noncomputable def bundlingLow (y : ℝ) : ℝ := max y (bundlingCut y)

/-- The utility from the prices (2.42) when `v_A = x` is at least `v_B = y`. -/
theorem bundlingOptimalUtility_eq {x y : ℝ} (hyx : y ≤ x) :
    bundlingOptimalUtility x y = max 0 (x - bundlingCut y) := by
  have hs := bundlingBundlePrice_bounds
  unfold bundlingOptimalUtility bundlingCut
  apply le_antisymm
  · refine max_le (le_max_left _ _) (max_le (max_le ?_ ?_) ?_)
    · exact le_max_of_le_right (by linarith [min_le_left (2 / 3) (bundlingBundlePrice - y)])
    · exact le_max_of_le_right (by linarith [min_le_left (2 / 3) (bundlingBundlePrice - y)])
    · exact le_max_of_le_right (by linarith [min_le_right (2 / 3) (bundlingBundlePrice - y)])
  · refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
    rcases min_choice (2 / 3) (bundlingBundlePrice - y) with h | h <;> rw [h]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (by linarith)

/-- The utility from the prices (2.42) is symmetric in the two goods. -/
theorem bundlingOptimalUtility_symm (x y : ℝ) :
    bundlingOptimalUtility x y = bundlingOptimalUtility y x := by
  unfold bundlingOptimalUtility
  rw [max_comm (x - 2 / 3), add_comm x y]

/-- The utility from the prices (2.42) where the buyer buys good `A` only. -/
theorem bundlingOptimalUtility_A {a b : ℝ} (h1 : 2 / 3 ≤ a) (h2 : b ≤ bundlingBundlePrice - 2 / 3) :
    bundlingOptimalUtility a b = a - 2 / 3 := by
  have hs := bundlingBundlePrice_bounds
  refine le_antisymm (max_le (by linarith) (max_le (max_le le_rfl (by linarith)) (by linarith))) ?_
  exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))

/-- The utility from the prices (2.42) where the buyer buys both goods. -/
theorem bundlingOptimalUtility_both {a b : ℝ} (h1 : bundlingBundlePrice - 2 / 3 ≤ a)
    (h2 : bundlingBundlePrice - 2 / 3 ≤ b) (h3 : bundlingBundlePrice ≤ a + b) :
    bundlingOptimalUtility a b = a + b - bundlingBundlePrice := by
  refine le_antisymm (max_le (by linarith) (max_le (max_le (by linarith) (by linarith)) le_rfl)) ?_
  exact le_max_of_le_right (le_max_right _ _)

/-- The utility from the prices (2.42) where the buyer buys nothing. -/
theorem bundlingOptimalUtility_none {a b : ℝ} (h1 : a ≤ 2 / 3) (h2 : b ≤ 2 / 3)
    (h3 : a + b ≤ bundlingBundlePrice) : bundlingOptimalUtility a b = 0 :=
  max_eq_left (max_le (max_le (by linarith) (by linarith)) (by linarith))

/-- The utility from the prices (2.42) is continuous. -/
theorem bundlingOptimalUtility_continuous :
    Continuous fun v : ℝ × ℝ => bundlingOptimalUtility v.1 v.2 := by
  unfold bundlingOptimalUtility
  fun_prop

/-- Position of the threshold in a row. -/
theorem bundlingLow_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bundlingLow y ∈ Set.Icc y 1 :=
  ⟨le_max_left _ _, max_le hy.2 ((min_le_left _ _).trans (by norm_num))⟩

/-- **The bound for one row.** For a nonnegative `V` on `[y, 1]` with slope at most one towards the
right end, `V(1) - 3 ∫_y^1 V` is at most its value when `V` is zero up to the threshold and has
slope one after it; and equality forces `V` to have that form. -/
theorem bundling_row {V : ℝ → ℝ} {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn V (Set.Icc y 1)) (h0 : ∀ x ∈ Set.Icc y 1, 0 ≤ V x)
    (h1 : ∀ x ∈ Set.Icc y 1, V 1 - V x ≤ 1 - x) :
    V 1 - 3 * ∫ x in y..1, V x ≤
        (1 - 3 * (1 - bundlingLow y)) * V 1 + 3 / 2 * (1 - bundlingLow y) ^ 2 ∧
    (V 1 - 3 * ∫ x in y..1, V x =
        (1 - 3 * (1 - bundlingLow y)) * V 1 + 3 / 2 * (1 - bundlingLow y) ^ 2 →
      (y < bundlingLow y → ∀ x ∈ Set.Icc y (bundlingLow y), V x = 0) ∧
      ∀ x ∈ Set.Icc (bundlingLow y) 1, V x = V 1 - (1 - x)) := by
  obtain ⟨hm1, hm2⟩ := bundlingLow_mem hy
  set m := bundlingLow y
  have c1 : ContinuousOn V (Set.Icc y m) := hc.mono (Set.Icc_subset_Icc_right hm2)
  have c2 : ContinuousOn V (Set.Icc m 1) := hc.mono (Set.Icc_subset_Icc_left hm1)
  have i1 : IntervalIntegrable V volume y m := c1.intervalIntegrable_of_Icc hm1
  have i2 : IntervalIntegrable V volume m 1 := c2.intervalIntegrable_of_Icc hm2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have hcl : Continuous fun x : ℝ => V 1 - (1 - x) := by fun_prop
  have hlin : ∫ x in m..1, (V 1 - (1 - x)) = (1 - m) * V 1 - (1 - m) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const,
      intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hdi : ∫ x in m..1, (V x - (V 1 - (1 - x))) =
      (∫ x in m..1, V x) - ((1 - m) * V 1 - (1 - m) ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub i2 (hcl.intervalIntegrable _ _), hlin]
  have n1 : 0 ≤ ∫ x in y..m, V x :=
    intervalIntegral.integral_nonneg hm1 fun x hx => h0 x ⟨hx.1, hx.2.trans hm2⟩
  have n2 : 0 ≤ ∫ x in m..1, (V x - (V 1 - (1 - x))) :=
    intervalIntegral.integral_nonneg hm2 fun x hx => by
      have := h1 x ⟨hm1.trans hx.1, hx.2⟩
      linarith
  refine ⟨by rw [← hsplit]; linarith, fun he => ?_⟩
  rw [← hsplit] at he
  have z1 : ∫ x in y..m, V x = 0 := by linarith
  have z2 : ∫ x in m..1, (V x - (V 1 - (1 - x))) = 0 := by linarith
  constructor
  · intro hlt x hx
    by_contra hne
    have := intervalIntegral.integral_pos hlt c1
      (fun z hz => h0 z ⟨hz.1.le, hz.2.trans hm2⟩)
      ⟨x, hx, lt_of_le_of_ne (h0 x ⟨hx.1, hx.2.trans hm2⟩) (Ne.symm hne)⟩
    linarith
  · intro x hx
    rcases hm2.eq_or_lt with h | hlt
    · have : x = 1 := le_antisymm hx.2 (h ▸ hx.1)
      rw [this]
      ring
    · by_contra hne
      have h3 : ∀ z ∈ Set.Icc m 1, 0 ≤ V z - (V 1 - (1 - z)) := fun z hz => by
        have := h1 z ⟨hm1.trans hz.1, hz.2⟩
        linarith
      have := intervalIntegral.integral_pos hlt (c2.sub hcl.continuousOn)
        (fun z hz => h3 z ⟨hz.1.le, hz.2⟩)
        ⟨x, hx, lt_of_le_of_ne (h3 x hx) (Ne.symm (sub_ne_zero.2 hne))⟩
      simp only [Pi.sub_apply] at this
      linarith

/-- The upper bound for a row after the slope constraint along the edge has been used; `h` is a
constant to be chosen. -/
noncomputable def bundlingRowBound (h y : ℝ) : ℝ :=
  (1 - 3 * (1 - bundlingLow y)) * (y - h) + 3 / 2 * (1 - bundlingLow y) ^ 2

/-- The integral of a quadratic polynomial. -/
theorem bundling_integral_quadratic (A B C a b : ℝ) :
    ∫ y in a..b, (A + B * y + C * y ^ 2) =
      A * (b - a) + B * (b ^ 2 - a ^ 2) / 2 + C * (b ^ 3 - a ^ 3) / 3 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun y : ℝ => A * y + B * y ^ 2 / 2 + C * y ^ 3 / 3) (A + B * x + C * x ^ 2) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul A).add
      (((hasDerivAt_pow 2 x).const_mul B).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul C).div_const 3)
    refine this.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The row bound is continuous. -/
theorem bundlingRowBound_continuous (h : ℝ) : Continuous (bundlingRowBound h) := by
  unfold bundlingRowBound bundlingLow bundlingCut
  fun_prop

/-- The integral of the row bound does not depend on the constant, and equals `(6 + √2)/27`. -/
theorem bundlingRowBound_integral (h : ℝ) :
    ∫ y in Set.Icc 0 1, bundlingRowBound h y = (6 + √2) / 27 := by
  have hs := bundlingBundlePrice_bounds
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := bundlingRowBound_continuous h
  set s := bundlingBundlePrice with hsdef
  have e1 : ∫ y in (0 : ℝ)..(s - 2 / 3), bundlingRowBound h y =
      ∫ y in (0 : ℝ)..(s - 2 / 3), (1 / 6 + 0 * y + 0 * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : bundlingLow y = 2 / 3 := by
      rw [bundlingLow, bundlingCut, min_eq_left (by linarith [hy.2]),
        max_eq_right (by linarith [hy.2])]
    simp only [bundlingRowBound]
    rw [h1]
    ring
  have e2 : ∫ y in (s - 2 / 3)..(s / 2), bundlingRowBound h y =
      ∫ y in (s - 2 / 3)..(s / 2), ((-(1 - 3 * (1 - s)) * h + 3 / 2 * (1 - s) ^ 2) +
        ((1 - 3 * (1 - s)) + 3 * h + 3 * (1 - s)) * y + (-3 + 3 / 2) * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : bundlingLow y = s - y := by
      rw [bundlingLow, bundlingCut, min_eq_right (by linarith [hy.1]),
        max_eq_right (by linarith [hy.2])]
    simp only [bundlingRowBound]
    rw [h1]
    ring
  have e3 : ∫ y in (s / 2)..1, bundlingRowBound h y =
      ∫ y in (s / 2)..1, ((2 * h + 3 / 2) + (-2 - 3 * h - 3) * y + (3 + 3 / 2) * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    have h1 : bundlingLow y = y :=
      max_eq_left ((min_le_right _ _).trans (by linarith [hy.1]))
    simp only [bundlingRowBound]
    rw [h1]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s / 2))
      (hc.intervalIntegrable (s / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s - 2 / 3))
      (hc.intervalIntegrable (s - 2 / 3) (s / 2)), e1, e2, e3, bundling_integral_quadratic,
    bundling_integral_quadratic, bundling_integral_quadratic, hsdef, bundlingBundlePrice]
  linear_combination (√2 / 54 - 1 / 36 + h / 12) * hr

/-- The weight `1 - 3 (1 - bundlingLow y)` changes sign once, at `y = 2/3`. -/
theorem bundling_weight_sign (y : ℝ) :
    (y ≤ 2 / 3 → 1 - 3 * (1 - bundlingLow y) ≤ 0) ∧
      (2 / 3 ≤ y → 0 ≤ 1 - 3 * (1 - bundlingLow y)) := by
  constructor <;> intro h
  · have : bundlingLow y ≤ 2 / 3 := max_le h (min_le_left _ _)
    linarith
  · have : y ≤ bundlingLow y := le_max_left _ _
    linarith

/-- **The bound for one half of the square.** `U y x` is the buyer's utility when the smaller
valuation is `y` and the larger one is `x`. -/
theorem bundling_half {U : ℝ → ℝ → ℝ}
    (h0 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U y x)
    (h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, U y 1 - U y x ≤ 1 - x)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, y ≤ y' → U y' 1 - U y 1 ≤ y' - y)
    (hc : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (U y) (Set.Icc 0 1))
    (hi : IntegrableOn (fun y => U y 1 - 3 * ∫ x in y..1, U y x) (Set.Icc 0 1)) :
    ∫ y in Set.Icc 0 1, (U y 1 - 3 * ∫ x in y..1, U y x) ≤ (6 + √2) / 27 ∧
    (∫ y in Set.Icc 0 1, (U y 1 - 3 * ∫ x in y..1, U y x) = (6 + √2) / 27 →
      ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ x ∈ Set.Icc y 1,
        U y x = bundlingOptimalUtility x y) := by
  have hs := bundlingBundlePrice_bounds
  have h23 : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set h := 2 / 3 - U (2 / 3) 1 with hh
  have hrow := fun y (hy : y ∈ Set.Icc (0 : ℝ) 1) => bundling_row hy
    ((hc y hy).mono (Set.Icc_subset_Icc_left hy.1))
    (fun x hx => h0 y hy x ⟨hy.1.trans hx.1, hx.2⟩)
    (fun x hx => h1 y hy x ⟨hy.1.trans hx.1, hx.2⟩)
  have hk : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 - 3 * (1 - bundlingLow y)) * U y 1 ≤
      (1 - 3 * (1 - bundlingLow y)) * (y - h) := by
    intro y hy
    obtain ⟨w1, w2⟩ := bundling_weight_sign y
    rcases le_total y (2 / 3) with hle | hle
    · have := hg y hy _ h23 hle
      exact mul_le_mul_of_nonpos_left (by linarith) (w1 hle)
    · have := hg _ h23 y hy hle
      exact mul_le_mul_of_nonneg_left (by linarith) (w2 hle)
  have hle : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      U y 1 - 3 * ∫ x in y..1, U y x ≤ bundlingRowBound h y := fun y hy =>
    (hrow y hy).1.trans (add_le_add_left (hk y hy) _)
  have hBi : IntegrableOn (bundlingRowBound h) (Set.Icc 0 1) :=
    (bundlingRowBound_continuous h).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨(setIntegral_mono_on hi hBi measurableSet_Icc hle).trans
    (bundlingRowBound_integral h).le, fun he => ?_⟩
  have hae : ∀ {q : ℝ → Prop}, (∀ θ ∈ Set.Icc (0 : ℝ) 1, q θ) →
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q θ := fun h =>
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have hz0 : ∫ y in Set.Icc 0 1, (bundlingRowBound h y - (U y 1 - 3 * ∫ x in y..1, U y x)) = 0 := by
    rw [integral_sub hBi hi, he, bundlingRowBound_integral, sub_self]
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (hae fun y hy => sub_nonneg.2 (hle y hy)) (hBi.sub hi)).1 hz0
  -- in almost every row both estimates are equalities
  have hrows : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), y ∈ Set.Icc (0 : ℝ) 1 ∧
      (y < bundlingLow y → ∀ x ∈ Set.Icc y (bundlingLow y), U y x = 0) ∧
      (∀ x ∈ Set.Icc (bundlingLow y) 1, U y x = U y 1 - (1 - x)) ∧
      (1 - 3 * (1 - bundlingLow y)) * U y 1 = (1 - 3 * (1 - bundlingLow y)) * (y - h) := by
    filter_upwards [hz, hae fun y hy => hy] with y hy hy1
    simp only [Pi.zero_apply] at hy
    have e1 := (hrow y hy1).1
    have e2 := hk y hy1
    simp only [bundlingRowBound] at hy
    obtain ⟨r1, r2⟩ := (hrow y hy1).2 (by linarith)
    exact ⟨hy1, r1, r2, by linarith⟩
  -- the constant is determined by a row between `s - 2/3` and `s/2`
  have hconst : h = bundlingBundlePrice - 1 := by
    have hsub : Set.Ioo (bundlingBundlePrice - 2 / 3) (bundlingBundlePrice / 2) ⊆
        Set.Icc (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hrows' := ae_restrict_of_ae_restrict_of_subset hsub hrows
    have hne : (ae (volume.restrict (Set.Ioo (bundlingBundlePrice - 2 / 3)
        (bundlingBundlePrice / 2)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      linarith
    obtain ⟨y, ⟨hy, r1, r2, r3⟩, hy2⟩ :=
      (hrows'.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hl : bundlingLow y = bundlingBundlePrice - y := by
      rw [bundlingLow, bundlingCut, min_eq_right (by linarith [hy2.1]),
        max_eq_right (by linarith [hy2.2])]
    rw [hl] at r1 r2 r3
    have z := r1 (by linarith [hy2.2]) _ ⟨by linarith [hy2.2], le_rfl⟩
    have z2 := r2 _ ⟨le_rfl, by linarith [hy.1]⟩
    have hne : 1 - 3 * (1 - (bundlingBundlePrice - y)) ≠ 0 := by
      have := hy2.1
      intro h
      linarith
    have := mul_left_cancel₀ hne r3
    linarith
  have hn1 : ∀ᵐ y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), y ≠ 2 / 3 :=
    ae_restrict_of_ae (Measure.ae_ne volume (2 / 3))
  filter_upwards [hrows, hn1] with y ⟨hy, r1, r2, r3⟩ hy23 x hx
  rw [bundlingOptimalUtility_eq hx.1]
  rcases lt_or_ge y (bundlingCut y) with hlt | hge
  · have hl : bundlingLow y = bundlingCut y := max_eq_right hlt.le
    rw [hl] at r1 r2 r3
    have hcut1 : bundlingCut y ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have z := r1 hlt _ ⟨hlt.le, le_rfl⟩
    have z2 := r2 _ ⟨le_rfl, hcut1⟩
    rcases le_total x (bundlingCut y) with hxc | hxc
    · rw [r1 hlt x ⟨hx.1, hxc⟩, max_eq_left (by linarith)]
    · rw [r2 x ⟨hxc, hx.2⟩, max_eq_right (by linarith)]
      linarith
  · have hl : bundlingLow y = y := max_eq_left hge
    have hcut : bundlingCut y = bundlingBundlePrice - y := by
      refine min_eq_right ?_
      by_contra hcon
      push Not at hcon
      have h2 : bundlingCut y = 2 / 3 := min_eq_left hcon.le
      linarith
    rw [hl] at r2 r3
    rw [hcut] at hge ⊢
    have hne : 1 - 3 * (1 - y) ≠ 0 := by
      intro h
      exact hy23 (by linarith)
    have := mul_left_cancel₀ hne r3
    rw [r2 x hx, max_eq_right (by linarith [hx.1])]
    linarith

/-- For the utility from the prices (2.42) the bound for one half of the square is attained. -/
theorem bundling_half_optimal :
    ∫ y in Set.Icc 0 1, (bundlingOptimalUtility 1 y -
      3 * ∫ x in y..1, bundlingOptimalUtility x y) = (6 + √2) / 27 := by
  have hs := bundlingBundlePrice_bounds
  rw [← bundlingRowBound_integral (bundlingBundlePrice - 1)]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hg : bundlingOptimalUtility 1 y = 1 - bundlingCut y := by
    rw [bundlingOptimalUtility_eq hy.2]
    refine max_eq_right ?_
    linarith [min_le_left (2 / 3) (bundlingBundlePrice - y), show bundlingCut y ≤ 2 / 3 from
      min_le_left _ _]
  have hcV : Continuous fun x => bundlingOptimalUtility x y :=
    bundlingOptimalUtility_continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, y))
  have hcut1 : bundlingCut y ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hupper : ∀ b, y ≤ b → bundlingCut y ≤ b → b ≤ 1 → ∫ x in b..1, bundlingOptimalUtility x y =
      -bundlingCut y * (1 - b) + (1 - b ^ 2) / 2 := by
    intro b hyb hb hb1
    have h1 : ∫ x in b..1, bundlingOptimalUtility x y =
        ∫ x in b..1, (-bundlingCut y + 1 * x + 0 * x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hb1] at hx
      rw [bundlingOptimalUtility_eq (hyb.trans hx.1), max_eq_right (by linarith [hx.1])]
      ring
    rw [h1, bundling_integral_quadratic]
    ring
  rw [hg]
  rcases lt_or_ge y (bundlingCut y) with hlt | hge
  · have hl : bundlingLow y = bundlingCut y := max_eq_right hlt.le
    have h1 : ∫ x in y..bundlingCut y, bundlingOptimalUtility x y =
        ∫ _ in y..bundlingCut y, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hlt.le] at hx
      rw [bundlingOptimalUtility_eq hx.1, max_eq_left (by linarith [hx.2])]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcV.intervalIntegrable y
      (bundlingCut y)) (hcV.intervalIntegrable (bundlingCut y) 1), h1,
      intervalIntegral.integral_zero, hupper _ hlt.le le_rfl hcut1, bundlingRowBound, hl]
    rcases min_choice (2 / 3) (bundlingBundlePrice - y) with h | h
    · rw [show bundlingCut y = 2 / 3 from h]
      ring
    · rw [show bundlingCut y = bundlingBundlePrice - y from h]
      ring
  · have hl : bundlingLow y = y := max_eq_left hge
    have hcut : bundlingCut y = bundlingBundlePrice - y := by
      refine min_eq_right ?_
      by_contra hcon
      push Not at hcon
      have h2 : bundlingCut y = 2 / 3 := min_eq_left hcon.le
      linarith
    rw [hupper y le_rfl hge hy.2, bundlingRowBound, hl, hcut]
    ring

/-- **Splitting the square along its diagonal.** Expected revenue is the sum
of the two half-square expressions bounded by `bundling_half`. -/
theorem bundling_revenue_split {m : BundlingMechanism} (h : m.IC) :
    IntegrableOn (fun y => m.u (1, y) - 3 * ∫ x in y..1, m.u (x, y)) (Set.Icc 0 1) ∧
    IntegrableOn (fun x => m.u (x, 1) - 3 * ∫ y in x..1, m.u (x, y)) (Set.Icc 0 1) ∧
    m.revenue = (∫ y in Set.Icc 0 1, (m.u (1, y) - 3 * ∫ x in y..1, m.u (x, y))) +
      ∫ x in Set.Icc 0 1, (m.u (x, 1) - 3 * ∫ y in x..1, m.u (x, y)) := by
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgA : IntegrableOn (fun y => m.u (1, y)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun y hy => ⟨h1m, hy⟩).integrableOn_compact isCompact_Icc
  have hgB : IntegrableOn (fun x => m.u (x, 1)) (Set.Icc 0 1) :=
    (h.continuousOn.comp (by fun_prop) fun x hx => ⟨hx, h1m⟩).integrableOn_compact isCompact_Icc
  have hui : IntegrableOn m.u bundlingSquare :=
    h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hA : MeasurableSet {v : ℝ × ℝ | v.2 ≤ v.1} := measurableSet_le measurable_snd measurable_fst
  unfold IntegrableOn at hui
  have hadd := integral_add_compl hA hui
  rw [bundling_measure] at hui hadd
  rw [← integral_indicator hA, ← integral_indicator hA.compl] at hadd
  have j1 := hui.indicator hA
  have j2 := hui.indicator hA.compl
  have hae : ∀ {q : ℝ → Prop}, (∀ θ ∈ Set.Icc (0 : ℝ) 1, q θ) →
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q θ := fun h =>
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)
  have r1 : (fun y => ∫ x in Set.Icc 0 1, Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1} m.u (x, y))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun y => ∫ x in y..1, m.u (x, y) := by
    refine hae fun y hy => ?_
    have e : (fun x => Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1} m.u (x, y)) =
        Set.indicator (Set.Ici y) fun x => m.u (x, y) := by
      funext x
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
    have h2 : Set.Ici y ∩ Set.Icc 0 1 = Set.Icc y 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hy.1.trans hz.1, hz.2⟩⟩
    beta_reduce
    rw [e, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, h2,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.2]
  have r2 : (fun x => ∫ y in Set.Icc 0 1, Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1}ᶜ m.u (x, y))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x => ∫ y in x..1, m.u (x, y) := by
    refine hae fun x hx => ?_
    have e : (fun y => Set.indicator {v : ℝ × ℝ | v.2 ≤ v.1}ᶜ m.u (x, y)) =
        Set.indicator (Set.Ioi x) fun y => m.u (x, y) := by
      funext y
      simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Ioi, not_le]
    have h2 : Set.Ioi x ∩ Set.Icc 0 1 = Set.Ioc x 1 := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hx.1.trans (le_of_lt hz.1), hz.2⟩⟩
    beta_reduce
    rw [e, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, h2,
      ← intervalIntegral.integral_of_le hx.2]
  have k1 : IntegrableOn (fun y => ∫ x in y..1, m.u (x, y)) (Set.Icc 0 1) :=
    j1.integral_prod_right.congr r1
  have k2 : IntegrableOn (fun x => ∫ y in x..1, m.u (x, y)) (Set.Icc 0 1) :=
    j2.integral_prod_left.congr r2
  refine ⟨hgA.sub (k1.const_mul 3), hgB.sub (k2.const_mul 3), ?_⟩
  rw [bundling_revenue_eq h, integral_sub hgA (k1.const_mul 3), integral_sub hgB (k2.const_mul 3),
    integral_const_mul, integral_const_mul, bundling_measure, ← hadd, integral_prod_symm _ j1,
    integral_prod _ j2, integral_congr_ae r1, integral_congr_ae r2]
  ring

/-- **The optimal revenue among all mechanisms** (compare Börgers, pp. 27-28, who restricts the
seller to three prices without claiming that this is without loss). Every incentive-compatible and
individually rational direct mechanism, random or not, has expected revenue at most
`(12 + 2√2)/27`, and it attains this value if and only if the buyer's utility is
`max(0, v_A - 2/3, v_B - 2/3, v_A + v_B - (4 - √2)/3)` at every valuation. -/
theorem claim_2_4_optimal_all_mechanisms {m : BundlingMechanism} (h : m.IC) (hIR : m.IR) :
    m.revenue ≤ (12 + 2 * √2) / 27 ∧
      (m.revenue = (12 + 2 * √2) / 27 ↔
        ∀ v ∈ bundlingSquare, m.u v = bundlingOptimalUtility v.1 v.2) := by
  have hs := bundlingBundlePrice_bounds
  obtain ⟨i1, i2, hsplit⟩ := bundling_revenue_split h
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have cA : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun x => m.u (x, y)) (Set.Icc 0 1) :=
    fun y hy => h.continuousOn.comp (by fun_prop) fun x hx => ⟨hx, hy⟩
  have cB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun y => m.u (x, y)) (Set.Icc 0 1) :=
    fun x hx => h.continuousOn.comp (by fun_prop) fun y hy => ⟨hx, hy⟩
  obtain ⟨b1, e1⟩ := bundling_half (U := fun y x => m.u (x, y))
    (fun y hy x hx => hIR _ ⟨hx, hy⟩) (fun y hy x hx => (h.lipA hx h1m hy hx.2).2)
    (fun y hy y' hy' hyy => (h.lipB h1m hy hy' hyy).2) cA i1
  obtain ⟨b2, e2⟩ := bundling_half (U := fun x y => m.u (x, y))
    (fun x hx y hy => hIR _ ⟨hx, hy⟩) (fun x hx y hy => (h.lipB hx hy h1m hy.2).2)
    (fun x hx x' hx' hxx => (h.lipA hx hx' h1m hxx).2) cB i2
  refine ⟨by rw [hsplit]; linarith, fun he => ?_, fun hu => ?_⟩
  · rw [hsplit] at he
    have f1 := e1 (by linarith)
    have f2 := e2 (by linarith)
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < x → ∀ y ∈ Set.Icc 0 x,
        m.u (x, y) = bundlingOptimalUtility x y := by
      intro x hx hx0 y hy
      have hsub : Set.Icc 0 x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hx.2
      refine Measure.eqOn_Icc_of_ae_eq volume hx0.ne ?_ ((cB x hx).mono hsub)
        (bundlingOptimalUtility_continuous.comp
          (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousOn hy
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub f1,
        ae_restrict_mem measurableSet_Icc] with z hz hz2
      exact hz x ⟨hz2.2, hx.2⟩
    have hpos' : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < y → ∀ x ∈ Set.Icc 0 y,
        m.u (x, y) = bundlingOptimalUtility x y := by
      intro y hy hy0 x hx
      have hsub : Set.Icc 0 y ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hy.2
      refine Measure.eqOn_Icc_of_ae_eq volume hy0.ne ?_ ((cA y hy).mono hsub)
        (bundlingOptimalUtility_continuous.comp
          (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn hx
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub f2,
        ae_restrict_mem measurableSet_Icc] with z hz hz2
      exact (hz y ⟨hz2.2, hy.2⟩).trans (bundlingOptimalUtility_symm _ _)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only at hx hy ⊢
    rcases hx.1.eq_or_lt with rfl | hx0
    · rcases hy.1.eq_or_lt with rfl | hy0
      · have g1 := hpos (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num) 0 ⟨le_rfl, by norm_num⟩
        have g2 := (h.lipA hx (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hy
          (by norm_num)).1
        have g3 := hIR (0, 0) ⟨hx, hy⟩
        have g4 : bundlingOptimalUtility (1 / 2) 0 = 0 :=
          max_eq_left (max_le (max_le (by norm_num) (by norm_num)) (by linarith))
        have g5 : bundlingOptimalUtility 0 0 = 0 :=
          max_eq_left (max_le (max_le (by norm_num) (by norm_num)) (by linarith))
        rw [g5]
        linarith
      · exact hpos' y hy hy0 0 ⟨le_rfl, hy.1⟩
    · rcases le_total y x with hyx | hyx
      · exact hpos x hx hx0 y ⟨hy.1, hyx⟩
      · exact hpos' y hy (hx0.trans_le hyx) x ⟨hx.1, hyx⟩
  · have g1 : ∫ y in Set.Icc 0 1, (m.u (1, y) - 3 * ∫ x in y..1, m.u (x, y)) =
        (6 + √2) / 27 := by
      rw [← bundling_half_optimal]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      rw [hu (1, y) ⟨h1m, hy⟩]
      congr 2
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hy.2] at hx
      exact hu (x, y) ⟨⟨hy.1.trans hx.1, hx.2⟩, hy⟩
    have g2 : ∫ x in Set.Icc 0 1, (m.u (x, 1) - 3 * ∫ y in x..1, m.u (x, y)) =
        (6 + √2) / 27 := by
      rw [← bundling_half_optimal]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      rw [hu (x, 1) ⟨hx, h1m⟩, bundlingOptimalUtility_symm x 1]
      congr 2
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hx.2] at hy
      exact (hu (x, y) ⟨hx, ⟨hx.1.trans hy.1, hy.2⟩⟩).trans (bundlingOptimalUtility_symm _ _)
    rw [hsplit, g1, g2]
    ring

end Borgers.Screening
