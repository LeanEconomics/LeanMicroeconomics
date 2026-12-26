/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.BidderNumberModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Problem 8.2: more bidders may bid less

Krishna, *Auction Theory*, p. 125. The result, `problem_8_2`, holds for every number `n ≥ 2` of
bidders: there is a value `x` in `(1/2, 1)` at which the equilibrium bid with `n + 1` bidders is
below the one with `n` bidders. The proof does not use numerical integration.

With `s_n = S_n^{(n-1)/n}` the bids are `x - ∫_r^x s_n(y) dy / s_n(x)`.

* `exists_lower_bid`: if the bids with `n + 1` bidders were at least as high for all values, then
  `∫_r^x s_{n+1} / ∫_r^x s_n` would be nondecreasing in `x` and at most `s_{n+1}(x) / s_n(x)`. So it
  suffices to find two points at which this fails.
* `lossWeight_drop`: the two points for `n = 2, 3`, from the slope of `s_{n+1} / s_n` at `r`.
* `lossWeight_gain`: a bound for `log (s_{n+1} / s_n)`, and `lossWeight_average`: the two points for
  `n ≥ 4`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The comparison -/

/-- If `s'(x) / s(x)` is below the ratio of the integrals of `s'` and `s` over an initial interval,
then at some point `z ≤ x` the bid of the form `z - ∫ s / s(z)` is higher for `s` than for `s'`. -/
theorem exists_lower_bid {s s' : ℝ → ℝ} (hs : ContinuousOn s (Set.Ioi 0))
    (hs' : ContinuousOn s' (Set.Ioi 0)) (h0 : ∀ t, 0 < s t) (h0' : ∀ t, 0 < s' t) {r x₀ x : ℝ}
    (hr : 0 < r) (hrx : r < x₀) (hx : x₀ ≤ x)
    (h : s' x * ∫ y in r..x₀, s y < s x * ∫ y in r..x₀, s' y) :
    ∃ z ∈ Set.Icc x₀ x, (∫ y in r..z, s y) / s z < (∫ y in r..z, s' y) / s' z := by
  by_contra hc
  push Not at hc
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioi 0) → ∀ z, 0 < z →
      IntervalIntegrable f volume r z := fun hf z hz =>
    (hf.mono fun t ht => (lt_min hr hz).trans_le ht.1).intervalIntegrable
  have hd : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioi 0) → ∀ z, 0 < z →
      HasDerivAt (fun z => ∫ y in r..z, f y) (f z) z := fun hf z hz =>
    intervalIntegral.integral_hasDerivAt_right (hint hf z hz)
      (hf.stronglyMeasurableAtFilter isOpen_Ioi z hz) (hf.continuousAt (Ioi_mem_nhds hz))
  have hpos : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioi 0) → (∀ t, 0 < f t) → ∀ z, r < z →
      0 < ∫ y in r..z, f y := fun hf hf0 z hz =>
    intervalIntegral.intervalIntegral_pos_of_pos_on (hint hf z (hr.trans hz)) (fun t _ => hf0 t) hz
  have hz : ∀ z ∈ Set.Icc x₀ x, 0 < z ∧ 0 < ∫ y in r..z, s y := fun z hz =>
    ⟨(hr.trans hrx).trans_le hz.1, hpos hs h0 z (hrx.trans_le hz.1)⟩
  have hmono : MonotoneOn (fun z => (∫ y in r..z, s' y) / ∫ y in r..z, s y) (Set.Icc x₀ x) := by
    have hdiv : ∀ z ∈ Set.Icc x₀ x, HasDerivAt (fun z => (∫ y in r..z, s' y) / ∫ y in r..z, s y)
        ((s' z * (∫ y in r..z, s y) - (∫ y in r..z, s' y) * s z) / (∫ y in r..z, s y) ^ 2) z :=
      fun z hzm => (hd hs' z (hz z hzm).1).div (hd hs z (hz z hzm).1) (hz z hzm).2.ne'
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hzm => (hdiv z hzm).continuousAt.continuousWithinAt)
      (fun z hzm => (hdiv z (interior_subset hzm)).differentiableAt.differentiableWithinAt)
      fun z hzm => ?_
    have hzm := interior_subset hzm
    rw [(hdiv z hzm).deriv]
    refine div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
    have := hc z hzm
    rw [div_le_div_iff₀ (h0' z) (h0 z)] at this
    linarith
  have h1 := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have h2 := hc x ⟨hx, le_rfl⟩
  simp only at h1
  have p0 := (hz x₀ ⟨le_rfl, hx⟩).2
  have p1 := (hz x ⟨hx, le_rfl⟩).2
  have hsx := h0 x
  rw [div_le_div_iff₀ (h0' x) (h0 x)] at h2
  rw [div_le_div_iff₀ p0 p1] at h1
  set P := ∫ y in r..x, s y
  set P' := ∫ y in r..x, s' y
  set R := ∫ y in r..x₀, s y
  set R' := ∫ y in r..x₀, s' y
  have h3 : s x * R' * P ≤ s' x * R * P := by
    calc s x * R' * P = s x * (R' * P) := by ring
      _ ≤ s x * (P' * R) := mul_le_mul_of_nonneg_left h1 hsx.le
      _ = P' * s x * R := by ring
      _ ≤ P * s' x * R := mul_le_mul_of_nonneg_right h2 p0.le
      _ = s' x * R * P := by ring
  exact absurd (le_of_mul_le_mul_right h3 p1) (not_le.2 h)

theorem continuousOn_lossWeight (n : ℝ) : ContinuousOn (lossWeight n) (Set.Ioi 0) := fun _ ht =>
  (continuousAt_lossWeight n (ne_of_gt ht)).continuousWithinAt

/-! ### Two and three bidders -/

/-- If `s_{n+1} / s_n` is lower at some `x` than at the reserve price, then it is lower than its
average over a short interval. -/
theorem lossWeight_drop {n m : ℝ} {x : ℝ} (hx : 1 / 2 < x)
    (h : lossWeight m x * lossWeight n (1 / 2) < lossWeight n x * lossWeight m (1 / 2)) :
    ∃ x₀, 1 / 2 < x₀ ∧ x₀ ≤ x ∧ lossWeight m x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y <
      lossWeight n x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight m y := by
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have c1 := (continuousAt_lossWeight n h2).const_mul (lossWeight m x)
  have c2 := (continuousAt_lossWeight m h2).const_mul (lossWeight n x)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (c1.eventually_lt c2 h)
  set x₀ := min x (1 / 2 + δ / 2) with hx₀
  have hx1 : 1 / 2 < x₀ := lt_min hx (by linarith)
  have hint : ∀ n, IntervalIntegrable (lossWeight n) volume (1 / 2) x₀ := fun n =>
    ((continuousOn_lossWeight n).mono fun t ht => by
      rw [Set.uIcc_of_le hx1.le] at ht
      exact lt_of_lt_of_le (by norm_num) ht.1).intervalIntegrable
  refine ⟨x₀, hx1, min_le_left _ _, ?_⟩
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← sub_pos,
    ← intervalIntegral.integral_sub ((hint m).const_mul _) ((hint n).const_mul _)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((hint m).const_mul _).sub ((hint n).const_mul _)) (fun t ht => sub_pos.2 (hd ?_)) hx1
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
  linarith [ht.2, min_le_right x (1 / 2 + δ / 2)]

/-- The logarithmic slope of `s_n` at `1/2`. -/
theorem hasDerivAt_log_lossWeight {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun t => (1 - 1 / n) * Real.log (sumExp n t)) (4 * (n - 1) *
      ((1 / 100 + 4 * Real.exp (-(19 / 10 * n))) / (1 / 10 + 2 * Real.exp (-(19 / 10 * n)))))
        (1 / 2) := by
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine (((hasDerivAt_sumExp n h2).log (sumExp_pos n _).ne').const_mul _).congr_deriv ?_
  have e1 : Real.exp (n / 10 * (1 - 1 / (1 / 2))) = Real.exp (-(n / 10)) := by congr 1; ring
  have e2 : Real.exp (2 * n * (1 - 1 / (1 / 2))) =
      Real.exp (-(n / 10)) * Real.exp (-(19 / 10 * n)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [sumExp, e1, e2]
  have p1 := Real.exp_pos (-(n / 10))
  have p2 := Real.exp_pos (-(19 / 10 * n))
  field_simp
  ring

/-- `s_{n+1} / s_n` falls just above the reserve price if the slopes at `1/2` are in the opposite
order. -/
theorem exists_drop {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (h : (m - 1) * ((1 / 100 + 4 * Real.exp (-(19 / 10 * m))) /
        (1 / 10 + 2 * Real.exp (-(19 / 10 * m)))) <
      (n - 1) * ((1 / 100 + 4 * Real.exp (-(19 / 10 * n))) /
        (1 / 10 + 2 * Real.exp (-(19 / 10 * n))))) :
    ∃ x, 1 / 2 < x ∧ x < 1 ∧
      lossWeight m x * lossWeight n (1 / 2) < lossWeight n x * lossWeight m (1 / 2) := by
  have hd := (hasDerivAt_log_lossWeight hm).sub (hasDerivAt_log_lossWeight hn)
  have hneg : 4 * (m - 1) * ((1 / 100 + 4 * Real.exp (-(19 / 10 * m))) /
      (1 / 10 + 2 * Real.exp (-(19 / 10 * m)))) - 4 * (n - 1) *
      ((1 / 100 + 4 * Real.exp (-(19 / 10 * n))) / (1 / 10 + 2 * Real.exp (-(19 / 10 * n)))) < 0 :=
    by linarith
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)
  have h2 : ∀ᶠ x in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), x ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨x, hx1, hx2⟩ := ((h1.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ioi _) =>
    ne_of_gt hx)).and h2).exists
  refine ⟨x, hx2.1, hx2.2, ?_⟩
  rw [slope_def_field, div_neg_iff] at hx1
  have hx3 := sub_pos.2 hx2.1
  have h3 := (hx1.resolve_left fun hc => absurd hc.2 (not_lt.2 hx3.le)).1
  simp only [Pi.sub_apply] at h3
  simp only [lossWeight, ← Real.exp_add]
  exact Real.exp_lt_exp.2 (by linarith)

/-- `e^{-19/10}` is between `0.14` and `0.16`. -/
theorem exp_nineteen_bounds : 14 / 100 < Real.exp (-(19 / 10)) ∧
    Real.exp (-(19 / 10)) < 16 / 100 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : Real.exp (-(19 / 10)) * (Real.exp 1 * Real.exp 1) = Real.exp (1 / 10) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : 1.1 ≤ Real.exp (1 / 10) := by
    have := Real.add_one_le_exp (1 / 10 : ℝ); norm_num at this ⊢; linarith
  have h4 : Real.exp (1 / 10) ≤ 10 / 9 := by
    have := Real.add_one_le_exp (-(1 / 10) : ℝ)
    rw [Real.exp_neg] at this
    have h5 : 9 / 10 ≤ (Real.exp (1 / 10))⁻¹ := by linarith
    have h6 := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h5
    norm_num at h6 ⊢
    exact h6
  have hw := Real.exp_pos (-(19 / 10))
  have h7 : 7.38 < Real.exp 1 * Real.exp 1 := by nlinarith
  have h8 : Real.exp 1 * Real.exp 1 < 7.39 := by nlinarith
  constructor <;> nlinarith

theorem exists_drop_two_three {n : ℝ} (hn : n = 2 ∨ n = 3) : ∃ x, 1 / 2 < x ∧ x < 1 ∧
    lossWeight (n + 1) x * lossWeight n (1 / 2) < lossWeight n x * lossWeight (n + 1) (1 / 2) := by
  obtain ⟨h1, h2⟩ := exp_nineteen_bounds
  have hw : ∀ m : ℕ, Real.exp (-(19 / 10 * (m : ℝ))) = Real.exp (-(19 / 10)) ^ m := fun m => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 := hw 2
  have e3 := hw 3
  have e4 := hw 4
  norm_num at e2 e3 e4
  set w := Real.exp (-(19 / 10)) with hwdef
  have hw2 : (14 / 100 : ℝ) ^ 2 < w ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
  have hw3 : (14 / 100 : ℝ) ^ 3 < w ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) three_ne_zero
  have hw3' : w ^ 3 < (16 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 (by linarith) three_ne_zero
  have hw4' : w ^ 4 < (16 / 100 : ℝ) ^ 4 := pow_lt_pow_left₀ h2 (by linarith) four_ne_zero
  have p2 : 0 < w ^ 2 := by positivity
  have p3 : 0 < w ^ 3 := by positivity
  have p4 : 0 < w ^ 4 := by positivity
  rcases hn with rfl | rfl
  · refine exists_drop (by norm_num) (by norm_num) ?_
    norm_num
    rw [e2, e3, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine exists_drop (by norm_num) (by norm_num) ?_
    norm_num
    rw [e3, e4, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### Four or more bidders -/

/-- `x ↦ x e^{-x}` is decreasing for `x ≥ 1`. -/
theorem mul_exp_neg_le {v₀ v : ℝ} (h1 : 1 ≤ v₀) (h : v₀ ≤ v) :
    v * Real.exp (-v) ≤ v₀ * Real.exp (-v₀) := by
  have h0 : 0 < v₀ := by linarith
  have h2 : v / v₀ ≤ Real.exp (v - v₀) := by
    refine le_trans ?_ (Real.add_one_le_exp (v - v₀))
    rw [div_le_iff₀ h0]
    nlinarith
  rw [div_le_iff₀ h0] at h2
  calc v * Real.exp (-v) ≤ Real.exp (v - v₀) * v₀ * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = v₀ * (Real.exp (v - v₀) * Real.exp (-v)) := by ring
    _ = v₀ * Real.exp (-v₀) := by rw [← Real.exp_add]; congr 2; ring

/-- `log 20` and `e^{-(5/2) log 20} = 20^{-5/2}`. -/
theorem log_twenty_bounds : 29956 / 10000 < Real.log 20 ∧ Real.log 20 < 29959 / 10000 ∧
    Real.exp (-(5 / 2 * Real.log 20)) < 1 / 1788 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e1 : Real.log 20 = Real.log 2 + Real.log 10 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e2 : 3 * Real.log 10 = 10 * Real.log 2 - Real.log (128 / 125) := by
    have h3 : Real.log ((10 : ℝ) ^ 3) = 3 * Real.log 10 := by rw [Real.log_pow]; norm_num
    have h4 : Real.log ((2 : ℝ) ^ 10) = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← h3, ← h4, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  have h4 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  norm_num at h3 h4
  refine ⟨by linarith, by linarith, ?_⟩
  have h5 : Real.exp (5 / 2 * Real.log 20) ^ 2 = 20 ^ 5 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (5 / 2 * Real.log 20) = ((5 : ℕ) : ℝ) * Real.log 20 := by
      push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h6 : 1788 < Real.exp (5 / 2 * Real.log 20) := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
    rw [h5]; norm_num
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) h6

/-- `log s_n(1/(1+a))`. -/
noncomputable def logWeight (n a : ℝ) : ℝ :=
  (1 - 1 / n) * (Real.log (1 / 10) + Real.log (1 + 20 * Real.exp (-(19 / 10 * n * a)))) -
    (n - 1) * a / 10

theorem lossWeight_eq {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    lossWeight n t = Real.exp (logWeight n (1 / t - 1)) := by
  have e : sumExp n t = 1 / 10 * (1 + 20 * Real.exp (-(19 / 10 * n * (1 / t - 1)))) *
      Real.exp (-(n * (1 / t - 1) / 10)) := by
    have e2 : Real.exp (2 * n * (1 - 1 / t)) = Real.exp (-(19 / 10 * n * (1 / t - 1))) *
        Real.exp (-(n * (1 / t - 1) / 10)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1 : n / 10 * (1 - 1 / t) = -(n * (1 / t - 1) / 10) := by ring
    rw [sumExp, e2, e1]; ring
  have hp : 0 < 1 + 20 * Real.exp (-(19 / 10 * n * (1 / t - 1))) := by positivity
  rw [lossWeight, e, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) hp.ne', Real.log_exp, logWeight]
  congr 1
  field_simp
  ring

/-- **The gain**: with `c = log 20 / (19 n / 10)`, where the two terms of `S_n` are equal, the
ratio `s_{n+1} / s_n` at `a ≥ 5c/2` exceeds the ratio at `c` by at least the given amount. -/
theorem lossWeight_gain {n : ℝ} (hn : 1 ≤ n) {a : ℝ}
    (ha : 5 / 2 * (Real.log 20 / (19 / 10 * n)) ≤ a) :
    (1 / n * (n / (n + 1) * (Real.log 20 / 2 - Real.log 20 ^ 2 / (8 * n)) - Real.log 2 / (n + 1) -
        50 * Real.log 20 * Real.exp (-(5 / 2 * Real.log 20))) -
          (a - Real.log 20 / (19 / 10 * n)) / 10) ≤
      (logWeight (n + 1) a - logWeight n a) -
        (logWeight (n + 1) (Real.log 20 / (19 / 10 * n)) -
          logWeight n (Real.log 20 / (19 / 10 * n))) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨hl1, hl2, -⟩ := log_twenty_bounds
  set l := Real.log 20 with hl
  set c := l / (19 / 10 * n) with hc
  have hc0 : 19 / 10 * n * c = l := by rw [hc]; field_simp
  have he : Real.exp (-l) = 1 / 20 := by
    rw [Real.exp_neg, hl, Real.exp_log (by norm_num)]; norm_num
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  -- the values at `c`
  have k1 : logWeight n c = (1 - 1 / n) * (Real.log (1 / 10) + Real.log 2) - (n - 1) * c / 10 := by
    rw [logWeight, hc0, he]; norm_num
  have k2 : Real.log (1 + 20 * Real.exp (-(19 / 10 * (n + 1) * c))) ≤
      Real.log 2 - l / n / 2 + (l / n) ^ 2 / 8 := by
    have e1 : 20 * Real.exp (-(19 / 10 * (n + 1) * c)) = Real.exp (-(l / n)) := by
      have : -(19 / 10 * (n + 1) * c) = -l + -(l / n) := by
        rw [hc]; field_simp; ring
      rw [this, Real.exp_add, he]; ring
    rw [e1]
    have h1 := Real.cosh_le_exp_half_sq (l / n / 2)
    rw [Real.cosh_eq] at h1
    have h2 : 1 + Real.exp (-(l / n)) ≤ 2 * Real.exp (-(l / n / 2) + (l / n / 2) ^ 2 / 2) := by
      have e2 : 1 + Real.exp (-(l / n)) = 2 * (Real.exp (-(l / n / 2)) *
          ((Real.exp (l / n / 2) + Real.exp (-(l / n / 2))) / 2)) := by
        have e3 : Real.exp (-(l / n / 2)) * Real.exp (l / n / 2) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have e4 : Real.exp (-(l / n / 2)) * Real.exp (-(l / n / 2)) = Real.exp (-(l / n)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← e4]; linear_combination -e3
      rw [e2, Real.exp_add]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(l / n / 2))).le
      linarith
    refine (Real.log_le_log (by positivity) h2).trans (le_of_eq ?_)
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- the values at `a`
  set η := 20 * Real.exp (-(19 / 10 * n * a)) with hη
  set η' := 20 * Real.exp (-(19 / 10 * (n + 1) * a)) with hη'
  have p1 : 0 < η := by positivity
  have p2 : 0 < η' := by positivity
  have k3 : η - η' ≤ 1 / n * (50 * l * Real.exp (-(5 / 2 * l))) := by
    have e1 : η' = η * Real.exp (-(19 / 10 * a)) := by
      rw [hη, hη', mul_assoc 20 (Real.exp _), ← Real.exp_add]; congr 2; ring
    have e2 := Real.add_one_le_exp (-(19 / 10 * a))
    have h1 : η - η' ≤ η * (19 / 10 * a) := by rw [e1]; nlinarith
    have h2 := mul_exp_neg_le (v₀ := 5 / 2 * l) (v := 19 / 10 * n * a) (by linarith) (by
      have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 19 / 10 * n)
      calc 5 / 2 * l = 19 / 10 * n * (5 / 2 * c) := by rw [← hc0]; ring
        _ ≤ _ := this)
    calc η - η' ≤ η * (19 / 10 * a) := h1
      _ = 1 / n * (20 * (19 / 10 * n * a * Real.exp (-(19 / 10 * n * a)))) := by
          rw [hη]; field_simp
      _ ≤ 1 / n * (20 * (5 / 2 * l * Real.exp (-(5 / 2 * l)))) := by gcongr
      _ = _ := by ring
  have k4 : Real.log (1 + η) - Real.log (1 + η') ≤ η - η' := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + η) / (1 + η') by positivity)
    have hle : η' ≤ η := by
      rw [hη, hη']
      have : -(19 / 10 * (n + 1) * a) ≤ -(19 / 10 * n * a) := by nlinarith
      gcongr
    have h2 : (1 + η) / (1 + η') - 1 ≤ η - η' := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have k5 : 0 ≤ Real.log (1 + η') := Real.log_nonneg (by linarith)
  have q1 : 1 - 1 / (n + 1) = n / (n + 1) := by field_simp; ring
  have q2 : 1 - 1 / n ≤ n / (n + 1) := by
    rw [← q1]
    have := one_div_le_one_div_of_le hn0 (by linarith : n ≤ n + 1)
    linarith
  have q3 : 0 ≤ 1 - 1 / n := by
    have : 1 / n ≤ 1 := by rw [div_le_one hn0]; exact hn
    linarith
  have k6 : -(1 / n * (50 * l * Real.exp (-(5 / 2 * l)))) ≤
      n / (n + 1) * Real.log (1 + η') - (1 - 1 / n) * Real.log (1 + η) := by
    have h1 := mul_le_mul_of_nonneg_right q2 k5
    have h2 := mul_le_mul_of_nonneg_left (k4.trans k3) q3
    have h3 : (1 - 1 / n) * (1 / n * (50 * l * Real.exp (-(5 / 2 * l)))) ≤
        1 / n * (50 * l * Real.exp (-(5 / 2 * l))) :=
      mul_le_of_le_one_left (by positivity) (by linarith [one_div_pos.2 hn0])
    nlinarith
  have k7 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ n / (n + 1))
  rw [k1]
  simp only [logWeight, q1]
  rw [← hη, ← hη']
  have e5 : (1 / n * (n / (n + 1) * (l / 2 - l ^ 2 / (8 * n)) - Real.log 2 / (n + 1) -
        50 * l * Real.exp (-(5 / 2 * l))) - (a - c) / 10) =
      -(1 / n * (50 * l * Real.exp (-(5 / 2 * l)))) - (a - c) / 10 -
        n / (n + 1) * (Real.log 2 - l / n / 2 + (l / n) ^ 2 / 8) + (1 - 1 / n) * Real.log 2 := by
    field_simp
    ring
  rw [e5]
  nlinarith

/-- An average with decreasing weights: `∫ s(y) (K - (a - a₀)) dy > 0` for `a = 1/y - 1`, if
`s(y) y² e^{q a}` is nondecreasing, and `K` exceeds the mean of `a - a₀` under the uniform
distribution on `[a₀, 1]`, or under the exponential distribution with the parameter `q`. -/
theorem weighted_average_pos {s : ℝ → ℝ} (hs : ContinuousOn s (Set.Ioi 0)) (h0 : ∀ t, 0 < s t)
    {q a₀ K : ℝ} (ha : 0 < a₀) (ha1 : a₀ < 1) (hK : 0 < K)
    (hM : MonotoneOn (fun y => s y * y ^ 2 * Real.exp (q * (1 / y - 1))) (Set.Ioi 0))
    (h : (q = 0 ∧ (1 - a₀) / 2 < K) ∨ (0 < q ∧ 1 / q < K)) :
    0 < ∫ y in (1 / 2 : ℝ)..1 / (1 + a₀), s y * (K - (1 / y - 1 - a₀)) := by
  set x₀ := 1 / (1 + a₀) with hx₀
  have hx1 : 1 / 2 < x₀ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hsub : Set.uIcc (1 / 2 : ℝ) x₀ ⊆ Set.Ioi 0 := fun y hy => by
    rw [Set.uIcc_of_le hx1.le] at hy
    exact lt_of_lt_of_le (by norm_num) hy.1
  have hinv : ContinuousOn (fun y : ℝ => 1 / y) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun y hy => ne_of_gt hy
  have hK' : ContinuousOn (fun y : ℝ => K - (1 / y - 1 - a₀)) (Set.Ioi 0) :=
    continuousOn_const.sub ((hinv.sub continuousOn_const).sub continuousOn_const)
  set M : ℝ → ℝ := fun y => s y * y ^ 2 * Real.exp (q * (1 / y - 1)) with hMdef
  -- the value at which the integrand changes sign
  set z := 1 / (1 + a₀ + K) with hz
  have hz0 : 0 < z := by positivity
  have hzi : 1 / z = 1 + a₀ + K := by rw [hz, one_div_one_div]
  have hc : 0 < M z := by have := h0 z; positivity
  set g : ℝ → ℝ := fun y => M z * (Real.exp (-(q * (1 / y - 1))) * (1 / y ^ 2) *
    (K - (1 / y - 1 - a₀))) with hg
  have hgc : ContinuousOn g (Set.Ioi 0) := by
    refine continuousOn_const.mul (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) hK')
    · exact ((continuousOn_const.mul (hinv.sub continuousOn_const)).neg).rexp
    · exact continuousOn_const.div (by fun_prop) fun y hy => (pow_pos hy 2).ne'
  have hle : ∫ y in (1 / 2 : ℝ)..x₀, g y ≤
      ∫ y in (1 / 2 : ℝ)..x₀, s y * (K - (1 / y - 1 - a₀)) := by
    refine intervalIntegral.integral_mono_on hx1.le (hgc.mono hsub).intervalIntegrable
      ((hs.mul hK').mono hsub).intervalIntegrable fun y hy => ?_
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have e : s y = M y * (Real.exp (-(q * (1 / y - 1))) * (1 / y ^ 2)) := by
      have h1 : Real.exp (q * (1 / y - 1)) * Real.exp (-(q * (1 / y - 1))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc s y = s y * (Real.exp (q * (1 / y - 1)) * Real.exp (-(q * (1 / y - 1)))) *
            (y ^ 2 * (1 / y ^ 2)) := by rw [h1]; field_simp
        _ = _ := by simp only [hMdef]; ring
    have hw : 0 < Real.exp (-(q * (1 / y - 1))) * (1 / y ^ 2) := by positivity
    have key : 0 ≤ (M y - M z) * (K - (1 / y - 1 - a₀)) := by
      rcases le_total y z with h1 | h1
      · have h2 := one_div_le_one_div_of_le hy0 h1
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hM hy0 hz0 h1)) (by linarith)
      · have h2 := one_div_le_one_div_of_le hz0 h1
        exact mul_nonneg (sub_nonneg.2 (hM hz0 hy0 h1)) (by linarith)
    have h3 := mul_nonneg hw.le key
    rw [e]
    simp only [hg]
    nlinarith
  refine lt_of_lt_of_le ?_ hle
  have hu : ∀ y, 0 < y → HasDerivAt (fun y : ℝ => 1 / y - 1 - a₀) (-(1 / y ^ 2)) y := fun y hy => by
    have h1 := ((hasDerivAt_inv hy.ne').sub_const 1).sub_const a₀
    simp only [← one_div] at h1
    exact h1
  have hx₀i : 1 / x₀ = 1 + a₀ := by rw [hx₀, one_div_one_div]
  rcases h with ⟨hq, h⟩ | ⟨hq, h⟩
  · have hd : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) x₀, HasDerivAt (fun y => M z *
        ((1 / y - 1 - a₀) ^ 2 / 2 - K * (1 / y - 1 - a₀))) (g y) y := fun y hy => by
      have h1 := hu y (hsub hy)
      refine ((((h1.pow 2).div_const 2).sub (h1.const_mul K)).const_mul (M z)).congr_deriv ?_
      simp only [hg, hq, zero_mul, neg_zero, Real.exp_zero]
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.mono hsub).intervalIntegrable,
      hx₀i]
    have e : M z * ((1 + a₀ - 1 - a₀) ^ 2 / 2 - K * (1 + a₀ - 1 - a₀)) -
        M z * ((1 / (1 / 2) - 1 - a₀) ^ 2 / 2 - K * (1 / (1 / 2) - 1 - a₀)) =
        M z * ((1 - a₀) * (K - (1 - a₀) / 2)) := by ring
    rw [e]
    exact mul_pos hc (mul_pos (by linarith) (by linarith))
  · have hd : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) x₀, HasDerivAt (fun y => M z * Real.exp (-(q * a₀)) *
        (Real.exp (-(q * (1 / y - 1 - a₀))) * ((K - (1 / y - 1 - a₀) - 1 / q) / q))) (g y) y :=
      fun y hy => by
        have h1 := hu y (hsub hy)
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(q * (1 / y - 1 - a₀))))
            (Real.exp (-(q * (1 / y - 1 - a₀))) * -(q * -(1 / y ^ 2))) y :=
          (h1.const_mul q).fun_neg.exp
        have h3 := (((h1.const_sub K).sub_const (1 / q)).div_const q)
        refine ((h2.mul h3).const_mul (M z * Real.exp (-(q * a₀)))).congr_deriv ?_
        have e : Real.exp (-(q * (1 / y - 1))) =
            Real.exp (-(q * a₀)) * Real.exp (-(q * (1 / y - 1 - a₀))) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [hg]
        rw [e]
        set E := Real.exp (-(q * (1 / y - 1 - a₀)))
        set E' := Real.exp (-(q * a₀))
        have hy0 : y ≠ 0 := ne_of_gt (hsub hy)
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.mono hsub).intervalIntegrable,
      hx₀i, ← mul_sub]
    refine mul_pos (by positivity) ?_
    have e1 : 1 + a₀ - 1 - a₀ = 0 := by ring
    have e2 : (1 : ℝ) / (1 / 2) - 1 - a₀ = 1 - a₀ := by ring
    rw [e1, e2, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero, sub_pos]
    have hE : Real.exp (-(q * (1 - a₀))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq.le (by linarith)))
    have hE0 := Real.exp_pos (-(q * (1 - a₀)))
    have h1 : 0 < (K - 1 / q) / q := div_pos (by linarith) hq
    rcases le_total ((K - (1 - a₀) - 1 / q) / q) 0 with h2 | h2
    · exact (mul_nonpos_of_nonneg_of_nonpos hE0.le h2).trans_lt h1
    · refine (mul_le_of_le_one_left h2 hE).trans_lt ?_
      exact (div_lt_div_iff_of_pos_right hq).2 (by linarith)

theorem lossWeight_monotone {n : ℝ} (hn : 1 ≤ n) {q : ℝ} (hq : q = 0 ∨ q = (n - 1) / 10) :
    MonotoneOn (fun y => lossWeight n y * y ^ 2 * Real.exp (q * (1 / y - 1))) (Set.Ioi 0) := by
  have hn0 : 0 < n := by linarith
  have key : ∀ y, lossWeight n y * y ^ 2 * Real.exp (q * (1 / y - 1)) =
      Real.exp ((1 - 1 / n) * (Real.log (1 / 10) +
        Real.log (1 + 20 * Real.exp (-(19 / 10 * n * (1 / y - 1)))))) * y ^ 2 *
          Real.exp (-(((n - 1) / 10 - q) * (1 / y - 1))) := fun y => by
    set Q := (1 - 1 / n) * (Real.log (1 / 10) +
      Real.log (1 + 20 * Real.exp (-(19 / 10 * n * (1 / y - 1)))))
    have e : Real.exp (Q - (n - 1) * (1 / y - 1) / 10) * Real.exp (q * (1 / y - 1)) =
        Real.exp Q * Real.exp (-(((n - 1) / 10 - q) * (1 / y - 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [lossWeight_eq hn0.ne', logWeight]
    linear_combination y ^ 2 * e
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simp only [key]
  have h1 := one_div_le_one_div_of_le hx' hxy
  have h2 : 0 ≤ 1 - 1 / n := by
    have : 1 / n ≤ 1 := by rw [div_le_one hn0]; exact hn
    linarith
  have h3 : 0 ≤ (n - 1) / 10 - q := by
    rcases hq with rfl | rfl
    · linarith
    · linarith
  have h4 : -(19 / 10 * n * (1 / x - 1)) ≤ -(19 / 10 * n * (1 / y - 1)) := by
    have : 0 ≤ 19 / 10 * n := by positivity
    nlinarith
  have h5 : -(((n - 1) / 10 - q) * (1 / x - 1)) ≤ -(((n - 1) / 10 - q) * (1 / y - 1)) := by
    nlinarith
  gcongr

/-- A quadratic inequality, for `4 ≤ n ≤ 23`. -/
theorem average_bound_low {n l B : ℝ} (hn : 4 ≤ n) (h : n ≤ 23) (hl : 29956 / 10000 < l)
    (hB : 11774 / 1000 * n - 21355 / 1000 ≤ B) : (n + 1) * (n - 25 / 19 * l) / 2 < B := by
  have h1 : (n + 1) * (n - 25 / 19 * l) ≤ (n + 1) * (n - 394 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 := mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 h)
  nlinarith

/-- A quadratic inequality, for `n ≥ 24`. -/
theorem average_bound_high {n B : ℝ} (h : 24 ≤ n)
    (hB : 11774 / 1000 * n - 21355 / 1000 ≤ B) : n * (n + 1) * 1 < B * ((n - 1) / 10) := by
  have h1 := mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ (n - 1) / 10)
  have h2 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)
  nlinarith

/-- The two points for `n ≥ 4` bidders. -/
theorem lossWeight_average {n : ℝ} (hn : 4 ≤ n) (hn' : n ≤ 23 ∨ 24 ≤ n) :
    ∃ x₀ x, 1 / 2 < x₀ ∧ x₀ ≤ x ∧ x < 1 ∧
      lossWeight (n + 1) x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y <
        lossWeight n x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight (n + 1) y := by
  have hn0 : 0 < n := by linarith
  obtain ⟨hl1, hl2, hE⟩ := log_twenty_bounds
  have hlog := Real.log_two_lt_d9
  set l := Real.log 20 with hl
  set c := l / (19 / 10 * n) with hc
  have hc0 : 0 < c := by positivity
  have hnc : n * c = 10 / 19 * l := by rw [hc]; field_simp
  have hc1 : 5 / 2 * c < 1 := by nlinarith
  set T := 50 * l * Real.exp (-(5 / 2 * l)) with hT
  have hT1 : T < 8379 / 100000 := by
    have h1 : 50 * l * Real.exp (-(5 / 2 * l)) ≤ 50 * l * (1 / 1788) :=
      mul_le_mul_of_nonneg_left hE.le (by linarith)
    linarith
  set H := 1 / n * (n / (n + 1) * (l / 2 - l ^ 2 / (8 * n)) - Real.log 2 / (n + 1) - T) -
    3 / 2 * c / 10 with hH
  have hHn : n * (n + 1) * H = n * l / 2 - l ^ 2 / 8 - Real.log 2 - (n + 1) * T -
      (n + 1) * (3 / 38 * l) := by
    have e : n * (n + 1) * H = n * l / 2 - l ^ 2 / 8 - Real.log 2 - (n + 1) * T -
        (n + 1) * (3 / 20 * (n * c)) := by
      rw [hH]; field_simp; ring
    rw [e, hnc]; ring
  have hl3 : l ^ 2 < 8976 / 1000 := by nlinarith
  have hlow : 11774 / 1000 * n - 21355 / 1000 ≤ 10 * (n * (n + 1) * H) := by
    rw [hHn]
    have h1 := mul_le_mul_of_nonneg_left hl1.le hn0.le
    have h2 := mul_le_mul_of_nonneg_left hT1.le (by linarith : 0 ≤ n + 1)
    have h3 := mul_le_mul_of_nonneg_left hl2.le (by linarith : 0 ≤ n + 1)
    linarith
  have hH0 : 0 < 10 * H := by
    have h1 : 0 < n * (n + 1) * H := by nlinarith
    have h2 : 0 < n * (n + 1) := by positivity
    have := (mul_pos_iff_of_pos_left h2).1 h1
    linarith
  set x := 1 / (1 + c) with hx
  set x₀ := 1 / (1 + 5 / 2 * c) with hx₀
  have hx1 : 1 / 2 < x₀ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hxx : x₀ ≤ x := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hxl : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  refine ⟨x₀, x, hx1, hxx, hxl, ?_⟩
  -- the average
  have havg : 0 < ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y * (10 * H - (1 / y - 1 - 5 / 2 * c)) := by
    rcases hn' with h | h
    · refine weighted_average_pos (q := 0) (continuousOn_lossWeight n) (lossWeight_pos n)
        (by linarith) hc1 hH0 (lossWeight_monotone (by linarith) (Or.inl rfl)) (Or.inl ⟨rfl, ?_⟩)
      have h2 : 0 < n * (n + 1) := by positivity
      refine lt_of_mul_lt_mul_left ?_ h2.le
      have e : n * (n + 1) * ((1 - 5 / 2 * c) / 2) = (n + 1) * (n - 25 / 19 * l) / 2 := by
        have : n * (n + 1) * ((1 - 5 / 2 * c) / 2) = (n + 1) * (n - 5 / 2 * (n * c)) / 2 := by
          ring
        rw [this, hnc]; ring
      have e2 : n * (n + 1) * (10 * H) = 10 * (n * (n + 1) * H) := by ring
      rw [e, e2]
      exact average_bound_low hn h hl1 hlow
    · have hq : 0 < (n - 1) / 10 := by linarith
      refine weighted_average_pos (q := (n - 1) / 10) (continuousOn_lossWeight n)
        (lossWeight_pos n) (by linarith) hc1 hH0 (lossWeight_monotone (by linarith) (Or.inr rfl))
        (Or.inr ⟨hq, ?_⟩)
      rw [div_lt_iff₀ hq]
      have h2 : 0 < n * (n + 1) := by positivity
      refine lt_of_mul_lt_mul_left ?_ h2.le
      have h3 : n * (n + 1) * (10 * H * ((n - 1) / 10)) =
          10 * (n * (n + 1) * H) * ((n - 1) / 10) := by ring
      rw [h3]
      exact average_bound_high h hlow
  -- the ratio of the weights
  have hpt : ∀ y ∈ Set.Icc (1 / 2 : ℝ) x₀, lossWeight (n + 1) x / 10 *
      (lossWeight n y * (10 * H - (1 / y - 1 - 5 / 2 * c))) ≤
      lossWeight n x * lossWeight (n + 1) y - lossWeight (n + 1) x * lossWeight n y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hya : 5 / 2 * c ≤ 1 / y - 1 := by
      have h1 := one_div_le_one_div_of_le hy0 hy.2
      rw [hx₀, one_div_one_div] at h1
      linarith
    have hgain := lossWeight_gain (by linarith : 1 ≤ n) hya
    rw [← hl, ← hc, ← hT] at hgain
    have hxi : 1 / x - 1 = c := by rw [hx, one_div_one_div]; ring
    rw [lossWeight_eq hn0.ne', lossWeight_eq hn0.ne', lossWeight_eq (by linarith : n + 1 ≠ 0),
      lossWeight_eq (by linarith : n + 1 ≠ 0), hxi, ← Real.exp_add, ← Real.exp_add]
    set A := logWeight (n + 1) (1 / y - 1)
    set B := logWeight n (1 / y - 1)
    set A' := logWeight (n + 1) c
    set B' := logWeight n c
    have h1 := Real.add_one_le_exp (A - B - (A' - B'))
    have e : Real.exp (B' + A) = Real.exp (A' + B) * Real.exp (A - B - (A' - B')) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (10 * H - (1 / y - 1 - 5 / 2 * c)) / 10 ≤ A - B - (A' - B') := by
      refine le_trans (le_of_eq ?_) hgain
      rw [hH]; ring
    have h3 := Real.exp_pos (A' + B)
    have h4 := mul_le_mul_of_nonneg_left (show (10 * H - (1 / y - 1 - 5 / 2 * c)) / 10 ≤
      Real.exp (A - B - (A' - B')) - 1 by linarith) h3.le
    rw [e]
    calc Real.exp A' / 10 * (Real.exp B * (10 * H - (1 / y - 1 - 5 / 2 * c))) =
          Real.exp (A' + B) * ((10 * H - (1 / y - 1 - 5 / 2 * c)) / 10) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := h4
      _ = _ := by ring
  have hsub : Set.uIcc (1 / 2 : ℝ) x₀ ⊆ Set.Ioi 0 := fun y hy => by
    rw [Set.uIcc_of_le hx1.le] at hy
    exact lt_of_lt_of_le (by norm_num) hy.1
  have hint : ∀ n, IntervalIntegrable (lossWeight n) volume (1 / 2) x₀ := fun n =>
    ((continuousOn_lossWeight n).mono hsub).intervalIntegrable
  have hint2 : IntervalIntegrable (fun y => lossWeight n y *
      (10 * H - (1 / y - 1 - 5 / 2 * c))) volume (1 / 2) x₀ := by
    refine (((continuousOn_lossWeight n).mul ?_).mono hsub).intervalIntegrable
    exact continuousOn_const.sub (((continuousOn_const.div continuousOn_id fun y hy =>
      ne_of_gt hy).sub continuousOn_const).sub continuousOn_const)
  have hfin := intervalIntegral.integral_mono_on hx1.le (hint2.const_mul _)
    (((hint (n + 1)).const_mul (lossWeight n x)).sub
      ((hint n).const_mul (lossWeight (n + 1) x))) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hint (n + 1)).const_mul _) ((hint n).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hfin
  have := mul_pos (div_pos (lossWeight_pos (n + 1) x) (by norm_num : (0 : ℝ) < 10)) havg
  linarith

/-- **Problem 8.2** (Krishna, p. 125): an increase in the number of bidders may cause bids to
decrease. For **every** number `n = k + 2 ≥ 2` of bidders there is a value `x > r = 1/2` with
`β⁽ⁿ⁾(x, r) > β⁽ⁿ⁺¹⁾(x, r)`. -/
theorem problem_8_2 (k : ℕ) :
    ∃ x, 1 / 2 < x ∧ x < 1 ∧ numberBid (k + 1) x < numberBid k x := by
  set n : ℝ := ((k + 2 : ℕ) : ℝ) with hn
  have hn1 : ((k + 1 + 2 : ℕ) : ℝ) = n + 1 := by rw [hn]; push_cast; ring
  obtain ⟨x₀, x, h1, h2, h3, h4⟩ : ∃ x₀ x, 1 / 2 < x₀ ∧ x₀ ≤ x ∧ x < 1 ∧
      lossWeight (n + 1) x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight n y <
        lossWeight n x * ∫ y in (1 / 2 : ℝ)..x₀, lossWeight (n + 1) y := by
    rcases (by omega : k + 2 = 2 ∨ k + 2 = 3 ∨ (4 ≤ k + 2 ∧ (k + 2 ≤ 23 ∨ 24 ≤ k + 2))) with
      h | h | ⟨h, h'⟩
    · obtain ⟨x, h1, h2, h3⟩ := exists_drop_two_three (Or.inl (by rw [hn, h]; norm_num) :
        n = 2 ∨ n = 3)
      obtain ⟨x₀, h4, h5, h6⟩ := lossWeight_drop h1 h3
      exact ⟨x₀, x, h4, h5, h2, h6⟩
    · obtain ⟨x, h1, h2, h3⟩ := exists_drop_two_three (Or.inr (by rw [hn, h]; norm_num) :
        n = 2 ∨ n = 3)
      obtain ⟨x₀, h4, h5, h6⟩ := lossWeight_drop h1 h3
      exact ⟨x₀, x, h4, h5, h2, h6⟩
    · exact lossWeight_average (by rw [hn]; exact_mod_cast h)
        (h'.imp (fun h => by rw [hn]; exact_mod_cast h) fun h => by rw [hn]; exact_mod_cast h)
  obtain ⟨z, hz, h5⟩ := exists_lower_bid (continuousOn_lossWeight n)
    (continuousOn_lossWeight (n + 1)) (lossWeight_pos n) (lossWeight_pos (n + 1)) (by norm_num)
    h1 h2 h4
  have hz1 : 1 / 2 < z := h1.trans_le hz.1
  have hz2 : z < 1 := hz.2.trans_lt h3
  refine ⟨z, hz1, hz2, ?_⟩
  rw [(numberBid_eq (k + 1) hz1.le hz2).2, (numberBid_eq k hz1.le hz2).2, hn1, ← hn]
  linarith

end Krishna.Asymmetries
