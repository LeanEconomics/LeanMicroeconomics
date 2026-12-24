/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.UniformValues

/-!
# Problem 5.2: an optimal auction with asymmetric buyers

Krishna, *Auction Theory*, Problem 5.2 (pp. 80-81). Buyer 1's value is uniform on `[0, 1 + k]` and
buyer 2's value is uniform on `[0, 1 - k]`, where `0 ≤ k < 1`.

* `problem_5_2_revenue`: the expected revenue of the second-price auction with a reserve price `r`.
* `problem_5_2_a`: the optimal reserve price. There is a number `k*` between `0.41` and `0.42`, the
  root of `11k³ - 9k² - 3k + 2` in `[0, 1/2]`. For `k < k*` the reserve price `1/2` is optimal; for
  `k > k*` the reserve price `(1 + k)/2` is optimal, which excludes buyer 2. At `k*` both are.
* `problem_5_2_b`: the optimal auction. Buyer 1 gets the object if `x₁ ≥ (1 + k)/2` and
  `x₁ - x₂ ≥ k`, and pays `max {(1 + k)/2, x₂ + k}`; buyer 2 gets it if `x₂ ≥ (1 - k)/2` and
  `x₁ - x₂ < k`, and pays `max {(1 - k)/2, x₁ - k}`.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {k : ℝ}

/-- **Problem 5.2** (Krishna, p. 80): the distributions of the two values. -/
noncomputable def dist52 (h0 : 0 ≤ k) (h1 : k < 1) : Fin 2 → ValueDist :=
  ![ValueDist.uniformDist (1 + k) (by linarith), ValueDist.uniformDist (1 - k) (by linarith)]

theorem dist52_integrable (h0 : 0 ≤ k) (h1 : k < 1) (i : Fin 2) :
    Integrable (fun x => x) (dist52 h0 h1 i).law := by
  fin_cases i
  · exact uniformDist_integrable (by linarith : 0 < 1 + k)
  · exact uniformDist_integrable (by linarith : 0 < 1 - k)

theorem dist52_regular (h0 : 0 ≤ k) (h1 : k < 1) (i : Fin 2) : Regular (dist52 h0 h1 i) := by
  fin_cases i
  · exact uniformDist_regular (by linarith : 0 < 1 + k)
  · exact uniformDist_regular (by linarith : 0 < 1 - k)

/-- The expected revenue as a function of the reserve price. -/
noncomputable def revenue52 (k r : ℝ) : ℝ :=
  if r ≤ 1 - k then
    (4 * (1 - k) ^ 3 / 3 - (1 - k) ^ 2 - 4 * r ^ 3 / 3 + r ^ 2) / ((1 + k) * (1 - k)) +
      2 * k * (1 - k) / (1 + k)
  else if r ≤ 1 + k then r * (1 - r / (1 + k)) else 0

/-- **Problem 5.2.a** (Krishna, p. 81): the expected revenue of the second-price auction with the
reserve price `r`, in the equilibrium in which the buyers bid their values. For `r > 1 - k` it is
`r (1 - r / (1 + k))`, the revenue from an offer of `r` to buyer 1. -/
theorem problem_5_2_revenue (h0 : 0 ≤ k) (h1 : k < 1) {r : ℝ} (hr : 0 ≤ r) :
    (secondPrice (Fin 2) r).expRevenue (fun i => (dist52 h0 h1 i).law) (fun _ x => x) =
      revenue52 k r := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  set D₁ := ValueDist.uniformDist (1 + k) ha with hD₁
  set D₂ := ValueDist.uniformDist (1 - k) hb with hD₂
  rw [← secondPriceDirect_revenue (dist52_integrable h0 h1) hr,
    secondPriceDirect_expectedPayment (dist52_integrable h0 h1) hr, Fin.sum_univ_two]
  have e0 : (Finset.univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase 1 : Finset (Fin 2)) = {0} := by decide
  rw [e0, e1]
  simp only [Finset.prod_singleton]
  change ∫ z, virtualValue D₁ z * (if r ≤ z then D₂.F z else 0) ∂D₁.law +
    ∫ z, virtualValue D₂ z * (if r ≤ z then D₁.F z else 0) ∂D₂.law = _
  have hF₂ : ∀ z ∈ Set.Icc 0 (1 - k), D₂.F z = z / (1 - k) := fun z hz =>
    ValueDist.uniformDist_F hb hz
  have hF₁ : ∀ z ∈ Set.Icc 0 (1 + k), D₁.F z = z / (1 + k) := fun z hz =>
    ValueDist.uniformDist_F ha hz
  have hF₂' : ∀ z, 1 - k ≤ z → D₂.F z = 1 := fun z hz =>
    D₂.F_eq_one (EReal.coe_le_coe_iff.2 hz)
  -- the two expected payments as integrals over `[r, ω_i]`
  have hint : ∀ {w : ℝ} (hw : 0 < w) (F : ℝ → ℝ), ∫ z, virtualValue (ValueDist.uniformDist w hw) z *
      (if r ≤ z then F z else 0) ∂(ValueDist.uniformDist w hw).law =
        (∫ z in (0 : ℝ)..w, if r ≤ z then (2 * z - w) * F z else 0) / w := fun {w} hw F => by
    rw [integral_uniform]
    congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Set.uIoc_of_le hw.le] at hz
    rw [uniformDist_virtualValue hw hz]
    split_ifs <;> simp
  rw [hint ha, hint hb]
  have hzero : ∀ {w : ℝ} (F : ℝ → ℝ), 0 < w → w ≤ r →
      ∫ z in (0 : ℝ)..w, (if r ≤ z then (2 * z - w) * F z else 0) = 0 := fun {w} F hw hwr => by
    rw [intervalIntegral.integral_of_le hw.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
      simp only [not_le.2 (hz.2.trans_le hwr), ↓reduceIte]
  have hc₁ : Continuous fun z => (2 * z - (1 + k)) * D₂.F z :=
    ((continuous_const.mul continuous_id).sub continuous_const).mul D₂.F_continuous
  have hc₂ : Continuous fun z => (2 * z - (1 - k)) * D₁.F z :=
    ((continuous_const.mul continuous_id).sub continuous_const).mul D₁.F_continuous
  -- above `1 - k` buyer 1 faces the reserve price only
  have htop : ∀ {s}, 1 - k ≤ s → s ≤ 1 + k →
      ∫ z in s..(1 + k), (2 * z - (1 + k)) * D₂.F z = s * (1 + k) - s ^ 2 := fun {s} hs hs' => by
    have h : ∫ z in s..(1 + k), (2 * z - (1 + k)) * D₂.F z =
        ∫ z in s..(1 + k), (0 * z ^ 2 + 2 * z + -(1 + k)) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hs'] at hz
        rw [hF₂' z (hs.trans hz.1)]; ring
    rw [h, integral_quadratic]; ring
  rw [revenue52]
  split_ifs with hrb hra
  · have h2 : ∫ z in r..(1 - k), (2 * z - (1 + k)) * D₂.F z =
        ∫ z in r..(1 - k), (2 / (1 - k) * z ^ 2 + -((1 + k) / (1 - k)) * z + 0) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hrb] at hz
        rw [hF₂ z ⟨hr.trans hz.1, hz.2⟩]; field_simp; ring
    have h3 : ∫ z in r..(1 - k), (2 * z - (1 - k)) * D₁.F z =
        ∫ z in r..(1 - k), (2 / (1 + k) * z ^ 2 + -((1 - k) / (1 + k)) * z + 0) :=
      intervalIntegral.integral_congr fun z hz => by
        rw [Set.uIcc_of_le hrb] at hz
        rw [hF₁ z ⟨hr.trans hz.1, hz.2.trans (by linarith)⟩]; field_simp; ring
    rw [integral_cutoff hr (by linarith) hc₁, integral_cutoff hr hrb hc₂,
      ← intervalIntegral.integral_add_adjacent_intervals (hc₁.intervalIntegrable r (1 - k))
        (hc₁.intervalIntegrable (1 - k) (1 + k)), htop le_rfl (by linarith), h2, h3,
      integral_quadratic, integral_quadratic]
    field_simp
    ring
  · push Not at hrb
    rw [hzero _ hb hrb.le, integral_cutoff hr hra hc₁, htop hrb.le hra]
    field_simp
    ring
  · push Not at hrb hra
    rw [hzero _ ha hra.le, hzero _ hb hrb.le]
    simp

/-! ### Part a: the optimal reserve price -/

/-- `12 (1 + k)(1 - k)` times the difference between the revenues at the reserve prices `1/2` and
`(1 + k)/2`. -/
def poly52 (k : ℝ) : ℝ := 11 * k ^ 3 - 9 * k ^ 2 - 3 * k + 2

/-- The value of the first formula at `r = 1/2`. -/
noncomputable def value52 (k : ℝ) : ℝ :=
  ((1 - k) * (1 + 2 * k) / 3 + 1 / (12 * (1 - k))) / (1 + k)

theorem value52_sub (h0 : 0 ≤ k) (h1 : k < 1) :
    value52 k - (1 + k) / 4 = poly52 k / (12 * ((1 + k) * (1 - k))) := by
  have ha : (1 + k : ℝ) ≠ 0 := by linarith
  have hb : (1 - k : ℝ) ≠ 0 := by linarith
  rw [value52, poly52]
  field_simp
  ring

theorem value52_sub_revenue (h0 : 0 ≤ k) (h1 : k < 1) {r : ℝ} (hr : r ≤ 1 - k) :
    value52 k - revenue52 k r = (2 * r - 1) ^ 2 * (4 * r + 1) / (12 * ((1 + k) * (1 - k))) := by
  have ha : (1 + k : ℝ) ≠ 0 := by linarith
  have hb : (1 - k : ℝ) ≠ 0 := by linarith
  simp only [value52, revenue52, hr, ↓reduceIte]
  field_simp
  ring

theorem corner_sub_revenue {r : ℝ} (hr : 1 - k < r) (hr' : r ≤ 1 + k) :
    (1 + k) / 4 - revenue52 k r = (2 * r - (1 + k)) ^ 2 / (4 * (1 + k)) := by
  have ha : (1 + k : ℝ) ≠ 0 := by linarith
  simp only [revenue52, not_le.2 hr, hr', ↓reduceIte]
  field_simp
  ring

/-- With a reserve price above `1 - k` the revenue is at most `(1 + k)/4`, with equality only at
`(1 + k)/2`. -/
theorem revenue52_le_corner (h0 : 0 ≤ k) {r : ℝ} (hr : 1 - k < r) :
    revenue52 k r ≤ (1 + k) / 4 ∧ (r ≠ (1 + k) / 2 → revenue52 k r < (1 + k) / 4) := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  by_cases hr' : r ≤ 1 + k
  · have h := corner_sub_revenue hr hr'
    refine ⟨?_, fun hne => ?_⟩
    · have : 0 ≤ (2 * r - (1 + k)) ^ 2 / (4 * (1 + k)) := by positivity
      linarith
    · have h2 : 2 * r - (1 + k) ≠ 0 := fun h3 => hne (by linarith)
      have : 0 < (2 * r - (1 + k)) ^ 2 / (4 * (1 + k)) := by positivity
      linarith
  · have h : revenue52 k r = 0 := by simp only [revenue52, not_le.2 hr, hr', ↓reduceIte]
    rw [h]
    exact ⟨by positivity, fun _ => by positivity⟩

/-- With a reserve price of at most `1 - k` the revenue is at most `value52 k`, with equality only
at `1/2`. -/
theorem revenue52_le_value (h0 : 0 ≤ k) (h1 : k < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 - k) :
    revenue52 k r ≤ value52 k ∧ (r ≠ 1 / 2 → revenue52 k r < value52 k) := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  have h := value52_sub_revenue h0 h1 hr
  refine ⟨?_, fun hne => ?_⟩
  · have : 0 ≤ (2 * r - 1) ^ 2 * (4 * r + 1) / (12 * ((1 + k) * (1 - k))) := by positivity
    linarith
  · have h2 : 2 * r - 1 ≠ 0 := fun h3 => hne (by linarith)
    have : 0 < (2 * r - 1) ^ 2 * (4 * r + 1) / (12 * ((1 + k) * (1 - k))) := by positivity
    linarith

/-- If `k ≥ 1/2`, a reserve price of at most `1 - k` yields less than `(1 + k)/4`. -/
theorem revenue52_lt_corner (h0 : 1 / 2 ≤ k) (h1 : k < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 - k) :
    revenue52 k r < (1 + k) / 4 := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  have h2 : (1 + k) / 4 - revenue52 k r = (1 - 3 * k) ^ 2 / (4 * (1 + k)) +
      ((1 - k) - r) * (((1 - k) + r) - 4 / 3 * ((1 - k) ^ 2 + (1 - k) * r + r ^ 2)) /
        ((1 + k) * (1 - k)) := by
    simp only [revenue52, hr, ↓reduceIte]
    field_simp
    ring
  have h3 : 0 ≤ ((1 - k) + r) - 4 / 3 * ((1 - k) ^ 2 + (1 - k) * r + r ^ 2) := by
    nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ 1 / 2 - (1 - k)),
      mul_nonneg hr0 (by linarith : 0 ≤ 1 / 2 - r),
      mul_nonneg hb.le (by linarith : 0 ≤ 1 / 2 - r),
      mul_nonneg hr0 (by linarith : 0 ≤ 1 / 2 - (1 - k))]
  have h4 : 0 < (1 - 3 * k) ^ 2 / (4 * (1 + k)) := by
    have : 1 - 3 * k ≠ 0 := by linarith
    positivity
  have h5 : 0 ≤ ((1 - k) - r) * (((1 - k) + r) - 4 / 3 * ((1 - k) ^ 2 + (1 - k) * r + r ^ 2)) /
      ((1 + k) * (1 - k)) :=
    div_nonneg (mul_nonneg (by linarith) h3) (mul_pos ha hb).le
  linarith

/-- `r` is the only optimal reserve price, and the revenue is `v`. -/
def UniqueOptimal52 (k r v : ℝ) : Prop :=
  0 ≤ r ∧ revenue52 k r = v ∧ ∀ s, 0 ≤ s → s ≠ r → revenue52 k s < v

theorem optimal52_half (h0 : 0 ≤ k) (h1 : k ≤ 1 / 2) (hP : 0 < poly52 k) :
    UniqueOptimal52 k (1 / 2) (value52 k) := by
  have h1' : k < 1 := by linarith
  have hd : 0 < value52 k - (1 + k) / 4 := by
    rw [value52_sub h0 h1']
    have ha : (0 : ℝ) < 1 + k := by linarith
    have hb : (0 : ℝ) < 1 - k := by linarith
    positivity
  refine ⟨by norm_num, ?_, fun s hs hne => ?_⟩
  · have h := value52_sub_revenue h0 h1' (r := 1 / 2) (by linarith)
    norm_num at h
    norm_num
    linarith
  · rcases le_or_gt s (1 - k) with h | h
    · exact (revenue52_le_value h0 h1' hs h).2 hne
    · linarith [(revenue52_le_corner h0 h).1]

theorem revenue52_corner (h0 : 1 / 3 < k) : revenue52 k ((1 + k) / 2) = (1 + k) / 4 := by
  have h := corner_sub_revenue (k := k) (r := (1 + k) / 2) (by linarith) (by linarith)
  have h2 : 2 * ((1 + k) / 2) - (1 + k) = 0 := by ring
  rw [h2] at h
  norm_num at h
  linarith

theorem optimal52_corner (h0 : 1 / 3 < k) (h1 : k < 1) (hP : poly52 k < 0 ∨ 1 / 2 ≤ k) :
    UniqueOptimal52 k ((1 + k) / 2) ((1 + k) / 4) := by
  have h0' : 0 ≤ k := by linarith
  refine ⟨by linarith, revenue52_corner h0, fun s hs hne => ?_⟩
  rcases le_or_gt s (1 - k) with h | h
  · rcases hP with hP | hP
    · have hd : value52 k - (1 + k) / 4 < 0 := by
        rw [value52_sub h0' h1]
        exact div_neg_of_neg_of_pos hP
          (mul_pos (by norm_num) (mul_pos (by linarith) (by linarith)))
      linarith [(revenue52_le_value h0' h1 hs h).1]
    · exact revenue52_lt_corner hP h1 hs h
  · exact (revenue52_le_corner h0' h).2 hne

theorem poly52_strictAnti : StrictAntiOn poly52 (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h : poly52 x - poly52 y =
      (y - x) * (3 + 9 * (x + y) - 11 * (x ^ 2 + x * y + y ^ 2)) := by
    rw [poly52, poly52]; ring
  have h2 : 0 < 3 + 9 * (x + y) - 11 * (x ^ 2 + x * y + y ^ 2) := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.2 hx.2), mul_nonneg hy.1 (sub_nonneg.2 hy.2),
      mul_nonneg hx.1 (sub_nonneg.2 hy.2), mul_nonneg hy.1 (sub_nonneg.2 hx.2), hx.1, hy.1]
  have := mul_pos (sub_pos.2 hxy) h2
  linarith

/-- **Problem 5.2.a** (Krishna, p. 81). There is a number `k*` between `0.41` and `0.42`, the only
root of `11k³ - 9k² - 3k + 2` in `[0, 1/2]`, such that among all reserve prices `r ≥ 0`

* for `k < k*` the reserve price `1/2` is the only optimal one, and the expected revenue is
  `[(1 - k)(1 + 2k)/3 + 1/(12(1 - k))]/(1 + k)`;
* for `k > k*` the reserve price `(1 + k)/2` is the only optimal one, and the expected revenue is
  `(1 + k)/4`; buyer 2 then never wins if `k > 1/3`;
* for `k = k*` both are optimal. -/
theorem problem_5_2_a : ∃ k₀ ∈ Set.Ioo (0.41 : ℝ) 0.42, poly52 k₀ = 0 ∧
    (∀ k, 0 ≤ k → k < k₀ → UniqueOptimal52 k (1 / 2) (value52 k)) ∧
    (∀ k, k₀ < k → k < 1 → UniqueOptimal52 k ((1 + k) / 2) ((1 + k) / 4)) ∧
    revenue52 k₀ (1 / 2) = (1 + k₀) / 4 ∧ revenue52 k₀ ((1 + k₀) / 2) = (1 + k₀) / 4 ∧
    ∀ s, 0 ≤ s → revenue52 k₀ s ≤ (1 + k₀) / 4 := by
  have hcont : Continuous poly52 := by unfold poly52; fun_prop
  have hlo : 0 < poly52 0.41 := by norm_num [poly52]
  have hhi : poly52 0.42 < 0 := by norm_num [poly52]
  obtain ⟨k₀, hk₀, hz⟩ := intermediate_value_Icc' (by norm_num : (0.41 : ℝ) ≤ 0.42)
    hcont.continuousOn (Set.mem_Icc.2 ⟨hhi.le, hlo.le⟩)
  have h1 : (0.41 : ℝ) < k₀ := lt_of_le_of_ne hk₀.1 fun h => by rw [← h] at hz; exact hlo.ne' hz
  have h2 : k₀ < 0.42 := lt_of_le_of_ne hk₀.2 fun h => by rw [h] at hz; exact hhi.ne hz
  norm_num at h1 h2
  have hk0 : 0 ≤ k₀ := by linarith
  have hk1 : k₀ < 1 := by linarith
  have hv : value52 k₀ = (1 + k₀) / 4 := by
    have h := value52_sub hk0 hk1
    rw [hz, zero_div] at h
    linarith
  have hmem : k₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hk0, by linarith⟩
  refine ⟨k₀, ⟨by norm_num; exact h1, by norm_num; exact h2⟩, hz, fun k h0 hlt => ?_,
    fun k hlt h => ?_, ?_, revenue52_corner (by linarith), fun s hs => ?_⟩
  · refine optimal52_half h0 (by linarith) ?_
    rw [← hz]
    exact poly52_strictAnti ⟨h0, by linarith⟩ hmem hlt
  · refine optimal52_corner (by linarith) h ?_
    rcases le_or_gt (1 / 2) k with h3 | h3
    · exact Or.inr h3
    · left
      rw [← hz]
      exact poly52_strictAnti hmem ⟨by linarith, h3.le⟩ hlt
  · have h := value52_sub_revenue hk0 hk1 (r := 1 / 2) (by linarith)
    norm_num at h
    norm_num
    linarith
  · rcases le_or_gt s (1 - k₀) with h | h
    · exact hv ▸ (revenue52_le_value hk0 hk1 hs h).1
    · exact (revenue52_le_corner hk0 h).1

/-! ### Part b: the optimal auction -/

/-- **Problem 5.2.b** (Krishna, p. 81): the optimal auction. Buyer 1 (index `0`) gets the object if
`x₁ ≥ (1 + k)/2` and `x₁ - x₂ ≥ k`, and pays `max {(1 + k)/2, x₂ + k}`. Buyer 2 (index `1`) gets it
if `x₂ ≥ (1 - k)/2` and `x₁ - x₂ < k`, and pays `max {(1 - k)/2, x₁ - k}`. Otherwise the seller
keeps it. -/
noncomputable def optimalAuction52 (k : ℝ) : DirectMechanism (Fin 2) where
  Q x := ![if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then 1 else 0,
    if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then 1 else 0]
  M x := ![if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then max ((1 + k) / 2) (x 1 + k) else 0,
    if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then max ((1 - k) / 2) (x 0 - k) else 0]

theorem optimalAuction52_isMyerson (h0 : 0 ≤ k) (h1 : k < 1) :
    IsMyerson (dist52 h0 h1) (optimalAuction52 k) := by
  have ha : (0 : ℝ) < 1 + k := by linarith
  have hb : (0 : ℝ) < 1 - k := by linarith
  have hm0 : ∀ t, t ∈ posSupport (dist52 h0 h1 0).ω ↔ t ∈ Set.Ioc 0 (1 + k) := fun t =>
    uniformDist_mem_posSupport ha
  have hm1 : ∀ t, t ∈ posSupport (dist52 h0 h1 1).ω ↔ t ∈ Set.Ioc 0 (1 - k) := fun t =>
    uniformDist_mem_posSupport hb
  have hv0 : ∀ t ∈ Set.Ioc 0 (1 + k), virtualValue (dist52 h0 h1 0) t = 2 * t - (1 + k) :=
    fun t ht => uniformDist_virtualValue ha ht
  have hv1 : ∀ t ∈ Set.Ioc 0 (1 - k), virtualValue (dist52 h0 h1 1) t = 2 * t - (1 - k) :=
    fun t ht => uniformDist_virtualValue hb ht
  have hQ0 : ∀ x, (optimalAuction52 k).Q x 0 =
      if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then 1 else 0 := fun _ => rfl
  have hQ1 : ∀ x, (optimalAuction52 k).Q x 1 =
      if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then 1 else 0 := fun _ => rfl
  have hM0 : ∀ x, (optimalAuction52 k).M x 0 =
      if (1 + k) / 2 ≤ x 0 ∧ x 1 + k ≤ x 0 then max ((1 + k) / 2) (x 1 + k) else 0 := fun _ => rfl
  have hM1 : ∀ x, (optimalAuction52 k).M x 1 =
      if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then max ((1 - k) / 2) (x 0 - k) else 0 := fun _ => rfl
  have m0 : Measurable fun x : Fin 2 → ℝ => x 0 := measurable_pi_apply 0
  have m1 : Measurable fun x : Fin 2 → ℝ => x 1 := measurable_pi_apply 1
  refine ⟨⟨fun i => ?_, fun x _ => ?_, fun x hx i h => ?_, fun x hx h => ?_, fun x hx i h => ?_⟩,
    fun x hx i => ?_, fun x hx i h => ?_⟩
  · fin_cases i
    · exact Measurable.ite ((measurableSet_le measurable_const m0).inter
        (measurableSet_le (m1.add_const k) m0)) measurable_const measurable_const
    · exact Measurable.ite ((measurableSet_le measurable_const m1).inter
        (measurableSet_lt m0 (m1.add_const k))) measurable_const measurable_const
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ (optimalAuction52 k).Q x 0
        rw [hQ0]; split_ifs <;> norm_num
      · change 0 ≤ (optimalAuction52 k).Q x 1
        rw [hQ1]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_two, hQ0, hQ1]
      split_ifs with h2 h3
      · exact absurd h2.2 (not_le.2 h3.2)
      · norm_num
      · norm_num
      · norm_num
  · have p0 := (hm0 _).1 (hx 0)
    have p1 := (hm1 _).1 (hx 1)
    have v0 := hv0 _ p0
    have v1 := hv1 _ p1
    fin_cases i
    · change 0 < (optimalAuction52 k).Q x 0 at h
      rw [hQ0] at h
      split_ifs at h with h2
      · refine ⟨v0.symm ▸ by linarith [h2.1], Fin.forall_fin_two.2 ⟨le_rfl, ?_⟩⟩
        exact v1.trans_le (v0.symm ▸ by linarith [h2.2])
      · exact absurd h (lt_irrefl _)
    · change 0 < (optimalAuction52 k).Q x 1 at h
      rw [hQ1] at h
      split_ifs at h with h2
      · refine ⟨v1.symm ▸ by linarith [h2.1], Fin.forall_fin_two.2 ⟨?_, le_rfl⟩⟩
        exact v0.trans_le (v1.symm ▸ by linarith [h2.2])
      · exact absurd h (lt_irrefl _)
  · have v0 := hv0 _ ((hm0 _).1 (hx 0))
    have v1 := hv1 _ ((hm1 _).1 (hx 1))
    rw [Fin.exists_fin_two, v0, v1] at h
    rw [Fin.sum_univ_two, hQ0, hQ1]
    by_cases h2 : x 1 + k ≤ x 0
    · have h3 : (1 + k) / 2 ≤ x 0 := by rcases h with h | h <;> linarith
      simp only [h2, h3, not_lt.2 h2, and_true, and_false, ↓reduceIte, add_zero]
    · have h2' := not_le.1 h2
      have h3 : (1 - k) / 2 ≤ x 1 := by rcases h with h | h <;> linarith
      simp only [h2, h3, h2', and_true, and_false, ↓reduceIte, zero_add]
  · fin_cases i
    · change x 0 = 0 at h
      change (optimalAuction52 k).Q x 0 = 0
      rw [hQ0, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))
    · change x 1 = 0 at h
      change (optimalAuction52 k).Q x 1 = 0
      rw [hQ1, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))
  · have p0 := (hm0 _).1 (hx 0)
    have p1 := (hm1 _).1 (hx 1)
    have v0 := hv0 _ p0
    have v1 := hv1 _ p1
    fin_cases i
    · change (optimalAuction52 k).M x 0 = (optimalAuction52 k).Q x 0 * threshold _ x 0
      rw [hM0, hQ0]
      split_ifs with h2
      · have hl : IsLeast (winSet (dist52 h0 h1) x 0) (max ((1 + k) / 2) (x 1 + k)) := by
          have hmem : max ((1 + k) / 2) (x 1 + k) ∈ Set.Ioc 0 (1 + k) :=
            ⟨lt_max_of_lt_left (by linarith), (max_le h2.1 h2.2).trans p0.2⟩
          refine ⟨⟨(hm0 _).2 hmem, ?_, fun j hj => ?_⟩, fun z hz => ?_⟩
          · rw [hv0 _ hmem]; linarith [le_max_left ((1 + k) / 2) (x 1 + k)]
          · obtain rfl : j = 1 := by omega
            rw [hv0 _ hmem, v1]; linarith [le_max_right ((1 + k) / 2) (x 1 + k)]
          · have hz1 := hz.2.1
            have hz2 := hz.2.2 1 (by decide)
            rw [hv0 z ((hm0 z).1 hz.1)] at hz1 hz2
            rw [v1] at hz2
            exact max_le (by linarith) (by linarith)
        rw [one_mul]
        exact hl.csInf_eq.symm
      · rw [zero_mul]
    · change (optimalAuction52 k).M x 1 = (optimalAuction52 k).Q x 1 * threshold _ x 1
      rw [hM1, hQ1]
      split_ifs with h2
      · have hl : IsLeast (winSet (dist52 h0 h1) x 1) (max ((1 - k) / 2) (x 0 - k)) := by
          have hmem : max ((1 - k) / 2) (x 0 - k) ∈ Set.Ioc 0 (1 - k) :=
            ⟨lt_max_of_lt_left (by linarith),
              (max_le h2.1 (by linarith [h2.2])).trans p1.2⟩
          refine ⟨⟨(hm1 _).2 hmem, ?_, fun j hj => ?_⟩, fun z hz => ?_⟩
          · rw [hv1 _ hmem]; linarith [le_max_left ((1 - k) / 2) (x 0 - k)]
          · obtain rfl : j = 0 := by omega
            rw [hv1 _ hmem, v0]; linarith [le_max_right ((1 - k) / 2) (x 0 - k)]
          · have hz1 := hz.2.1
            have hz2 := hz.2.2 0 (by decide)
            rw [hv1 z ((hm1 z).1 hz.1)] at hz1 hz2
            rw [v0] at hz2
            exact max_le (by linarith) (by linarith)
        rw [one_mul]
        exact hl.csInf_eq.symm
      · rw [zero_mul]
  · fin_cases i
    · change x 0 = 0 at h
      change (optimalAuction52 k).M x 0 = 0
      rw [hM0, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))
    · change x 1 = 0 at h
      change (optimalAuction52 k).M x 1 = 0
      rw [hM1, h]
      exact (ite_eq_right_iff.2 fun h2 => absurd h2.1 (not_le.2 (by linarith)))

/-- **Problem 5.2.b** (Krishna, p. 81): `optimalAuction52 k` is an optimal mechanism. For `k > 0` it
favours the disadvantaged buyer 2, who wins against higher values of buyer 1: if
`x₂ ≥ (1 - k)/2` and `x₂ < x₁ < x₂ + k`, buyer 2 gets the object. -/
theorem problem_5_2_b (h0 : 0 ≤ k) (h1 : k < 1) :
    IsOptimal (dist52 h0 h1) (optimalAuction52 k) ∧
      ∀ x : Fin 2 → ℝ, (1 - k) / 2 ≤ x 1 → x 1 < x 0 → x 0 < x 1 + k →
        (optimalAuction52 k).Q x 1 = 1 := by
  refine ⟨(proposition_5_3 (dist52_integrable h0 h1) (dist52_regular h0 h1)
    (optimalAuction52_isMyerson h0 h1)).1, fun x h2 _ h4 => ?_⟩
  change (if (1 - k) / 2 ≤ x 1 ∧ x 0 < x 1 + k then (1 : ℝ) else 0) = 1
  simp only [h2, h4, and_self, ↓reduceIte]

end Krishna.MechanismDesign
