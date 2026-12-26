/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.DiscriminatoryPayoffs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.CDF

/-!
# One bid function against two distributions of competing bids

The analytic part of the proof of Krishna, *Auction Theory*, Proposition 13.7 (p. 200).

Suppose an increasing function `φ` on `(0, ω)` is a best reply in a first-price auction both when
the value to be defeated has the distribution function `G₀` and when it has the distribution
function `G₁`: bidding `φ(s)` is at least as good for the value `s` as bidding `φ(z)`. Then `G₀` and
`G₁` are proportional: `common_bid_proportional`. It is enough that the values for which this is
true are dense, and that the inequality holds for `z` away from the ends of the interval.

`continuous_cdf`: the distribution function of a random variable without mass points is continuous.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory

/-- The distribution function of a random variable without mass points is continuous. -/
theorem continuous_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (h : ∀ z, P {w | Y w = z} = 0) :
    Continuous fun z => P.real {w | Y w ≤ z} := by
  have hprob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have h1 : (fun z => P.real {w | Y w ≤ z}) = ProbabilityTheory.cdf (P.map Y) := by
    funext z
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply hY measurableSet_Iic]
    rfl
  rw [h1, continuous_iff_continuousAt]
  intro z
  have h2 := (ProbabilityTheory.cdf (P.map Y)).measure_singleton z
  rw [ProbabilityTheory.measure_cdf, Measure.map_apply hY (measurableSet_singleton z)] at h2
  have h3 : Y ⁻¹' {z} = {w | Y w = z} := rfl
  rw [h3, h, eq_comm, ENNReal.ofReal_eq_zero] at h2
  rw [(ProbabilityTheory.cdf (P.map Y)).mono.continuousAt_iff_leftLim_eq_rightLim,
    StieltjesFunction.rightLim_eq]
  exact le_antisymm ((ProbabilityTheory.cdf (P.map Y)).mono.leftLim_le le_rfl) (by linarith)

/-- The values `s` for which the bid `φ(s)` is at least as good as the bids `φ(z)`, for all `z` that
are not too close to the ends of the interval `(0, ω)`, are dense. -/
def DenselyOptimal (ω : ℝ) (φ G : ℝ → ℝ) : Prop :=
  ∀ η, 0 < η → ∀ a b, 0 < a → a < b → b < ω → ∃ s ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo η (ω - η),
    G z * (s - φ z) ≤ G s * (s - φ s)

variable {ω : ℝ} {φ G G₀ G₁ : ℝ → ℝ}

/-- An increasing function that is densely optimal has no jumps. -/
theorem DenselyOptimal.continuousAt (h : DenselyOptimal ω φ G) (hφ : MonotoneOn φ (Set.Ioo 0 ω))
    (hφ0 : ∀ z ∈ Set.Ioo 0 ω, 0 ≤ φ z) (hG : Continuous G) (hGm : Monotone G)
    (hpos : ∀ z ∈ Set.Ioo 0 ω, 0 < G z)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) : ContinuousAt φ s := by
  have hω : 0 < ω := hs.1.trans hs.2
  -- there are arguments on both sides of `s` with almost the same bids
  have key : ∀ ε > 0, ∃ z ∈ Set.Ioo 0 s, ∃ y ∈ Set.Ioo s ω, φ y - φ z < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hGs := hpos s hs
    set δ := min (G s / 2) (ε * G s / (8 * ω)) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := s)) δ hδ0
    have hG1 : ∀ z, |z - s| < r → |G z - G s| < δ := fun z hz => by
      have := hball (x := z) (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at this
    set z := max (s / 2) (s - r / 2) with hz
    have hz1 : z < s := max_lt (by linarith [hs.1]) (by linarith)
    have hz0 : 0 < z := lt_of_lt_of_le (by linarith [hs.1]) (le_max_left _ _)
    set b := min ((s + ω) / 2) (s + r / 2) with hb
    have hb1 : s < b := lt_min (by linarith [hs.2]) (by linarith)
    have hb2 : b < ω := (min_le_left _ _).trans_lt (by linarith [hs.2])
    obtain ⟨y, hy, hopt⟩ := h (min (z / 2) ((ω - z) / 2)) (lt_min (by linarith)
      (by linarith [hs.2])) s b hs.1 hb1 hb2
    have h1 := hopt z ⟨(min_le_left _ _).trans_lt (by linarith), by
      have := min_le_right (z / 2) ((ω - z) / 2)
      linarith [hs.2]⟩
    have h2 := hcon z ⟨hz0, hz1⟩ y ⟨hy.1, hy.2.trans hb2⟩
    have h3 := abs_lt.1 (hG1 z (abs_lt.2 ⟨by linarith [le_max_right (s / 2) (s - r / 2)],
      by linarith⟩))
    have h4 := abs_lt.1 (hG1 y (abs_lt.2 ⟨by linarith [hy.1],
      by linarith [hy.2, min_le_right ((s + ω) / 2) (s + r / 2)]⟩))
    have h5 := hφ0 y ⟨hs.1.trans hy.1, hy.2.trans hb2⟩
    have h6 : δ ≤ G s / 2 := min_le_left _ _
    have h7 : 8 * ω * δ ≤ ε * G s := by
      have := min_le_right (G s / 2) (ε * G s / (8 * ω))
      rw [← hδ, le_div_iff₀ (by positivity)] at this
      linarith
    have hGz : G s / 2 < G z := by linarith
    -- `ε G(z) ≤ (G(y) - G(z)) (y - φ(y))`
    have h8 : ε * G z ≤ (G y - G z) * (y - φ y) := by nlinarith
    have h9 : y - φ y ≤ ω := by linarith [hy.2]
    have h10 : ε * (G s / 2) < ε * G z := mul_lt_mul_of_pos_left hGz hε
    rcases le_or_gt (y - φ y) 0 with h11 | h11
    · have h12 : (G y - G z) * (y - φ y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hGm (hz1.trans hy.1).le)) h11
      have h13 : 0 < ε * (G s / 2) := by positivity
      linarith
    · have h12 : (G y - G z) * (y - φ y) ≤ 2 * δ * (y - φ y) :=
        mul_le_mul_of_nonneg_right (by linarith) h11.le
      have h13 : 2 * δ * (y - φ y) ≤ 2 * δ * ω := mul_le_mul_of_nonneg_left h9 (by linarith)
      nlinarith
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨z, hz, y, hy, hlt⟩ := key ε hε
  refine ⟨min (s - z) (y - s), lt_min (sub_pos.2 hz.2) (sub_pos.2 hy.1), fun {w} hw => ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have h1 := abs_lt.1 (hw.trans_le (min_le_left _ _))
  have h2 := abs_lt.1 (hw.trans_le (min_le_right _ _))
  have hzω : z ∈ Set.Ioo 0 ω := ⟨hz.1, hz.2.trans hs.2⟩
  have hyω : y ∈ Set.Ioo 0 ω := ⟨hs.1.trans hy.1, hy.2⟩
  have hwω : w ∈ Set.Ioo 0 ω := ⟨by linarith [hz.1], by linarith [hy.2]⟩
  have h3 := hφ hzω hwω (by linarith)
  have h4 := hφ hwω hyω (by linarith)
  have h5 := hφ hzω hs hz.2.le
  have h6 := hφ hs hyω hy.1.le
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- With a continuous bid function the inequality holds for all values. -/
theorem DenselyOptimal.optimal (h : DenselyOptimal ω φ G) (hφ : ContinuousOn φ (Set.Ioo 0 ω))
    (hG : Continuous G) {s z : ℝ} (hs : s ∈ Set.Ioo 0 ω) (hz : z ∈ Set.Ioo 0 ω) :
    G z * (s - φ z) ≤ G s * (s - φ s) := by
  by_contra hlt
  rw [not_le] at hlt
  have hφs := hφ.continuousAt (isOpen_Ioo.mem_nhds hs)
  have h1 : ContinuousAt (fun s => G z * (s - φ z) - G s * (s - φ s)) s :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
      (hG.continuousAt.mul (continuousAt_id.sub hφs))
  have h2 := h1.eventually (lt_mem_nhds (sub_pos.2 hlt))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h2
  set b := min ((s + ω) / 2) (s + r / 2) with hb
  have hb1 : s < b := lt_min (by linarith [hs.2]) (by linarith)
  have hb2 : b < ω := (min_le_left _ _).trans_lt (by linarith [hs.2])
  obtain ⟨y, hy, hopt⟩ := h (min (z / 2) ((ω - z) / 2))
    (lt_min (by linarith [hz.1]) (by linarith [hz.2])) s b hs.1 hb1 hb2
  have h3 := hopt z ⟨(min_le_left _ _).trans_lt (by linarith [hz.1]), by
    have := min_le_right (z / 2) ((ω - z) / 2)
    linarith [hz.2]⟩
  have h4 := hball (y := y) (by
    rw [Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [hy.1], by
      linarith [hy.2, min_le_right ((s + ω) / 2) (s + r / 2)]⟩)
  linarith

/-- The envelope theorem: the maximal payoff `G(s) (s - φ(s))` has the derivative `G(s)`. -/
theorem hasDerivAt_of_optimal (hG : Continuous G) (h : ∀ s ∈ Set.Ioo 0 ω, ∀ z ∈ Set.Ioo 0 ω,
    G z * (s - φ z) ≤ G s * (s - φ s)) {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) :
    HasDerivAt (fun s => G s * (s - φ s)) (G s) s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ z in nhds s, |G z - G s| < c := by
    have := Metric.continuousAt_iff'.1 (hG.continuousAt (x := s)) c hc
    simpa only [Real.dist_eq] using this
  filter_upwards [h1, isOpen_Ioo.mem_nhds hs] with z hz hzω
  have h2 := h s hs z hzω
  have h3 := h z hzω s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h4 : 0 ≤ G z * (z - φ z) - G s * (s - φ s) - (z - s) * G s := by linarith
  have h5 : G z * (z - φ z) - G s * (s - φ s) - (z - s) * G s ≤ (G z - G s) * (z - s) := by
    linarith
  rw [abs_of_nonneg h4]
  refine h5.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hz.le (abs_nonneg _)

/-- If one increasing bid function is optimal against `G₀` and against `G₁`, these distribution
functions are proportional on `(0, ω)`. -/
theorem common_bid_proportional (hφ : MonotoneOn φ (Set.Ioo 0 ω))
    (hφ0 : ∀ z ∈ Set.Ioo 0 ω, 0 ≤ φ z) (hlow : ∀ s ∈ Set.Ioo 0 ω, ∃ z ∈ Set.Ioo 0 ω, φ z < s)
    (hG₀ : Continuous G₀) (hG₁ : Continuous G₁) (hm₀ : Monotone G₀)
    (hpos₀ : ∀ z ∈ Set.Ioo 0 ω, 0 < G₀ z) (hpos₁ : ∀ z ∈ Set.Ioo 0 ω, 0 < G₁ z)
    (h₀ : DenselyOptimal ω φ G₀) (h₁ : DenselyOptimal ω φ G₁) :
    ∃ c, ∀ s ∈ Set.Ioo 0 ω, G₀ s = c * G₁ s := by
  have hcont : ContinuousOn φ (Set.Ioo 0 ω) := fun s hs =>
    (h₀.continuousAt hφ hφ0 hG₀ hm₀ hpos₀ hs).continuousWithinAt
  have hd₀ := fun {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) =>
    hasDerivAt_of_optimal hG₀ (fun s hs z hz => h₀.optimal hcont hG₀ hs hz) hs
  have hd₁ := fun {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) =>
    hasDerivAt_of_optimal hG₁ (fun s hs z hz => h₁.optimal hcont hG₁ hs hz) hs
  have hlt : ∀ s ∈ Set.Ioo 0 ω, φ s < s := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hlow s hs
    have h1 := (mul_pos (hpos₁ z hz) (sub_pos.2 hzs)).trans_le (h₁.optimal hcont hG₁ hs hz)
    exact sub_pos.1 ((pos_iff_pos_of_mul_pos h1).1 (hpos₁ s hs))
  have hne : ∀ s ∈ Set.Ioo 0 ω, G₁ s * (s - φ s) ≠ 0 := fun s hs =>
    (mul_pos (hpos₁ s hs) (sub_pos.2 (hlt s hs))).ne'
  have hd := fun {s : ℝ} (hs : s ∈ Set.Ioo 0 ω) => (hd₀ hs).div (hd₁ hs) (hne s hs)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd hs).differentiableAt.differentiableWithinAt) fun s hs => by
      rw [(hd hs).deriv, Pi.zero_apply, div_eq_zero_iff]
      left
      ring
  refine ⟨c, fun s hs => ?_⟩
  have h1 := hc s hs
  change G₀ s * (s - φ s) / (G₁ s * (s - φ s)) = c at h1
  rw [mul_div_mul_right _ _ (sub_pos.2 (hlt s hs)).ne', div_eq_iff (hpos₁ s hs).ne'] at h1
  exact h1

end Krishna.MultiunitPrivate
