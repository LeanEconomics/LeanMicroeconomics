/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import StrzaleckiFechnerTransitivity.DifferenceDecomposition

/-!
# Different shocks with the same distribution of differences

Strzalecki, *Stochastic Choice Theory*, p. 32 with footnote 4: `F` does not determine the
distribution of the shocks, not even up to location and scale.

The book refers to an example of Feller with two symmetric distributions, and says that these do not
have full support "but perhaps such counterexamples also exist". They do
(`claim_3_2_not_identified`): two symmetric distributions with everywhere positive densities, the
same `F`, and neither is an affine image of the other.

The construction: take a distribution `κ` whose characteristic function `a ≥ 0` vanishes outside a
bounded interval; it has the density `|ĥ|²` for a smooth function `h ≥ 0` with small support. The
distributions with the densities `1 ± cos(6 π x)` with respect to `κ` have the characteristic
functions `a(s) ± (a(s + 3) + a(s - 3))/2`. The three pieces have disjoint supports, so the squares
are equal. Adding an independent normal random variable makes the densities positive.
-/

namespace Strzalecki.FechnerTransitivity

open MeasureTheory ProbabilityTheory Strzalecki.LogitMixtures
open scoped FourierTransform ContDiff

/-! ### A characteristic function with bounded support -/

/-- There is a distribution on the real line whose characteristic function is real, nonnegative and
even, and vanishes outside an interval. (The argument is scaled by `2π`.) -/
theorem exists_charFun_bounded_support : ∃ (κ : Measure ℝ) (a : ℝ → ℝ), IsProbabilityMeasure κ ∧
    (∀ s, charFun κ (2 * Real.pi * s) = (a s : ℂ)) ∧ (∀ s, 0 ≤ a s) ∧ (∀ s, a (-s) = a s) ∧
      a 0 = 1 ∧ ∀ s, 1 ≤ |s| → a s = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  -- the shifted functions `h(y + s)`
  let h : ℝ → ℝ → ℂ := fun s y => ((b (y + s) : ℝ) : ℂ)
  have hcs : ∀ s, HasCompactSupport (h s) := fun s =>
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.addRight s)).comp_left
      (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have hcd : ∀ s, ContDiff ℝ ∞ (h s) := fun s =>
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_id.add contDiff_const))
  let f : ℝ → SchwartzMap ℝ ℂ := fun s => (hcs s).toSchwartzMap (hcd s)
  have hf : ∀ s y, f s y = ((b (y + s) : ℝ) : ℂ) := fun s y => rfl
  let A : ℝ → ℝ := fun s => ∫ y, b y * b (y + s)
  -- the Fourier transform of the shifted function
  have hshift : ∀ s ξ, 𝓕 (f s) ξ = Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) *
      𝓕 (f 0) ξ := by
    intro s ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_add_right_eq_self
      (fun y : ℝ => Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I) • f 0 y)) s)
    dsimp only
    rw [hf, hf, add_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  let G : ℝ → ℝ := fun ξ => ‖𝓕 (f 0) ξ‖ ^ 2
  have hplan : ∀ s, ∫ ξ, Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) * (G ξ : ℂ) =
      (A s : ℂ) := by
    intro s
    have h1 := SchwartzMap.integral_inner_fourier_fourier (f 0) (f s)
    have h2 : ∀ ξ, inner ℂ (𝓕 (f 0) ξ) (𝓕 (f s) ξ) =
        Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) * (G ξ : ℂ) := fun ξ => by
      rw [hshift s ξ, RCLike.inner_apply, mul_assoc]
      congr 1
      rw [mul_comm]
      dsimp only [G]
      push_cast
      exact Complex.conj_mul' _
    have h3 : ∀ y, inner ℂ (f 0 y) (f s y) = ((b y * b (y + s) : ℝ) : ℂ) := fun y => by
      rw [hf, hf, add_zero, RCLike.inner_apply]
      simp [mul_comm]
    simp only [h2, h3] at h1
    rw [h1, integral_complex_ofReal]
  have hbc : Continuous fun y => b y * b y := b.continuous.mul b.continuous
  have hA0 : A 0 = ∫ y, b y * b y := by simp only [A, add_zero]
  have hApos : 0 < A 0 := by
    rw [hA0]
    refine hbc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (b.hasCompactSupport.mul_left) (fun y => mul_self_nonneg _) ?_
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [h1]
    norm_num
  have hAnn : ∀ s, 0 ≤ A s := fun s =>
    integral_nonneg fun y => mul_nonneg (b.nonneg' _) (b.nonneg' _)
  have hAev : ∀ s, A (-s) = A s := fun s => by
    have h1 := integral_add_right_eq_self (μ := volume) (fun y : ℝ => b y * b (y + -s)) s
    simp only [A, ← h1, add_neg_cancel_right]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hAz : ∀ s, 1 ≤ |s| → A s = 0 := fun s hs => by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have h1 : ∀ z : ℝ, 1 / 2 ≤ |z| → b z = 0 := fun z hz =>
      b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
    dsimp only [Pi.zero_apply]
    rcases le_or_gt (1 / 2) |y| with h2 | h2
    · rw [h1 y h2, zero_mul]
    · rw [h1 (y + s), mul_zero]
      have h3 := abs_sub_abs_le_abs_sub s (-y)
      rw [abs_neg, sub_neg_eq_add, add_comm s y] at h3
      linarith
  have hGint : ∫ ξ, G ξ = A 0 := by
    have h1 := hplan 0
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at h1
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_injective h1
  let g : ℝ → ℝ := fun ξ => G ξ / A 0
  have hgnn : ∀ ξ, 0 ≤ g ξ := fun ξ => by dsimp only [g, G]; positivity
  have hgone : ∫ ξ, g ξ = 1 := by
    simp only [g]
    rw [integral_div, hGint, div_self hApos.ne']
  have hgcont : Continuous g := ((𝓕 (f 0)).continuous.norm.pow 2).div_const _
  have hgi : Integrable g := by
    by_contra h1
    rw [integral_undef h1] at hgone
    exact zero_ne_one hgone
  have hprob : IsProbabilityMeasure (volume.withDensity fun ξ => ENNReal.ofReal (g ξ)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgnn), hgone, ENNReal.ofReal_one]
  refine ⟨_, fun s => A s / A 0, hprob, fun s => ?_, fun s => div_nonneg (hAnn s) hApos.le,
    fun s => congrArg (· / A 0) (hAev s), div_self hApos.ne',
    fun s hs => (congrArg (· / A 0) (hAz s hs)).trans (zero_div _)⟩
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    hgcont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∀ ξ : ℝ, (ENNReal.ofReal (g ξ)).toReal •
      Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * ξ * Complex.I) =
        Complex.exp (((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) * (G ξ : ℂ) / (A 0 : ℂ) :=
    fun ξ => by
      rw [ENNReal.toReal_ofReal (hgnn ξ), Complex.real_smul]
      dsimp only [g]
      push_cast
      ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_div, hplan]
  push_cast
  rfl

/-! ### Tilting by a cosine -/

/-- The distribution with density `1 + σ cos(6 π x)`, `|σ| ≤ 1`, with respect to `κ` has the
characteristic function `a(s) + σ (a(s + 3) + a(s - 3))/2`. -/
theorem exists_cosine_tilt {κ : Measure ℝ} [IsProbabilityMeasure κ] {a : ℝ → ℝ}
    (ha : ∀ s, charFun κ (2 * Real.pi * s) = (a s : ℂ)) (h0 : a 0 = 1) (h3 : a 3 = 0)
    (h3' : a (-3) = 0) {σ : ℝ} (hσ : |σ| ≤ 1) : ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧
      ∀ s, charFun τ (2 * Real.pi * s) = ((a s + σ * (a (s + 3) + a (s - 3)) / 2 : ℝ) : ℂ) := by
  let e : ℝ → ℝ → ℂ := fun s x => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * x * Complex.I)
  have he : ∀ s, ∫ x, e s x ∂κ = (a s : ℂ) := fun s => by
    rw [← ha, charFun_apply_real]
  have hei : ∀ s, Integrable (e s) κ := fun s => by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun x => ?_)
    have h1 : e s x = Complex.exp (((2 * Real.pi * s * x : ℝ) : ℂ) * Complex.I) := by
      dsimp only [e]
      push_cast
      rfl
    rw [h1, Complex.norm_exp_ofReal_mul_I, norm_one]
  let g : ℝ → ℝ := fun x => 1 + σ * Real.cos (6 * Real.pi * x)
  have hcos : ∀ x : ℝ, |σ * Real.cos (6 * Real.pi * x)| ≤ 1 := fun x => by
    rw [abs_mul]
    calc |σ| * |Real.cos (6 * Real.pi * x)| ≤ 1 * 1 :=
          mul_le_mul hσ (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hg : ∀ x, 0 ≤ g x := fun x => by linarith [(abs_le.1 (hcos x)).1]
  have hgm : Continuous g := by fun_prop
  have hpt : ∀ s x, (g x : ℂ) * e s x = e s x + (σ / 2 : ℂ) * (e (s + 3) x + e (s - 3) x) := by
    intro s x
    have h1 : e (s + 3) x = e s x * Complex.exp ((6 * Real.pi * x : ℂ) * Complex.I) := by
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : e (s - 3) x = e s x * Complex.exp (-(6 * Real.pi * x : ℂ) * Complex.I) := by
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2]
    dsimp only [g]
    push_cast
    rw [Complex.cos]
    ring
  have hint : ∀ s, ∫ x, (g x : ℂ) * e s x ∂κ =
      ((a s + σ * (a (s + 3) + a (s - 3)) / 2 : ℝ) : ℂ) := by
    intro s
    simp only [hpt]
    have h1 : Integrable (fun x => e (s + 3) x + e (s - 3) x) κ := (hei _).add (hei _)
    rw [integral_add (hei s) (h1.const_mul _), integral_const_mul,
      integral_add (hei _) (hei _), he, he, he]
    push_cast
    ring
  have hgi : Integrable g κ := by
    refine (integrable_const (2 : ℝ)).mono hgm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hg x), Real.norm_of_nonneg zero_le_two]
    linarith [(abs_le.1 (hcos x)).2]
  have hone : ∫ x, g x ∂κ = 1 := by
    have h1 := hint 0
    have h2 : ∀ x, e 0 x = 1 := fun x => by simp [e]
    simp only [h2, mul_one, zero_add, zero_sub, h0, h3, h3', add_zero, mul_zero, zero_div] at h1
    rw [integral_complex_ofReal] at h1
    exact Complex.ofReal_injective h1
  refine ⟨κ.withDensity fun x => ENNReal.ofReal (g x), ⟨?_⟩, fun s => ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg), hone, ENNReal.ofReal_one]
  · rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
      hgm.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← hint s]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg x), Complex.real_smul]

/-! ### Positive densities -/

/-- The sum of any random variable and an independent one with a positive density has a positive
density. -/
theorem positiveDensity_conv (κ ν : Measure ℝ) [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    (hν : PositiveDensity ν) : PositiveDensity (κ.conv ν) := by
  have hkey : ∀ N : Set ℝ, MeasurableSet N →
      ((κ.conv ν) N = 0 ↔ ∀ᵐ x ∂κ, ν ((fun y => x + y) ⁻¹' N) = 0) := fun N hN => by
    rw [Measure.conv, Measure.map_apply (by fun_prop) hN,
      Measure.measure_prod_null (hN.preimage (by fun_prop))]
    rfl
  have hvol : ∀ (x : ℝ) (N : Set ℝ), volume ((fun y => x + y) ⁻¹' N) = volume N :=
    fun x N => measure_preimage_add volume x N
  rw [positiveDensity_iff]
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => (hkey N hN).2 (ae_of_all _ fun x => ?_)
    exact hν.absolutelyContinuous (by rw [hvol, h0])
  · refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    obtain ⟨x, hx⟩ := ((hkey N hN).1 h0).exists
    rw [← hvol x N]
    exact hν.volume_absolutelyContinuous hx

/-! ### The example -/

/-- **`F` does not determine the distribution of the shocks** (Strzalecki, p. 32 with footnote 4;
the book cites an example of Feller without full support and asks for one with full support): there
are two distributions `μ₁`, `μ₂` with everywhere positive densities, both symmetric about zero, with
the same distribution function `F` of the difference of two independent copies, such that `μ₂` is
not the distribution of `α ε + c` for any `α`, `c` when `ε` has the distribution `μ₁`. -/
theorem claim_3_2_not_identified : ∃ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ ∧
    IsProbabilityMeasure μ₂ ∧ PositiveDensity μ₁ ∧ PositiveDensity μ₂ ∧
      μ₁.map (fun t => -t) = μ₁ ∧ μ₂.map (fun t => -t) = μ₂ ∧
        differenceCDF μ₁ = differenceCDF μ₂ ∧ ∀ α c : ℝ, μ₂ ≠ μ₁.map fun t => α * t + c := by
  obtain ⟨κ, a, hκ, ha, hnn, hev, h0, hz⟩ := exists_charFun_bounded_support
  have h3 : a 3 = 0 := hz 3 (by norm_num)
  have h3' : a (-3) = 0 := hz (-3) (by norm_num)
  let ψ : ℝ → ℝ → ℝ := fun σ s => a s + σ * (a (s + 3) + a (s - 3)) / 2
  let N : Measure ℝ := gaussianReal 0 1
  have hN : ∀ t, charFun N t = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := fun t => by
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  have hNd : PositiveDensity N := positiveDensity_gaussian 0 one_ne_zero
  have key : ∀ σ : ℝ, |σ| ≤ 1 → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ PositiveDensity μ ∧
      ∀ s, charFun μ (2 * Real.pi * s) =
        ((ψ σ s * Real.exp (-((2 * Real.pi * s) ^ 2 / 2)) : ℝ) : ℂ) := by
    intro σ hσ
    obtain ⟨τ, hτ, h⟩ := exists_cosine_tilt ha h0 h3 h3' hσ
    refine ⟨τ.conv N, inferInstance, positiveDensity_conv τ N hNd, fun s => ?_⟩
    rw [charFun_conv, h, hN, ← Complex.ofReal_mul]
  have hpi : 2 * Real.pi ≠ 0 := by have := Real.pi_pos; positivity
  have hscale : ∀ t : ℝ, t = 2 * Real.pi * (t / (2 * Real.pi)) := fun t =>
    (mul_div_cancel₀ t hpi).symm
  have hψev : ∀ σ s, ψ σ (-s) = ψ σ s := fun σ s => by
    have e1 : a (-s + 3) = a (s - 3) := by rw [← hev]; congr 1; ring
    have e2 : a (-s - 3) = a (s + 3) := by rw [← hev]; congr 1; ring
    dsimp only [ψ]
    rw [hev, e1, e2]
    ring
  have hsymm : ∀ (σ : ℝ) (μ : Measure ℝ), IsProbabilityMeasure μ →
      (∀ s, charFun μ (2 * Real.pi * s) =
        ((ψ σ s * Real.exp (-((2 * Real.pi * s) ^ 2 / 2)) : ℝ) : ℂ)) →
          μ.map (fun t => -t) = μ := by
    intro σ μ hμ h
    have : IsProbabilityMeasure (μ.map fun t => -t) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h1 : (fun t : ℝ => -t) = ((-1 : ℝ) * ·) := funext fun t => (neg_one_mul t).symm
    rw [h1, charFun_map_mul, hscale t]
    have h2 : (-1 : ℝ) * (2 * Real.pi * (t / (2 * Real.pi))) =
        2 * Real.pi * (-(t / (2 * Real.pi))) := by ring
    rw [h2, h, h, hψev]
    congr 3
    ring
  obtain ⟨μ₁, hp₁, hd₁, hc₁⟩ := key 1 (by norm_num)
  obtain ⟨μ₂, hp₂, hd₂, hc₂⟩ := key (-1) (by norm_num)
  refine ⟨μ₁, μ₂, hp₁, hp₂, hd₁, hd₂, hsymm _ _ hp₁ hc₁, hsymm _ _ hp₂ hc₂, ?_, ?_⟩
  · -- the two characteristic functions have the same absolute value
    refine differenceCDF_eq_iff.2 fun t => ?_
    rw [hscale t, hc₁, hc₂, Complex.norm_real, Complex.norm_real, norm_mul, norm_mul]
    congr 1
    generalize t / (2 * Real.pi) = s
    dsimp only [ψ]
    by_cases hs : 1 ≤ |s|
    · rw [hz s hs, ← norm_neg]
      congr 1
      ring
    · have hs' := abs_lt.1 (not_le.1 hs)
      rw [hz (s + 3) (by rw [abs_of_pos] <;> linarith),
        hz (s - 3) (by rw [abs_of_neg] <;> linarith)]
      simp
  · intro α c h
    have hmap : ∀ t, charFun μ₂ t = charFun μ₁ (α * t) * Complex.exp ((c * t : ℝ) * Complex.I) := by
      intro t
      have h1 : μ₁.map (fun t => α * t + c) = (μ₁.map (α * ·)).map (· + c) :=
        (Measure.map_map (g := fun t => t + c) (f := fun t => α * t) (by fun_prop)
          (by fun_prop)).symm
      rw [h, h1, charFun_map_add_const, charFun_map_mul]
      congr 4
      simp [mul_comm]
    have hψ₁ : ∀ s, 0 ≤ ψ 1 s := fun s => by
      dsimp only [ψ]
      linarith [hnn s, hnn (s + 3), hnn (s - 3)]
    -- for some `n` the point `3/n` is so small that `a(3/n) > 0`
    obtain ⟨n, hn2, hn⟩ : ∃ n : ℕ, 2 ≤ n ∧ 0 < a (3 / n) := by
      have hcont : Continuous fun s : ℝ => (charFun κ (2 * Real.pi * s)).re :=
        Complex.continuous_re.comp (continuous_charFun.comp (by fun_prop))
      have hlim : Filter.Tendsto (fun n : ℕ => (3 : ℝ) / n) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 3
      have h1 := (hcont.tendsto 0).comp hlim
      simp only [ha, Complex.ofReal_re, h0] at h1
      obtain ⟨n, h2, h4⟩ := ((h1.eventually_const_lt zero_lt_one).and
        (Filter.eventually_ge_atTop 2)).exists
      exact ⟨n, h4, by simpa only [Function.comp_apply, ha, Complex.ofReal_re] using h2⟩
    have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn3 : (0 : ℝ) < 3 / n ∧ (3 : ℝ) / n ≤ 3 / 2 :=
      ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn0⟩
    have hψn : ψ (-1) (3 / n) = a (3 / n) := by
      dsimp only [ψ]
      rw [hz (3 / n + 3) (by rw [abs_of_pos] <;> linarith),
        hz (3 / n - 3) (by rw [abs_of_neg] <;> linarith)]
      ring
    -- hence `exp(i c 2π 3/n) = 1`
    have hexp : Complex.exp ((c * (2 * Real.pi * (3 / n)) : ℝ) * Complex.I) = 1 := by
      have h1 := hmap (2 * Real.pi * (3 / n))
      have h2 : α * (2 * Real.pi * (3 / n)) = 2 * Real.pi * (α * (3 / n)) := by ring
      rw [hc₂, h2, hc₁, hψn] at h1
      set p := a (3 / n) * Real.exp (-((2 * Real.pi * (3 / n)) ^ 2 / 2)) with hp
      set q := ψ 1 (α * (3 / n)) * Real.exp (-((2 * Real.pi * (α * (3 / n))) ^ 2 / 2)) with hq
      have hp0 : 0 < p := mul_pos hn (Real.exp_pos _)
      have hq0 : 0 ≤ q := mul_nonneg (hψ₁ _) (Real.exp_pos _).le
      have h4 := congrArg norm h1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hq0] at h4
      rw [← h4] at h1
      exact (mul_eq_left₀ (Complex.ofReal_ne_zero.2 hp0.ne')).1 h1.symm
    have hexp3 : Complex.exp ((c * (2 * Real.pi * 3) : ℝ) * Complex.I) = 1 := by
      have h1 : ((c * (2 * Real.pi * 3) : ℝ) * Complex.I : ℂ) =
          n * ((c * (2 * Real.pi * (3 / n)) : ℝ) * Complex.I) := by
        have h2 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast
        field_simp
      rw [h1, Complex.exp_nat_mul, hexp, one_pow]
    have h1 := hmap (2 * Real.pi * 3)
    have h2 : α * (2 * Real.pi * 3) = 2 * Real.pi * (α * 3) := by ring
    rw [hexp3, mul_one, h2, hc₂, hc₁, Complex.ofReal_inj] at h1
    have h4 : ψ (-1) 3 = -1 / 2 := by
      dsimp only [ψ]
      rw [h3, sub_self, h0, hz (3 + 3) (by norm_num)]
      norm_num
    have h5 : 0 ≤ ψ 1 (α * 3) * Real.exp (-((2 * Real.pi * (α * 3)) ^ 2 / 2)) :=
      mul_nonneg (hψ₁ _) (Real.exp_pos _).le
    rw [← h1, h4] at h5
    have h6 := Real.exp_pos (-((2 * Real.pi * 3) ^ 2 / 2))
    linarith

end Strzalecki.FechnerTransitivity
