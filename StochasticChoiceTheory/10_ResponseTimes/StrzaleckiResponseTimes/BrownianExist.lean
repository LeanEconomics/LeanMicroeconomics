/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import StrzaleckiResponseTimes.BrownianUnit
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Brownian motion on `[0, ∞)` exists

With `B` the motion on `[0,1]` of `BrownianUnit` and `u(t) = t/(1+t)`, the process
`W(t) = (1+t) B(u(t)) − t B(1)` is a centred Gaussian process with covariance `min s t`, and every
path is continuous and starts at `0`. So it is a Brownian motion in the sense of Mathlib's
`IsBrownianReal`, as Strzalecki's Definitions 9.6 and 9.8 need (pp. 126, 128 and footnote 11).

**Origin.** Copied from the repository LeanMonetaryEconomics, project
`MonetaryEconomics/Cochrane/Monetarism`, file `TidyR7BrownianExist.lean`
(copyright and licence as above; the construction on `[0,1]` comes from the repository
LeanDynamicProgramming, project `StochasticStability/LimitTheorems`). Only the namespace, the
docstrings and the selection of declarations differ.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The
time change `u(t) = t/(1+t)`, mapping `[0, ∞)` into `[0, 1)`. -/
noncomputable def bmTime (t : ℝ≥0) : unitInterval :=
  ⟨(t : ℝ) / (1 + t), div_nonneg t.coe_nonneg (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩

/-- The value of the time change `bmTime`. -/
lemma coe_bmTime (t : ℝ≥0) : ((bmTime t : unitInterval) : ℝ) = (t : ℝ) / (1 + t) := rfl

/-- The time change `bmTime` is continuous. -/
lemma continuous_bmTime : Continuous bmTime := by
  refine Continuous.subtype_mk ?_ _
  exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
    fun t => by positivity

/-- The time change starts at `0`. -/
lemma bmTime_zero : bmTime 0 = 0 := by
  ext
  simp [coe_bmTime]

/-- The time change is monotone,
`s ≤ t → s/(1+s) ≤ t/(1+t)`. -/
lemma coe_bmTime_mono {s t : ℝ≥0} (hst : s ≤ t) :
    ((bmTime s : unitInterval) : ℝ) ≤ bmTime t := by
  have h : (s : ℝ) ≤ t := hst
  have hs : (0 : ℝ) ≤ s := s.coe_nonneg
  rw [coe_bmTime, coe_bmTime, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **the Brownian motion on `[0, ∞)`**, `W(t) = (1+t) B(t/(1+t)) − t B(1)` for the `[0,1]` motion
`B = brownian` on the Gaussian sequence space `(ℕ → ℝ, gaussSeq)`. -/
noncomputable def bmPath (t : ℝ≥0) (ω : ℕ → ℝ) : ℝ :=
  (1 + (t : ℝ)) * brownian (bmTime t) ω - t * brownian 1 ω

/-- Every path of `bmPath` is continuous. -/
theorem continuous_bmPath (ω : ℕ → ℝ) : Continuous fun t => bmPath t ω := by
  have h : Continuous fun t => brownian (bmTime t) ω :=
    (continuous_brownian ω).comp continuous_bmTime
  exact ((continuous_const.add NNReal.continuous_coe).mul h).sub
    (NNReal.continuous_coe.mul continuous_const)

/-- Every path of `bmPath` starts at `0`. -/
theorem bmPath_zero (ω : ℕ → ℝ) : bmPath 0 ω = 0 := by
  simp [bmPath, bmTime_zero, brownian_zero]

/-- Each `bmPath t` is measurable. -/
theorem measurable_bmPath (t : ℝ≥0) : Measurable (bmPath t) :=
  (measurable_const.mul (measurable_brownian _)).sub (measurable_const.mul (measurable_brownian _))

/-- `bmPath` is a Gaussian process (Mathlib's
`IsGaussianProcess`): each `W t` is a fixed linear combination of the two values
`B(t/(1+t))`, `B(1)` of the Gaussian process `brownian`. -/
theorem isGaussianProcess_bmPath : IsGaussianProcess bmPath gaussSeq := by
  classical
  refine isGaussianProcess_brownian.of_isGaussianProcess fun t => ?_
  let I : Finset unitInterval := {bmTime t, 1}
  have h1 : bmTime t ∈ I := by simp [I]
  have h2 : (1 : unitInterval) ∈ I := by simp [I]
  refine ⟨I, (1 + (t : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨_, h1⟩
    - (t : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨_, h2⟩, fun ω => ?_⟩
  simp [bmPath, Finset.restrict]

/-- Each `B(u)` of the `[0,1]` motion is centred.
The mean half of `gaussSeq_map_brownian`. -/
lemma integral_brownian (u : unitInterval) : ∫ ω, brownian u ω ∂gaussSeq = 0 := by
  have h : HasLaw (brownian u) (gaussianReal 0 (u : ℝ).toNNReal) gaussSeq :=
    ⟨(measurable_brownian u).aemeasurable, gaussSeq_map_brownian u⟩
  rw [h.integral_eq, integral_id_gaussianReal]

/-- `bmPath` is centred, `E[W t] = 0`. -/
theorem integral_bmPath (t : ℝ≥0) : ∫ ω, bmPath t ω ∂gaussSeq = 0 := by
  have := isProbabilityMeasure_gaussSeq
  unfold bmPath
  rw [integral_sub ((memLp_brownian _).integrable one_le_two |>.const_mul _)
    ((memLp_brownian _).integrable one_le_two |>.const_mul _), integral_const_mul,
    integral_const_mul, integral_brownian, integral_brownian]
  ring

/-- **covariance of `bmPath`**: for `s ≤ t`,
`cov[W s, W t] = s` (Brownian-bridge covariance `min(u,v) − uv` times `(1+s)(1+t)`). -/
theorem covariance_bmPath {s t : ℝ≥0} (hst : s ≤ t) :
    cov[bmPath s, bmPath t; gaussSeq] = s := by
  have := isProbabilityMeasure_gaussSeq
  have hs := memLp_brownian (bmTime s)
  have ht := memLp_brownian (bmTime t)
  have h1 := memLp_brownian 1
  have hS : bmPath s = fun ω => (1 + (s : ℝ)) * brownian (bmTime s) ω - s * brownian 1 ω := rfl
  have hT : bmPath t = fun ω => (1 + (t : ℝ)) * brownian (bmTime t) ω - t * brownian 1 ω := rfl
  have hZ : MemLp (fun ω => (1 + (t : ℝ)) * brownian (bmTime t) ω - t * brownian 1 ω) 2
      gaussSeq := (ht.const_mul _).sub (h1.const_mul _)
  rw [hS, hT, covariance_fun_sub_left (hs.const_mul _) (h1.const_mul _) hZ,
    covariance_fun_sub_right (hs.const_mul _) (ht.const_mul _) (h1.const_mul _),
    covariance_fun_sub_right (h1.const_mul _) (ht.const_mul _) (h1.const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, covariance_brownian]
  have hm := coe_bmTime_mono hst
  have hs1 : ((bmTime s : unitInterval) : ℝ) ≤ 1 := (bmTime s).2.2
  have ht1 : ((bmTime t : unitInterval) : ℝ) ≤ 1 := (bmTime t).2.2
  rw [min_eq_left hm]
  simp only [Set.Icc.coe_one, min_self]
  rw [min_eq_left hs1, min_eq_right ht1, coe_bmTime, coe_bmTime]
  have h0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have h0' : (0 : ℝ) ≤ t := t.coe_nonneg
  field_simp
  ring

/-- `bmPath` is a pre-Brownian motion (Mathlib's `IsPreBrownianReal`), by
`IsGaussianProcess.isPreBrownianReal_of_covariance`. -/
theorem isPreBrownianReal_bmPath : IsPreBrownianReal bmPath gaussSeq :=
  isGaussianProcess_bmPath.isPreBrownianReal_of_covariance integral_bmPath
    fun _ _ hst => covariance_bmPath hst

/-- **`bmPath` is a Brownian motion** (Mathlib's `IsBrownianReal`); its paths are continuous for
EVERY `ω`, not only almost surely. -/
theorem isBrownianReal_bmPath : IsBrownianReal bmPath gaussSeq :=
  ⟨isPreBrownianReal_bmPath, Eventually.of_forall continuous_bmPath⟩

/-- **a Brownian motion on `[0, ∞)` exists**, in the sense of Mathlib's `IsBrownianReal`. -/
theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P :=
  ⟨ℕ → ℝ, inferInstance, gaussSeq, isProbabilityMeasure_gaussSeq, bmPath, isBrownianReal_bmPath⟩

/-- The existence theorem in the form the tools of
`BrownianTools` uses: a Brownian motion with each `W t` measurable and with EVERY path
continuous and starting at `0`. -/
theorem exists_isBrownianReal_measurable_continuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P ∧ (∀ t, Measurable (W t)) ∧
        ∀ ω, Continuous (fun t => W t ω) ∧ W 0 ω = 0 :=
  ⟨ℕ → ℝ, inferInstance, gaussSeq, isProbabilityMeasure_gaussSeq, bmPath, isBrownianReal_bmPath,
    measurable_bmPath, fun ω => ⟨continuous_bmPath ω, bmPath_zero ω⟩⟩

end Strzalecki.ResponseTimes
