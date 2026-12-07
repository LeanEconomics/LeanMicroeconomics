/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating optimized values by feasible repairs

Support for Kreps I, Proposition 11.1, pp. 262–266. Equal first-order lower and upper
bounds determine the derivative. Strict differentiability controls objective differences
at two moving endpoints, although neither endpoint need itself be differentiable.
A vanishing differentiable factor times a continuous factor has the expected derivative.
The final theorem packages the two feasible budget repairs used in the economic proof.
These are generic support lemmas; the primitive consumer assumptions are separate.
-/

open Filter Topology Asymptotics
namespace Kreps.ClassicDemandTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two local bounds with the same value and derivative determine the middle derivative. -/
theorem hasFDerivAt_of_eventually_between {f lo hi : E → ℝ} {a : E} {L : E →L[ℝ] ℝ}
    (hl : HasFDerivAt lo L a) (hh : HasFDerivAt hi L a)
    (hl0 : lo a = f a) (hh0 : hi a = f a)
    (hlo : ∀ᶠ t in 𝓝 a, lo t ≤ f t) (hhi : ∀ᶠ t in 𝓝 a, f t ≤ hi t) :
    HasFDerivAt f L a := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hl' := hl.isLittleO.bound hε
  have hh' := hh.isLittleO.bound hε
  filter_upwards [hl', hh', hlo, hhi] with t hlt hht hlot hhit
  rw [Real.norm_eq_abs, abs_le] at hlt hht ⊢
  rw [hl0] at hlt
  rw [hh0] at hht
  constructor <;> linarith

/-- Strict differentiability differentiates a difference along two moving endpoints,
provided their difference is differentiable. Neither endpoint must be differentiable. -/
theorem strictFDerivAt_moving_difference {u : F → ℝ} {D : F →L[ℝ] ℝ}
    {x : F} (hu : HasStrictFDerivAt u D x) {y z : E → F} {a : E}
    (hy : Tendsto y (𝓝 a) (𝓝 x)) (hz : Tendsto z (𝓝 a) (𝓝 x))
    (hy0 : y a = x) (hz0 : z a = x) {A : E →L[ℝ] F}
    (hd : HasFDerivAt (fun t => y t - z t) A a) :
    HasFDerivAt (fun t => u (y t) - u (z t)) (D.comp A) a := by
  have hb : (fun t => y t - z t) =O[𝓝 a] (fun t => t - a) := by
    simpa [hy0, hz0] using hd.isBigO_sub
  have hr := (hu.isLittleO.comp_tendsto (hy.prodMk_nhds hz)).trans_isBigO hb
  have hl := (D.hasFDerivAt.comp a hd).isLittleO
  apply HasFDerivAt.of_isLittleO
  convert hr.add hl using 1
  ext t
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hy0, hz0, sub_self,
    map_zero, sub_zero]
  ring

/-- Only continuity of the second factor is needed when the differentiable first factor vanishes. -/
theorem hasFDerivAt_mul_continuous_zero {g h : E → ℝ} {a : E} {L : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g L a) (hg0 : g a = 0) (hh : ContinuousAt h a) :
    HasFDerivAt (fun t => g t * h t) ((h a) • L) a := by
  have hb : (fun t => g t) =O[𝓝 a] (fun t => ‖t - a‖) := by
    simpa [hg0] using hg.isBigO_sub.norm_right
  have hh' : (fun t => h t - h a) =o[𝓝 a] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hh.tendsto.sub_const (h a))
  have he : (fun t => g t * (h t - h a)) =o[𝓝 a] (fun t => t - a) := by
    apply IsLittleO.of_norm_right
    simpa only [mul_one] using hb.mul_isLittleO hh'
  have hl := (hg.const_mul (h a)).isLittleO
  apply HasFDerivAt.of_isLittleO
  convert he.add hl using 1
  ext t
  simp only [hg0, zero_mul, mul_zero, sub_zero, smul_apply, smul_eq_mul]
  ring

/-- Matching first-order feasible repairs prove an optimized value derivative, without
assuming differentiability of the optimizing selection. -/
theorem optimalValue_hasFDerivAt_of_repairs {u : F → ℝ} {D : F →L[ℝ] ℝ}
    {x : F} (hu : HasStrictFDerivAt u D x) {v : E → ℝ} {a : E}
    {lo y hi : E → F} {A : E →L[ℝ] F} (hv0 : v a = u x)
    (hlo0 : lo a = x) (hlo : HasFDerivAt lo A a)
    (hy : Tendsto y (𝓝 a) (𝓝 x)) (hhi : Tendsto hi (𝓝 a) (𝓝 x))
    (hy0 : y a = x) (hhi0 : hi a = x)
    (hd : HasFDerivAt (fun t => y t - hi t) A a)
    (hlower : ∀ᶠ t in 𝓝 a, u (lo t) ≤ v t)
    (hupper : ∀ᶠ t in 𝓝 a, v t ≤ u (y t) - u (hi t) + v a) :
    HasFDerivAt v (D.comp A) a := by
  apply hasFDerivAt_of_eventually_between
    (lo := fun t => u (lo t)) (hi := fun t => u (y t) - u (hi t) + v a)
  · exact (hlo0 ▸ hu.hasFDerivAt).comp a hlo
  · exact (strictFDerivAt_moving_difference hu hy hhi hy0 hhi0 hd).add_const (v a)
  · rw [hlo0, hv0]
  · simp [hy0, hhi0]
  · exact hlower
  · exact hupper

end Kreps.ClassicDemandTheory
