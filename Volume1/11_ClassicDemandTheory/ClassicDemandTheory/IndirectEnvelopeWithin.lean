/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.IndirectEnvelopeSupport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Envelope estimates on a closed consumption domain

Kreps I, Proposition 11.1, pp. 262–266. Continuously differentiable utility on a convex
consumption domain has a strict first-order estimate along pairs within that domain.
The proof uses Mathlib's local mean-value estimate for a continuous derivative field.
Consequently the two feasible budget repairs establish the optimized-value derivative
even at boundary bundles, without assuming an ambient differentiable extension.
-/

namespace Kreps.ClassicDemandTheory
open Filter Topology Asymptotics
open scoped NNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous derivative field on a convex domain gives a strict within-domain estimate. -/
theorem convex_continuousDerivative_strictWithin {s : Set E} (hs : Convex ℝ s)
    {f : E → F} {D : E → E →L[ℝ] F} {x : E}
    (hd : ∀ y ∈ s, HasFDerivWithinAt f (D y) s y) (hc : ContinuousWithinAt D s x) :
    (fun p : E × E => f p.1 - f p.2 - D x (p.1 - p.2)) =o[𝓝[s ×ˢ s] (x,x)]
      (fun p : E × E => p.1 - p.2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  have he : ‖D x - D x‖₊ < e := by
    simpa only [sub_self, nnnorm_zero] using (show (0 : ℝ≥0) < e from hε)
  have hder : ∀ᶠ y in 𝓝[s] x,
      HasFDerivWithinAt (fun z => f z - D x z) (D y - D x) s y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).sub (D x).hasFDerivWithinAt
  obtain ⟨t, ht, hl⟩ :=
    hs.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
      hder (hc.sub continuousWithinAt_const) e he
  apply mem_nhdsWithin_prod_iff.mpr
  refine ⟨t, ht, t, ht, fun p hp => ?_⟩
  have h := (lipschitzOnWith_iff_norm_sub_le.mp hl) hp.1 hp.2
  have heq : f p.1 - D x p.1 - (f p.2 - D x p.2) =
      f p.1 - f p.2 - D x (p.1 - p.2) := by rw [map_sub]; abel
  change ‖f p.1 - f p.2 - D x (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖
  rw [show (e : ℝ) = ε from rfl] at h
  simpa only [heq] using h

/-- C¹ on a convex unique-differentiability domain gives the strict two-point remainder. -/
theorem contDiffOn_strictWithin {s : Set E} (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) {f : E → F} (hf : ContDiffOn ℝ 1 f s) {x : E} (hx : x ∈ s) :
    (fun p : E × E => f p.1 - f p.2 - fderivWithin ℝ f s x (p.1 - p.2))
      =o[𝓝[s ×ˢ s] (x,x)] (fun p : E × E => p.1 - p.2) :=
  convex_continuousDerivative_strictWithin hs
    (fun y hy => (hf.differentiableOn (by norm_num) y hy).hasFDerivWithinAt)
    (hf.continuousOn_fderivWithin hsu le_rfl x hx)


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Differentiate objective differences along domain-constrained moving endpoints. -/
theorem contDiffOn_moving_difference {s : Set E} (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u s) {x : E} (hx : x ∈ s)
    {y z : P → E} {a : P} (hy : Tendsto y (𝓝 a) (𝓝[s] x))
    (hz : Tendsto z (𝓝 a) (𝓝[s] x)) (hy0 : y a = x) (hz0 : z a = x)
    {A : P →L[ℝ] E} (hd : HasFDerivAt (fun t => y t - z t) A a) :
    HasFDerivAt (fun t => u (y t) - u (z t)) ((fderivWithin ℝ u s x).comp A) a := by
  have hb : (fun t => y t - z t) =O[𝓝 a] (fun t => t - a) := by
    simpa [hy0, hz0] using hd.isBigO_sub
  have ht : Tendsto (fun t => (y t, z t)) (𝓝 a) (𝓝[s ×ˢ s] (x,x)) := by
    rw [nhdsWithin_prod_eq]
    exact hy.prodMk hz
  have hr := ((contDiffOn_strictWithin hs hsu hu hx).comp_tendsto ht).trans_isBigO hb
  have hl := ((fderivWithin ℝ u s x).hasFDerivAt.comp a hd).isLittleO
  apply HasFDerivAt.of_isLittleO
  convert hr.add hl using 1
  ext t
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hy0, hz0, sub_self,
    map_zero, sub_zero]
  ring

/-- The closed-domain envelope theorem from two feasible repairs with matching
first-order effects. -/
theorem optimalValue_hasFDerivAt_of_withinRepairs {s : Set E} (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u s) {x : E} (hx : x ∈ s)
    {v : P → ℝ} {a : P} {lo y hi : P → E} {A : P →L[ℝ] E} (hv0 : v a = u x)
    (hlo0 : lo a = x) (hlo : HasFDerivAt lo A a) (hlos : Tendsto lo (𝓝 a) (𝓝[s] x))
    (hy : Tendsto y (𝓝 a) (𝓝[s] x)) (hhi : Tendsto hi (𝓝 a) (𝓝[s] x))
    (hy0 : y a = x) (hhi0 : hi a = x)
    (hd : HasFDerivAt (fun t => y t - hi t) A a)
    (hlower : ∀ᶠ t in 𝓝 a, u (lo t) ≤ v t)
    (hupper : ∀ᶠ t in 𝓝 a, v t ≤ u (y t) - u (hi t) + v a) :
    HasFDerivAt v ((fderivWithin ℝ u s x).comp A) a := by
  have hconst : Tendsto (fun _ : P => x) (𝓝 a) (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hx⟩
  have hlow := contDiffOn_moving_difference hs hsu hu hx hlos hconst hlo0 rfl
    (hlo.sub_const x)
  have hlow' : HasFDerivAt (fun t => u (lo t)) ((fderivWithin ℝ u s x).comp A) a := by
    simpa only [sub_add_cancel] using hlow.add_const (u x)
  apply hasFDerivAt_of_eventually_between hlow'
    ((contDiffOn_moving_difference hs hsu hu hx hy hhi hy0 hhi0 hd).add_const (v a))
  · rw [hlo0, hv0]
  · simp [hy0, hhi0]
  · exact hlower
  · exact hupper

end Kreps.ClassicDemandTheory
